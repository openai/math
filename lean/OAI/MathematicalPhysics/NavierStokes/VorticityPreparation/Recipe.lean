module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Frame
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Peel.Projection

/-!
# Peeling recipe

Relative words use depths zero and up; moving them to a base depth
produces the schedule. At step i:

* From the current relative residual take a projection targeting
  degree i.
* Use the local filter on this; project again to obtain the local
  correction.
* Update the residual by the inverse of the correction.
* Also keep a ledger of short replacements for the inverse
  corrections: same recipe, using the short filter instead.

Using the rate recurrences, at each standard step the local and
short corrections have the same action; and the residual at depth
N is good through this step. Thus the long sample followed by
the ledger is good in all degrees.
-/

open OAI.Analysis.AsymptoticField Hyperfinite
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Polynomial

/-!
## Shift polynomial calculus

Work directly on Hyper-real representatives of depth sequences,
to avoid manipulating iterated sums in Col.
-/

namespace VorticityPreparation.Asymptotic.Hyper

def seqShift : Module.End ℝ (ℕ → ℝ) where
  toFun f n := f (n + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def shiftDot (p : Hyper ℝ[X]) (F : Hyper (ℕ → ℝ)) : Hyper (ℕ → ℝ) :=
  ⌜aeval seqShift (↧p) (↧F)⌝

private theorem shift_pow (f : ℕ → ℝ) (n l : ℕ) :
    (seqShift ^ n) f l = f (l + n) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply, ih, ← add_assoc]
    rfl

private theorem dot_formula (p : ℝ[X]) (f : ℕ → ℝ) (l : ℕ) :
    aeval seqShift p f l =
      ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * f (l + i) := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
  rw [map_sum, LinearMap.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, aeval_C, map_pow, aeval_X, Module.End.mul_apply, ← shift_pow f i l]
  rfl

variable (p q : Hyper ℝ[X]) (F : Hyper (ℕ → ℝ)) (l : Hyper ℕ)

theorem shiftDot_formula :
    (shiftDot p) F l = p.stencilDot ⌜fun i => ↧F (↧l + i)⌝ := by
  transfer j; exact dot_formula ..

theorem shiftDot_sub :
    (shiftDot (p - q)) F l =
      (shiftDot p) F l - (shiftDot q) F l := by
  transfer j; rw [map_sub]; rfl

theorem shiftDot_one : (shiftDot (1 : Hyper ℝ[X])) F l = F l := by
  transfer j; rw [map_one]; rfl

theorem shiftDot_mul :
    (shiftDot (p * q)) F l = (shiftDot p)
      (shiftDot q F) l := by
  transfer j; rw [map_mul]; rfl

theorem shiftDot_varPow (k : Hyper ℕ) :
    (shiftDot (varPow k)) F l = F (l + k) := by
  transfer j; rw [map_pow, aeval_X]; exact shift_pow ..

variable {p F l} [Scale]

theorem shiftDot_sum (hp : p.natDegree.Poly)
    {f : Hyper ℕ → 𝓡}
    (h : ∀ k ≤ p.natDegree, (p.coeffAt k * F (l + k)).ProjectsTo (f k)) :
    (shiftDot p F l).ProjectsTo ((p.natDegree + 1).range.sum f) := by
  let g := ⌜fun k => (↧p).coeff k * ↧F (↧l + k)⌝
  rw [shiftDot_formula, show p.stencilDot ⌜fun i => ↧F (↧l + i)⌝ =
      ⌜∑ k ∈ ↧((p.natDegree + 1).range), ↧g k⌝ by transfer j; rfl]
  apply Hyper.projectsTo_sum hp.succ.card_range
  intro k hk
  rw [show g k = p.coeffAt k * F (l + k) by transfer j; rfl]
  exact h k (Hyper.lt_hsucc_iff.mp (Hyper.mem_range.mp hk))

theorem shiftDot_zero (hp : (Cheap p))
    (h : ∀ k ≤ p.natDegree, (F (l + k)).ProjectsTo 0) :
    (shiftDot p F l).ProjectsTo 0 := by
  rw [← Hyper.sum_zero hp.small.poly.succ.card_range]
  refine shiftDot_sum hp.small.poly (fun k hk => ?_)
  simpa only [mul_zero] using (hp.coeff k).moderate.represents.mul (h k hk)

end VorticityPreparation.Asymptotic.Hyper

namespace VorticityPreparation.LaunchDepth.Peel

open Analysis.AsymptoticField Asymptotic.Hyper Action Lens

section

variable [Scale]
variable {S I : Type} {a : Excursion.Action ℕ S I} {L : (Action.Lens a)}
variable {w : Excursion.Schedule ℕ} {n : ℕ}

def RepresentsDepth (t : L.Test) (n : ℕ) (w : Excursion.Schedule ℕ) (F : Hyper (ℕ → ℝ)) : Prop :=
  ∀ l, a.Fits (w.moved l) → (F l).ProjectsTo (a.coeff (w.moved l) t.x t.i n)

theorem depth_rep (t : L.Test) (n : ℕ) (w : Excursion.Schedule ℕ) : ∃ F, RepresentsDepth t n w F :=
  NearlyInternalOn.representing (s := {l | a.Fits (w.moved l)})
    ((t.ni n).comp (by ni_hyper) fun _ h => h)

def Allowed (a : Excursion.Action ℕ S I) (j U : Hyper ℕ) : Prop :=
  ∀ k, j ≤ k → k ≤ U → a.allowed k

variable {j U s l : Hyper ℕ} {p q : Hyper ℝ[X]} {t : L.Test} {F : Hyper (ℕ → ℝ)}

theorem Allowed.moved (h : Allowed a j U)
    (hw : Excursion.ScheduleFits (· ≤ s) w) (lo : j ≤ l) (hi : l + s ≤ U) :
    a.Fits (w.moved l) := by
  refine ScheduleFits.recolor hw fun k hk => ?_
  have ok : a.allowed (l + k) :=
    h _ (lo.trans le_self_add) ((add_le_add le_rfl hk).trans hi)
  convert ok using 1
  transfer i; rfl

/-- Apply recurrence with a multiple of the annihilator, provided there
is room in the depth range. -/
theorem RepresentsDepth.zero (f : RepresentsDepth t n w F)
    (hn : 0 < n) (h : Allowed a j U) (hw : Excursion.ScheduleFits (· ≤ s) w)
    (recurs : a.Recurs t.x t.i j U q) {r} (hp : Multiple r q p)
    (lo : j ≤ l) (hi : l + r + s ≤ U) :
    (shiftDot p F l).ProjectsTo 0 := by
  obtain ⟨u, rfl, hu, d⟩ := hp
  rw [shiftDot_mul]
  refine shiftDot_zero hu fun k hk => ?_
  have low : j ≤ l + k := lo.trans le_self_add
  have up : l + k + s + q.natDegree ≤ U := by
    rw [add_right_comm, add_assoc l]
    exact (add_le_add (add_le_add le_rfl ((add_le_add hk le_rfl).trans d)) le_rfl).trans hi
  rw [shiftDot_formula]
  refine recurs w _ _ hw low up n hn _ ?_
  intro m hm
  rw [show (⌜fun i => ↧F (↧(l + k) + i)⌝) m = F (l + k + m) by transfer i; rfl]
  exact f _ (h.moved hw (low.trans le_self_add)
    (by rw [add_right_comm]; exact (add_le_add le_rfl hm).trans up))

end

section

/-!
## Realizing a stencil

The input is a schedule on relative atoms. Move it to depths and
combine the copies to realize the stencil coefficient at one degree.
-/

namespace RealPattern

def line (i : ℕ) (p : ℝ[X]) (w : Excursion.Word ℕ) (l k : ℕ) : Excursion.Word ℕ :=
  spread i (p.coeff k) (w.recolor (l + k + ·))

def stencil (i : ℕ) (p : ℝ[X]) (w : Excursion.Word ℕ) (l : ℕ) : Excursion.Word ℕ :=
  (List.range (p.natDegree + 1)).flatMap (line i p w l)

theorem move_stencil (i p w l) :
    (stencil i p w 0).recolor (l + ·) = stencil i p w l := by
  have e (k) : (line i p w 0 k).recolor (l + ·) = line i p w l k := by
    simp only [line, spread, Word.recolor_append, Word.recolor_dil, Word.recolor_back,
      Word.recolor_recolor, Function.comp_def, zero_add, add_assoc]
  unfold stencil
  rw [Excursion.Word.recolor, List.map_flatMap]
  rw [← funext e]
  rfl

end RealPattern

def line (i : Hyper ℕ) (p : Hyper ℝ[X]) (w : Excursion.Schedule ℕ) (l : Hyper ℕ) :
    Hyper (ℕ → Excursion.Word ℕ) :=
  ⌜RealPattern.line ↧i ↧p ↧w ↧l⌝

def stencil (i : Hyper ℕ) (p : Hyper ℝ[X]) (w : Excursion.Schedule ℕ) (l : Hyper ℕ) :
    Excursion.Schedule ℕ :=
  (p.natDegree + 1).irange.bind (line i p w l)

theorem line_apply (i p w l k) :
    line i p w l k = spread i (p.coeffAt k) (w.moved (l + k)) := by
  transfer j; rfl

theorem move_stencil (i p w l) : (stencil i p w 0).moved l = stencil i p w l := by
  transfer j; exact RealPattern.move_stencil ..

variable [Scale]
variable {i l : Hyper ℕ} {p : Hyper ℝ[X]} {w : Excursion.Schedule ℕ} {A : Hyper ℕ → Prop}

theorem sound_stencil (hp : (Short p))
    (hw : ∀ k ≤ p.natDegree, Sound A (w.moved (l + k))) :
    Sound A (stencil i p w l) := by
  refine Sound.bind_range (hp.finite.add Hyper.finiteN_one) fun k hk => ?_
  rw [line_apply]
  exact (hw k (Hyper.lt_hsucc_iff.mp hk)).spread i (hp.cheap.coeff k)

theorem fit_stencil (hp : (Cheap p))
    (hw : ∀ k ≤ p.natDegree, Excursion.ScheduleFits A (w.moved (l + k))) :
    Excursion.ScheduleFits A (stencil i p w l) := by
  refine ScheduleFits.bind (by rw [Hyper.length_irange]; exact hp.small.add Hyper.small_one)
    fun k hk => ?_
  rw [line_apply]
  have h := hw k (Hyper.lt_hsucc_iff.mp (Hyper.mem_irange.mp hk))
  exact ScheduleFits.append (ScheduleFits.dil h (plus_wide i (hp.coeff k)).slow)
    (ScheduleFits.back (ScheduleFits.dil h (plus_wide i (hp.coeff k).neg).slow))

variable {S I : Type} {a : Excursion.Action ℕ S I}
variable {law : a.Laws} {n : ℕ}

/-- Output realizes the filter at l: identity below degree n,
degree n given by applying the filter to the input depth sequence. -/
structure Realizes (law : a.Laws) (n : ℕ) (p : Hyper ℝ[X]) (w : Excursion.Schedule ℕ) (l : Hyper ℕ)
    (out : Excursion.Schedule ℕ) : Prop where
  cut : (Laws.full law).Cut n out Hyper.nil
  rep {L : Lens a} {t : L.Test} {F} : RepresentsDepth t n w F →
    (shiftDot p F l).ProjectsTo (a.coeff out t.x t.i n)

theorem realize (hn : 0 < n) (hp : (Cheap p))
    (h : ∀ k ≤ p.natDegree, (Laws.full law).Cut n (w.moved (l + k)) Hyper.nil) :
    Realizes law n p w l (stencil (Hyper.std n) p w l) := by
  have lines (k) (hk : k ≤ p.natDegree) :
      (Laws.full law).Cut n (line (Hyper.std n) p w l k) Hyper.nil ∧
      ∀ t : (Laws.full law).Test, t.diff n (line (Hyper.std n) p w l k) Hyper.nil =
        (p.coeffAt k).col * t.diff n (w.moved (l + k)) Hyper.nil := by
    rw [line_apply]
    have hi : 0 < Hyper.std n := Hyper.std_nat_strictMono hn
    simpa only [spread_nil, moment_target hi] using spread_cut (Hyper.std n) (hp.coeff k) (h k hk)
  obtain ⟨c, d⟩ := cut_diff_range0
    (fit_stencil hp (fun k hk => (h k hk).left))
    hp.small.poly.succ (fun k hk => (lines k (Hyper.lt_hsucc_iff.mp hk)).1)
  refine ⟨c, fun {L t F} f => ?_⟩
  let u := Laws.test law t.dom t.i
  change (shiftDot p F l).ProjectsTo
    (a.coeff (stencil (Hyper.std n) p w l) u.x u.i n)
  rw [← u.diff_nil _ hn, stencil, d]
  refine shiftDot_sum hp.small.poly (fun k hk => ?_)
  rw [(lines k hk).2, u.diff_nil _ hn]
  exact (hp.coeff k).moderate.represents.mul (f _ (h k hk).left)

end

section

/-! ## Correction and ledger recursion -/

namespace RealPattern

def fixWord (d i : ℕ) (w : Excursion.Word ℕ) (p : ℝ[X]) (l : ℕ) : Excursion.Word ℕ :=
  proj i d (stencil i p (proj i d w) l)

def residual (d : ℕ) (χ : ℝ[X]) : ℕ → Excursion.Word ℕ
  | 0 => Excursion.Word.unit 0
  | k + 1 =>
      let w := residual d χ k
      w ++ (fixWord d (k + 1) w χ 0).back

def ledger (d j : ℕ) (χ ψ : ℝ[X]) : ℕ → Excursion.Word ℕ
  | 0 => []
  | k + 1 =>
      ledger d j χ ψ k ++ (fixWord d (k + 1) (residual d χ k) ψ j).back

end RealPattern

namespace Frame

variable (z : Frame)

/-- Relative residual after k steps. Initially the long sample (when based at N). -/
def residual (k : Hyper ℕ) : Excursion.Schedule ℕ :=
  ⌜RealPattern.residual ↧(z.d) ↧(z.χ) ↧k⌝

/-- First projection (targeting degree k+1). -/
def focus (k : Hyper ℕ) := proj (k + 1) z.d (z.residual k)

/-- Focus, filter with p at base l, then project again. -/
def correction (k : Hyper ℕ) (p : Hyper ℝ[X]) (l : Hyper ℕ) : Excursion.Schedule ℕ :=
  proj (k + 1) z.d (stencil (k + 1) p (z.focus k) l)

/-- Short stand-ins for the steps taken. -/
def ledger (j k : Hyper ℕ) : Excursion.Schedule ℕ :=
  ⌜RealPattern.ledger ↧(z.d) ↧j ↧(z.χ) ↧(z.ψ) ↧k⌝

theorem residual_zero : z.residual 0 = (0 : Hyper ℕ).unit := by
  transfer i; rfl

theorem residual_step (k : Hyper ℕ) :
    z.residual (k + 1) = z.residual k ++ (z.correction k z.χ 0).back := by
  transfer i; rfl

theorem move_zero (l) : (z.residual 0).moved l = l.unit := by
  rw [residual_zero]
  transfer i
  simp [Excursion.Word.recolor, Excursion.Word.unit, Excursion.Evt.recolor]

theorem move_step (k l : Hyper ℕ) :
    (z.residual (k + 1)).moved l =
      (z.residual k).moved l ++ (z.correction k z.χ l).back := by
  have eq (w v : Excursion.Schedule ℕ) :
      (w ++ v.back).moved l = w.moved l ++ (v.moved l).back := by
    transfer i; rw [Word.recolor_append, Word.recolor_back]
  rw [residual_step, eq, correction, moved_proj, move_stencil, correction]

theorem ledger_zero (j : Hyper ℕ) : z.ledger j 0 = Hyper.nil := by transfer i; rfl

theorem ledger_step (j k : Hyper ℕ) :
    z.ledger j (k + 1) = z.ledger j k ++ (z.correction k z.ψ j).back := by
  transfer i; rfl

end Frame

def ShortRange (j k : Hyper ℕ) : Prop := j ≤ k ∧ k ≤ j + j

variable [Scale]
variable {j : Hyper ℕ} {z : Frame}

/-- Recipe budget. -/
@[mk_iff] structure Within (z : Frame) (j : Hyper ℕ) : Prop where
  projector : ∀ k < z.d, Projector (k + 1) z.d
  residual : ∀ k ≤ z.d, Excursion.ScheduleFits (· ≤ room j) (z.residual k)
  ledger : ∀ k ≤ z.d, Excursion.ScheduleFits (ShortRange j) (z.ledger j k)

mk_iff_of_inductive_prop OAI.Analysis.AsymptoticField.Hyperfinite.Excursion.ScheduleFits
  OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.fits_iff

theorem closed_within : Hyper.Closed (fun z => Within (unpack z) j) := by
  simp only [within_iff, projector_iff, step_iff, fits_iff, ShortRange]
  hyper_closed

variable (f : FiniteFrame z) (hj : j.Big)
include f hj

theorem FiniteFrame.sound (k) (hk : k ≤ z.d) :
    Sound Hyper.FiniteN (z.residual k) ∧ Sound (ShortRange j) (z.ledger j k) := by
  refine (f.d.mono hk).induction ?_ (fun i hi ih => ?_)
  · rw [Frame.residual_zero, Frame.ledger_zero]
    exact ⟨.unit Hyper.finiteN_zero, .nil⟩
  rw [Frame.residual_step, Frame.ledger_step]
  have fi := f.d.mono ((Hyper.hsucc_le hi).trans hk)
  have g : Sound Hyper.FiniteN (z.focus i) := ih.1.projection fi f.d
  constructor
  · refine ih.1.append (Sound.back (Sound.projection ?_ fi f.d))
    refine sound_stencil f.local_filter (fun l hl => g.moved (fun _ hm => ?_))
    exact (Hyper.finiteN_zero.add (f.local_filter.finite.mono hl)).add hm
  · refine ih.2.append (Sound.back (Sound.projection ?_ fi f.d))
    refine sound_stencil f.short_filter (fun l hl => g.moved (fun _ hm => ?_))
    rw [add_assoc]
    exact ⟨le_self_add, add_le_add le_rfl (((f.short_filter.finite.mono hl).add hm).le hj)⟩

theorem FiniteFrame.within : Within z j where
  projector k hk := finite_projector (Hyper.hsucc_pos k) (f.d.mono (Hyper.hsucc_le hk)) f.d
  residual k hk := ScheduleFits.mono (f.sound hj k hk).1.fits fun _ h => h.le (room_big hj)
  ledger k hk := (f.sound hj k hk).2.fits

end

/-! ## Effect of peeling, given rates -/

variable [Scale]
variable {S I : Type} {a : Excursion.Action ℕ S I}

structure Setup (j N : Hyper ℕ) (z : Frame) (L : Lens a) : Prop where
  budget : Budget j N z
  within : Within z j
  big : z.d.Big
  le : j ≤ N
  allowed : Allowed a j (N + j)
  rates : a.Rates L.planar L.bad j (N + j) z.s

namespace Setup

variable {j N : Hyper ℕ} {z : Frame} {L : Lens a}
variable (s : Setup j N z L)
variable {k l : Hyper ℕ} {p : Hyper ℝ[X]}
include s

theorem start_fit : a.Fits N.unit :=
  ScheduleFits.unit (s.allowed _ s.le le_self_add)

theorem short_fit {w : Excursion.Schedule ℕ}
    (hw : Excursion.ScheduleFits (ShortRange j) w) : a.Fits w :=
  ScheduleFits.mono hw fun _ h => s.allowed _ h.1 (h.2.trans (add_le_add s.le le_rfl))

private theorem focus (hk : k < z.d) :
    Excursion.ScheduleFits (· ≤ room j) (z.focus k) :=
  (s.within.projector _ hk).fit le_rfl (s.within.residual k hk.le)

private theorem sample {w : Excursion.Schedule ℕ} (hw : Excursion.ScheduleFits (· ≤ room j) w)
    (lo : j ≤ l) (hi : l ≤ N) {m} (hm : m ≤ room j) :
    a.Fits (w.moved (l + m)) :=
  s.allowed.moved hw (lo.trans le_self_add)
    (by rw [add_assoc]; exact add_le_add hi ((add_le_add hm le_rfl).trans room_le))

private theorem central (hk : k < z.d) {n : ℕ} (hn : Hyper.std n ≤ k + 1) :
    (Laws.full L.law).Cut n (z.correction k z.ψ j) Hyper.nil := by
  apply (s.within.projector _ hk).central s.big _ _ hn
  exact fit_stencil s.budget.short_filter.cheap fun _ h =>
    s.sample (s.focus hk) le_rfl s.le (h.trans s.budget.short_filter.deg)

variable (r : ℕ)

private theorem projOk : Projector (Hyper.std r + 1) z.d :=
  s.within.projector _ (s.big.gt r)

private theorem realizes (hp : Light j p) (lo : j ≤ l) (hi : l ≤ N) :
    Realizes L.law (r + 1) p (z.focus (Hyper.std r)) l
      (stencil (Hyper.std r + 1) p (z.focus (Hyper.std r)) l) := by
  refine realize (Nat.succ_pos _) hp.cheap ?_
  intro k hk
  rw [Frame.focus, moved_proj]
  exact (s.projOk r).central s.big _
    (s.sample (s.within.residual _ (s.big r)) lo hi (hk.trans hp.deg)) le_rfl

/-- At step r+1 the short correction agrees with the local one.
The stencil inputs to second projection agree through degree r+1:
at r+1 compare on representatives, using the full recurrence. -/
theorem replacements (n) :
    (Laws.full L.law).Cut n (z.correction (Hyper.std r) z.χ N)
      (z.correction (Hyper.std r) z.ψ j) := by
  have c := s.realizes r s.budget.local_filter s.le le_rfl
  have d := s.realizes r s.budget.short_filter le_rfl s.le
  refine (s.projOk r).all_cuts s.big n ((c.cut.trans d.cut.symm).succ ?_) rfl
  intro t
  obtain ⟨F, f⟩ := depth_rep t (r + 1) (z.focus (Hyper.std r))
  have zero := f.zero (Nat.succ_pos _) s.allowed (s.focus (s.big.gt r))
    (s.rates.full t.dom t.i) s.budget.full le_rfl (by
      rw [← add_assoc j, add_tsub_cancel_of_le s.le, add_assoc]
      exact add_le_add le_rfl room_le)
  rw [shiftDot_sub, shiftDot_mul, shiftDot_varPow, add_tsub_cancel_of_le s.le] at zero
  exact ((c.rep f).sub (d.rep f)).col.symm.trans zero.col

/-- The step gains goodness: the local correction matches the bad
coefficient, using that projection preserves it under through-degree-r
goodness and that χ is one modulo the bad recurrence polynomial. -/
private theorem gain
    (g : L.Cut (r + 1) ((z.residual (Hyper.std r)).moved N) Hyper.nil) :
    L.Cut (r + 2) ((z.residual (Hyper.std (r + 1))).moved N) Hyper.nil := by
  have c := s.realizes r s.budget.local_filter s.le le_rfl
  have ok := s.projOk r
  have cw : L.Cut (r + 1) (z.correction (Hyper.std r) z.χ N) Hyper.nil :=
    ok.central s.big L c.cut.left le_rfl
  rw [Hyper.std_succ_nat, Frame.move_step]
  refine (g.append0 cw.back0).succ fun t => ?_
  have pos := Nat.succ_pos r
  rw [g.diff_append0 cw.back0, cw.diff_back0, t.diff_nil _ pos, t.diff_nil _ pos]
  obtain ⟨F, f⟩ := depth_rep t (r + 1) (z.focus (Hyper.std r))
  have fit := s.focus (s.big.gt r)
  have zero := f.zero pos s.allowed fit (s.rates.bad_coord t.dom t.planar t.bad)
    s.budget.bad s.le (by rw [add_assoc]; exact add_le_add le_rfl room_le)
  rw [shiftDot_sub, shiftDot_one] at zero
  have atN := f N (by simpa using s.sample fit s.le le_rfl zero_le)
  have eq := sub_eq_zero.mp (((c.rep f).sub atN).col.symm.trans zero.col)
  rw [Frame.correction, ok.coeff s.big (c.cut.weaken L) rfl t, eq,
      Frame.focus, moved_proj, ok.coeff s.big g rfl t, add_neg_cancel]

theorem residual :
    L.Cut (r + 1) ((z.residual (Hyper.std r)).moved N) Hyper.nil := by
  induction r with
  | zero =>
    rw [show Hyper.std (0 : ℕ) = 0 from rfl, Frame.move_zero]
    exact (L.one s.start_fit).cut_one
  | succ r ih => exact s.gain r ih

theorem ledger_fit (hk : k ≤ z.d) :
    a.Fits (N.unit ++ z.ledger j k) :=
  ScheduleFits.append s.start_fit (s.short_fit (s.within.ledger _ hk))

theorem uses_ledger (n) :
    (Laws.full L.law).Cut n ((z.residual (Hyper.std r)).moved N)
      (N.unit ++ z.ledger j (Hyper.std r)) := by
  induction r with
  | zero =>
    rw [show Hyper.std (0 : ℕ) = 0 from rfl, Frame.move_zero, Frame.ledger_zero, Hyper.append_nil]
    exact Laws.refl L.law s.start_fit n
  | succ r ih =>
    rw [Hyper.std_succ_nat, Frame.move_step, Frame.ledger_step, ← Hyper.append_assoc]
    exact ih.append (s.replacements r n).back

/-- NI telescoping: a test at r is insensitive to ledger terms after the
first r steps (subsequent projections kill r). -/
theorem peeled (n) : L.Cut n (N.unit ++ z.ledger j z.d) Hyper.nil := by
  refine ⟨L.one (s.ledger_fit le_rfl), fun t r _ => ?_⟩
  have c := (s.residual r).same_left (s.ledger_fit (s.big r))
    (Same.symm (Laws.same L.law (s.uses_ledger r)))
  have ni : NearlyInternalOn (fun k => t.val r (N.unit ++ z.ledger j k))
    (Set.Icc (Hyper.std r) z.d) :=
    (t.ni r).comp (by ni_hyper) fun _ hk => s.ledger_fit hk.2
  have e := Hyper.telescope_eq (s.big r) s.budget.small.poly ni (by
    intro k ge hk
    have step := s.central hk (n := r + 1) (add_le_add ge le_rfl)
    have p := (Laws.refl L.law (s.ledger_fit hk.le) _).append step.back0
    rw [Hyper.append_nil] at p
    rw [Frame.ledger_step, ← Hyper.append_assoc]
    exact sub_eq_zero.mp (p.symm.eq (Laws.test L.law t.dom t.i) r (Nat.lt_succ_self _)))
  rw [Test.diff, ← e]
  exact c.eq t _ (Nat.lt_succ_self _)

end Setup

end VorticityPreparation.LaunchDepth.Peel

end

end OAI.MathematicalPhysics.NavierStokes
