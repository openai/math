module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthTwinBand
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthExteriorPeriod
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Ultra.Rules
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Ultra.Mixed
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Ultra.API
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Ultra.Work
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthUltraInstalled
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewWorkAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewExtend
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewBlurPower
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthTwinAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewRegular

/-!
# Reconstruction and cap preservation on the working cylinder

On short intervals launch waves using slice band representatives.
They agree with the given solution on the interior modulo negligible data
(`Case.match_span`); on overlaps representative waves thus agree in this
sense even on a narrow collar once outflow has gained room
(`Case.overlap`). We blend these representatives in time to reach the
reconstruction conclusion with a negligible PDE residual through a collar
(`Ticket.reconstructs`).

Consequently the canonical equation preserves the given cap on the
forcing, for solutions of any larger cap. To derive this we also
extend fields off the cylinder (`extend_pair`, `Ticket.preserves`).
See `Work` for these conclusions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Ultra

set_option autoImplicit false
open scoped Accelerate FastAdditive FastFinite

@[expose] public section
noncomputable section

open scoped Price Sat.Tactic VPrice

open Slab
variable {ι : Type} [Fintype ι]

open Slab.SM Set Filter
open scoped Topology

abbrev RealField (ι : Type) [Fintype ι] := St (ι → ℝ)
abbrev RealData (ι : Type) [Fintype ι] := Data (ι → ℝ)

/-! ## Representatives -/

/-- Same solution through a collar after a short step. -/
lemma Stage.gain_germ {G : Medium ι} {K a b : ℝ}
    {w : St ℝ} {u v : RealField ι}
    (h : Stage G univ) (wide : Wide K) (hw : Exit K G univ w)
    (ha : b-a ∈ Ioo (1/K) (10/K))
    (he : applyOp G u = applyOp G v)
    (hz : ∀ x, w (X.cons a x) < 0 → atPt x (data a (u-v)) = 0)
    (x) (hx : w (X.cons b x) ≤ K ^ (-2 : ℝ)) :
    u.val =ᶠ[𝓝 (X.cons b x)] v.val := by
  have c : Continuous (fun y : X 4 => y 0 - a) := by fun_prop
  have hk : 0 < K := zero_lt_one.trans wide.big
  have hx' : w (X.cons b x) < K ^ (-2 : ℝ) * 2 := by price only [hx, hk]
  filter_upwards [c.continuousAt.eventually (isOpen_Ioo.mem_nhds ha),
    w.smooth.continuous.continuousAt.eventually (gt_mem_nhds hx')] with z ht hw'
  have s : Step K univ a (z 0) :=
    ⟨⟨(one_div_pos.mpr hk).le.trans ht.1.le, ht.2.le⟩, subset_univ _⟩
  have H : atPt z.tail (data (z 0) (u-v)) = 0 := by
    refine h.gain wide s hw ht.1.le ?_ hz _ (by simpa using hw'.le)
    intro y _
    rw [← applyOp_apply, map_sub, he, sub_self]; rfl
  have H' : u (X.cons (z 0) z.tail) - v (X.cons (z 0) z.tail) = 0 :=
    congrArg Prod.fst H
  simpa using sub_eq_zero.mp H'

variable {k k₀ : Scale} {S : ℋ (Setup ι)}
    {l : Lane} {n : ℕ} {x b : ℝ}
    {t s r : ℋ ℝ} {P : ℋ (Medium ι)}
    {u f g : ℋ (RealField ι)}

section
variable [DecidableEq ι]

/-- Hypotheses giving estimates at a scale k and allowing surgery
also at a possibly smaller scale k₀. -/
structure Ticket (k k₀ : Scale) (S : ℋ (Setup ι))
    (l : Lane) (n : ℕ) : Prop where
  mild : Mild k slope S
  subhyper : SubHyper k S.base
  rays : Rays k S l true
  out : Ev (Outflow k.val S)
  slow : Ev (k₀.val ≤ k.val)
  calm : Calm k₀ univ S.base
  bar : Ev (Barrier k₀.val S.base S.outlet)
  soft : Soft k₀ S.outlet
  high : 10 ≤ n
  rate : l.rate n < 0

lemma Ticket.mild' (h : Ticket k k₀ S l n) : Mild k 0.000001 S :=
  h.mild.mono (slope_le_small.trans (by norm_num))

lemma Ticket.gentle (h : Ticket k k₀ S l n) : Gentle k k₀ S.base :=
  ⟨h.slow, h.mild'.quiet, h.calm⟩

lemma Ticket.ready (h : Ticket k k₀ S l n) : Ready k S.base n :=
  h.mild'.gentle.ready h.high (.refl h.calm.wave) le_rfl

lemma Ticket.exit (h : Ticket k k₀ S l n) : Ev (Exit k₀.val S.base univ S.outlet) := by
  evt [wide k₀, h.bar] with wk hb
  intro y _ hy; price only [hb _ hy, wk.buf]

/-- Assumptions on the fields; b combines the costs for the solution
and the source. -/
structure Case (k k₀ : Scale) (S : ℋ (Setup ι)) (l : Lane) (n : ℕ)
    (x b : ℝ) (t : ℋ ℝ) (P : ℋ (Medium ι)) (u f g : ℋ (RealField ι)) : Prop
    extends Ticket k k₀ S l n where
  xcost : cost ≤ x
  adm : ∀ A, Admissible k n threshold A S.base (Iic t) P
  equation : Ev (Solves S (Iic t) P u (f+g))
  field (s : ℋ ℝ) : Ev (s ≤ t) → YB k n b (data s u)
  forcing (s : ℋ ℝ) : Ev (s ≤ t) → Strip k s x b f
  error (s : ℋ ℝ) : Ev (s ≤ t) → HN k (n-1) (slice s g)

/-- Discrepancy in Y negligible with an exact extension. -/
def Match (k : Scale) (S : ℋ (Setup ι)) (n : ℕ) (r : ℋ ℝ)
    (u v : ℋ (RealField ι)) : Prop :=
  ∃ p : ℋ (RealData ι), YN k n p ∧ Ev (Agree S r 0 (data r u - data r v) p)

omit [DecidableEq ι] in
lemma Admissible.smaller {d : ℕ} {G : ℋ (Medium ι)} {T T' : ℋ (Set ℝ)}
    (h : Admissible k n d b G T P) (sub : Ev (T' ⊆ T)) :
    Admissible k n d b G T' P := by
  have incl {y : ℋ ℝ} (hy : Ev (y ∈ T')) : Ev (y ∈ T) := by
    evt [hy, sub]; exact sub hy
  exact ⟨h.wave, h.level, h.lower, fun w y hw hy => h.low w y hw (incl hy),
    fun r hr => h.high r (incl hr)⟩

namespace Case

-- Keep the operator bundled for cheaper unification in the representative argument.

attribute [local irreducible] applyOp

variable (h : Case k k₀ S l n x b t P u f g)
include h

lemma one : 1 ≤ n := (by decide : 1 ≤ 10).trans h.high
lemma oneX : 1 ≤ x := one_le_cost.trans h.xcost

lemma budgetP : Budget k k₀ (Iic t) P n :=
  (h.gentle.budget h.one).perturb
    ((h.adm 10).mono (threshold_ge.trans' (by decide)) le_rfl)

lemma exitP : Ev (Exit k₀.val P (Iic t) S.outlet) :=
  to_exit (h.adm 10) h.slow (h.gentle.budget h.one).toCalm
    h.budgetP.toCalm h.soft h.bar

/-- Sharp on all earlier slices, with an internal family of
representatives. -/
lemma representatives :
    ∃ B ≥ b, ∃ p : ℋ (ℝ → RealData ι),
      ∀ s : ℋ ℝ, Ev (s ≤ t) →
        YBand k x B (p s) ∧
        ∃ q : ℋ (RealData ι), Ev (Agree S s 0 (data s u) (p s + q)) ∧ YN k n q := by
  let B := max b (b + l.cost (cost+x) n)
  obtain ⟨p, hp⟩ := Sat.selector
    (R := fun (s : ℋ ℝ) (d : ℋ (RealData ι)) =>
      YBand k x B d ∧
      ∃ q : ℋ (RealData ι), Ev (Agree S s 0 (data s u) (d+q)) ∧ k.Negl (Y n q))
    (by sati)
  refine ⟨B, le_max_left .., p, fun s hs => hp _ ?_⟩
  have sub : Ev (Iic s ⊆ Iic t) := hs.mono fun hs => Iic_subset_Iic.mpr hs
  have along {r : ℋ ℝ} (hr : Ev (r ≤ s)) : Ev (r ≤ t) := by
    evt [hr, hs]; exact hr.trans hs
  obtain ⟨p', q, he, hb, hq⟩ := sharp h.mild h.out h.rays (h.high.trans' (by decide))
    h.rate h.xcost s P (fun A => (h.adm A).smaller sub) u f g b
    (by evt [h.equation, sub] with e sub; exact fun y hy => e y (sub hy))
    (fun _ hr => h.field _ (along hr))
    (fun _ hr => (h.forcing _ (along hr)).spacelike)
    (fun _ hr => h.error _ (along hr))
  exact ⟨p', hb.mono le_rfl (le_max_right ..), q, he, hq⟩

/-- The reference launch tracks the interior solution over a short span:
compare with a corrected launch for the true operator. -/
lemma match_span {B : ℝ} (hb : b ≤ B)
    (sp : Span k₀ (Iic t) s r)
    {v : ℋ (RealField ι)} (eqn : Ev (applyOp S.base v = f))
    (band : YBand k x B (data s v))
    {q : ℋ (RealData ι)} (hq : YN k n q)
    (he : Ev (Agree S s 0 (data s u) (data s v + q))) :
    Match k S n r u v := by
  obtain ⟨w, hw⟩ := Ev.exists_iff.mp (h.budgetP.wave.mono fun hw =>
    real_solve hw s (data s v + q) (f+g))
  refine ⟨data r w - data r v, ?_, ?_⟩
  · refine h.budgetP.compare_negl h.adm h.one sp (hw.mono And.right) eqn ?_ ?_
      (x := x) (b := B+1) ?_
    · exact hq.congr (by evt [hw]; rw [hw.1, add_sub_cancel_left])
    · intro a ha
      apply (h.error _ (sp.init ha).right).congr
      exact Ev.all (by intro; rw [add_sub_cancel_left])
    · intro a ha
      exact h.gentle.band (sp.init ha) h.oneX eqn band
        (fun _ ht => ((h.forcing _ ((sp.init ha).init ht).right).mono hb).spacelike)
  · evt [sp.step, h.exitP, wide k₀, h.budgetP.toCalm.stage, hw, he, h.equation]
      with st ex wd stage hw he eqn'
    intro y hy
    rw [← sub_eq_zero, ← map_sub, sub_sub_sub_cancel_right, ← map_sub]
    refine stage.stay wd st ex (by simpa using wd.buf.le) ?_ ?_ y hy
    · intro z hz hz'
      rw [← applyOp_apply, map_sub, hw.2, SM.sub_apply, applyOp_apply,
        eqn' _ (st.sub hz) hz', sub_self]
    · intro z hz
      rw [map_sub, map_sub, hw.1, he z hz, sub_self]

lemma launches :
    ∃ B : ℝ, ∃ V : ℋ (ℝ → RealField ι),
      (∀ s : ℋ ℝ, Ev (applyOp S.base (V s) = f)) ∧
      ∀ {s r : ℋ ℝ}, Span k₀ (Iic t) s r →
        Strip k r x B (V s) ∧ Match k S n r u (V s) := by
  obtain ⟨B, hb, p, hp⟩ := h.representatives
  have sol := h.calm.wave.mono fun hw => Classical.axiomOfChoice fun s =>
    real_solve hw s (p s) f
  simp only [Ev.exists_iff, Ev.forall_iff, Ev.and_iff] at sol
  obtain ⟨V, H⟩ := sol
  refine ⟨B+1+2*x, V, fun s => (H s).2, ?_⟩
  intro s r sp
  obtain ⟨band, q, he, hq⟩ := hp _ sp.left
  obtain ⟨data_eq, eqn⟩ := H s
  have band' : YBand k x B (data s (V s)) :=
    fun _ hm => (band.bound hm).congr (data_eq.mono Eq.symm)
  constructor
  · have h' := h.gentle.band_strip sp eqn le_rfl h.oneX
      (fun _ => h.subhyper.small _) band'
      (fun _ ht => (h.forcing _ (sp.init ht).right).mono hb)
    rwa [add_zero] at h'
  · refine h.match_span hb sp eqn band' hq ?_
    evt [he, data_eq]; rwa [data_eq]

/-- An overlap difference can be represented, through a collar,
by a solution uniformly negligible to order n. -/
lemma overlap {v w : ℋ (RealField ι)}
    (ve : Ev (applyOp S.base v = f)) (we : Ev (applyOp S.base w = f))
    (hv : Match k S n s u v) (hw : Match k S n s u w)
    (d : Ev (r-s ∈ Ioo (1/k₀.val) (10/k₀.val))) :
    ∃ Q : ℋ (RealField ι),
      (∀ B, UB k r n B Q) ∧
      Ev (∀ y, S.outlet (X.cons r y) ≤ k₀.val ^ (-2 : ℝ) →
        (w - v : RealField ι).val =ᶠ[𝓝 (X.cons r y)] Q.val) := by
  obtain ⟨p, hp, hv⟩ := hv
  obtain ⟨q, hq, hw⟩ := hw
  obtain ⟨Q, eqn⟩ := Ev.exists_iff.mp (h.calm.wave.mono fun hw => real_solve hw s (p-q) 0)
  refine ⟨Q, ?_, ?_⟩
  · have e := eqn.mono And.right
    have sp : Span k₀ univ s r := by
      evt [d]
      exact ⟨by price only [d.1, k₀.pos], d.2.le, subset_univ _⟩
    have hq := (h.gentle.budget h.one).step_negl h.one sp e
      ((hp.sub hq).congr (eqn.mono fun h => h.1.symm))
      (fun _ _ => by simp only [map_zero]; exact PowerBall.Negl.zero)
    intro B
    exact (h.ready.recover e (hq (B - 2*n)) .zero).mono (by price only)
  · evt [eqn, d, hv, hw, ve, we, h.exit, wide k₀, h.calm.stage] with eqn d hv hw ve we ex wd st
    refine st.gain_germ wd ex d (by rw [eqn.2, map_sub, we, ve, sub_self]) ?_
    intro y hy
    rw [map_sub, eqn.1, map_sub (data s),
      ← sub_sub_sub_cancel_left (data s v) (data s w) (data s u),
      map_sub, map_sub, hv y hy, hw y hy, ← map_sub, sub_self]

/-- On a blending seam, the representative still tracks the solution.
Moreover even the local residual (commutator on the overlap difference)
is negligible through the collar. -/
lemma seam {v w z : ℋ (RealField ι)} {c : ℋ (St ℝ)}
    (ve : Ev (applyOp S.base v = f)) (we : Ev (applyOp S.base w = f))
    (hv : Match k S n s u v) (hw : Match k S n s u w)
    (d : Ev (r-s ∈ Ioo (1/k₀.val) (10/k₀.val)))
    (mv : Match k S n r u v) (cut : Strip k r x 0 c)
    (hz : Ev (Around r (v + mult c (w-v)) z)) :
    Match k S n r u z ∧
    ∀ y : ℋ (X 3), Ev (S.outlet (X.cons r y) ≤ k₀.val ^ (-2 : ℝ)) →
      k.Negl (op S.base z (X.cons r y) - f (X.cons r y)) := by
  obtain ⟨Q, hq, he⟩ := h.overlap ve we hv hw d
  have hn := h.high
  constructor
  · obtain ⟨p, hp, mp⟩ := mv
    have mc : YN k n (data r (mult c Q)) := by
      intro B
      exact (((cut n).toUB h.one).mult (hq (B - x*n)) (by omega)).spatial.mono (by price only)
    refine ⟨_, hp.sub mc, ?_⟩
    evt [he, hz, mp]
    intro y hy
    have germ := he y (hy.le.trans (by price only [k₀.pos]))
    have germ' : (mult c (w-v)).val =ᶠ[𝓝 (X.cons r y)] (mult c Q).val :=
      germ.mono fun a e => congrArg (c a • ·) e
    have same : atPt y (data r (mult c (w-v))) = atPt y (data r (mult c Q)) :=
      Prod.ext germ'.eq_of_nhds (pd_congr _ germ')
    rw [← hz.data_eq, map_add, ← sub_sub, map_sub, mp y hy, same, map_sub]
  · intro y hy B
    let A := 0 + x * ((n+1 : ℕ) : ℝ)
    have bc := ab_comm (by omega) (by positivity) (h.ready.coeff r)
      (cut (n+1)) (hq (B - n - A))
    apply (((bc.spatial.eval (by omega) y).mono (by unfold A; price only)) :
      k.Bd B _).congr
    evt [hy, he, hz, ve, we]
    have e := comm_congr S.base (c := c) .rfl (he y hy)
    change comm S.base c Q (X.cons r y) = _
    rw [← e, ← op_congr (G := S.base) rfl (hz y),
      ← applyOp_apply, map_add, ve, SM.add_apply, add_sub_cancel_left,
      comm_eq, map_sub (applyOp _), we, ve, sub_self, map_zero, sub_zero]

lemma reconstruct :
    ∃ (z : ℋ (RealField ι)) (B : ℝ),
      ∀ r : ℋ ℝ, Ev (r ≤ t) →
        Strip k r x B z ∧ Match k S n r u z ∧
        ∀ y : ℋ (X 3), Ev (S.outlet (X.cons r y) ≤ k₀.val ^ (-2 : ℝ)) →
          k.Negl (op S.base z (X.cons r y) - f (X.cons r y)) := by
  obtain ⟨B, V, eqn, H⟩ := h.launches
  let a : ℋ (ℤ → ℝ) := fun j => (j-4)/k₀.val
  let W : ℋ (ℤ → RealField ι) := fun j => V (a j)
  let z : ℋ (RealField ι) := (blend k₀.pos W).choose
  refine ⟨z, B, ?_⟩
  intro r hr
  let j : ℋ ℤ := ⌊r*k₀.val⌋
  let s : ℋ ℝ := r - 2/k₀.val
  have hs (i : ℋ ℤ) (hi : Ev (i ∈ Icc j (j+1))) {w : ℋ ℝ} (hw : Ev (w ∈ Icc s r)) :
      Strip k w x B (W i) ∧ Match k S n w u (W i) := by
    apply H
    evt [hr, hi, hw]
    have da : w - a i ∈ Icc 0 (10/k₀.val) := by
      unfold a; unfold j at hi; unfold s at hw
      price only [k₀.pos, hw.1, hw.2, hi.1, hi.2]
    exact ⟨sub_nonneg.mp da.1, da.2, fun _ h => h.2.trans (hw.2.trans hr)⟩
  have d : Ev (r-s ∈ Ioo (1/k₀.val) (10/k₀.val)) := by
    evt []; unfold s; price only [k₀.pos]
  have sr : Ev (s ≤ r) := by evt []; unfold s; price only [k₀.pos]
  have hl := sr.mono (fun h => left_mem_Icc.mpr h)
  have hr' := sr.mono (fun h => right_mem_Icc.mpr h)
  have hv := @hs j (Ev.all ⟨le_rfl, by omega⟩)
  have hw := @hs (j+1) (Ev.all ⟨by omega, le_rfl⟩)
  let c : ℋ (St ℝ) := riseTime k₀.val (j/k₀.val)
  have small : k.Bd 1 k₀.val := by
    intro a ha
    evt [h.slow] with e
    rw [Real.norm_of_nonneg k₀.pos.le]
    exact e.trans (Real.self_le_rpow_of_one_le k.one_lt.le ha.le)
  have cut : Strip k r x 0 c := (rise_strip k small _).grow h.oneX le_rfl
  have hz : Ev (Around r (piece k₀.val W j) z) :=
    Ev.all ((blend k₀.pos W).choose_spec _)
  refine ⟨?_, h.seam (eqn _) (eqn _) (hv hl).2 (hw hl).2 d (hv hr').2 cut hz⟩
  have hm := cut.mult ((hw hr').1.sub (hv hr').1) (zero_le_one.trans h.oneX)
  exact ((hv hr').1.add (hm.mono (zero_add _).le)).germ hz

end Case
end

/-! ## Transfer to working domain and scale -/

open Ep (K work)

variable {p : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma strip_shift (h : K.Powers p k) {v : ℋ (St E)} :
    Strip K t (p*x) (p*b) v ↔ Strip k t x b v := by
  unfold Strip JB
  simp_rw [h.bd, mul_add, mul_assoc]

lemma cap_shift (h : K.Powers p k) (hx : 0 ≤ x) {v : ℋ (St E)} :
    (untilTime t).Cap (p*x) v ↔
      ∃ b, ∀ s : ℋ ℝ, Ev (s ≤ t) → Strip k s x b v := by
  change (over K (Iic t)).Cap _ _ ↔ _
  unfold View.Cap
  rw [h.rescale.exists]
  simp_rw [band_over (mul_nonneg h.pos.le hx), strip_shift h]
  rfl

lemma continuous_atPt (p : Data E) : Continuous (fun x => atPt x p) :=
  p.1.smooth.continuous.prodMk p.2.smooth.continuous

lemma admit_shift (hp : K.Powers p k)
    (h : ∀ A, Admissible K n threshold A S.base (Iic t) P) (A : ℝ) :
    Admissible k n threshold A S.base (Iic t) P := by
  have h' := h (p*A)
  refine ⟨h'.wave, h'.level, h'.lower, ?_, ?_⟩
  · intro w y hw hy; rw [hp.bd, mul_neg]; exact h'.low w y hw hy
  · intro s hs; rw [hp.bd, mul_neg]; exact h'.high s hs

lemma Ticket.cap_op [DecidableEq ι] (h : Ticket k k₀ S l n) (hp : K.Powers p k)
    (hx : 1 ≤ x) (hu : (untilTime t).Cap (p*x) u) :
    (untilTime t).Cap (p*x) (op S.base u) := by
  have x0 := zero_le_one.trans hx
  obtain ⟨a, ha⟩ := (cap_shift hp x0).mp hu
  suffices (untilTime t).Cap (p*x) (applyOp S.base u) from
    this.congr (by evt []; exact funext (applyOp_apply _ _))
  apply (cap_shift hp x0).mpr
  have quiet := h.mild'.quiet.mono (show 0.000001 ≤ x by price only [hx])
  exact ⟨_, fun _ hr => (quiet.strip x0).op_bd (ha _ hr) x0 x0⟩

def lipLevel : ℋ ℝ := 20 + K.val ^ (-0.0005 : ℝ)

lemma twenty : Ev ((20 : ℝ) ∈ Ep.levels) := by evt []; unfold Ep.levels; norm_num

lemma lip_level : Ev (lipLevel ∈ Ep.levels) := by
  evt []
  unfold Ep.levels lipLevel
  price only [K.one_lt, Real.rpow_le_one_of_one_le_of_nonpos K.one_lt.le
    (by norm_num : (-0.0005 : ℝ) ≤ 0)]

variable [Epoch]

def prefixSet (a t : ℋ ℝ) : ℋ (Set (X 4)) :=
  {z | z ∈ work a ∧ z 0 ≤ t}

def prefixV (a t : ℋ ℝ) := View.of K (prefixSet a t)
abbrev past20 (t : ℋ ℝ) := prefixV 20 t

lemma prefix_reg (h : Ep.Rims) {a : ℋ ℝ} (ha : Ev (a ∈ Ep.levels)) :
    (prefixV a t).Reg x := by
  intro y hy
  change Ev (_ ∧ _) at hy
  obtain ⟨v, δ, hv, hδ, l, H⟩ :=
    h.work_through_reg (x := x) ha t y ⟨hy.mono And.left, hy.mono And.right⟩
  refine ⟨v, δ, hv, hδ, l, fun u hu r hr s hs hs' => ?_⟩
  obtain ⟨⟨a, b⟩, w⟩ := H u hu r hr s hs hs'
  exact ⟨Ev.and a b, w⟩

lemma prefix_sub {a : ℋ ℝ} : (prefixV a t).Sub (untilTime t) :=
  View.of_sub (Ev.all fun h => h.2)

/-- Agreement of the marker with the working cylinder. -/
structure Houses (k₀ : Scale) (S : ℋ (Setup ι)) : Prop where
  inside : Ev (∀ z, S.outlet z < 0 → ∃ i, z + stepT i ∈ work 20)
  covers : Ev (∀ t y, X.cons t y ∈ work 20 → y ∈ closure {x | S.outlet (X.cons t x) < 0})
  collar : Ev (∀ z ∈ work lipLevel, S.outlet z ≤ k₀.val ^ (-2 : ℝ))

lemma Houses.solves (h : Houses k₀ S)
    (he : Ev (∀ z ∈ work 20, z 0 ≤ t → op P u z = f z + g z)) :
    Ev (Solves S (Iic t) P u (f+g)) := by
  evt [h.inside, he] with ins he
  intro z ht hz
  obtain ⟨i, hi⟩ := ins z hz
  have e := he _ hi (by simpa [stepT] using ht)
  rw [← applyOp_apply, SM.per, SM.per, SM.per, applyOp_apply] at e
  exact e

theorem Ticket.reconstructs [DecidableEq ι] (h : Ticket k k₀ S l n)
    (hp : K.Powers p k) (house : Houses k₀ S)
    (rims : Ep.Rims)
    (hx : p*cost ≤ x) :
    Reconstructs S.base n threshold x := by
  obtain ⟨x, rfl⟩ := hp.rescale x
  have xc : cost ≤ x := (mul_le_mul_iff_right₀ hp.pos).mp hx
  have x1 := one_le_cost.trans xc
  have x0 := zero_le_one.trans x1
  intro t P u f g adm eqn field forcing error
  obtain ⟨a, ha⟩ := (cap_shift hp x0).mp forcing
  obtain ⟨b, hb⟩ := Scale.Modt.uniform (P := fun s : ℋ ℝ => Ev (s ≤ t))
    (f := fun s => Y n (data s u)) (by sati)
    (fun _ hs => hp.modt.mpr (field _ hs))
  have trial : Case k k₀ S l n x (max a b) t P u f g := by
    refine ⟨h, xc, admit_shift hp adm, house.solves eqn, ?_,
      fun _ hs => (ha _ hs).mono (le_max_left ..), fun _ hs => hp.negl.mpr (error _ hs)⟩
    intro s hs c hc
    exact (hb s hs).mono fun hb => hb.trans
      (Real.rpow_le_rpow_of_exponent_le k.one_lt.le ((le_max_right ..).trans hc.le))
  obtain ⟨z, B, H⟩ := trial.reconstruct
  have hz := (cap_shift hp x0).mpr ⟨B, fun _ hs => (H _ hs).1⟩
  refine ⟨z, hz, ?_, fun r hr => ?_⟩
  · have cap := (h.cap_op hp x1 hz).sub forcing
    apply (prefix_reg rims lip_level).null (cap.restrict prefix_sub)
    intro b
    apply View.bd_of.mpr
    intro y hy
    have ht : Ev (y 0 ≤ t) := hy.mono fun hy => hy.2
    have hy' : Ev (S.outlet (X.cons (y 0) y.tail) ≤ k₀.val ^ (-2 : ℝ)) := by
      evt [hy, house.collar] with hy collar
      simpa using collar y hy.1
    simpa using hp.negl.mp ((H _ ht).2.2 y.tail hy') b
  · obtain ⟨q, hq, he⟩ := (H _ hr).2.1
    refine ⟨q, hp.negl.mp hq, ?_⟩
    evt [he, house.covers] with he covers
    exact fun y hy => EqOn.closure (fun x hx => he x hx)
      (continuous_atPt _) (continuous_atPt _) (covers _ y hy)

/-! ## Extending fields from a prefix -/

open scoped Real ContDiff

/-- The same extension geometry with a slightly decreased aperture
works for every prefix ending at a constant time. -/
def port (t : ℋ ℝ) : ℋ (Harbor 4) :=
  ⟨prefixSet 20 t, (Ep.workH 20).δ/2, some 0⟩

lemma port_safe (h : Ep.Rims) : K.Safe (port t) := by
  obtain ⟨hv, hlo⟩ := h.work_safe twenty
  constructor
  · evt [hv]
    let H := Ep.workH 20
    change H.Valid at hv
    have pos := hv.pos
    have cont : Continuous (fun y : X 4 => y 0) := by fun_prop
    let D := H.D ∩ {y | y 0 ≤ t}
    have cl : IsClosed D := hv.closed.inter (isClosed_le cont continuous_const)
    change Harbor.Valid ⟨D, H.δ/2, some 0⟩
    refine ⟨cl, half_pos pos, ?_, ?_⟩
    · exact (half_le_self pos.le).trans hv.le_one
    intro z hz
    obtain ⟨v, vn, inward, past⟩ := hv.allows _ hz.1
    have pv := past 0 rfl
    refine ⟨v, vn, ?_, fun i hi => (past i hi).trans (neg_le_neg (half_le_self pos.le))⟩
    change InwardAt D z v (H.δ/2)
    intro y hy dy w dw a ha
    rw [cl.closure_eq] at hy
    rw [show D = _ ∩ _ from rfl, interior_inter]
    have e := half_le_self pos.le
    refine ⟨inward _ (subset_closure hy.1) (dy.trans e) _ (dw.trans e) _
      ⟨ha.1, ha.2.trans e⟩, ?_⟩
    refine interior_maximal (t := {y : X 4 | y 0 < t}) (fun y (hy : y 0 < t) => hy.le)
      (isOpen_lt cont continuous_const) ?_
    change y 0 + a * w 0 < t
    have y0 : y 0 ≤ t := hy.2
    vprice only [pv, pos, y0, dw, ha.1]
  · change K.Lo 0 ((Ep.workH 20).δ/2)
    have m : K.Mag 0 ((2 : ℝ)⁻¹) := K.const_mag (by norm_num)
    simpa [div_eq_mul_inv] using hlo.mul m.2

section Extend
variable [CompleteSpace E] {v : ℋ (X 4 → E)}

lemma prefix_norm [Cur] {y : X 4} (hy : y ∈ prefixSet 20 t) : ‖y.tail‖ ≤ 1 :=
  (norm_le_len _).trans hy.1.1

def spill (t : ℋ ℝ) (v : ℋ (X 4 → E)) : ℋ (X 4 → E) :=
  (port t).extend v ∘ Ep.foldX

lemma spill_per [Cur] (y i) : spill t v (y + stepT i) = spill t v y :=
  congrArg ((port t).extend v) (Ep.foldX_space y i)

lemma spill_eq (h : Ep.Rims) :
    Ev (∀ y ∈ prefixSet 20 t, spill t v y = v y) := by
  evt [(port_safe (t := t) h).1] with hv
  intro y hy
  rw [spill, Function.comp_apply, Ep.foldX_of_lt (by price only [prefix_norm hy, Real.two_le_pi])]
  exact hv.extend_eq v hy

lemma port_blank (h : Ep.Rims) :
    Ev (∀ y, ‖X.tail y‖ ∈ Icc (π - 0.1) (π + 0.1) → (port t).extend v y = 0) := by
  evt [(port_safe (t := t) h).1] with hv
  intro y hy
  refine hv.extend_zero_if (fun z hz => False.elim ?_)
  have sm : (port t).δ ≤ 0.5 := by
    change (Ep.workH 20).δ/2 ≤ _
    price only [Ep.workH_small 20]
  have dz : dist z.tail y.tail ≤ 0.5 :=
    (X.norm_tail_le (z-y)).trans (hz.2.1.trans sm)
  have nz := prefix_norm (t := t) hz.1
  vprice only [dz, nz, hy.1, Real.two_le_pi]

lemma spill_low (h : Ep.Rims) (hv : (past20 t).Low n b v) :
    (View.all K _).Low n b (spill t v) := by
  have hw := hv.ck_extend (port_safe h) View.picks_access
  refine View.Low.intro ?_ (fun w hw' => View.bd_all.mpr (fun y => ?_))
  · intro y _ m hm
    evt [port_blank (t := t) (v := v) h, hw.uc (Ep.foldX y) trivial _ hm] with h0 h1
    exact Ep.cat_comp_foldX h0 h1
  · apply ((hw.jet w hw').all_val (Ep.foldX y)).congr
    evt [port_blank (t := t) (v := v) h] with h0
    exact (Ep.pds_comp_foldX h0 w y).symm

lemma extend_null (h : Ep.Rims) (hs : Ev (ContDiff ℝ ∞ v)) (hv : (past20 t).Null v) :
    ∃ w : ℋ (St E), (View.all K _).Null w ∧ Ev (∀ y ∈ prefixSet 20 t, w y = v y) := by
  let w : ℋ (St E) := SM.bundle (spill t v)
  have e : Ev (spill t v = w.val) := by
    evt [hs, (port_safe (t := t) h).1, port_blank (t := t) (v := v) h] with hs valid h0
    refine (SM.bundle_eq ?_ spill_per).symm
    apply contDiff_iff_contDiffAt.mpr
    intro x
    apply Ep.cat_comp_foldX h0
    exact valid.extend_cAt (fun _ _ => hs.contDiffAt)
  refine ⟨w, ?_, ?_⟩
  · exact View.Null.congr (fun n b => spill_low h (hv n b)) e
  · evt [e, spill_eq (t := t) (v := v) h] with e he; rwa [← e]

lemma extend_cap (h : Ep.Rims) (hv : (past20 t).Cap x v) :
    ∃ w : ℋ (St E), (View.all K _).Cap x w ∧ (past20 t).Null (w.val - v) := by
  let a := max x 0 + 1
  let d : ℋ ℝ := K.val ^ (-a)
  have d0 : Ev (0 < d) := Ev.all (Real.rpow_pos_of_pos K.pos _)
  have db : K.Bd (-a) d := (K.pow_mag _).bd
  let f : ℋ (X 4 → E) := K.blur .omni d (spill t v)
  let w : ℋ (St E) := SM.bundle f
  obtain ⟨b, band⟩ := hv
  have H : (View.all K _).Band 0 x b (spill t v) :=
    fun n => spill_low h (band n)
  have e : Ev (f = w.val) := by
    evt [H.low.blur_smooth K.blurry_omni d0 View.all_access] with hs
    exact (SM.bundle_eq hs (fun y i => K.blur_periodic _ _ (fun y => spill_per y i) y)).symm
  refine ⟨w, (H.cap.blur K.blurry_omni d0 View.all_access).congr e, ?_⟩
  have hn := H.cap.blur_error K.blurry_omni d0 (lt_add_one _) db View.all_access
  have hn' : (past20 t).Null (spill t v - v) := by
    apply (prefix_reg h twenty).null_of_eq ((H.cap.restrict View.of_sub_all).sub band.cap)
    intro y hy
    evt [spill_eq (t := t) (v := v) h, hy] with eq hy
    rw [eq y hy, sub_self]
  have nul : (past20 t).Null (f - v) :=
    (hn.restrict View.of_sub_all).trans hn'
  exact nul.congr (by evt [e]; rw [e])

end Extend

/-! ## Cap preservation -/

section Preserve

variable {G : ℋ (Medium ι)} {y : ℝ} {v : ℋ (X 4 → ι → ℝ)}

/-- Extend both a field and its source, retaining their respective caps;
isolate the negligible PDE residual as a globally negligible source. -/
lemma extend_pair
    (h : Ep.Rims) (coeff : (past20 t).Cap x G)
    (hv : (past20 t).Cap y v) (hL : (past20 t).Cap x (Twin.single G v)) :
    ∃ u f g : ℋ (RealField ι),
      (View.all K _).Cap y u ∧ (View.all K _).Cap x f ∧ (View.all K _).Null g ∧
      (past20 t).Null (u.val - v) ∧
      Ev (∀ z ∈ prefixSet 20 t, op G u z = f z + g z) := by
  obtain ⟨u, hu, hu'⟩ := extend_cap h hv
  obtain ⟨f, hf, hf'⟩ := extend_cap h hL
  have L : (past20 t).Null (op G u - Twin.single G v) := by
    apply (hu'.single coeff).germ
    intro z hz
    evt [hv.uc z hz 2 le_top] with hv'
    filter_upwards [hv'.eventually (by simp)] with x hx
    exact Twin.single_sub _ u.cat hx
  have smooth : Ev (ContDiff ℝ ∞ (op G u - f.val)) := by
    evt []
    have e : (applyOp G u).val = op G u := funext (applyOp_apply _ _)
    rw [← e]; exact (applyOp G u - f).smooth
  obtain ⟨g, hg, eq⟩ := extend_null h smooth (L.trans hf'.symm)
  refine ⟨u, f, g, hu, hf, hg, hu', ?_⟩
  evt [eq]
  intro z hz
  rw [eq z hz, Pi.sub_apply, add_sub_cancel]

/-- Unweighted internal prefix case. Reconstruct a lower-cap representative
and transfer the cap back using the regularity of the domain. -/
lemma preserve_through
    (h : Ep.Rims) (coeff : (past20 t).Cap x G)
    (hw : Ev (IsWave G)) (hn : 2 ≤ n) (recovers : Reconstructs G n threshold x)
    (hv : (past20 t).Cap y v) (hL : (past20 t).Cap x (Twin.single G v)) :
    (past20 t).Cap x v := by
  obtain ⟨u, f, g, hu, hf, hg, nul, eq⟩ := extend_pair h coeff hv hL
  obtain ⟨w, cw, -, agree⟩ := recovers (t := t)
    (fun _ => Admissible.refl hw) (eq.mono fun eq z hz ht => eq z ⟨hz, ht⟩)
    (fun r _ => by
      obtain ⟨_, band⟩ := hu
      exact ⟨_, ((low_all.mp (band n) r).toUB (by omega)).spatial⟩)
    (hf.restrict View.of_sub_all)
    (fun r _ b => (low_all.mp (hg _ b) r).slice_bd)
  have hu' := hu.restrict (d' := past20 t) View.of_sub_all
  have cw' := cw.restrict (d' := past20 t) prefix_sub
  suffices H : (past20 t).Null (u.val - w.val) from (cw'.of_null H.symm).of_null nul
  apply (prefix_reg h twenty).null
    ((hu'.mono (le_max_left ..)).sub (cw'.mono (le_max_right ..)))
  intro b
  apply View.bd_of.mpr
  intro z hz
  obtain ⟨q, hq, he⟩ := agree (z 0) (hz.mono fun hz => hz.2)
  have bound : YB K n b q := hq _
  apply (bound.fst.eval hn z.tail).congr
  evt [he, hz]
  have e : u (X.cons (z 0) z.tail) - w (X.cons (z 0) z.tail) = q.1 z.tail :=
    congrArg Prod.fst (he z.tail (by simpa using hz.1))
  simpa using e.symm

variable {d : View K (X 4)} {z : ℋ (X 4)}

lemma Prefix.normalize {F : ℋ (X 4 → E)}
    (h : Prefix d) (hz : d.has z) (hf : d.Band n x b F) :
    (past20 (z 0)).Band n x b ((d.w z)⁻¹ • F) := by
  intro m y hy
  obtain ⟨hy', hw⟩ := (h _ hz).2 y
    (Ev.mono hy fun h => h.1) (Ev.mono hy fun h => h.2)
  have a : K.g.Dom ((d.w z)⁻¹) ((d.w z)⁻¹) := .refl
  apply ((Gauge.Sym.const a).smul (hf m y hy')).mono
  change K.g.Dom _ (1 * _)
  apply Gauge.Dom.of_le
  evt [(h _ hz).1, (h _ hy').1, hw] with hz hy hw
  rw [← mul_assoc, norm_mul, one_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) (by price only [hz.2, hy.2, hw])

lemma Prefix.denormalize {F : ℋ (X 4 → E)} (h : Prefix d)
    (hf : ∀ z : ℋ (X 4), d.has z →
      (past20 (z 0)).Band n x b ((d.w z)⁻¹ • F)) :
    d.Band n x b F := by
  intro m z hz
  have s := View.low_of.mp (hf z hz m) z
    ((h _ hz).1.mono fun h => ⟨h.1, le_rfl⟩)
  have a : K.g.Dom (d.w z) (d.w z) := .refl
  apply ((Gauge.Sym.const a).smul s).congr
  evt [(h _ hz).1] with hz
  exact Eventually.of_forall fun y => (smul_inv_smul₀ hz.2.ne' (F y)).symm

/-- Weight normalization reduces general prefixes to `preserve_through`. -/
theorem Ticket.preserves [DecidableEq ι] (h : Ticket k k₀ S l n)
    (hp : K.Powers p k) (house : Houses k₀ S)
    (rims : Ep.Rims)
    {c : ℝ} (hc : p*cost ≤ c) :
    Preserves c (Twin.single (E := ℝ) S.base) := by
  intro d pre x y v hx hv hL
  have coeff (t : ℋ ℝ) : (past20 t).Cap x S.base := by
    have bound : (untilTime t).Cap (p*cost) S.base := by
      have cq := h.mild'.quiet.mono ((by norm_num : (0.000001 : ℝ) ≤ 1).trans one_le_cost)
      have c0 := zero_le_one.trans one_le_cost
      exact (cap_shift hp c0).mpr ⟨_, fun _ _ => cq.strip c0⟩
    exact (bound.restrict prefix_sub).mono (hc.trans hx)
  obtain ⟨a, ha⟩ := hv
  obtain ⟨b, hb⟩ := hL
  refine ⟨a, pre.denormalize (fun z hz => ?_)⟩
  have band := pre.normalize hz ha
  refine (prefix_reg rims twenty).renew_bd ?_ band.bd
  refine preserve_through rims (coeff _) h.calm.wave (h.high.trans' (by decide))
    (h.reconstructs hp house rims (hc.trans hx)) band.cap ?_
  apply (pre.normalize hz hb).cap.germ
  intro y hy
  have hy' := ((pre _ hz).2 y
    (Ev.mono hy fun h => h.1) (Ev.mono hy fun h => h.2)).1
  evt [ha.uc y hy' 2 le_top] with hy
  filter_upwards [hy.eventually (by simp)] with w hw
  exact (Twin.single_smul _ (d.w z)⁻¹ hw).symm

end Preserve

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Ultra
