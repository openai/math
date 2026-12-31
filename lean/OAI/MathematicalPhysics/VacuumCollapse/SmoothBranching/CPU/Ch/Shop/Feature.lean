module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Shop.Comic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Hinge.Hinge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Local
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar

/-!
# Long truncation and sketches

We continue the short-step WKB amplitudes through sufficiently
slowly increasing order to annihilate the residual. In the
high-frequency band the terms of unlimited order are individually
negligible through all derivatives. The truncation is good
simultaneously for all short steps of the window, with margin.

We check the one-step seam and phase-space chart hypotheses for
the resulting amplitudes.

On each showing window we keep auxiliary data for the sketch: outer
collar for patching, coarse estimate on exact solutions, and an
auxiliary wide chart with the one-step propagation property. The
sketch amplitudes are multiplied by the phase beat and trimmed.
We set up these data, verify both engine packages and render and
prove the quantitative wire match.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Shop

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.Grow Ultra.UPar

open Bichar EAlg Param Ultra
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open WJ Filter Set WKB
open scoped ContDiff Topology
local notation "sm" => Budget.level YY

attribute [local instance] makeGait makeTempo makeMaster

section
variable [Attic] [Scale]
  {l : Hy Coeff} {s t : Hy ℝ} {x k : Hy (V 3)} {j n : Hy ℕ}
  {K e a : Hy ℝ} {imp : Hy Bool}

def Near (s t : Hy ℝ) : Prop := Ev (|t-s| ≤ 8*step)

/-- Internal tests at each order of the expansion. -/
def checkTick (step h : ℝ) (l : Coeff) (s : ℝ) (j : ℕ) : Prop :=
  ∀ t, |t - s| ≤ 8 * step →
    (∀ k, k ≠ 0 → Run l j s t k) ∧
    (0 < j → ∀ imp x k K, ‖k‖ = 1 → |K⁻¹| ≤ h ^ (0.09*b) → ∀ i ≤ j,
      ‖iteratedFDeriv ℝ i (tick l imp j K) (s,t,x,k)‖ ≤ h ^ (0.08*b*j))

structure Feature (l : Hy Coeff) (n : Hy ℕ) (s : Hy ℝ) : Prop where
  shell : Shell l s
  long : ¬ Std YY n
  size : ↑n ≲[sub] 1
  check : Ev (∀ j ≤ n, checkTick step hh l s j)

/-- High frequency band. -/
structure Pitch (K e : Hy ℝ) : Prop where
  std : Std YY e
  lo : Ev (b/10 ≤ e)
  pos : Ev (0 < K)
  gain : K⁻¹ ≲[sub] hh ^ e

variable [VaultOK] [Fact Scale.Ok]

omit [Scale] [Fact Scale.Ok] in
lemma Near.brief (h : Near s t) : Brief s t :=
  .of_le (filter_all _ => (¡h).trans (mul_le_mul_of_nonneg_right
    (by norm_num) (¡step_pos).le))

lemma Shell.tick_std (h : Shell l s) (sj : Std YY j) (d : Brief s t)
    (hk : ‖k‖ ≐[sub] 1) (g : K⁻¹ ≲[sub] hh ^ e) :
    Hue pearl sky ((e-2*pearl.p)*j) (tick l imp j K) (s,t,x,k) :=
  .of_all fun _ m => ((h.parade (m.map₂ sj (· + 2 * ·))).tick_gain d hk g
    (.of_forall (by omega))).fix

omit [Attic] [VaultOK] in
lemma rpow_cut {u : Hy ℝ} (g : u ≲[sub] hh ^ a) (sa : Std YY a) (se : Std YY e)
    (le : Ev (e < a)) : Ev (|u| ≤ hh ^ e) :=
  have v := (scaleOk.rpow_lt_rpow sa se).mpr le
  have w : u ≺[sub] hh ^ e := by ugrow [v,g]
  filter_all _ => by simpa only [abs_of_pos (Real.rpow_pos_of_pos ¡scaleOk.pos e)]
    using (¡w.strict.lt).le

lemma Shell.check (h : Shell l s) (sj : Std YY j) : Ev (checkTick step hh l s j) := by
  unfold checkTick
  refine ev_forall.mpr fun t => ev_imp.mpr fun d => ?_
  have v := Near.brief d
  refine ev_and.mpr ⟨ev_forall.mpr fun k => ev_imp.mpr fun hk =>
    filter_all _ => ⟨¡(h.plain.room.stanza v hk),
      ¡((h.parade (sj.map (2 * ·))).ink trivial (.of_forall (by omega)) v hk)⟩, ?_⟩
  refine ev_imp.mpr fun jp => ev_forall.mpr fun imp => ev_forall.mpr fun x =>
    ev_forall.mpr fun k => ev_forall.mpr fun K => ev_imp.mpr fun hk =>
    ev_imp.mpr fun g => ev_forall.mpr fun i => ev_imp.mpr fun hi => ?_
  have G : K⁻¹ ≲[sub] hh ^ (0.09*b) :=
    .of_abs_le (g.mono fun h => h.trans (le_abs_self _))
  have u := h.tick_std (x := x) (imp := imp) sj v
    ⟨.of_ev_eq hk,.of_ev_eq (hk.mono Eq.symm)⟩ G
  have s := rpow_cut ((u.typed.jet sj).iter hi)
    (sj.map₂ (sj.of_le hi) (fun j i => (0.09*b - 2*(5*b0))*j - i*(5*b0))) (sj.map (0.08*b*↑·))
  simp only [abs_norm] at s
  apply s
  filter_upwards [hi,jp] with _ a p
  have q := (Nat.cast_le (α := ℝ)).mpr a
  have r := (Nat.cast_pos (α := ℝ)).mpr p
  norm_num [pearl,b,b0]
  linarith

lemma feature_exists (I : Hy (Set ℝ)) (h : ∀ s : Hy ℝ, Ev (s ∈ I) → Shell l s) :
    ∃ n : Hy ℕ, ∀ s : Hy ℝ, Ev (s ∈ I) → Feature l n s := by
  obtain ⟨m,_,r,f⟩ := std_overspill (k := YY)
    (fun n => (n : ℝ) ≤ L ∧ ∀ s ∈ I, ∀ j ≤ n, checkTick step hh l s j) (by
      intro n sn
      refine ev_and.mpr ⟨?_,ev_forall.mpr fun s => ev_imp.mpr fun hs => ev_forall.mpr
        fun _ => ev_imp.mpr fun e => (h _ hs).check (sn.of_le e)⟩
      have v : ↑n ≺[sm] L := by
        ugrow [scaleOk.one_strict_L,(sn.map Nat.cast).level_bound]
      exact filter_all _ => (le_abs_self _).trans (by simpa only [abs_of_pos ¡scaleOk.L_pos]
        using (¡v.strict.lt).le))
  exact ⟨m, fun s hs => ⟨h _ hs,r,
    .trans (.of_le (.of_forall (Nat.cast_nonneg _)) (f.mono And.left)) scaleOk.L_sub.1,
    filter_all _ => (¡f).2 s ¡hs⟩⟩

omit [Attic] [VaultOK] [Scale] [Fact Scale.Ok] in
lemma further (u : ¬ Std YY j) (v : Std YY n) : Ev (n < j) := by
  by_contra h
  exact u (v.of_le ((ev_not.mpr h).mono le_of_not_gt))

omit [Attic] [VaultOK] [Scale] [Fact Scale.Ok] in
lemma far_cost (u : ¬ Std YY j) (v : Std YY a) : Ev (a ≤ 0.08*b*j) :=
  filter_all _ => by
    rw [mul_comm, ← div_le_iff₀ (show 0 < 0.08*b by unfold b; positivity)]
    exact (Nat.le_ceil _).trans
      (Nat.cast_le.mpr (¡(further u (v.map (fun a => ⌈a / (0.08*b)⌉₊)))).le)

namespace Feature
variable (h : Feature l n s)
include h

omit [VaultOK] [Fact Scale.Ok] in
lemma run (d : Near s t) (hk : Ev (k ≠ 0)) : Ev (Run l n s t k) :=
  filter_all _ => ((¡h.check) _ le_rfl _ ¡d).1 k ¡hk

omit [VaultOK] in
lemma tick_one (d : Near s t) (le : Ev (j ≤ n)) (u : ¬ Std YY j)
    (hk : Ev (‖k‖ = 1)) (g : Ev (|K⁻¹| ≤ hh ^ (0.09*b))) (sa : Std YY a) (c : Tint) :
    Hue c sky a (tick l imp j K) (s,t,x,k) := by
  have ne := hk.mono fun p => norm_ne_zero_iff.mp (p.symm ▸ one_ne_zero)
  have cd : Ev (ContDiffAt ℝ ∞ (tick l imp j K) (s,t,x,k)) := by
    unfold tick
    exact filter_all _ => contDiffAt_const.fun_smul
      ((¡(h.run d ne)).ink.increments _ _ ¡le)
  refine ⟨fun v _ => ⟨cd.mono (fun c => c.of_le (by exact WithTop.coe_le_coe.mpr le_top)), fun i e => ?_⟩, fun _ => cd⟩
  have f : Ev (a - i*c.p ≤ 0.08*b*j) :=
    filter_all _ => (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) ¡c.nonneg)).trans ¡(far_cost u sa)
  exact .trans (.of_le (.of_forall (norm_nonneg _)) (filter_all _ =>
    ((¡h.check) j ¡le _ ¡d).2 ¡(further u (.const 0)) imp x k K ¡hk ¡g i
      ((¡e).trans (¡(further u v)).le))) (scaleOk.rpow_le f)

omit h [Attic] [VaultOK] [Scale] [Fact Scale.Ok] in
private lemma tick_move {l : Coeff} {imp : Bool} {j : ℕ} {K r : ℝ} (p : 0 < r)
    (z : Args) :
    tick l imp j K z = (if imp then r⁻¹ else 1) •
      tick l imp j (K*r) (z.1,z.2.1,z.2.2.1,r⁻¹ • z.2.2.2) := by
  unfold tick
  obtain ⟨s,t,x,k⟩ := z
  have e := note_smul (l := l) (j := j) (s := s) (t := t) (x := x)
    (k := r⁻¹ • k) (imp := imp) p
  rw [smul_inv_smul₀ p.ne'] at e
  rw [e, smul_smul, smul_smul, mul_inv, mul_pow, ← mul_assoc, mul_comm _ (ite ..)]

omit [VaultOK] in
lemma tick_far (d : Near s t) (p : Pitch K e) (hk : ‖k‖ ≐[sub] 1)
    (le : Ev (j ≤ n)) (u : ¬ Std YY j) (sa : Std YY a) (c : Tint) :
    Hue c sky a (tick l imp j K) (s,t,x,k) := by
  have pos : Ev (0 < ‖k‖) := by ugrow [hk]
  have v : ‖k‖⁻¹ ≲[sub] 1 := by ugrow [hk]
  have nk : Ev (‖‖k‖⁻¹ • k‖ = 1) :=
    pos.mono fun p => by rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr p).le,inv_mul_cancel₀ p.ne']
  have g : (K*‖k‖)⁻¹ ≲[sub] hh ^ e := by ugrow [hk,p.gain]
  have f := h.tick_one (x := x) (imp := imp) d le u nk (rpow_cut g p.std (.const _)
    (p.lo.mono fun q => lt_of_lt_of_le (by norm_num [b]) q)) sa c
  have i : Edge c sky (fun z => z) (s,t,x,k) := .id
  have w := f.pull (i.fst.prod (i.snd.fst.prod (i.snd.snd.fst.prod (i.snd.snd.snd.scale v))))
  exact ((Hue.ite (p := imp) (.const' v.abs) (.const' (z := (1 : Hy ℝ)) (by simpa using Budget.Bound.rfl))).smul' w).eq
    (pos.mono fun p => tick_move p)

end Feature

/-- The two estimates on a symbol. -/
inductive Coat : Tint → (Hy ℕ) → Prop where
  | paper : Coat ivory penOrd
  | gloss : Coat gilt sky

variable {c : Tint} {m : Hy ℕ}

omit [Attic] [VaultOK] [Fact Scale.Ok] in
lemma Pitch.epos (p : Pitch K e) : Ev (0 < e) :=
  p.lo.mono fun h => lt_of_lt_of_le (by unfold b; positivity) h

-- Terms through `margin` have better bounds from the lossless coefficient
-- estimates; above `margin` the differentiation budget can be absorbed.

lemma Shell.tick_coat (h : Shell l s) (d : Brief s t) (p : Pitch K e) (hk : ‖k‖ ≐[sub] 1)
    (sj : Std YY j) (c' : Coat c @m) :
    Hue c m (0.99*e*j) (tick l imp j K) (s,t,x,k) := by
  have v := h.tick_std (x := x) (imp := imp) sj d hk p.gain
  have le : Ev (0.99*e ≤ e - 2*pearl.p - pearl.p) :=
    p.lo.mono fun l => by norm_num [pearl,b,b0] at l ⊢; linarith only [l]
  cases c' with
  | gloss =>
      exact v.gold.mono (filter_all _ => mul_le_mul_of_nonneg_right
        ((¡le).trans (sub_le_self _ ¡pearl.nonneg)) (Nat.cast_nonneg _))
  | paper =>
      by_cases q : Ev (j ≤ margin)
      · have ord : Ev (penOrd+1+2*j ≤ paper) := filter_all _ => by
          have := ¡q; have := ¡le_margin; have := ¡paper_margin; omega
        exact (h.plain.tick_gain d hk p.gain ord).fix.mono (p.epos.mono fun a =>
          mul_le_mul_of_nonneg_right (by norm_num [ivory]; linarith only [a]) (Nat.cast_nonneg _))
      refine .plain ((v.typed.jet pen_std).mono_each ?_)
      filter_upwards [le,le_margin, ev_not.mpr q,pearl.nonneg] with _ e a b n i hi
      have u : (i : ℝ) ≤ j := Nat.cast_le.mpr (by omega)
      rw [mul_zero,sub_zero]
      refine (mul_le_mul_of_nonneg_right e (Nat.cast_nonneg _)).trans ?_
      rw [sub_mul, mul_comm pearl.p]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_right u n) _

namespace Feature
variable (h : Feature l n s)
  (d : Near s t) (p : Pitch K e) (hk : ‖k‖ ≐[sub] 1) (c' : Coat c @m)
include h d p hk c'

lemma interval (sj : Std YY j) :
    Hue c m (0.99*e*(j+1)) (fun z => tune l imp n K z - tune l imp j K z) (s,t,x,k) := by
  refine tune_interval (L := fun _ => l) ((further h.long sj).mono fun i => i.le) h.size
    (z := fun z => z) ?_
  intro i hi
  by_cases v : Std YY i
  · exact (h.shell.tick_coat d.brief p hk v c').mono (filter_all _ =>
      mul_le_mul_of_nonneg_left (by exact_mod_cast (¡hi).1)
        (mul_nonneg (by norm_num) (¡p.epos).le))
  · exact (h.tick_far d p hk (hi.mono And.right) v
      (p.std.map₂ sj (fun e j => 0.99*e*(j+1))) c).any

lemma tail :
    Hue c m (0.99*e) (fun z => tune l imp n K z - note l imp 0 z) (s,t,x,k) := by
  simpa only [tune_zero,Nat.cast_zero,zero_add,mul_one] using
    (h.interval (x := x) (imp := imp) d p hk c' (.const 0))

lemma scale_tune :
    Hue c m 0 (tune l imp n K) (s,t,x,k) := by
  have a := h.shell.tick_coat (x := x) (imp := imp) d.brief p hk (.const 0) c'
  unfold tick at a
  simp only [pow_zero,one_smul,Nat.cast_zero,mul_zero] at a
  have v : Ev (0 ≤ 0.99*e) := p.epos.mono fun e => mul_nonneg (by norm_num) e.le
  simpa only [sub_add_cancel] using (((h.tail (x := x) (imp := imp) d p hk c').mono v).add a)

end Feature
end

/-! ## Wave and seam errors -/

section
variable [Scale] [Fact Scale.Ok]
  {l : Hy Coeff} {s t : Hy ℝ} {x k : Hy (V 3)} {n : Hy ℕ}
  {K e a : Hy ℝ} {imp : Hy Bool}

/-- Actual frequency k in the band. -/
structure Playing (k : Hy (V 3)) (e : Hy ℝ) : Prop where
  pitch : Pitch ‖k‖ e

omit [Fact Scale.Ok] in
lemma Playing.ne (p : Playing k e) : Ev (k ≠ 0) :=
  p.pitch.pos.mono fun p => norm_pos_iff.mp p

omit [Fact Scale.Ok] in
lemma Playing.neg (p : Playing k e) : Playing (-k) e :=
  ⟨by simp only [norm_neg]; exact p.pitch⟩

open Micro (cis)

def play : Ten ℂ →L[ℝ] Mtx →L[ℝ] Ten ℂ :=
  LinearMap.toContinuousLinearMap
    ⟨⟨playVec,fun v w => ContinuousLinearMap.ext fun A => Matrix.mulVec_add A v w⟩,
      fun r v => ContinuousLinearMap.ext fun A => Matrix.mulVec_smul A r v⟩

namespace Hue
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {c : Tint}

lemma pad {f : Hy (E → F)} {x : Hy E} (h : Hue c sky a f x) :
    Hue c n a (fun w => f w.2) ((0 : ℝ), x) :=
  h.any.pull Edge.id.snd

protected lemma pd {f : Hy (V 4 → F)} {z : Hy (V 4)} (h : Hue c sky a f z)
    (i : Fin 4) :
    Hue c sky (a-c.p) (pd i f) z :=
  (h.pad.dright_i (f := fun _ => f) i).fix

protected lemma play {f : Hy (E → Mtx)} {x : Hy E} (h : Hue c sky a f x)
    {v : Hy (Ten ℂ)} (hv : Lim ‖v‖) :
    Hue c sky a (fun z => f z *ᵥ v) x :=
  ((const' (Budget.Bound.mono hv level_le_sub)).bilinear Shop.play h).cost
    (.of_forall (zero_add _))

protected lemma slice {f : Hy (V 4 → F)} (h : Hue c sky a f (tx s x)) :
    Hue c sky a (fun y => f (tx s y)) x :=
  h.pull (.tx .const .id)

protected lemma jump {A : Hy (V 3 → V 4 → Mtx)}
    (h : Hue c sky a (A k) (tx s x)) (hm : Hue c sky a (A (-k)) (tx s x)) :
    Hue c sky (a-c.p) (fun y => jump s A (y,k)) x :=
  (h.pd 0).slice.add ((hm.pd 0).slice.map barL)

end Hue

omit [Scale] [Fact Scale.Ok] in
lemma gilt_clear : Ev (clear.p ≤ gilt.p) :=
  .of_forall (by intro; norm_num [clear,gilt,penFee,b0])

omit [Scale] [Fact Scale.Ok] in
lemma gilt_std : Std YY gilt.p := .const _

lemma Hue.gold' {z : Hy (V 4)} (h : Hue clear sky 0 l z) :
    Hue gilt sky 0 l z :=
  ⟨fun s _ => (h.typed.jet s).mono_p gilt_clear,h.gloss⟩

def unitK (k : V 3) := ‖k‖⁻¹ • k

omit [Fact Scale.Ok] in
lemma Playing.unit (p : Playing k e) : ‖unitK k‖ ≐[sub] 1 :=
  have v : Ev (‖unitK k‖ = 1) := p.pitch.pos.mono fun h => by
    rw [unitK,norm_smul,Real.norm_of_nonneg (inv_pos.mpr h).le,inv_mul_cancel₀ h.ne']
  ⟨.of_ev_eq v,.of_ev_eq (v.mono Eq.symm)⟩

lemma Pitch.inv (p : Pitch K e) : K⁻¹ ≺[sub] 1 := by
  ugrow [p.gain,scaleOk.strict_rpow p.std p.epos]

variable [Attic] [VaultOK]

omit [Scale] [Fact Scale.Ok] in
lemma Near.self : Near s s :=
  step_pos.mono fun h => by rw [sub_self,abs_zero]; positivity

namespace Feature
variable (h : Feature l n s) {v : Hy (Ten ℂ)}
include h

omit [VaultOK] in
lemma last (d : Near s t) (p : Playing k e) (sa : Std YY a) :
    Hue gilt sky a (part l s imp n k) (tx t x) := by
  have u := h.tick_far (imp := imp) (x := x) d p.pitch p.unit (.of_forall le_rfl) h.long sa gilt
  have z := u.pull (Edge.weave (.const (z := s)) (.const (z := unitK k))
    (.id (x := tx t x))) (.of_forall weave_tx)
  refine ((Hue.ite (p := imp) (.const' p.pitch.inv.bound.abs)
    (.const' (z := (1 : Hy ℝ)) (.const _))).smul' z).eq (p.pitch.pos.mono fun q y => ?_)
  rw [← note_weave]
  simp only [Function.comp_apply,weave]
  rw [tick,smul_smul,mul_comm,← note_smul q,unitK,smul_inv_smul₀ q.ne']

lemma impulse (p : Playing k e) :
    Hue gilt sky e (series l s true n k) (tx s x) := by
  have z := (h.scale_tune (imp := true) .self p.pitch p.unit .gloss).pull
    (Edge.weave (.const (z := s)) (.const (z := unitK k)) (.id (x := tx s x))) (.of_forall weave_tx)
  refine (((Hue.const p.pitch.gain.abs).smul z).cost (.of_forall (add_zero _))).eq
    (p.pitch.pos.mono fun q y => ?_)
  rw [weave,← tune_scale q,unitK,smul_inv_smul₀ q.ne',ite_eq_left rfl,inv_smul_smul₀ q.ne',tune_one]
  simp

lemma coefficient (d : Near s t) : Hue gilt sky 0 l (tx t x) :=
  (h.shell.clear (by simpa only [tx_zero] using d.brief.soon)).gold'

lemma after (p : Playing k e) (hv : Lim ‖v‖) :
    Typed gilt.p (e-gilt.p)
      (fun y => cis (-(y ⬝ᵥ k)) • Hinge.readout l (hum l true n s k v) (tx s y) - v) x := by
  have plus := h.impulse (x := x) p
  have force : Hue gilt sky (e-gilt.p)
      (fun z => (-2:ℝ) • ∑ i, (l z).a 0 i • pd i (series l s true n k) z) (tx s x) :=
    (Hue.const' (.const _)).smul' (Hue.finite_sum fun i =>
      ((h.coefficient .self).fst.entry 0 i).smul' (plus.pd i))
  have j := plus.jump (A := series l s true n) (h.impulse p.neg)
  have last := (h.last (x := x) .self p p.pitch.std).jump (A := part l s true n)
    (h.last .self p.neg p.pitch.std)
  exact ((((force.slice.sub j).add last).play hv).eq (filter_all _ => fun _ =>
    (¡(h.run .self p.ne)).flux ¡(h.run .self p.neg.ne))).typed

omit [VaultOK] [Fact Scale.Ok] in
lemma normalized : Ev ((l (tx s x)).a 0 0 = -1) := by
  obtain ⟨_,_,d⟩ := h.shell.dew.fresh (z := tx s x) (by simp only [tx_zero]; exact .refl)
  exact d.mono Safe.normalized

lemma seam_pd (p : Playing k e) (hv : Lim ‖v‖) :
    ‖pd 0 (hum l true n s k v + star (hum l true n s (-k) (star v))) (tx s x) -
        cis (x ⬝ᵥ k) • v‖ ≺[powb] 1 := by
  refine scaleOk.negl_iff.mpr fun a sa => ?_
  have sa' := sa.map₂ gilt_std (·+·)
  have i := (h.last (x := x) .self p sa').jump (A := part l s true n)
    (h.last .self p.neg sa')
  refine .trans (.of_ev_eq ?_) ((i.play hv).cost (.of_forall (add_sub_cancel_right ..))).val
  filter_upwards [h.run .self p.ne,h.run .self p.neg.ne,h.normalized (x := x)] with _ b c d
  rw [b.seam_pd d c,smul_add,add_sub_cancel_left,norm_smul]
  simp [cis,Complex.norm_exp]

lemma wave (d : Ev (|t-s| < 8*step)) (p : Playing k e) (hv : Lim ‖v‖) :
    ‖slate l (hum l imp n s k v) (tx t x)‖ ≺[powb] 1 := by
  have near : Near s t := d.mono fun h => h.le
  refine scaleOk.negl_iff.mpr fun a sa => ?_
  have sa' := (sa.map₂ gilt_std (·+·)).map₂ gilt_std (·+·)
  have last := h.last (x := x) (imp := imp) near p sa'
  have z := (last.pad.res (f := fun _ => part l s imp n k)
    (n := sky) (L := fun _ => l) (h.coefficient near).pad).fix.play hv
  refine .trans (.of_ev_eq ?_) (z.cost (.of_forall (by simp))).val
  filter_upwards [d,h.check,p.ne] with _ d c e
  have w : ∀ u ∈ uIcc s t, ∀ᶠ v in 𝓝 u, Run l n s v k := by
    intro u hu
    have i : |u-s| < 8*step := (abs_sub_left_of_mem_uIcc hu).trans_lt d
    exact ((continuous_id.sub continuous_const).abs.continuousAt.eventually
      (gt_mem_nhds i)).mono fun _ f => (c n le_rfl _ (le_of_lt f)).1 k e
  rw [slate,WKB.wave w,Matrix.smul_mulVec,norm_smul]
  simp [cis,Complex.norm_exp]

end Feature
end

/-! ## Aperture and frequency cutoffs -/

abbrev Fade := Icc (0 : ℝ) 1

lemma fade_mul {a b : ℝ} (h : a ∈ Fade) (g : b ∈ Fade) : a*b ∈ Fade :=
  ⟨mul_nonneg h.1 g.1, (mul_le_of_le_one_right h.1 g.2).trans h.2⟩

lemma fade_flip {a : ℝ} (h : a ∈ Fade) : 1-a ∈ Fade :=
  ⟨sub_nonneg.mpr h.2, sub_le_self _ h.1⟩

lemma fade_abs {a : ℝ} (h : a ∈ Fade) : |a| ≤ 1 :=
  (abs_of_nonneg h.1).le.trans h.2

structure Button (f : V 3 → ℝ) : Prop where
  cd : ContDiff ℝ ∞ f
  fade (x) : f x ∈ Fade
  even (x) : f (-x) = f x
  one {x} : ‖x‖ ≤ 0.28 → f x = 1
  zero {x} : 0.35 < ‖x‖ → f x = 0

lemma button_exists : ∃ f, Button f := by
  obtain ⟨g,c,f,a,b⟩ := PDE.exists_contDiff_cutoff_of_isClosed
    (s := {x : V 3 | ‖x‖ ≤ (0.28:ℝ)}) (t := {x : V 3 | 0.35 ≤ ‖x‖})
    (isClosed_le continuous_norm continuous_const)
    (isClosed_le continuous_const continuous_norm)
    (disjoint_left.mpr fun _ h k => (by norm_num : ¬ (0.35:ℝ) ≤ 0.28)
      (le_trans k h))
  have p {x} (h : ‖x‖ ≤ (0.28:ℝ)) : g x = 1 := subset_of_mem_nhdsSet a h
  have q {x} (h : 0.35 ≤ ‖x‖) : g x = 0 := subset_of_mem_nhdsSet b h
  exact ⟨fun x => g x * g (-x), c.mul (c.comp contDiff_id.neg), fun _ => fade_mul (f _) (f _),
    fun _ => by rw [neg_neg,mul_comm], fun h => by rw [p h,p (by simpa),one_mul],
    fun h => by rw [q h.le, zero_mul]⟩

def tab := button_exists.choose
lemma tab_ok : Button tab := button_exists.choose_spec

structure Filtered (χ : Hy (V 3 → ℝ)) : Prop where
  std : Std YY χ
  cd : Ev (ContDiff ℝ ∞ χ)
  fade : Ev (∀ x, χ x ∈ Fade)
  supp : Ev (∀ x, χ x ≠ 0 → ‖x‖ ≤ 0.5)

lemma filt_tab : Filtered tab :=
  ⟨.const _, .of_forall tab_ok.cd, .of_forall tab_ok.fade, .of_forall fun _ h =>
    (le_of_not_gt (fun g => h (tab_ok.zero g))).trans (by norm_num)⟩

def iris (h a : ℝ) (k : V 3) : ℝ := tab (h^a • k)
def bottom : ℝ := b/10

/-- Window from the bottom of the band up to a chosen endpoint. -/
def strip (h a : ℝ) (k : V 3) : ℝ :=
  (1 - iris h bottom k) * iris h a k

lemma iris_mem (h a : ℝ) (k) : iris h a k ∈ Fade := tab_ok.fade _
lemma strip_mem (h a : ℝ) (k) : strip h a k ∈ Fade :=
  fade_mul (fade_flip (iris_mem ..)) (iris_mem ..)

lemma strip_even (h a : ℝ) (k) : strip h a (-k) = strip h a k := by
  simp only [strip,iris,smul_neg,tab_ok.even]

section
variable [Scale] [Fact Scale.Ok] {c : Tint} {m : Hy ℕ}
  {x k : Hy (V 3)} {χ : Hy (V 3 → ℝ)} {K e a s t : Hy ℝ}

lemma Filtered.hue (h : Filtered χ) (x : Hy (V 3)) :
    Hue c m 0 χ x := by
  by_cases d : Ev (‖x‖ ≤ 0.5)
  · have w := Warm.of_lim (show Lim ‖x‖ from
      .trans (.of_le (.of_forall (norm_nonneg _)) d) (.const _))
    have u := w.typed h.std (h.cd.mono fun c _ _ => c.contDiffAt)
    exact ⟨fun s _ => (u.jet s).mono_p c.nonneg, fun _ => h.cd.mono (·.contDiffAt)⟩
  · refine Hue.zero.congr ?_
    filter_upwards [h.supp,ev_not.mpr d] with _ p d
    exact (continuous_norm.continuousAt.eventually (lt_mem_nhds (lt_of_not_ge d))).mono fun y l =>
      not_not.mp fun e => not_le_of_gt l (p y e)

lemma iris_cost (hk : ‖k‖ ≐[sub] 1) :
    Hue c m 0 (fun v => iris hh a (K • v)) k := by
  by_cases g : Ev (‖hh^a • K • k‖ ≤ 0.35)
  · simp only [smul_smul,norm_smul,Real.norm_eq_abs] at g
    have u : hh^a * K ≲[sub] 1 := by ugrow [hk,g]
    simp only [iris,smul_smul]
    exact (filt_tab.hue _).pull (Edge.id.scale u)
  · refine Hue.zero.congr ((ev_not.mpr g).mono fun g => ?_)
    have w : ContinuousAt (fun v => ‖hh^a • K • v‖) k := by fun_prop
    exact (w.eventually (lt_mem_nhds (lt_of_not_ge g))).mono fun _ e => tab_ok.zero e

lemma strip_cost (hk : ‖k‖ ≐[sub] 1) :
    Hue c m 0 (fun v => strip hh a (K • v)) k :=
  ((Hue.const' (z := (1 : Hy ℝ)) (.const _)).sub
    (iris_cost (a := bottom) hk)).smul' (iris_cost hk)

lemma iris_supp (h : Ev (iris hh a k ≠ 0)) : ‖k‖ ≲[sub] hh ^ (-a) := by
  have v : Ev (‖hh^a • k‖ ≤ 0.35) := h.mono fun h => le_of_not_gt (mt tab_ok.zero h)
  simp only [norm_smul,Real.norm_eq_abs] at v
  ugrow [v,scaleOk.pos]

lemma iris_lo (h : Ev (iris hh a k ≠ 1)) : hh ^ (-a) ≲[sub] ‖k‖ := by
  have v : Ev (0.28 ≤ ‖hh^a • k‖) := h.mono fun h => (lt_of_not_ge (mt tab_ok.one h)).le
  simp only [norm_smul,Real.norm_eq_abs] at v
  ugrow [v,scaleOk.pos]

variable {C : Hy Studio}

lemma strip_band (h : Ev (strip hh C.top k ≠ 0)) (v : Studio.Valid C) :
    ∃ e : Hy ℝ, Studio.Range C ‖k‖ e := by
  simp only [strip,Ne,mul_eq_zero,sub_eq_zero,not_or] at h
  have up := iris_supp (h.mono And.right)
  have lo := iris_lo (h.mono fun g => Ne.symm g.1)
  have u : ‖‖k‖‖ ≲[powb] 1 := by
    simp only [norm_norm]
    exact scaleOk.moderate_iff.mpr ⟨_, v.std_top.map (-·), up⟩
  obtain ⟨e,f⟩ := Freq.exists scaleOk u
  refine ⟨e,f,?_,f.ge scaleOk (.const bottom) ?_,
    (f.bound_iff scaleOk v.std_top (v.one_le.mono (zero_le_one.trans ·))).mp
      (by simpa only [norm_norm])⟩
  · ugrow [lo,scaleOk.rpow_pos (-bottom)]
  · simp only [norm_norm]
    exact lo.trans (.of_le (.of_forall (norm_nonneg _))
      (.of_forall (le_add_of_nonneg_right zero_le_one)))

lemma iris_one (f : Freq ‖k‖ e) (sa : Std YY a) (h : Ev (e < a)) :
    Ev (iris hh a k = 1) := by
  by_contra q
  have lo := iris_lo (ev_not.mpr q)
  have bad := f.ge scaleOk sa (by
    simp only [norm_norm]
    exact lo.trans (.of_le (.of_forall (norm_nonneg _))
      (.of_forall (le_add_of_nonneg_right zero_le_one))))
  exact ev_not.mp (bad.mono not_lt.mpr) h

lemma strip_one (f : Freq ‖k‖ e) (sa : Std YY a)
    (l : Ev (bottom < e)) (u : Ev (e < a)) : Ev (strip hh a k = 1) := by
  have g : Ev (iris hh bottom k = 0) := by
    by_contra q
    have bad := (f.bound_iff scaleOk (.const bottom)
      (.of_forall (by intro; norm_num [bottom,b]))).mp (by
        simpa only [norm_norm] using iris_supp (ev_not.mpr q))
    exact ev_not.mp (bad.mono not_lt.mpr) l
  exact filter_all _ => by rw [strip,¡(iris_one f sa u),¡g,sub_zero,one_mul]

lemma range_test (r : Studio.Range C K e) (hk : ‖k‖ ≐[sub] 1) :
    Studio.Range C ‖K • k‖ e :=
  have v : ‖K • k‖ ≐[sub] K := by simp only [norm_smul,Real.norm_eq_abs]; ugrow [hk]
  r.of_same scaleOk (by ugrow [v,r.pos]) v

lemma pitch (r : Studio.Range C K e) : Pitch K e :=
  ⟨r.std,r.lo,r.pos, by ugrow [r.scale scaleOk,scaleOk.pos]⟩

end

private def ringOf (C : Pool) (d : ℝ) :=
  Metric.cthickening d C.K ∩ {a | a.IsSymm ∧ a 0 0 = -1}

private def readyRing (C : Pool) (d : ℝ) : Prop :=
  0 < d ∧ IsCompact (ringOf C d) ∧ ∀ a ∈ ringOf C d, GoodA a

private lemma ring_exists (C : Pool) (h : IsCompact C.K) (g : ∀ a ∈ C.K, GoodA a) :
    ∃ d, readyRing C d := by
  have u : C.K ⊆ interior {a : Mat 4 4 | a.IsSymm → Lorentz a} :=
    fun _ ha => mem_interior_iff_mem_nhds.mpr (g _ ha).1.eventually_symm
  obtain ⟨d,p,v⟩ := h.exists_cthickening_subset_open isOpen_interior u
  refine ⟨d, p, h.cthickening.inter_right ?_,
    fun _ ha => ⟨interior_subset (v ha.1) ha.2.1,ha.2.2⟩⟩
  have s : IsClosed {a : Mat 4 4 | a.IsSymm} := isClosed_eq (by fun_prop) continuous_id
  exact s.inter (isClosed_eq (by fun_prop) continuous_const)

lemma Pool.Ok.compact_ring {C : Hy Pool} (h : Pool.Ok C) :
    ∃ G : Hy (Set (Mat 4 4)), Std YY G ∧
      Ev (IsCompact G ∧ ∀ a ∈ G, GoodA a) ∧
      (∀ (l : Hy Coeff) (z : Hy (V 4)), Fresh C l z → Ev ((l z).a ∈ G)) := by
  let d : Hy ℝ := Classical.epsilon (readyRing C)
  have sd := h.std.map (fun C => Classical.epsilon (readyRing C))
  have v : Ev (readyRing C d) :=
    filter_all _ => Classical.epsilon_spec (ring_exists C ¡h.compact ¡h.good)
  refine ⟨_, h.std.map₂ sd ringOf, v.mono (·.2), fun l z f => ?_⟩
  filter_upwards [f.safe sd (v.mono (·.1))] with _ e
  obtain ⟨a,u,b⟩ := e.close
  exact ⟨Metric.mem_cthickening_of_dist_le _ _ _ _ u (by rwa [dist_eq_norm]),e.symm,e.normalized⟩

lemma lim_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : Hy ℝ} {x : Hy E} (a : Lim ‖c‖) (b : Lim ‖x‖) : Lim ‖c • x‖ := by
  simp only [norm_smul]
  exact Budget.Bound.mul_right a b

/-! ## Building an engine box -/

section
variable [Attic] [Scale] {C : Hy Studio} {l : Hy Coeff}
  {K e s t : Hy ℝ} {x k : Hy (V 3)} {F : Hy Sym}

structure Venue (C : Hy Studio) (l : Hy Coeff) : Prop where
  valid : Studio.Valid C
  shell {s : Hy ℝ} : NearTime C.lo s → Shell l s
  width : Ev (C.step < 8*step)

namespace Venue
variable (h : Venue C l)
include h

lemma slot_width (e : Ev (C.Slot s t)) : Ev (|t-s| < 8*step) :=
  filter_all _ => by
    rw [abs_of_nonneg (sub_nonneg.mpr (¡e).2.1)]
    exact (¡e).2.2.2.trans_lt ¡h.width

lemma slot (e : Ev (C.Slot s t)) : Near s t :=
  (h.slot_width e).mono fun e => e.le

variable [VaultOK] [Fact Scale.Ok]

lemma glass : Hinge.Glass C l where
  typed hs := ((h.shell (h.valid.near_of hs)).clear .refl).typed
  low hs :=
    ((h.shell (h.valid.near_of hs)).plain.deck.now.low.of_le
      (.of_forall (by intro; decide))).bound
  compact := by
    obtain ⟨G,s,v,f⟩ := lot_ok.compact_ring
    exact ⟨G,s, ev_and.mpr ⟨v.left, ev_and.mpr ⟨v.right,
      ev_forall.mpr fun z => ev_imp.mpr fun e =>
        f l z ((h.shell (h.valid.near_of e)).dew.fresh .refl)⟩⟩⟩

open WJ.LC (met)

lemma small :
    Ev (∀ s t, C.Slot s t → ∀ p, p.2 ≠ 0 →
      ‖(ray (met l) s p t).1 - p.1‖ ≤ 0.001) :=
  ev_forall.mpr fun _ => ev_forall.mpr fun _ => ev_imp.mpr fun e => ev_forall.mpr fun p =>
    ev_imp.mpr fun k => ((h.shell (h.valid.near_start e)).plain.room.crisp
      (h.slot e).brief k).mono fun g =>
        ((norm_le_rad _).trans (g.rad p.1)).trans (by norm_num)

omit [Fact Scale.Ok] in
lemma look (u : Studio.Test C K e s t x k) : Look s t x k :=
  ⟨(h.slot u.slot).brief,
    .of_le (.of_forall (norm_nonneg _)) u.space,
    ⟨u.norm.1.mono level_le_sub,u.norm.2.mono level_le_sub⟩⟩

lemma engine (phase : Ev (F.S = tone l))
    (χ : Filtered F.χ)
    (band : ∀ (imp : Hy Bool) (s t : Hy ℝ) (x k : Hy (V 3)),
      Ev (F.a imp s t x k ≠ 0) → ∃ e : Hy ℝ, Studio.Range C ‖k‖ e)
    (amp : ∀ (K e s t : Hy ℝ) (x k : Hy (V 3)), Studio.Test C K e s t x k →
      ∀ imp : Hy Bool, Hue gilt sky 0 (aScale K F.a imp) (s,t,x,k) ∧
        Lim ‖aScale K F.a imp (s,t,x,k)‖) :
    Engine C (met l) F where
  valid := h.valid
  medium := medium mild h.valid.ok (fun _ e => (h.shell e).plain.deck)
  χ_bound := χ.fade.mono fun h _ => fade_abs (h _)
  χ_supp := χ.supp
  χ_typed x := (χ.hue (c := ivory) x).typed
  band := band _ _ _ _ _
  test {K e s t x k} u := by
    have S := h.shell (h.valid.near_start u.slot)
    have p := h.look u
    have P := S.plain.room
    have ph : Ev (∀ z, phScale K F.S z = (tone l).all z) := by
      filter_upwards [phase,u.rng.pos] with _ e q z
      rw [phScale,onScale,e,tone_smul q,mul_div_cancel_left₀ _ q.ne']
      rfl
    have A (imp : Hy Bool) :
        Hue gilt sky 0 (onScale K (F.a imp)) (s,t,x,k) ∧
          Lim ‖F.a imp s t x (K • k)‖ := by
      obtain ⟨r,v⟩ := amp _ _ _ _ _ _ u imp
      let c : Hy ℝ := if imp then K⁻¹ else 1
      have m := (pitch u.rng).inv
      have w : Lim ‖c‖ := by
        have n : K⁻¹ ≲[sm] 1 := by ugrow [level_le_sub,m]
        by_cases t : Ev (imp = true)
        · exact .trans (.of_ev_eq (t.mono fun h => by rw [show c = K⁻¹ from ite_eq_left h,Real.norm_eq_abs])) n.abs
        · exact .trans (.of_ev_eq ((ev_not.mpr t).mono fun h => by
            rw [show c = 1 from ite_eq_right h,norm_one])) .rfl
      have eq : Ev (∀ z, onScale K (F.a imp) z = c • aScale K F.a imp z) := by
        filter_upwards [u.rng.pos] with _ q z
        rw [aScale]; unfold c; split
        · rw [inv_smul_smul₀ q.ne']
        · simp
      exact ⟨((Hue.const' (Budget.Bound.mono w level_le_sub)).smul' r).eq eq,
        .trans (.of_ev_eq (eq.mono fun h => congrArg norm (h (s,t,x,k)))) (lim_smul w v)⟩
    have ne := (u.range scaleOk).pos.mono fun g => norm_pos_iff.mp g
    refine ⟨((S.phase p).eq ph).typed.mono_p (u.rng.lo.mono ?_),
      ?_,fun i => (A i).1.typed.mono_p (u.rng.lo.mono ?_),fun i => (A i).2, ?_, ?_⟩
    · intro _ a; exact le_trans (by norm_num [pearl,b,b0])
        (mul_le_mul_of_nonneg_left a (by norm_num))
    · exact (((P.tone_low p.d u.norm p.here).congr
        (ph.mono fun g => .of_forall g)).of_le (.of_forall (by intro; decide))).bound
    · intro _ a; exact le_trans (by norm_num [gilt,penFee,b,b0])
        (mul_le_mul_of_nonneg_left a (by norm_num))
    · filter_upwards [phase,P.stanza p.d ne] with _ e st
      rw [e]; exact st.generates
    · have j := P.J (x := x) p.d ne
      have eq : Ev (F.S.J s t x (K • k) = (tone l).J s t x (K • k)) :=
        phase.mono fun e => by rw [e]
      exact ⟨.trans (.of_ev_eq eq) j.1,j.2.trans (.of_ev_eq (eq.mono Eq.symm))⟩

end Venue
end

/-! ## A prism on this window -/

open Hinge
open WJ.LC (met)

/-- The wide-band one-step chart. -/
def chart (h : ℝ) (C : Studio) (l : Coeff) (n : ℕ) : Sym where
  S := tone l
  χ := tab
  a imp s t x k := strip h C.top k • tune l imp n 1 (s,t,x,k)

section
variable {l : Coeff} {C : Studio} {n : ℕ} {h s : ℝ} {k : V 3} {v : Ten ℂ} {imp : Bool}

lemma chart_scale {K : ℝ} (p : 0 < K) (z : Args) :
    aScale K (chart h C l n).a imp z =
      strip h C.top (K • z.2.2.2) • tune l imp n K z := by
  rw [aScale,onScale]
  simp only [chart]
  rw [smul_comm,tune_scale p]

lemma raylet_chart :
    raylet (chart h C l n) imp s k v = hum l imp n s k (strip h C.top k • v) := by
  funext z
  simp only [raylet,chart,tune_one,tone,hum,Matrix.smul_mulVec,Matrix.mulVec_smul]
  rw [smul_comm]
  simp

lemma double_chart :
    double (chart h C l n) s k v =
      hum l true n s k (strip h C.top k • v)
        + star (hum l true n s (-k) (star (strip h C.top k • v))) := by
  rw [double, raylet_chart, raylet_chart,strip_even,star_smul,star_trivial (strip ..)]

end

lemma lim_fade {r : Hy ℝ} (h : Ev (r ∈ Fade)) : Lim ‖r‖ :=
  .of_le (.of_forall (norm_nonneg _)) (h.mono fade_abs)

lemma lim_approx [Scale] [Fact Scale.Ok] {E : Type} [NormedAddCommGroup E]
    {a : Hy ℝ} {x y : Hy E}
    (h : Lim ‖x‖) (sa : Std YY a) (pa : Ev (0 < a)) (v : ‖y-x‖ ≲[sub] hh ^ a) :
    Lim ‖y‖ := by
  have u : ‖y-x‖ ≲[sm] 1 := by ugrow [scaleOk.strict_rpow sa pa,level_le_sub,v]
  simpa only [sub_add_cancel] using vbAdd u h

section
variable [Attic] [Scale]
  {l : Hy Coeff} {C : Hy Studio} {n : Hy ℕ}
  {K e s t : Hy ℝ} {x k : Hy (V 3)} {imp : Hy Bool}

structure Shoot (C : Hy Studio) (l : Hy Coeff) (n : Hy ℕ) : Prop where
  venue : Venue C l
  feature {s : Hy ℝ} : Ev (s ∈ Icc C.lo C.hi) → Feature l n s

variable [VaultOK] [Fact Scale.Ok]

lemma Venue.shoot (h : Venue C l) : ∃ n : Hy ℕ, Shoot C l n := by
  obtain ⟨n,v⟩ := feature_exists _ (fun _ e => h.shell (h.valid.near_of e))
  exact ⟨n,h, fun e => v _ e⟩

lemma Feature.tune_lim (h : Feature l n s) (d : Near s t) (p : Pitch K e)
    (hk : ‖k‖ ≐[sm] 1) :
    Lim ‖tune l imp n K (s,t,x,k)‖ :=
  lim_approx (h.shell.plain.room.head_low d.brief hk).val (p.std.map (0.99 * ·))
    (p.epos.mono fun i => mul_pos (by norm_num) i)
    (h.tail d p ⟨hk.1.mono level_le_sub,hk.2.mono level_le_sub⟩ .paper).val

namespace Shoot
variable (h : Shoot C l n)
include h

omit [VaultOK] [Fact Scale.Ok] in
lemma slot (d : Ev (C.Slot s t)) : Feature l n s :=
  h.feature (d.mono fun e => ⟨e.1,e.2.1.trans e.2.2.1⟩)

lemma engine : Engine C (met l) (chart hh C l n) := by
  refine h.venue.engine (.of_forall rfl) filt_tab (fun _ _ _ _ _ u =>
    strip_band (u.mono fun u e => u (smul_eq_zero_of_left e _)) h.venue.valid) ?_
  intro K e s t x k u imp
  have v := h.venue.look u
  have f := h.slot u.slot
  have d := h.venue.slot u.slot
  have p := pitch u.rng
  refine ⟨(((strip_cost v.band).pull Edge.id.snd.snd.snd).smul'
    (f.scale_tune d p v.band .gloss)).eq (p.pos.mono fun q => chart_scale q), ?_⟩
  exact .trans (.of_ev_eq (p.pos.mono fun q => congrArg norm (chart_scale q (s,t,x,k))))
    (lim_smul (lim_fade (.of_forall (strip_mem ..))) (f.tune_lim d p u.norm))

lemma zero (s' : Ev (s ∈ Icc C.lo C.hi)) :
    Ev (∀ v, double (chart hh C l n) s k v (tx s x) = 0) := by
  simp only [double_chart]
  by_cases a : Ev (strip hh C.top k = 0)
  · filter_upwards [a] with _ a v
    simp [a,hum]
  obtain ⟨_,r⟩ := strip_band (ev_not.mpr a) h.venue.valid
  have f := h.feature s'
  exact filter_all _ => fun _ =>
    (¡(f.run .self (r.pos.mono fun e => norm_pos_iff.mp e))).seam ¡f.normalized

lemma settle {v : Hy (Ten ℂ)} (s' : Ev (s ∈ Icc C.lo C.hi))
    (r : Studio.Range C ‖k‖ e) (lo : Ev (floorRate < e)) (hi : Ev (e < C.top))
    (hv : Lim ‖v‖) :
    Settle l (chart hh C l n) s x k v := by
  have w := strip_one r.freq h.venue.valid.std_top (lo.mono fun g =>
    lt_trans (by norm_num [bottom,b,floorRate]) g) hi
  have f := h.feature s'
  have p : Playing k e := ⟨pitch r⟩
  constructor
  · simp only [raylet_chart]
    refine scaleOk.negl_iff.mpr fun _ _ => .of_abs_le ?_
    filter_upwards [f.run .self p.ne,w] with _ g w
    rw [g.initial,w,one_smul,sub_self,norm_zero,abs_zero]
    exact abs_nonneg _
  · simp only [double_chart]
    have z := f.seam_pd (x := x) p hv
    exact fun q => z (q.trans (.of_ev_eq (w.mono fun w => by rw [w, one_smul])))
  · have fee : Ev (gilt.p ≤ 0.01*b) := .of_forall (by intro; norm_num [gilt,b,b0,penFee])
    have gain : Ev (0.15*b ≤ e-gilt.p) := lo.mono fun g =>
      (le_sub_iff_add_le.mpr (le_trans (by norm_num [gilt,b,b0,penFee,floorRate]) g.le))
    exact ((((f.after p hv).mono_p fee).mono_cost gain)).congr
      (w.mono fun w => .of_forall fun _ => by rw [afterimage,raylet_chart,w,one_smul])

lemma prism (ss : Std YY C.step) (sp : Ev (0 < C.step))
    (P : Hy ℝ) (st : Std YY P) (bound : Ev (1 ≤ P ∧ P < C.top)) :
    Prism C l (met l) (chart hh C l n) P where
  glass := h.venue.glass
  engine := h.engine
  step_std := ss
  step_pos := sp
  std := st
  bounds := bound.mono fun b => ⟨b.1,b.2.le⟩
  cut := .of_forall (fun _ => ⟨tab_ok.one, tab_ok.zero⟩)
  small := h.venue.small
  wave _ d _ r hv := by
    simp only [raylet_chart]
    exact (h.slot d).wave (h.venue.slot_width d) ⟨pitch r⟩
      (lim_smul (lim_fade (.of_forall (strip_mem ..))) hv)
  zero :=
    ev_forall.mpr fun _ => ev_imp.mpr fun s => ev_forall.mpr fun _ =>
      ev_imp.mpr fun _ => ev_forall.mpr fun _ => h.zero s
  settle s _ r w :=
    h.settle s r w.left (filter_all _ => (¡w).2.trans_lt (¡bound).2)

end Shoot
end

attribute [irreducible] chart

/-! ## Rolls and sketches -/

open Micro (cis)
attribute [local instance] makeSoundstage

/-- Parameters of a window with both a narrow and wide chart. -/
structure Roll where
  n : Fld
  l : ℝ
  r : ℝ
  r1 : ℝ
  r2 : ℝ
  r3 : ℝ
  r4 : ℝ
  P : ℝ
  depth : ℕ

section
variable [Attic] [Clock] [Drum]

def refC : Hy Coeff := clip (lc 0)

namespace Roll
def small : Hy (Roll → Studio) :=
  fun q => stage q.l q.r
def big : Hy (Roll → Studio) :=
  fun q => ⟨q.l-1,q.r+3,2*step,q.P+1⟩
def c : Hy (Roll → Coeff) :=
  fun q => clip (patch q.n q.r3 q.r4)
def g : Hy (Roll → Met) :=
  fun q => LC.met q.c

def wide [Scale] : Hy (Roll → Sym) :=
  fun q => chart hh q.big q.c q.depth

def shutter [Scale] : Hy (V 3 → ℝ) :=
  iris hh 1.6

def aperture (q : Roll) := PDE.cutRad q.r1 q.r2

def narrow [Scale] : Hy (Roll → Sym) :=
  fun q => {
    S := tone refC
    χ := q.aperture
    a := fun imp s t x k => shutter k •
      cis (q.wide.S s t x k - tone refC s t x k) • q.wide.a imp s t x k
  }
end Roll

variable [Green]

structure Negative [Scale] (q : Hy Roll) : Prop where
  showing : Showing q.n q.l q.r
  hem : Hem q.r1 q.r2 q.r3 q.r4
  std : Std YY q.P
  floor : Ev (2 ≤ q.P)
  shoot : Shoot q.big q.c q.depth
  coarse {p d : Hy ℝ} {f : Hy CFld} :
    Src q.l q.r f → Cost q.l q.r p d f →
    Std YY p → Ev (1 ≤ p ∧ p ≤ 1.1) → Std YY d →
      ∃ d' : Hy ℝ, Std YY d' ∧ Cost q.l q.r q.P d' (w q.n q.l f)

@[instance_reducible] def makeGraphite : Graphite where
  IsSketch n l r r1 r2 F :=
    ∃ (r3 r4 P : Hy ℝ) (j : Hy ℕ),
      Negative ⟨n,l,r,r1,r2,r3,r4,P,j⟩ ∧ Eq (α := Hy Sym) @F (Roll.narrow ⟨n,l,r,r1,r2,r3,r4,P,j⟩)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Ch.Shop.makeGraphite
attribute [local instance] makeGraphite

section
variable [Scale] {q : Hy Roll}

/-- Verify a statement about all sketches by considering roll parameters. -/
lemma every_sketch {P : Hy Fld → Hy ℝ → Hy ℝ → Hy ℝ → Hy ℝ → Hy Sym → Prop}
    (h : ∀ q : Hy Roll, Negative q → P q.n q.l q.r q.r1 q.r2 q.narrow) :
    ∀ ⦃n : Hy Fld⦄ ⦃l r r1 r2 : Hy ℝ⦄ ⦃F : Hy Sym⦄, Sketch n l r r1 r2 F →
      P @n @l @r @r1 @r2 @F := by
  rintro n l r r1 r2 F ⟨r3,r4,e,j,a,g⟩
  let q : Hy Roll := ⟨n,l,r,r1,r2,r3,r4,e,j⟩
  change Eq (α := Hy Sym) @F q.narrow at g
  subst F
  exact h q a
omit [Clock] [Drum] [Green] in
lemma Roll.lo (ok : Scale.Ok) : NearTime q.l q.big.lo :=
  .of_lim ok (by change q.l-1-q.l ≲[sm] 1; simpa using (Budget.Bound.const (b := sm) (-1)))

variable [VaultOK] [ClockOK] [DrumOK] [CbLow] [ActualLease]

omit [Green] in
lemma big_venue (h : Showing q.n q.l q.r) (b : Hem q.r1 q.r2 q.r3 q.r4)
    (s : Std YY q.P) (f : Ev (2 ≤ q.P)) : Venue q.big q.c where
  valid :=
    have hi : NearTime q.r q.big.hi :=
      .of_lim h.ok (by change q.r+3-q.r ≲[sm] 1; simp; exact .const _)
    ⟨h.ok,(Roll.lo (q := q) h.ok).symm.trans (h.right.trans hi), (step_std.map (2 * ·)).level_bound,
      s.map (·+1), f.mono fun g => by change 1 ≤ q.P+1; linarith⟩
  shell d := shell_patch (((Roll.lo (q := q) h.ok).trans d).alive h.left) h.valid b.outer
  width := step_pos.mono fun s => by change 2*step < _; linarith

lemma sketch_exists [Volume] [Act2]
    {n : Hy Fld} {l r r1 r2 : Hy ℝ} (h : Showing n l r) (b : Border r1 r2) :
    ∃ F : Hy Sym, Sketch n l r r1 r2 F := by
  obtain ⟨r3,r4,g⟩ := hem b
  obtain ⟨P,s,f,v⟩ := coarse_w h
  let := Fact.mk h.ok
  obtain ⟨j,a⟩ := (big_venue (q := ⟨n,l,r,r1,r2,r3,r4,P,0⟩) h g s f).shoot
  exact ⟨_,r3,r4,P,j,⟨h,g,s,f,a,@v⟩,rfl⟩

end

section
variable [Scale] {q : Hy Roll} {s t K e : Hy ℝ} {x k : Hy (V 3)} {imp : Hy Bool}

namespace Negative
variable (h : Negative q)
include h

lemma ok : Scale.Ok := h.showing.ok

lemma border : Border q.r1 q.r2 := h.hem.aperture

lemma cut :
    Ev (∀ x, (q.aperture x ≠ 0 → rad x ≤ q.r2 ∧ rad x < Rcpu)
      ∧ (rad x ≤ q.r1 → q.aperture x = 1)) := by
  filter_upwards [h.border.range] with _ p x
  have a := (by norm_num : (0:ℝ) ≤ 0.12).trans p.1.le
  refine ⟨fun g => ?_, PDE.cutRad_one a p.2.1⟩
  have l := lt_of_not_ge (mt (PDE.cutRad_zero a p.2.1) g)
  exact ⟨l.le,l.trans p.2.2⟩

lemma filtered : Filtered q.aperture where
  std := h.border.std1.map₂ h.border.std2 PDE.cutRad
  cd := .of_forall (PDE.contDiff_cutRad ..)
  fade := .of_forall (PDE.cutRad_mem _ _)
  supp := h.cut.mono fun c x e => (norm_le_rad _).trans
    (((c x).1 e).2.le.trans (by norm_num [Rcpu]))

variable [VaultOK]

lemma valid : Studio.Valid q.small :=
  ⟨h.ok,h.showing.right, step_lim, .const 1.6, .of_forall (by norm_num [Roll.small,stage])⟩

lemma prism : Prism q.big q.c q.g q.wide q.P :=
  letI := Fact.mk h.ok
  h.shoot.prism (step_std.map (2 * ·)) (step_pos.mono fun p => mul_pos (by norm_num) p)
    _ h.std (h.floor.mono fun g => ⟨(by norm_num : (1:ℝ) ≤ 2).trans g, lt_add_one _⟩)

lemma engine_wide : Engine q.big q.g q.wide := h.prism.engine

omit [VaultOK] in
lemma tops : Ev (1.6 < q.big.top) := h.floor.mono fun g => by change 1.6 < q.P+1; linarith

variable [ClockOK] [DrumOK] [CbLow] [ActualLease]

lemma venue : Venue q.small refC where
  valid := h.valid
  shell d := shell_base (d.alive h.showing.left)
  width := step_pos.mono fun p => by change step < _; linarith

lemma near : ArtNear q.l (patch q.n q.r3 q.r4) (lc 0) nCost :=
  patch_near h.showing.left h.showing.valid h.hem.outer

end Negative

omit [Clock] [Drum] [Green] [Scale] in
lemma Roll.include_slot [VaultOK] :
    Ev (∀ s t, q.small.Slot s t → q.big.Slot s t) :=
  step_pos.mono fun p _ _ e => ⟨(sub_le_self _ zero_le_one).trans e.1,
    e.2.1,e.2.2.1.trans (le_add_of_nonneg_right (by norm_num)),
    e.2.2.2.trans (by change step ≤ 2*step; linarith)⟩

open Roll

/-! ## Pulling back the narrow symbol -/

namespace Roll

/-- Net fade multiplier at a frequency. -/
def gauze : Hy (Roll → V 3 → ℝ) :=
  fun q k => shutter k * strip hh q.big.top k

/-- Phase-modulated amplitude without the fade. -/
def fill : Hy (Roll → Bool → ℝ → Args → Mtx) :=
  fun q imp K z => cis (beat K q.c refC z) • tune q.c imp q.depth K z

omit [Clock] [Drum] [Green] in
lemma gauze_mem [UIdx] (q : Roll) (k : V 3) : q.gauze k ∈ Fade :=
  fade_mul (iris_mem ..) (strip_mem ..)

omit [Green] in
lemma scale [UIdx] (q : Roll) (imp : Bool) {K : ℝ} (p : 0 < K) (z : Args) :
    aScale K q.narrow.a imp z = q.gauze (K • z.2.2.2) • q.fill imp K z := by
  obtain ⟨s,t,x,k⟩ := z
  simp only [aScale,onScale,narrow]
  have e : (if imp then K else 1) • q.wide.a imp s t x (K • k) =
      strip hh q.big.top (K • k) • tune q.c imp q.depth K (s,t,x,k) :=
    chart_scale p (s,t,x,k)
  have g : q.wide.S = tone q.c := by rw [wide,chart]
  rw [g,tone_smul p,tone_smul p,← mul_sub,
    smul_comm,smul_comm _ (cis _),e,smul_comm (cis _),smul_smul]
  rfl

end Roll

attribute [irreducible] Roll.wide Roll.gauze Roll.fill

structure Closeup (q : Hy Roll) (K e s t : Hy ℝ) (x k : Hy (V 3)) : Prop where
  neg : Negative q
  band : Studio.Range q.small K e
  slot : Ev (q.small.Slot s t)
  ask : Asking s t x k

omit [Attic] [Clock] [Drum] [Green] [Scale] in
lemma two_rate : Rate 2 :=
  ⟨.const _, .of_forall (by intro; norm_num)⟩

namespace Closeup
variable (p : Closeup q K e s t x k)
include p

lemma look : Look s t x k := Shop.look p.ask
section
variable [VaultOK]
lemma big : Ev (q.big.Slot s t) := filter_all _ => (¡Roll.include_slot) s t ¡p.slot
lemma near : Near s t := p.neg.shoot.venue.slot p.big
lemma f : Feature q.c q.depth s := p.neg.shoot.slot p.big
lemma d : NearTime q.l s := p.neg.valid.near_start p.slot
end
lemma hi : Ev (e ≤ 1.6) := p.band.hi
lemma high : K ≲[sub] hh ^ (-(1.6:ℝ)) := p.band.upper p.neg.ok
lemma top : Ev (0.9*e ≤ 2) :=
  p.hi.mono fun g => (mul_le_mul_of_nonneg_left g (by norm_num)).trans (by norm_num)
lemma rate : Rate (0.9*e) :=
  ⟨p.band.std.map _,p.band.epos.mono fun h => mul_pos (by norm_num) h⟩

section
variable [Fact Scale.Ok]

lemma pitch : Pitch K e := Shop.pitch p.band

/-- No frequency fading in the central band. -/
lemma full (lo : Ev (bottom < e)) (hi : Ev (e < 1.6)) :
    Ev (aScale K q.narrow.a imp =ᶠ[𝓝 (s,t,x,k)] q.fill imp K) := by
  have w : Ev (∀ᶠ z : Args in 𝓝 (s,t,x,k), q.gauze (K • z.2.2.2) = 1) := by
    apply Glint.eventually
    intro z g
    have r := range_test p.band ((p.look.move g).band)
    have i := iris_one r.freq (.const _) hi
    have j := strip_one r.freq p.neg.shoot.venue.valid.std_top lo
      (filter_all _ => (¡hi).trans ¡p.neg.tops)
    exact filter_all _ => by rw [gauze,shutter,¡i,¡j,one_mul]
  filter_upwards [w,p.band.pos] with _ w g
  exact w.mono fun _ h => by rw [Roll.scale _ _ g,h,one_smul]

variable [VaultOK] [ClockOK] [DrumOK] [CbLow] [ActualLease]

section
omit [Fact Scale.Ok]
omit [DrumOK] [CbLow] [ActualLease] in
lemma alive : Alive s := p.d.alive p.neg.showing.left
lemma shell : Shell refC s := p.neg.venue.shell p.d
lemma dye : Dye (q.c - refC) s nCost :=
  dye_patch p.alive p.neg.showing.valid p.neg.hem.outer
end

variable {c : Tint} {m : Hy ℕ}

/-- Phase beat is small even with carrier amplification. -/
lemma beat_hue (coat : Coat c @m) :
    Hue c m 2 (beat K q.c refC) (s,t,x,k) := by
  have base (y : Hy Args) (g : Glint (s,t,x,k) y) :
      Hue ivory penOrd 2 (beat K q.c refC) y ∧
      Hue gilt sky (0-1.6) (beat K q.c refC) y := by
    have d := (p.look.move g)
    have a := g.fst.soon.alive p.alive
    have u : Shell refC y.1 := shell_base a
    have v : Shell q.c y.1 := shell_patch a p.neg.showing.valid p.neg.hem.outer
    have i : Dye (q.c - refC) y.1 nCost := dye_patch a p.neg.showing.valid p.neg.hem.outer
    exact ⟨(d.beat_cost gate u.dew n_rate i p.high).mono (by upar),
      ((v.phase d).gold.sub (u.phase d).gold).amplify p.high⟩
  cases coat with
  | paper => exact (base _ .refl).1
  | gloss =>
    have tiny := scaleOk.strict_rpow gilt_std (.of_forall (by intro; norm_num [gilt,penFee,b0]))
    have g (y : Hy Args) (h : Mic gilt.p (s,t,x,k) y) : Glint (s,t,x,k) y := by
      unfold Glint; ugrow [h.2,tiny]
    exact ⟨fun s _ => (typed_sharpen (.const _) (.const _) gilt.nonneg
      (fun y h => (base y (g y h)).2.typed) (fun y h => (base y (g y h)).1.val)).jet s,
      (base _ .refl).2.gloss⟩

lemma fill_hue (coat : Coat c m) :
    Hue c m 0 (q.fill imp K) (s,t,x,k) := by
  unfold Roll.fill
  exact ((p.beat_hue coat).cis_small two_rate).csmul'
    (p.f.scale_tune p.near p.pitch p.look.band coat)

lemma amp (coat : Coat c m) :
    Hue c m 0 (aScale K q.narrow.a imp) (s,t,x,k) := by
  have g : Hue c m 0 (fun v => q.gauze (K • v)) k := by
    unfold Roll.gauze
    exact (iris_cost p.look.band).smul' (strip_cost p.look.band)
  exact ((g.pull Edge.id.snd.snd.snd).smul' (p.fill_hue coat)).eq
    (p.band.pos.mono fun r => Roll.scale q imp r)

lemma fill_cost :
    Hue ivory penOrd (0.9*e) (fun z => q.fill imp K z - lead (lc 0) imp z) (s,t,x,k) := by
  have w := p.look
  have a := (((p.beat_hue .paper).cis_cost two_rate).csmul
    (p.f.scale_tune (imp := imp) p.near p.pitch w.band .paper)).mono
      (p.top.mono fun i => i.trans (add_zero _).ge)
  have b := (p.f.tail (x := x) (imp := imp) p.near p.pitch w.band .paper).mono
    (p.pitch.epos.mono fun i => mul_le_mul_of_nonneg_right (by norm_num : (0.9:ℝ) ≤ 0.99) i.le)
  have v : Ev (0.9*e ≤ nCost) :=
    p.top.and (show Ev (2 ≤ nCost) by upar) |>.mono fun i => i.1.trans i.2
  have f := ((w.heads (imp := imp)).difference gate p.shell.dew n_rate p.dye).mono v
  refine ((a.add b).add f).congr ?_
  filter_upwards [p.shell.plain.room.lead_eq (x := x) (f := lc 0) (imp := imp) w.d w.ne] with _ g
  filter_upwards [g] with z g
  rw [g, Roll.fill,sub_smul,one_smul,sub_add_sub_cancel,sub_add_sub_cancel]
  rfl

lemma tinted : Tinted (lc 0) q.narrow K e s t x k imp where
  value := by
    refine ⟨q.gauze (K • k), .of_forall (gauze_mem ..), .trans (.of_le
      (.of_forall (norm_nonneg _)) ?_) (p.fill_cost (imp := imp)).val⟩
    filter_upwards [p.band.pos] with _ g
    rw [Roll.scale _ _ g, ← smul_sub,norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (fade_abs (gauze_mem ..))
  center b :=
    (p.fill_cost.jet pen_std).congr ((p.full (b.mono fun g =>
      lt_of_lt_of_le (by norm_num [bottom,Param.b]) g.1)
      (b.mono fun g => g.2.trans_lt (by norm_num))).mono fun u =>
        u.sub (EventuallyEq.refl ..))

lemma render : Render q.narrow K e s t x k imp where
  smooth := (p.amp .gloss).gloss trivial
  jet := (p.amp .paper).jet pen_std
  typed := (p.amp .gloss).typed
  tinted := p.tinted
  lim hk := by
    obtain ⟨r,f,e⟩ := (p.tinted (imp := imp)).value
    have h := p.shell.plain.room
    exact lim_approx (lim_smul (lim_fade f)
      ((h.head_low p.look.d hk).congr (h.lead_eq p.look.d p.look.ne)).val)
      p.rate.std p.rate.pos e
end
end Closeup

lemma Negative.engine [VaultOK] [ClockOK] [DrumOK] [CbLow] [ActualLease]
    (h : Negative q) : Engine q.small g₀ q.narrow := by
  let := Fact.mk h.ok
  unfold g₀ metric
  refine h.venue.engine (F := q.narrow) (.of_forall rfl) h.filtered ?_ ?_
  · intro i s t x k ne
    have w : Ev (iris hh q.small.top k ≠ 0 ∧ q.wide.a i s t x k ≠ 0) := by
      filter_upwards [ne] with _ g
      simp only [narrow,shutter,ne_eq,smul_eq_zero,not_or] at g
      exact ⟨g.1,g.2.2⟩
    obtain ⟨e,r⟩ := h.engine_wide.band w.right
    exact ⟨e,r.freq,r.pos,r.lo,
      (r.freq.bound_iff scaleOk h.valid.std_top
        (h.valid.one_le.mono (zero_le_one.trans ·))).mp
          (by simpa only [norm_norm] using iris_supp w.left)⟩
  · intro K e s t x k u i
    have p := Closeup.mk h u.rng u.slot (Studio.Test.asking (l := q.l) (r := q.r) u)
    exact ⟨p.amp .gloss,p.render.lim u.norm⟩
end

attribute [irreducible] Roll.narrow

end

/-! ## Match at wire scale -/

lemma trail_rate : Ev (2*nCost ≤ 0.99*1*(penDepth+1 : ℝ)) := by upar

attribute [local instance] makeGraphite
open Stab

variable [Bench] [Stock] [Scope] [Cal.Device] [Cal.DeviceOK] [Annual] [Cal.Program] [Built]
  [AnnualOK] [Drum] [Attic] [DrumOK] [CbLow] [DrumClean] [VaultOK] [ActualLease] [CleanLease]
  [DrumForecast] [Green]

theorem makeMatch : CartoonMatchAPI where
  match_wire _ {_ _} h {n l r F} d a {w u v} pos g _ _ uv {s t x k} left right slot ask imp := by
    let := Fact.mk h.alive.ok
    obtain ⟨r3,r4,P,j,f,eq⟩ := a
    let q : Hy Roll := ⟨n,l,r,0.129,0.130,r3,r4,P,j⟩
    change Eq (α := Hy Sym) @F q.narrow at eq
    subst F
    change Negative q at f
    change Jet _ _ _ (aScale w⁻¹ q.narrow.a imp - _) _
    have b : Studio.Range q.small w⁻¹ 1 := by
      refine ⟨Freq.of_norm scaleOk (.const _) (.of_forall zero_le_one) ?_,
        pos.mono inv_pos.mpr, .of_forall (by intro; norm_num [Param.b]),
        .of_forall (by intro; change 1 ≤ (1.6:ℝ); norm_num)⟩
      simp only [Real.norm_eq_abs, Real.rpow_neg_one]
      ugrow [g,pos]
    have p := Closeup.mk f b slot ask
    have u := p.f.interval (x := x) (imp := imp) p.near p.pitch p.look.band .paper depth_std
    have song := Wired.match_estimate ⟨pos,g,uv,left,right⟩ h (d.trans p.d)
      f.showing.valid f.hem p.look (u.mono trail_rate)
    refine song.congr ((p.full (imp := imp) (.of_forall (by intro; norm_num [bottom,Param.b]))
      (.of_forall (by intro; norm_num))).mono fun g => ?_)
    exact g.mono fun z gz => by rw [Pi.sub_apply,gz,Roll.fill]; rfl

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Ch.Shop.makeMatch

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Shop
