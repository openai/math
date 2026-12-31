module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Inner.SolverPair
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyc.ThirdRibbonCycBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyc.ThirdRibbonCycSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymFamily
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra

/-!
# Phase boxes

Circle symbol calculus in generality with parameter space P and base Y.
A phase box chooses a symbol test point and costs on P × Y × ℝ;
we test uniformly in the last coordinate (the angle). Space-only and
circle versions of estimates, algebra around that vertical line, and
gains on oscillations via angular primitives, for use in Fusion.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Inner

set_option autoImplicit false
set_option synthInstance.maxSize 512
open scoped Accelerate

@[expose] public noncomputable section

open ER Filter Topology

variable {P ι Y κ E : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Axes Y κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Phase (P ι Y κ : Type) where
  g : Gauge
  p : ℋ P
  x : ℋ Y
  w : ℋ (ι → ℝ)
  c : ℋ (κ → ℝ)
  ang : ℋ ℝ

namespace Phase
open scoped Est

variable (A : Phase P ι Y κ)
  {f g' : ℋ (P → Y × ℝ → E)} {a b : ℋ ℝ} {u : ℋ (P → Y → E)}

abbrev cost : ℋ (κ ⊕ Unit → ℝ) := Sum.elim A.c (fun _ => A.ang)

abbrev box : Box (P × Y) (ι ⊕ κ) :=
  ⟨A.g, (A.p, A.x), Sum.elim A.w A.c, Mask.simple.left⟩

abbrev atAngle (t : ℋ ℝ) : Box (P × Y × ℝ) (ι ⊕ κ ⊕ Unit) :=
  ⟨A.g, (A.p, A.x, t), Sum.elim A.w A.cost, Mask.simple.left⟩

/-- Space symbol. -/
@[est_unfold] abbrev Base (u : ℋ (P → Y → E)) (a : ℋ ℝ) :=
  A.box.J (fun z => u z.1 z.2) a

/-- Circle symbol. Doesn't include periodicity. -/
def J (f : ℋ (P → Y × ℝ → E)) (a : ℋ ℝ) : Prop :=
  ∀ t : ℋ ℝ, (A.atAngle t).J (fun z => f z.1 z.2) a

/-! ### Reassociation -/

-- Use ((p,x),angle) when applying operations such as mean. The mask
-- is still only on the P variables. Proof: pull estimates along the
-- reassociation (axis reindexing, directly in both directions).

lemma sym_assoc {Z ρ : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Axes Z ρ]
    {G : Gauge} {F : ℋ (P × Y × Z → E)} {p : ℋ P} {x : ℋ Y} {z : ℋ Z} {k : ℕ∞}
    {w : ℋ (ι → ℝ)} {c : ℋ (κ → ℝ)} {d : ℋ (ρ → ℝ)} {m : Mask ι} :
    G.Sym k F (p, x, z) (Sum.elim w (Sum.elim c d)) a m.left ↔
      G.Sym k (fun u => F (u.1.1, u.1.2, u.2)) ((p, x), z) (Sum.elim (Sum.elim w c) d) a
        m.left.left := by
  let L := ContinuousLinearEquiv.prodAssoc ℝ P Y Z
  constructor
  · intro h
    refine Gauge.Sym.pullAxes (A := L) h (some ∘ Equiv.sumAssoc ..) ?_ ?_ ?_
    · exact Ev.all (AxisMap.of_linear L.toContinuousLinearMap
        (by rintro ((_ | _) | _) <;> rfl))
    · rintro ((_ | _) | _) _ hj <;> cases hj <;> exact .refl
    · intro v hv _
      simp only [Mask.left, Mask.mem_via, List.filterMap_filterMap] at hv ⊢
      refine (List.filterMap_congr (l := v) ?_).symm ▸ hv
      rintro i _; rcases i with ((_ | _) | _) <;> rfl
  · intro h
    refine Gauge.Sym.pullAxes (A := L.symm) (x := (p, x, z)) (g := fun u => F (u.1.1, u.1.2, u.2))
      h (some ∘ (Equiv.sumAssoc ..).symm) ?_ ?_ ?_
    · exact Ev.all (AxisMap.of_linear L.symm.toContinuousLinearMap
        (by rintro (_ | (_ | _)) <;> rfl))
    · rintro (_ | (_ | _)) _ hj <;> cases hj <;> exact .refl
    · intro v hv _
      simp only [Mask.left, Mask.mem_via, List.filterMap_filterMap] at hv ⊢
      refine (List.filterMap_congr (l := v) ?_).symm ▸ hv
      rintro i _; rcases i with (_ | (_ | _)) <;> rfl

variable {A}

lemma j_iff : A.J f a ↔ ∀ t : ℋ ℝ,
    (A.box.extra t A.ang).J (fun z => f z.1.1 (z.1.2, z.2)) a :=
  forall_congr' fun _ => sym_assoc

/-! ### Vertical germs -/

def vertical (A : Phase P ι Y κ) : ℋ (Filter (P × Y × ℝ)) :=
  ⨆ t, 𝓝 (A.p, A.x, t)

/-- Holds near the vertical line. -/
abbrev Around (A : Phase P ι Y κ) (q : ℋ (P × Y × ℝ → Prop)) : Prop :=
  Ev (∀ᶠ z in A.vertical, q z)

/-- Holds around the base point. -/
abbrev Here (A : Phase P ι Y κ) (q : ℋ (P × Y → Prop)) : Prop :=
  Ev (∀ᶠ z in 𝓝 (A.p, A.x), q z)

variable {q : ℋ (P × Y × ℝ → Prop)}

local notation "turn" => 2 * Real.pi

section
omit [NormedSpace ℝ P] [Axes P ι] [NormedSpace ℝ Y] [Axes Y κ]

lemma around_iff :
    A.Around q ↔ ∀ t : ℋ ℝ, Ev (∀ᶠ z in 𝓝 (A.p, A.x, t), q z) := by
  simp only [Around, vertical, eventually_iSup, Ev.forall_iff]

lemma Around.spec (h : A.Around q) (t : ℋ ℝ) :
    Ev (∀ᶠ z in 𝓝 (A.p, A.x, t), q z) :=
  around_iff.mp h t

lemma Here.lift {p : ℋ (P × Y → Prop)} (h : A.Here p) :
    A.Around fun z => p (z.1, z.2.1) := by
  refine around_iff.mpr fun _ => ?_
  evt [h]
  exact (continuous_fst.prodMk continuous_snd.fst).continuousAt.eventually h

lemma Around.band (h : A.Around q) :
    A.Here fun z => ∀ t ∈ Set.uIcc 0 turn, q (z.1, z.2, t) := by
  evt [h]
  apply isCompact_uIcc.eventually_forall_of_forall_eventually
  intro t _
  exact (continuous_fst.fst.prodMk
    (continuous_fst.snd.prodMk continuous_snd)).continuousAt.eventually
      (eventually_iSup.mp h t)

end

/-! ### Algebra -/

namespace J

lemma mono (h : A.J f a) (hle : A.g.Dom a b) : A.J f b :=
  fun t => (h t).thin hle

lemma congr (h : A.J f a) (he : A.Around fun z => g' z.1 z.2 = f z.1 z.2) : A.J g' a :=
  fun t => (h t).congr (he.spec t)

lemma equal (h : A.J f a) (he : Ev (∀ v z, g' v z = f v z)) : A.J g' a := by
  refine h.congr ?_
  evt [he]
  exact .of_forall fun _ => he _ _

lemma add (hf : A.J f a) (hg : A.J g' a) :
    A.J (fun v z => f v z + g' v z) a :=
  fun t => (hf t).add (hg t)

lemma sub (hf : A.J f a) (hg : A.J g' a) :
    A.J (fun v z => f v z - g' v z) a :=
  fun t => (hf t).sub (hg t)

lemma zero : A.J (fun _ _ => 0 : ℋ (P → Y × ℝ → E)) a :=
  fun _ => Gauge.Sym.zero

lemma clm {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (hf : A.J f a)
    (L : E →L[ℝ] F) : A.J (fun v z => L (f v z)) a :=
  fun t => (hf t).clm L

lemma smul {r : ℋ (P → Y × ℝ → ℝ)} (hr : A.J r a) (h : A.J f b) :
    A.J (fun v z => r v z • f v z) (a*b) :=
  fun t => (hr t).smul (h t)

lemma scale (h : A.J f b) (a : ℋ ℝ) : A.J (fun v z => a • f v z) (a*b) :=
  smul (fun _ => Gauge.Sym.const .refl) h

lemma eval {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : ℋ (P → Y × ℝ → E →L[ℝ] F)} (hr : A.J r a) (h : A.J f b) :
    A.J (fun v z => r v z (f v z)) (a*b) :=
  fun t => (hr t).eval (h t)

variable {ρ : Type} [Fintype ρ] {w : ℋ (P → Y × ℝ → ρ → E)}

lemma arr (h : ∀ i, A.J (fun v z => w v z i) a) : A.J w a :=
  fun t => .arr (fun i => h i t)

lemma slot (h : A.J w a) (i) : A.J (fun v z => w v z i) a :=
  h.clm (.proj i)

lemma total (h : ∀ i, A.J (fun v z => w v z i) a) :
    A.J (fun v z => ∑ i, w v z i) a :=
  fun t => .total _ fun i _ => h i t

lemma slice (h : A.J f a) (t : ℋ ℝ) :
    A.Base (fun v y => f v (y, t)) a := by
  simpa only [pds_nil, List.length_nil, pow_zero, mul_one] using
    Box.J.slice (u := fun (z : P × Y) t => f z.1 (z.2, t)) (j_iff.mp h t) []

end J

lemma Base.lift (h : A.Base u a) : A.J (fun v z => u v z.1) a :=
  j_iff.mpr fun t => h.extra t A.ang

/-! ### Regularity -/

lemma Base.cat (h : A.Base u a) (n : ℕ) :
    A.Here fun z => CAt n (u z.1) z.2 :=
  fiberCat h.uc n

lemma J.cat (h : A.J f a) (n : ℕ) :
    A.Around fun z => CAt n (f z.1) z.2 :=
  around_iff.mpr fun t => fiberCat (h t).uc n

lemma J.line (h : A.J f a) (hp : Ev (∀ v, Cyc.Per (f v))) (n : ℕ) :
    A.Here fun z => ∀ t, CAt n (f z.1) (z.2, t) := by
  evt [(h.cat n).band, hp] with hc hp
  filter_upwards [hc] with z hc t
  obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ioc Real.two_pi_pos t 0
  rw [zero_add] at hk
  refine ((hc _ (Set.Icc_subset_uIcc ⟨hk.1.le, hk.2⟩)).chain
    (f := fun w : Y × ℝ => (w.1, w.2+k • turn)) (by unfold CAt; fun_prop)).congr ?_
  exact .of_forall fun w => (((hp z.1).at_x w.1).zsmul k w.2).symm

omit [Axes Y κ] in
lemma continuous_line {f : Y × ℝ → E} {y : Y} {k : ℕ∞}
    (h : ∀ t, CAt k f (y, t)) :
    Continuous (fun t => f (y, t)) :=
  continuous_iff_continuousAt.mpr fun t =>
    (h t).continuousAt.comp (continuous_const.prodMk continuous_id).continuousAt

lemma J.cont (h : A.J f a) (hp : Ev (∀ v, Cyc.Per (f v))) :
    A.Here fun z => Continuous (fun t => f z.1 (z.2, t)) := by
  evt [h.line hp 0] with h
  exact h.mono fun _ => continuous_line

lemma Base.partialY (h : A.Base u a) (i : κ) :
    A.Base (fun v => pd i (u v)) (a * A.c i) :=
  h.pd_fiber i le_top

lemma J.derive (h : A.J f a) (i : κ ⊕ Unit) :
    A.J (fun v => pd i (f v)) (a * A.cost i) :=
  fun t => (h t).pd_fiber i le_top

abbrev spin (f : Y × ℝ → E) : Y × ℝ → E :=
  pd (.inr ()) f

lemma J.spin (h : A.J f a) :
    A.J (fun v => Phase.spin (f v)) (a * A.ang) :=
  h.derive (.inr ())

lemma spin_deriv {f : Y × ℝ → E} {y : Y} {t : ℝ} (h : CAt 1 f (y, t)) :
    HasDerivAt (fun s => f (y, s)) (spin f (y, t)) t := by
  exact h.diff1.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t y).prodMk (hasDerivAt_id' t))

/-! ### Gains on oscillations -/

lemma J.integrable (h : A.J f a) :
    A.Here fun z => IntervalIntegrable (fun t => f z.1 (z.2, t)) MeasureTheory.volume 0 turn := by
  evt [(h.cat 0).band] with h
  filter_upwards [h] with z hz
  apply ContinuousOn.intervalIntegrable
  exact fun t ht => ((hz t ht).continuousAt.comp
    (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt

variable [Finite ι] [Finite κ] [CompleteSpace E]

lemma J.mean (h : A.J f a) : A.Base (fun v => Cyc.mean (f v)) a :=
  Cyc.sym_mean (j_iff.mp h)

lemma J.osc (h : A.J f a) : A.J (fun v => Cyc.osc (f v)) a :=
  j_iff.mpr (Cyc.sym_osc (j_iff.mp h))

lemma J.prim (h : A.J f a) : A.J (fun v => Cyc.prim (f v)) a :=
  j_iff.mpr (Cyc.sym_prim (j_iff.mp h))

/-- Poincaré with arbitrary gain on the derivative. -/
lemma J.osc_of_spin (h : A.J f a) (hp : Ev (∀ v, Cyc.Per (f v)))
    (hb : A.J (fun v => Phase.spin (f v)) b) :
    A.J (fun v => Cyc.osc (f v)) b := by
  apply hb.prim.congr
  evt [(h.line hp 1).lift, hp] with hl hp
  filter_upwards [hl] with z hz
  exact (Cyc.prim_of_deriv (fun t => spin_deriv (hz t)) (hp _ _)
    (continuous_line fun t => (hz t).pd _ (show (0:ℕ∞)+1 ≤ 1 by decide)) _).symm

lemma J.osc_gain (h : A.J f a) (hp : Ev (∀ v, Cyc.Per (f v))) :
    A.J (fun v => Cyc.osc (f v)) (a * A.ang) :=
  h.osc_of_spin hp h.spin

lemma J.spin_osc_prim (h : A.J f a) (hp : Ev (∀ v, Cyc.Per (f v))) :
    A.Around fun z =>
      Phase.spin (Cyc.osc (Cyc.prim (f z.1))) z.2 = Cyc.osc (f z.1) z.2 := by
  evt [(h.cont hp).lift, hp, h.prim.osc.cat 1] with hc hp hr
  filter_upwards [hc, hr] with z hc hr
  exact (spin_deriv hr).unique ((Cyc.prim_deriv hc (hp _ _) z.2.2).sub_const
    (Cyc.mean (Cyc.prim (f z.1)) z.2.1))

/-- Discard a constant-in-angle part before taking the oscillation. -/
lemma J.osc_of (hg : A.J g' a) (u : ℋ (P → Y → E))
    (h : A.Around fun z => f z.1 z.2 = u z.1 z.2.1 + g' z.1 z.2) :
    A.J (fun v => Cyc.osc (f v)) a := by
  apply hg.osc.congr
  evt [hg.integrable.lift, h.band.lift, h] with hi hb h
  filter_upwards [hi, hb, h] with z hi hb h
  unfold Cyc.osc Cyc.mean
  rw [h, intervalIntegral.integral_congr hb,
    intervalIntegral.integral_add intervalIntegrable_const hi,
    intervalIntegral.integral_const, sub_zero, smul_add, inv_smul_smul₀ (by positivity)]
  abel

/-- Mean error relative to an explicit model. -/
lemma J.mean_sub (hf : A.J f a) (h : A.J (fun v z => f v z - g' v z) b) :
    A.Base (fun v y => Cyc.mean (f v) y - Cyc.mean (g' v) y) b := by
  apply h.mean.congr
  evt [hf.integrable, h.integrable] with hf h
  filter_upwards [hf, h] with z hf h
  rw [sub_eq_iff_eq_add', ← sub_eq_iff_eq_add, ← Cyc.mean_sub_int hf h]
  exact Cyc.mean_congr fun _ => sub_sub_cancel _ _

lemma J.osc_pow (h : A.J f a) (hp : Ev (∀ v, Cyc.Per (f v))) (j : ℕ) :
    A.J (fun v => Cyc.osc (f v)) (a * A.ang ^ j) := by
  induction j with
  | zero => simpa only [pow_zero, mul_one] using h.osc
  | succ j ih =>
    have g := ih.osc_gain (by evt [hp]; exact fun v => (hp v).osc)
    simpa only [Cyc.osc_osc, pow_succ, ← mul_assoc] using g

end Phase

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Inner
