module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Miss.Defs
public import OAI.MathematicalPhysics.NewtonianGravity.VolumeDefs
public import OAI.MathematicalPhysics.NewtonianGravity.FastVolume
public import OAI.MathematicalPhysics.NewtonianGravity.Symp.Density
public import OAI.MathematicalPhysics.NewtonianGravity.Mass.NBodyDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Level
import OAI.MathematicalPhysics.NewtonianGravity.Geometry
import OAI.MathematicalPhysics.NewtonianGravity.Carries
import OAI.MathematicalPhysics.NewtonianGravity.Jacobian
import OAI.MathematicalPhysics.NewtonianGravity.Mass.NBody
import OAI.MathematicalPhysics.NewtonianGravity.LevelBasic
import OAI.MathematicalPhysics.NewtonianGravity.Mass.Dynamics
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiff
import OAI.MathematicalPhysics.NewtonianGravity.ChartMap
import OAI.MathematicalPhysics.NewtonianGravity.Mass.Symmetry
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.FlowBasic

/-!
# Transferring lower volume estimates by sweeping a cut

Paper I §§Q.3, ZD.4–5. A version of the central tube estimate (see
`centralSweep` below).

We turn the local volume computation (`PiecewiseCarries`) into the global
`CentralSweep` estimate assuming that

* the cut map is injective;
* any positive times between cuts within the sweep duration are comparable;
* the target measure gives collision ends zero volume.

Indeed the first two facts bound sweep multiplicity. We work throughout
with outer measures; no hypotheses on the event being measured.

Then we prove the local volume result. We use section coordinates
at fixed energy. The calculation is directly from the section form
density and virial nondegeneracy at sweep points; no need even to
realize the cut as a level set. This is why we go directly via
piecewise measure preservation rather than via the general sweep
formula on a level-set section.
-/

noncomputable section
open ContinuousLinearMap renaming map_zero → clm_zero, map_add → clm_add,
  map_neg → clm_neg, map_smul → clm_smul
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.FastBox OAI.MathematicalPhysics.NewtonianGravity.FastVolume
set_option maxSynthPendingDepth 3

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Miss
open Set MeasureTheory
open scoped ENNReal

/-! ## Global estimate from returns and piecewise measure preservation -/

/-- Fubini lower bound, without even needing density measurability. -/
lemma vertical {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {ρ : β → ℝ≥0∞} {s : Set (α × β)} {t : Set β} {b : ℝ≥0∞}
    (h : ∀ y ∈ t, b ≤ μ {x | (x, y) ∈ s}) :
    b * ν.withDensity ρ t ≤ (μ.prod ν).withDensity (ρ ∘ Prod.snd) s := by
  obtain ⟨u, sub, hu, he⟩ := exists_measurable_superset
    ((μ.prod ν).withDensity (ρ ∘ Prod.snd)) s
  let slice (y : β) := {x | (x, y) ∈ u}
  let p := {y | b ≤ μ (slice y)}
  have hp : MeasurableSet p :=
    measurableSet_le measurable_const (measurable_measure_prodMk_right hu)
  have tp : t ⊆ p := fun y hy =>
    (h y hy).trans (measure_mono (fun _ hx => sub hx))
  obtain ⟨f, hf, hle, heq⟩ := exists_measurable_le_lintegral_eq (ν.restrict p) ρ
  apply le_trans (mul_le_mul_right (measure_mono tp) b)
  rw [← he, withDensity_apply _ hp, withDensity_apply _ hu, heq]
  apply le_trans _ (lintegral_mono (f := f ∘ Prod.snd) (fun z => hle z.2))
  rw [← lintegral_const_mul _ hf, ← lintegral_indicator hp,
    ← lintegral_indicator hu, lintegral_prod_symm _
      ((hf.comp measurable_snd).indicator hu).aemeasurable]
  apply lintegral_mono
  intro y
  by_cases hy : y ∈ p
  · rw [indicator_of_mem hy]
    have hs : MeasurableSet (slice y) := hu.preimage (measurable_id.prodMk measurable_const)
    change b * f y ≤ ∫⁻ x, (slice y).indicator (fun _ => f y) x ∂μ
    rw [lintegral_indicator_const hs, mul_comm]
    exact mul_le_mul_right hy _
  · rw [indicator_of_notMem hy]
    exact zero_le

lemma encard_packed {α : Type} {s : Set α} {A : ℝ} (hA : 0 ≤ A) (f : α → ℝ)
    (h : ∀ x ∈ s, ∀ y ∈ s, f x ≤ f y → x ≠ y → f y - f x ∈ Icc 1 A) :
    s.encard ≤ (⌊A⌋₊ + 1 : ℕ) := by
  let a := sInf (f '' s)
  have mem (x) (hx : x ∈ s) : f x - a ∈ Icc 0 A := by
    have low : f x - A ∈ lowerBounds (f '' s) := by
      rintro _ ⟨y, hy, rfl⟩
      rcases lt_or_ge (f y) (f x) with lt | ge
      · exact sub_le_comm.mp (h y hy x hx lt.le (ne_of_apply_ne f lt.ne)).2
      · exact (sub_le_self _ hA).trans ge
    have hfx := mem_image_of_mem f hx
    exact ⟨sub_nonneg.mpr (csInf_le ⟨_, low⟩ hfx),
      sub_le_comm.mp (le_csInf ⟨_, hfx⟩ (fun _ hy => low hy))⟩
  let cell x := ⌊f x - a⌋₊
  let cells := Finset.range (⌊A⌋₊ + 1)
  have maps : MapsTo cell s cells := fun x hx =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (mem x hx).2))
  have separate {x y} (hx : x ∈ s) (hy : y ∈ s) (eq : cell x = cell y)
      (le : f x ≤ f y) : x = y := by
    by_contra ne
    have lt := Nat.lt_floor_add_one (f y - a)
    unfold cell at eq
    rw [← eq] at lt
    exact (not_lt_of_ge (h x hx y hy le ne).1) (by
      rw [← sub_sub_sub_cancel_right (f y) (f x) a]
      exact sub_lt_iff_lt_add'.mpr
        (lt.trans_le (add_le_add (Nat.floor_le (mem x hx).1) le_rfl)))
  have inj : InjOn cell s := fun x hx y hy eq =>
    (le_total _ _).elim (separate hx hy eq) (fun le => (separate hy hx eq.symm le).symm)
  simpa only [encard_coe_eq_coe_finsetCard, cells, Finset.card_range] using
    encard_le_encard_of_injOn maps inj

variable {ι : Type} [Fintype ι] {d : ℕ} {m : Mass ι}
variable {α : Type} {cuts : Set α} {π : α → Phase ι d} {δ A : ℝ}

lemma multiplicity {H : ℝ} (hδ : 0 < δ) (hA : 0 ≤ A)
    (times : ∀ a ∈ cuts, ∀ t ∈ Icc 0 H, t ∈ (m.vf d).times (π a))
    (inj : InjOn π cuts)
    (returns : ∀ a ∈ cuts, ∀ b ∈ cuts, ∀ t ∈ Ioc 0 H,
      (m.vf d).flow t (π a) = π b → t / δ ∈ Icc 1 A)
    (y : Phase ι d) :
    {p ∈ Icc 0 H ×ˢ cuts | (m.vf d).flow p.1 (π p.2) = y}.encard ≤ (⌊A⌋₊ + 1 : ℕ) := by
  let F := m.vf d
  apply encard_packed hA (fun p => p.1 / δ)
  rintro ⟨s, b⟩ ⟨⟨hs, hb⟩, hb'⟩ ⟨t, a⟩ ⟨⟨ht, ha⟩, ha'⟩ le ne
  have eq : F.flow t (π a) = F.flow s (π b) := ha'.trans hb'.symm
  have sa := times b hb s hs
  have ta := times a ha t ht
  have lt : s < t := lt_of_le_of_ne ((div_le_div_iff_of_pos_right hδ).mp le) (by
    rintro rfl
    have same := congrArg (F.flow (-s)) eq
    rw [F.flow_neg ta, F.flow_neg sa] at same
    exact ne (Prod.ext rfl (inj hb ha same.symm)))
  have mem : t - s ∈ Ioc 0 H :=
    ⟨sub_pos.mpr lt, (sub_le_self _ hs.1).trans ht.2⟩
  rw [← sub_div]
  apply returns a ha b hb (t - s) mem
  have add := F.flow_add ta
    (show -s + t ∈ _ from by
      rw [neg_add_eq_sub]; exact times _ ha _ ⟨mem.1.le, mem.2⟩)
  rw [neg_add_eq_sub, eq, F.flow_neg sa] at add
  exact add

variable [MeasurableSpace α] {μ : Measure α} [SFinite μ] {ρ : α → ℝ≥0∞}
  {ν : Measure (Phase ι d)}

/-- Sweep volume estimate from local measure preservation and bounded
returns. The measure on cut space is `μ.withDensity ρ`. -/
theorem sweep_from_local {C T D : ℝ} {n : ℕ}
    (hδ : 0 < δ) (hA : 0 ≤ A) (hC : A + 1 ≤ C)
    (sweep : ∀ a ∈ cuts, ∀ t ∈ Icc 0 (T / C),
      t ∈ (m.vf d).times (π a) ∧ (m.vf d).flow t (π a) ∈ launch m d n ∧
      D / C ≤ diameter ((m.vf d).flow t (π a)).1)
    (ae : ∀ᵐ z ∂ν, NoCollision m z)
    (inj : InjOn π cuts)
    (returns : ∀ a ∈ cuts, ∀ b ∈ cuts, ∀ t ∈ Ioc 0 (T / C),
      (m.vf d).flow t (π a) = π b → t / δ ∈ Icc 1 A)
    (localVolume : PiecewiseCarries ((volume.prod μ).withDensity (ρ ∘ Prod.snd)) ν
      (fun p => (m.vf d).flow p.1 (π p.2)) (Icc 0 (T / C) ×ˢ cuts)) :
    CentralSweep m n C T D (μ.withDensity ρ) cuts π ν := by
  refine ⟨fun _ => sweep _, ?_⟩
  intro S b E sub _ hb good
  let I := Icc 0 (T / C)
  let F (p : ℝ × α) := (m.vf d).flow p.1 (π p.2)
  -- Add the null set of collisions.
  let E' := E ∪ {z | ¬ NoCollision m z}
  let U := I ×ˢ cuts ∩ F ⁻¹' E'
  have upper : ν (F '' U) ≤ ν E := by
    have inc : F '' U ⊆ E' := by rintro _ ⟨p, hp, rfl⟩; exact hp.2
    apply ((measure_mono inc).trans (measure_union_le ..)).trans
    rw [ae_iff.mp ae, add_zero]
  have times a ha t ht := (sweep a ha t ht).1
  have length (a) (ha : a ∈ S) : ENNReal.ofReal b ≤ volume {t | (t, a) ∈ U} := by
    by_cases h : NoCollision m (π a)
    · exact (good a ha h).trans (measure_mono fun _ ht => ⟨⟨ht.1, sub ha⟩, .inl ht.2⟩)
    have le : ENNReal.ofReal b ≤ volume I := by
      rw [Real.volume_Icc, sub_zero]
      exact ENNReal.ofReal_le_ofReal hb
    exact le.trans (measure_mono fun t ht =>
      ⟨⟨ht, sub ha⟩, .inr (fun h' => h (fun s col =>
        h' s ((Mass.collision_flow (times _ (sub ha) _ ht)).mpr col)))⟩)
  -- Fubini below; multiplicity above.
  let N := ⌊A⌋₊ + 1
  have pos : 0 < C := lt_of_lt_of_le (add_pos_of_nonneg_of_pos hA zero_lt_one) hC
  have many : (N : ℝ≥0∞) ≤ ENNReal.ofReal C := by
    rw [← ENNReal.ofReal_natCast]
    apply ENNReal.ofReal_le_ofReal
    rw [Nat.cast_add, Nat.cast_one]
    exact (add_le_add (Nat.floor_le hA) le_rfl).trans hC
  apply (ENNReal.mul_le_mul_iff_right
    (ENNReal.ofReal_pos.mpr pos).ne' ENNReal.ofReal_ne_top).mp
  rw [← mul_assoc, ← ENNReal.ofReal_mul pos.le, mul_div_cancel₀ _ pos.ne']
  apply (vertical length).trans
  exact (localVolume.le_mul_measure_image_of_subset N
    (multiplicity hδ hA times inj returns) inter_subset_left).trans
      (mul_le_mul' many upper)

end OAI.MathematicalPhysics.NewtonianGravity.One.Miss

/-!
## Form density in sweep coordinates

Linear algebra lemma for section volume. Split coordinates into
`(center, energy, angular)` and `(time, section)`. The center is a symplectic
factor, while time pairs with energy. The remaining form density can be read
from the section, with angular varying.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Miss

open MeasureTheory Module Symp

set_option synthInstance.maxSize 1024

variable {C : Type} [FastBox C] [FastVolume C]
variable {G : Type} [FastBox G] [FastVolume G]

lemma density_factor (Ω : Bil (C × G)) (ω : Bil C) (σ : Bil G)
    (skew : IsSkew Ω)
    (left : ∀ x z, Ω (x, 0) z = ω x z.1)
    (right : ∀ x y, Ω (0, x) (0, y) = σ x y) :
    density Ω = density ω * density σ := by
  suffices Ω = prodForm ω σ by rw [this, density_prodForm]
  refine ContinuousLinearMap.ext (fun ⟨a, x⟩ => ContinuousLinearMap.ext ?_)
  rintro ⟨b, y⟩
  rw [prodForm_apply]
  vector [skew, left a (b, y), left b (0, x), right x y]

open ContinuousLinearMap

lemma density_shear (Ω : Bil ((ℝ × ℝ) × G)) (σ : Bil G) (skew : IsSkew Ω)
    (time : ∀ z, Ω ((1, 0), 0) z = z.1.2)
    (right : ∀ x y, Ω (0, x) (0, y) = σ x y) :
    density Ω = density σ := by
  let e : ((ℝ × ℝ) × G) := ((0, 1), 0)
  -- Shear time by the energy cross term.
  let f : G →L[ℝ] ℝ := (Ω e).comp (inr ..)
  let A : ((ℝ × ℝ) × G) →L[ℝ] ((ℝ × ℝ) × G) :=
    (ContinuousLinearMap.prod ((fst ..).comp (fst ..) + f.comp (snd ..))
      ((snd ..).comp (fst ..))).prod (snd ..)
  have act (t h x) : A ((t, h), x) = ((t + f x, h), x) := rfl
  have keep (p : ℝ × ℝ) : A (p, 0) = (p, 0) := by
    rcases p with ⟨t, h⟩
    rw [act, clm_zero, add_zero]
  have unit : jac A = 1 := by
    rw [jac_upper_triangular rfl A (.id ..) (.id ..)
      (fun p => congrArg Prod.fst (keep p)) (fun _ => rfl), jac_id, jac_id, mul_one]
  calc
    _ = density (pull Ω A) := by rw [density_pull rfl, unit, mul_one]
    _ = density (canon ℝ) * density σ := by
      refine density_factor _ _ _ (fun x y => skew (A x) (A y)) ?_ ?_
      · rintro ⟨t, h⟩ ⟨⟨s, k⟩, x⟩
        have shear : Ω ((0, 1), 0) (0, x) = f x := rfl
        rw [pull_apply, keep, act, canon_apply, Real.inner_apply, Real.inner_apply]
        vector [skew, shear, time ((0, 1), 0), time (0, x)]
      · intro x y
        rw [pull_apply, show (0 : ℝ × ℝ) = (0, 0) from rfl, act, act]
        vector [skew, time (0, x), time (0, y), right x y]
    _ = _ := by rw [density_canon, one_mul]

variable {J : Type} [FastBox J] [FastVolume J]
variable {U : Type} [FastBox U] [FastVolume U]

def shuffle : (C × (ℝ × ℝ) × J × U) →L[ℝ] ((C × ℝ × J) × ℝ × U) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => ((x.1, x.2.1.2, x.2.2.1), x.2.1.1, x.2.2.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

open Metric

lemma volume_prod {A B : Type} [MeasureSpace A] [MeasureSpace B]
    [SFinite (volume : Measure B)] (s : Set A) (t : Set B) :
    volume (s ×ˢ t) = volume s * volume t :=
  Measure.prod_prod s t

lemma jac_shuffle : jac (shuffle : (C × (ℝ × ℝ) × J × U) →L[ℝ] ((C × ℝ × J) × ℝ × U)) = 1 := by
  let R : (C × (ℝ × ℝ) × J × U) →L[ℝ] ((C × ℝ × J) × ℝ × U) := shuffle
  have hd : finrank ℝ (C × (ℝ × ℝ) × J × U) ≤ finrank ℝ ((C × ℝ × J) × ℝ × U) := by
    simp only [finrank_prod]; omega
  have hp : 0 < volume.real (closedBall ((0, (0, 0), 0, 0) : (C × (ℝ × ℝ) × J × U)) 1) :=
    ENNReal.toReal_pos (measure_closedBall_pos _ _ zero_lt_one).ne'
      (isCompact_closedBall ..).measure_lt_top.ne
  apply jac_test hd hp zero_le_one
  simp only [ENNReal.ofReal_one, one_mul, ← closedBall_prod_same]
  have eq (c : Set C) (t h : Set ℝ) (j : Set J) (u : Set U) :
      R '' (c ×ˢ (t ×ˢ h) ×ˢ j ×ˢ u) = (c ×ˢ h ×ˢ j) ×ˢ t ×ˢ u := by
    apply Set.Subset.antisymm
    · rintro _ ⟨_, ⟨a, ⟨b, d⟩, e, f⟩, rfl⟩
      exact ⟨⟨a, d, e⟩, b, f⟩
    · rintro ⟨⟨a, d, e⟩, b, f⟩ ⟨⟨ha, hd, he⟩, hb, hf⟩
      exact ⟨(a, (b, d), e, f), ⟨ha, ⟨hb, hd⟩, he, hf⟩, rfl⟩
  unfold R at eq
  rw [eq]
  simp only [volume_prod]
  ac_rfl

/-- Form density after splitting center, time, energy coordinates.
The remaining form `σ` includes angular variables. -/
theorem sweep_density (Ω : Bil ((C × ℝ × J) × ℝ × U)) (ω : Bil C) (σ : Bil (J × U))
    (skew : IsSkew Ω)
    (center : ∀ c z, Ω ((c, 0), 0) z = ω c z.1.1)
    (time : ∀ z, Ω (0, 1, 0) z = z.1.2.1)
    (rest : ∀ x y : J × U,
      Ω ((0, 0, x.1), 0, x.2) ((0, 0, y.1), 0, y.2) = σ x y) :
    density Ω = density ω * density σ := by
  let R : (C × (ℝ × ℝ) × J × U) →L[ℝ] ((C × ℝ × J) × ℝ × U) := shuffle
  let S := R.comp (inr ..)
  have hr : jac R = 1 := jac_shuffle
  calc
    density Ω = density (pull Ω R) := by
      rw [density_pull (jac_finrank (hr.symm ▸ zero_lt_one)), hr, mul_one]
    _ = density ω * density (pull Ω S) :=
      density_factor _ _ _ (fun x y => skew (R x) (R y))
        (fun c z => center c (R z)) (fun _ _ => rfl)
    _ = _ := congrArg _ (density_shear (pull Ω S) σ
      (fun x y => skew (S x) (S y))
      (fun z => time (S z))
      (fun x y => rest x y))

end OAI.MathematicalPhysics.NewtonianGravity.One.Miss

/-! ## Sweep chart

Consider the section data at fixed physical energy, with angular momentum
proportional to its parameter by positive factor `k`. For volume, augment
the flowed section by center and energy coordinates, using a virial
lift for the latter. The augmented map only has to move between fibers
*to first order*. We use conditional change of variables; the angular
factor is exactly divided out, while the phase density is Liouville's.
-/
namespace OAI.MathematicalPhysics.NewtonianGravity.One.Miss

open Set MeasureTheory Module Symp Filter
open scoped Topology ENNReal RealInnerProductSpace
set_option synthInstance.maxSize 1024

variable {ι : Type} [Fintype ι] {m : Mass ι} {d : ℕ}

/-! ### Lifts for the center and energy coordinates -/

structure GoodLift (m : Mass ι) (d : ℕ) : Prop where
  com (c : V d × V d) : m.com (constPhase c) = c
  form (c x) : m.symp d (constPhase c) x = canon (V d) c (m.com x)

lemma goodLift [Nonempty ι] (hm : m.Pos) (ht : m.total = 1) : GoodLift m d := by
  have com (c : V d × V d) : m.com (constPhase c) = c := by
    simpa only [galilean_apply, zero_add, clm_zero, ht, Real.sqrt_one, one_smul] using
      hm.com_galilean c 0
  refine ⟨com, ?_⟩
  intro c x
  have central : m.centralPhase (constPhase c) = 0 := by
    simpa only [galilean_apply, zero_add, clm_zero] using hm.centralPhase_galilean c 0
  rw [hm.symp_split, com, central, clm_zero, zero_apply, zero_add]

lemma GoodLift.trunk (h : GoodLift m d) {x} (hx : x ∈ ordinary) (hc : m.com x = 0)
    (c : V d × V d) :
    fderiv ℝ m.trunk x (constPhase c) = (c, 0, 0) := by
  rw [m.fderiv_trunk_apply hx, h.com]
  have zero (y : Phase ι d) (hy : m.com y = 0) : m.symp d y (constPhase c) = 0 := by
    rw [m.isSkew_symp, h.form, hy, clm_zero, neg_zero]
  congr 1
  congr 1
  · rw [(m.hasFDerivAt_H hx).fderiv, zero]
    rw [m.com_vec, hc]; rfl
  · refine (inner_self_eq_zero (𝕜 := ℝ)).mp ?_
    rw [← m.symp_rotate, zero]
    rw [m.com_rotatePhase, hc, Prod.fst_zero, Prod.snd_zero, clm_zero]
    rfl

def liftEnergy (m : Mass ι) (x : Phase ι d) : Phase ι d :=
  (-(m.U x.1 + 2 * m.H x))⁻¹ • reversePhase x

structure Live (m : Mass ι) (k E : ℝ) (j : Biv d) (x : Phase ι d) : Prop where
  ok : x ∈ ordinary
  com : m.com x = 0
  H : m.H x = E
  J : m.J x = k • j

variable {k E : ℝ}

lemma energyLift {j : Biv d} {x} (h : Live m k E j x) (hv : m.U x.1 + 2 * m.H x ≠ 0) :
    ContDiffAt ℝ 1 (liftEnergy m) x ∧ fderiv ℝ m.trunk x (liftEnergy m x) = (0, 1, 0) := by
  constructor
  · unfold liftEnergy
    cd [m.contDiffAt_H (n := 1) h.ok, m.contDiffAt_U (n := 1) (q := x.1) h.ok]
    exact neg_ne_zero.mpr hv
  · have en : (fderiv ℝ m.H x) (reversePhase x) = -(m.U x.1 + 2 * m.H x) := by
      rw [m.fderiv_H_apply h.ok, reversePhase_fst, reversePhase_snd, clm_neg,
        m.pairing_comm _ x.1, m.pairing_accel]
      unfold Mass.H Mass.K Mass.inertia
      ring
    rw [liftEnergy, clm_smul, m.fderiv_trunk_apply h.ok, en, m.com_reversePhase, h.com,
      m.fderiv_J_apply, reversePhase_fst, reversePhase_snd, clm_neg, add_neg_cancel]
    simp only [Prod.fst_zero, Prod.snd_zero, neg_zero, Prod.smul_mk, smul_zero, smul_eq_mul,
      inv_mul_cancel₀ (neg_ne_zero.mpr hv)]
    rfl

/-! ### The swept section, before adding lifts -/

variable {U : Type} [FastBox U]

structure Swept (m : Mass ι) (k E : ℝ)
    (g : ℝ × Biv d × U → Phase ι d) (x : ℝ × Biv d × U)
    (σ : Bil (Biv d × U)) : Prop where
  live : Live m k E x.2.1 (g x)
  smooth : ContDiffAt ℝ 1 g x
  tangent (v) : fderiv ℝ m.trunk (g x) (fderiv ℝ g x v) = (0, 0, k • v.2.1)
  time : fderiv ℝ g x (1, 0) = (m.vf d).vec (g x)
  rest (p q) : m.symp d (fderiv ℝ g x (0, p)) (fderiv ℝ g x (0, q)) = σ p q

lemma swept {x : ℝ × Biv d × U} {χ : Biv d × U → Phase ι d}
    (hf : ContDiffAt ℝ 1 χ x.2) (ht : x.1 ∈ (m.vf d).times (χ x.2))
    (hl : ∀ᶠ y in 𝓝 x.2, m.trunk (χ y) = (0, E, k • y.1)) :
    Swept m k E (fun y => (m.vf d).flow y.1 (χ y.2)) x
      (pull (m.symp d) (fderiv ℝ χ x.2)) := by
  let g (y : ℝ × Biv d × U) := (m.vf d).flow y.1 (χ y.2)
  have ok : g x ∈ ordinary := (m.vf d).flow_mem ht
  have hflow := (m.vf d).contDiffAt_flow (fun _ h =>
    ((m.vf d).contDiffAt_vec h).contDiffWithinAt) ht
  have hg : ContDiffAt ℝ 1 g x := by unfold g; cd [hflow, hf]
  have dg (v) : fderiv ℝ g x v = v.1 • (m.vf d).vec (g x) +
      fderiv ℝ ((m.vf d).flow x.1) (χ x.2) (fderiv ℝ χ x.2 v.2) := by
    unfold g
    fd lhs [hflow, hf]
    exact (m.vf d).fderiv_uncurry_flow ht _
  have values : m.trunk ∘ g =ᶠ[𝓝 x] fun y => (0, E, k • y.2.1) := by
    filter_upwards [continuous_snd.continuousAt (x := x) hl] with y hy
    change m.trunk (g y) = _
    rw [← hy]
    have hc : m.com (χ y.2) = 0 := congrArg Prod.fst hy
    simp only [Mass.trunk, g, m.H_flow, m.J_flow, m.com_flow_zero hc, hc]
  change Swept _ _ _ g x _
  refine ⟨⟨ok, ?_, ?_, ?_⟩, hg, ?_, ?_, ?_⟩
  · exact congrArg Prod.fst values.self_of_nhds
  · exact congrArg (fun p => p.2.1) values.self_of_nhds
  · exact congrArg (fun p => p.2.2) values.self_of_nhds
  · intro v
    have h := AutoDiff.diffEq ℝ values v
    fd [m.contDiffAt_trunk (n := 1) ok, hg] at h
    exact h
  · simpa only [clm_zero, add_zero, one_smul] using dg (1, 0)
  · intro p q
    rw [dg, dg]
    simp only [zero_smul, zero_add]
    exact m.preserves_flow ht _ _

/-! ### Augmented map -/

def trunkScale (k : ℝ) : Trunk d →L[ℝ] Trunk d :=
  (ContinuousLinearMap.id ℝ _).prodMap
    ((ContinuousLinearMap.id ℝ _).prodMap (k • (ContinuousLinearMap.id ℝ _)))

lemma jac_trunkScale (hk : 0 < k) :
    jac (trunkScale (d := d) k) = k ^ finrank ℝ (Biv d) := by
  unfold trunkScale
  rw [jac_prodMap, jac_id, one_mul, jac_prodMap, jac_id, one_mul,
    jac_smul, jac_id, mul_one, abs_of_pos hk]

omit [FastBox U] in
def addLifts (m : Mass ι) (g : ℝ × Biv d × U → Phase ι d)
    (a : Trunk d × ℝ × U) : Phase ι d :=
  let y := g (a.2.1, a.1.2.2, a.2.2)
  y + constPhase a.1.1 + a.1.2.1 • liftEnergy m y

variable {g : ℝ × Biv d × U → Phase ι d} {j : Biv d} {y : ℝ × U}
variable {σ : Bil (Biv d × U)}

omit [FastBox U] in
lemma slice : addLifts m g ((0, 0, j), y) = g (y.1, j, y.2) := by simp [addLifts]

/-- First-order properties of the augmented map. -/
structure Augmented (m : Mass ι) (k : ℝ) (f : Trunk d × ℝ × U → Phase ι d)
    (a : Trunk d × ℝ × U) (σ : Bil (Biv d × U)) : Prop where
  smooth : ContDiffAt ℝ 1 f a
  tangent (v) : fderiv ℝ m.trunk (f a) (fderiv ℝ f a v) = trunkScale k v.1
  center (c) : fderiv ℝ f a ((c, 0), 0) = constPhase c
  time : fderiv ℝ f a (0, 1, 0) = (m.vf d).vec (f a)
  rest (p q : Biv d × U) :
    m.symp d (fderiv ℝ f a ((0, 0, p.1), 0, p.2)) (fderiv ℝ f a ((0, 0, q.1), 0, q.2)) = σ p q

lemma Swept.lift (h : Swept m k E g (y.1, j, y.2) σ)
    (hv : m.U (g (y.1, j, y.2)).1 + 2 * m.H (g (y.1, j, y.2)) ≠ 0)
    (hl : GoodLift m d) :
    Augmented m k (addLifts m g) ((0, 0, j), y) σ := by
  obtain ⟨hlift, dLift⟩ := energyLift h.live hv
  let x := (y.1, j, y.2)
  have df (v : Trunk d × ℝ × U) :
      fderiv ℝ (addLifts m g) ((0, 0, j), y) v =
        fderiv ℝ g x (v.2.1, v.1.2.2, v.2.2) +
          constPhase v.1.1 + v.1.2.1 • liftEnergy m (g x) := by
    unfold addLifts
    fd lhs [h.smooth, hlift]
    rw [zero_smul, add_zero]
  constructor
  · unfold addLifts; cd [h.smooth, hlift]
  · intro v
    rw [slice, df, clm_add, clm_add, clm_smul, h.tangent, dLift, hl.trunk h.live.ok h.live.com]
    change _ = (v.1.1, v.1.2.1, k • v.1.2.2)
    simp
  · intro c
    rw [df]
    change fderiv ℝ g x 0 + _ + (0 : ℝ) • _ = _
    rw [clm_zero, zero_add, zero_smul, add_zero]
  · rw [df, slice]
    change _ + constPhase 0 + (0 : ℝ) • _ = _
    rw [clm_zero, zero_smul, add_zero, add_zero]
    exact h.time
  · intro p q
    rw [df, df]
    simp only [clm_zero, zero_smul, add_zero]
    exact h.rest p q

variable {f : Trunk d × ℝ × U → Phase ι d} {a : Trunk d × ℝ × U}

lemma Augmented.fiber (h : Augmented m k f a σ) (hl : Live m k E j (f a)) (hk : 0 < k) :
    f a ∈ regFiber m.trunk (0, E, k • j) := by
  have pos : 0 < jac (trunkScale (d := d) k) :=
    (jac_trunkScale hk).symm ▸ pow_pos hk _
  refine ⟨⟨m.contDiffAt_trunk hl.ok, ?_⟩, Prod.ext hl.com (Prod.ext hl.H hl.J)⟩
  intro z
  obtain ⟨u, rfl⟩ := (jac_pos.mp pos).surjective z
  exact ⟨_, h.tangent (u, 0)⟩

variable [FastVolume U]

lemma Augmented.jac (h : Augmented m k f a σ) (hl : GoodLift m d) (ok : f a ∈ ordinary)
    (hd : finrank ℝ (Trunk d × ℝ × U) = finrank ℝ (Phase ι d)) :
    density (m.symp d) * jac (fderiv ℝ f a) = density σ := by
  rw [← density_pull hd, sweep_density _ (canon (V d)) σ, density_canon, one_mul]
  · exact fun _ _ => m.isSkew_symp _ _ _
  · intro c z
    have com := congrArg Prod.fst (h.tangent z)
    rw [m.fderiv_trunk_apply ok] at com
    rw [pull_apply, h.center, hl.form]
    exact congrArg _ com
  · intro z
    rw [pull_apply, h.time, ← (m.hasFDerivAt_H ok).fderiv]
    have t := congrArg (fun v => v.2.1) (h.tangent z)
    rw [m.fderiv_trunk_apply ok] at t
    exact t
  · exact h.rest

/-! ### Change of variables -/

lemma lifted_carries {f : Trunk d × ℝ × U → Phase ι d} {c : Trunk d} {S : Set (ℝ × U)}
    {w : ℝ × U → ℝ≥0∞}
    (hm : m.Pos) (hl : GoodLift m d) (hdens : density (m.symp d) = ∏ i, m i ^ d)
    (hd : finrank ℝ (Trunk d × ℝ × U) = finrank ℝ (Phase ι d))
    (hk : 0 < k) (hs : MeasurableSet S)
    (live : ∀ y ∈ S, Live m k E j (f (c, y)))
    (h : ∀ y ∈ S, ∃ σ, Augmented m k f (c, y) σ ∧
      w y = ENNReal.ofReal (density σ / k ^ finrank ℝ (Biv d))) :
    PiecewiseCarries (volume.withDensity w) (m.vol (.joint E (k • j))) (fun y => f (c, y)) S := by
  let a := m.scaling d
  have af : a ≠ ∞ := (m.scaling_lt_top d).ne
  have ap : a ≠ 0 := (hm.scaling_pos d).ne'
  have h₀ : PiecewiseCarries (volume.withDensity (a⁻¹ • w)) (fiberVol m.trunk (0, E, k • j))
      (fun y => f (c, y)) S := by
    refine piecewiseCarries_chart hd.le hs ?_ ?_ ?_
    · intro y hy
      obtain ⟨_, ha, -⟩ := h y hy
      exact ha.smooth
    · intro y hy
      obtain ⟨_, ha, -⟩ := h y hy
      exact ha.fiber (live y hy) hk
    intro y hy
    obtain ⟨σ, ha, hσ⟩ := h y hy
    refine ⟨trunkScale k, by rw [jac_trunkScale hk]; exact pow_pos hk _,
      ContinuousLinearMap.ext ha.tangent, ?_⟩
    have hj := ha.jac hl (live y hy).ok hd
    have he : ENNReal.ofReal (density (m.symp d)) = a := congrArg _ hdens
    rw [Pi.smul_apply, smul_eq_mul, hσ, ← hj, mul_div_assoc,
      ENNReal.ofReal_mul (density_nonneg _), he, ← mul_assoc,
      ENNReal.inv_mul_cancel ap af, one_mul, jac_trunkScale hk]
  have hm' := (h₀.congr_target isOpen_ordinary.measurableSet (fun y hy => (live y hy).ok)
    (Measure.restrict_restrict_of_subset Subset.rfl).symm).smul a
  rw [← withDensity_smul' _ _ af, smul_smul, ENNReal.mul_inv_cancel ap af, one_smul] at hm'
  exact hm'

lemma sweep_carries [Nonempty ι]
    {S : Set (ℝ × U)} {w : U → ℝ≥0∞} (χ : Biv d × U → Phase ι d)
    (hm : m.Pos) (htotal : m.total = 1)
    (hdens : density (m.symp d) = ∏ i, m i ^ d)
    (hd : finrank ℝ (Trunk d × ℝ × U) = finrank ℝ (Phase ι d))
    (hk : 0 < k) (hs : MeasurableSet S)
    (h : ∀ y ∈ S, let x := (j, y.2)
      ContDiffAt ℝ 1 χ x ∧
      (∀ᶠ b in 𝓝 x, m.trunk (χ b) = (0, E, k • b.1)) ∧
      w y.2 = ENNReal.ofReal (density (pull (m.symp d) (fderiv ℝ χ x)) /
        k ^ finrank ℝ (Biv d)) ∧
      y.1 ∈ (m.vf d).times (χ x) ∧
      let p := (m.vf d).flow y.1 (χ x)
      m.U p.1 + 2 * m.H p ≠ 0) :
    PiecewiseCarries (volume.withDensity (w ∘ Prod.snd)) (m.vol (.joint E (k • j)))
      (fun y => (m.vf d).flow y.1 (χ (j, y.2))) S := by
  let g (p : ℝ × Biv d × U) := (m.vf d).flow p.1 (χ p.2)
  have hl := goodLift (d := d) hm htotal
  apply (lifted_carries (c := (0, 0, j)) (f := addLifts m g) hm hl hdens hd hk hs ?_ ?_).congr
  · exact fun _ _ => slice
  · intro y hy
    obtain ⟨hf, he, _, ht, _⟩ := h y hy
    rw [slice]
    exact (swept (x := (y.1, j, y.2)) hf ht he).live
  · intro y hy
    obtain ⟨hf, he, hw, ht, hv⟩ := h y hy
    exact ⟨_, (swept (x := (y.1, j, y.2)) hf ht he).lift hv hl, hw⟩

lemma density_section_comp {A B P : Type}
    [FastBox A] [FastVolume A] [FastBox B] [FastVolume B] [FastBox P]
    (ω : Bil P) {L : A →L[ℝ] B} (hj : jac L = 1)
    {x : A} {f : B → P} (hf : DifferentiableAt ℝ f (L x)) :
    density (pull ω (fderiv ℝ (f ∘ L) x)) = density (pull ω (fderiv ℝ f (L x))) := by
  rw [fderiv_comp x hf L.differentiableAt, L.fderiv]
  change density (pull (pull ω (fderiv ℝ f (L x))) L) = _
  rw [density_pull (jac_finrank (hj.symm ▸ zero_lt_one)), hj, mul_one]

variable {Z : Type} [FastBox Z] [FastVolume Z]

/-- Sweep criterion. In addition to launch and return properties, require
section data from a chart `χ`, at fixed energy. The energy scaling itself
doesn't enter the volume calculation. -/
public theorem centralSweep [Nonempty ι] {cuts : Set (U × Z)} {w : U × Z → ℝ≥0∞}
    {π : U × Z → Phase ι d} {C T D δ A : ℝ} {n : ℕ}
    (hm : m.Pos) (htotal : m.total = 1)
    (hdens : density (m.symp d) = ∏ i, m i ^ d)
    (hd : finrank ℝ (Trunk d × ℝ × U × Z) = finrank ℝ (Phase ι d))
    (hk : 0 < k) (hs : MeasurableSet cuts)
    (χ : (Biv d × U) × Z → Phase ι d)
    (section_data : ∀ y ∈ cuts, let x := ((j, y.1), y.2)
      χ x = π y ∧
      ContDiffAt ℝ 1 χ x ∧
      (∀ᶠ b in 𝓝 x, m.trunk (χ b) = (0, E, k • b.1.1)) ∧
      w y = ENNReal.ofReal (density (pull (m.symp d) (fderiv ℝ χ x)) /
        k ^ finrank ℝ (Biv d)))
    (hδ : 0 < δ) (hA : 0 ≤ A) (hC : A + 1 ≤ C)
    (sweep : ∀ a ∈ cuts, ∀ t ∈ Icc 0 (T / C),
      t ∈ (m.vf d).times (π a) ∧ (m.vf d).flow t (π a) ∈ launch m d n ∧
      D / C ≤ diameter ((m.vf d).flow t (π a)).1)
    (ae : ∀ᵐ z ∂m.vol (.joint E (k • j)), NoCollision m z)
    (inj : InjOn π cuts)
    (returns : ∀ a ∈ cuts, ∀ b ∈ cuts, ∀ t ∈ Ioc 0 (T / C),
      (m.vf d).flow t (π a) = π b → t / δ ∈ Icc 1 A) :
    CentralSweep m n C T D (volume.withDensity w) cuts π (m.vol (.joint E (k • j))) := by
  apply sweep_from_local hδ hA hC sweep ae inj returns
  let L := (ContinuousLinearEquiv.prodAssoc ℝ (Biv d) U Z).symm.toContinuousLinearMap
  have hj : jac L = 1 := by unfold L; rw [jac_symm, jac_prodAssoc, inv_one]
  refine (sweep_carries (χ ∘ L) hm htotal hdens hd hk
    (measurableSet_Icc.prod hs) ?_).congr ?_
  · intro y hy
    obtain ⟨hπ, hf, he, hw⟩ := section_data _ hy.2
    obtain ⟨ht, hl, -⟩ := sweep _ hy.2 _ hy.1
    rw [← hπ] at ht hl
    change ContDiffAt ℝ 1 χ (L (j, y.2)) at hf
    change ∀ᶠ b in 𝓝 (L (j, y.2)), m.trunk (χ b) = (0, E, k • b.1.1) at he
    have he' := L.continuous.continuousAt.eventually he
    exact ⟨hf.comp _ L.contDiff.contDiffAt, he',
      by rw [density_section_comp _ hj (hf.differentiableAt one_ne_zero)]; exact hw,
      ht, ((inv_pos.mpr (budget_pos n)).trans_le hl.2.2.2.1).ne'⟩
  · exact fun y hy => congrArg _ (section_data _ hy.2).1

end OAI.MathematicalPhysics.NewtonianGravity.One.Miss
