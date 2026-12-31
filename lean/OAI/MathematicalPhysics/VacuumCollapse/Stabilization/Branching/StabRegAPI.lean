module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegWaveDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNorm
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubeRegularity
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PhysicalMap
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

open scoped Names

open_stabilization_methods

/-!
# Spacetime regularity: estimates

Deterministic interface to estimates relating gauges, differentiated fields,
and representatives. In particular:

* Conversion between mixed cube and Sobolev gauges at small cost in spatial order.
* Time differentiation on slabs costs one temporal order.
* Temporal boot step: controlling dt in a gauge controls u one order higher,
  provided we control the slice values.
* Isotropic versions, extension of representatives at the ends.
* Preservation of the spatial extension property by time differentiation.
* Extension from intrinsic spacetime regularity in a fixed chamber.

Quantitative estimates here are uniform over slabs, including arbitrarily short.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

section
namespace Ground
open SmoothBranching SmoothBranching.Ground

open Set Branching.Micro SmoothBranching.Micro SmoothBranching.Gauge

/-- Space-local variant of `Class`. -/
def ClassOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : Ground E) (k : ℕ) (T : Set ℝ) (X : Set (V 3)) : Prop :=
  ∀ t ∈ T, ∀ x ∈ X, ContDiffAt ℝ k u.uncurry (tx t x)

/-- Interface to deterministic regularity estimates. -/
class RegAPI : Prop where

  /-- Spatial embedding. -/
  WS_rg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {j : ℕ} {T : Set ℝ} {r : ℝ} {u : Ground E},
      WS (k+2) j T u r → Rg k j T u (C*r)

  Rg_ws {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {j : ℕ} {T : Set ℝ} {r : ℝ} {u : Ground E},
      Rg (k+1) j T u r → u.Per T → WS k j T u (C*r)

  RgOn_dt_iff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {u : Ground E} {k j : ℕ} {T : Set ℝ} {X : Set (V 3)} {r : ℝ}
    (hc : u.ClassOn 1 T X) (hT : Span T) :
    RgOn k (j+1) T X u r ↔ RgOn k 0 T X u r ∧ RgOn k j T X u.dt r

  WS_dt_iff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {u : Ground E} {j : ℕ} {T : Set ℝ} {s r : ℝ}
    (hc : u.Class 1 T) (hT : Span T) :
    WS s (j+1) T u r ↔ WS s 0 T u r ∧ WS s j T u.dt r

  RgOn_dx {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {u : Ground E} {k j : ℕ} {T : Set ℝ} {X : Set (V 3)} {r : ℝ}
    (hu : RgOn (k+1) j T X u r) (hc : u.ClassOn 1 T X) (hX : IsOpen X) (i : Fin 3) :
    RgOn k j T X (u.dx i) r

  WS_dx {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {u : Ground E} {j : ℕ} {T : Set ℝ} {s r : ℝ}
    (hu : WS (s+1) j T u r) (hc : u.Class 1 T) (i : Fin 3) :
    WS s j T (u.dx i) r

  Iso_class_rep {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {k : ℕ} {T : Set ℝ} {u : Ground E} {r : ℝ}
    (hu : Iso (k+1) T u r) (hT : Span T) :
    ∃ v : Ground E, EqOn v u T ∧ v.Class k T

  WS_closed {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {s : ℝ} (hs : 2 ≤ s) (j : ℕ) (T : Set ℝ) (r : ℝ) :
    IsClosed {u : Ground E | WS s j T u r}

  WS_compact {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {s : ℝ} (hs : 2 ≤ s) (j : ℕ) (r : ℝ) :
    IsCompact {u : Ground E | WS s j univ u r}

  WS_complete {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {s : ℝ} (hs : 2 ≤ s) (j : ℕ) (T : Set ℝ) :
    (WS (E := E) s j T).Complete

  dt_extendPhys {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {st : Stencil 3} {O : Set (V 3)} {T : Set ℝ} {t : ℝ}
    {u : Ground E} (h : st.Inward O) (hT : Span T) (hc : u.Class 1 T)
    (hu : ∀ t ∈ T, (torGauge (sob 5)).mem (u t))
    (he : ∀ t ∈ T, st.extendPhys O (u t) = u t)
    (ht : t ∈ T)
    {f : V 3 → E} (hf : (torGauge (sob 5)).mem f) (hf' : EqOn f (u.dt t) O) :
    st.extendPhys O f = u.dt t

  Tri_extendPhys_intrinsic {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    (st : Stencil 3) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {O}, st.Inward O → ∀ {T : Set ℝ} {u : Ground E} {r : ℝ},
      Per (fun t => O.indicator (u t)) T →
      (∀ X, IsOpen X → Convex ℝ X → X ⊆ O → IsoOn (k+10) T X u r) →
      let v := fun t => st.extendPhys O (O.indicator (u t))
      Tri (k+8) k T v (C*r) ∧ ∀ t ∈ T, EqOn (v t) (u t) O

export RegAPI (WS_rg Rg_ws RgOn_dt_iff WS_dt_iff RgOn_dx WS_dx
  Iso_class_rep WS_closed WS_compact WS_complete
  dt_extendPhys Tri_extendPhys_intrinsic)

/-! ## Isotropic and triangular regularity -/

section
open Filter

variable [RegAPI]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem Tri_iso (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : Set ℝ} {r : ℝ} {u : Ground E},
      Tri (k+2) k T u r → Iso k T u (C*r) := by
  choose c hc hc' using fun i => WS_rg (E := E) i
  have he : ∀ᶠ C : ℝ in atTop, ∀ i : Fin (k+1), c i ≤ C :=
    eventually_all.mpr fun i => eventually_ge_atTop _
  obtain ⟨C, hC, h⟩ := ((eventually_gt_atTop 0).and he).exists
  refine ⟨2^k*C, by positivity, fun hu => ?_⟩
  rw [mul_assoc]
  refine Iso_of_rg fun i j hij => Rg_valid.mono (hc' i (Tri_ws hu ?_ (by omega)))
    (mul_le_mul_of_nonneg_right (h ⟨i, by omega⟩) hu.1)
  have : (i : ℝ) + j = k := by exact_mod_cast hij
  linarith

theorem Iso_tri (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : Set ℝ} {r : ℝ} {u : Ground E},
      Iso (k+1) T u r → u.Per T → Tri k k T u (C*r) := by
  choose c hc hc' using fun i => Rg_ws (E := E) i
  have he : ∀ᶠ C : ℝ in atTop, ∀ i : Fin (k+1), c i ≤ C :=
    eventually_all.mpr fun i => eventually_ge_atTop _
  obtain ⟨C, hC, h⟩ := ((eventually_gt_atTop 0).and he).exists
  refine ⟨C, hC, fun hu hp => Tri_iff.mpr fun i hi => ?_⟩
  rw [← Nat.cast_sub hi]
  exact WS_valid.mono (hc' _ (Iso_rg hu (by omega)) hp)
    (mul_le_mul_of_nonneg_right (h ⟨_, by omega⟩) hu.1)

theorem Iso_extendPhys_intrinsic (st : Stencil 3) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {O}, st.Inward O → ∀ {T : Set ℝ} {u : Ground E} {r : ℝ},
      Per (fun t => O.indicator (u t)) T →
      (∀ X, IsOpen X → Convex ℝ X → X ⊆ O → IsoOn (k+10) T X u r) →
      let v := fun t => st.extendPhys O (O.indicator (u t))
      Iso k T v (C*r) ∧ ∀ t ∈ T, EqOn (v t) (u t) O := by
  obtain ⟨A,ha,ha'⟩ := Tri_extendPhys_intrinsic (E := E) st k
  obtain ⟨B,hb,hb'⟩ := Tri_iso (E := E) k
  refine ⟨B*A,mul_pos hb ha,fun h _ _ _ hp hu => ?_⟩
  obtain ⟨hw,he⟩ := ha' h hp hu
  rw [mul_assoc]
  exact ⟨hb' (Tri_of_le hw (by linarith) le_rfl), he⟩

variable {s r : ℝ} {k j : ℕ} {T : Set ℝ} {u : Ground E}

theorem Tri_class_rep (hu : Tri s j T u r) (hs : k + 3 ≤ s)
    (hj : k < j) (hT : Span T) : ∃ v : Ground E, EqOn v u T ∧ v.Class k T := by
  obtain ⟨_,_,h⟩ := Tri_iso (E := E) (k+1)
  exact Iso_class_rep (h (Tri_of_le hu (by push_cast; linarith) hj)) hT

theorem WS_dt (hu : WS s (j+1) T u r) (hc : u.Class 1 T)
    (hT : Span T) : WS s j T u.dt r :=
  ((WS_dt_iff hc hT).mp hu).2

theorem Tri_dt (hu : Tri s (j+1) T u r) (hc : u.Class 1 T)
    (hT : Span T) : Tri (s-1) j T u.dt r := by
  refine Tri_iff.mpr fun i hi => ?_
  exact WS_dt (Tri_ws hu (by push_cast; linarith) (by omega)) hc hT

theorem Tri_dt_iff (hc : u.Class 1 T) (hT : Span T) :
    Tri s (j+1) T u r ↔ WS s 0 T u r ∧ Tri (s-1) j T u.dt r := by
  refine ⟨fun hu => ⟨Tri_ws_zero hu, Tri_dt hu hc hT⟩, fun h => Tri_iff.mpr ?_⟩
  rintro (_|i) hi
  · simpa using h.1
  · exact (WS_dt_iff hc hT).mpr
      ⟨WS_of_le h.1 (sub_le_self _ (by positivity)) le_rfl,
        Tri_ws h.2 (by push_cast; linarith) (by omega)⟩

theorem Tri_dx (hu : Tri s j T u r) (hc : u.Class 1 T) (i : Fin 3) :
    Tri (s-1) j T (u.dx i) r := by
  refine Tri_iff.mpr fun i hi => ?_
  exact WS_dx (Tri_ws hu (by linarith) hi) hc _

end

/-! ## Comparison with classical jets -/

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {k k' : ℕ} {r : ℝ}

section
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
  {s : Set F} {f : F → E}

/-- Comparison of cube gauge and jnorm on a convex domain. -/
private theorem cube_jnorm_iff (hv : Convex ℝ s) (hs : Ultra.CubeDomain s)
    (hf : ∀ x ∈ s, ContDiffAt ℝ k f x) :
    ofNorm.cube k s f r ↔ 0 ≤ r ∧ ∀ x ∈ s, jnorm k f x ≤ r := by
  rw [cube_ofNorm_iff, Ultra.axBound_iff_of_contDiffOn zero_lt_one zero_lt_one hv hs
    (fun x hx => (hf x hx).contDiffWithinAt)]
  have e x (hx : x ∈ s) i (hi : i ≤ k) :
      iteratedFDerivWithin ℝ i f s x = iteratedFDeriv ℝ i f x :=
    iteratedFDerivWithin_eq_iteratedFDeriv hs.uniqueDiffOn
      ((hf x hx).of_le (by exact_mod_cast hi)) hx
  simp only [one_pow, div_one, jnorm_le_iff]
  exact and_congr_right fun _ =>
    ⟨fun h x hx i hi => e x hx i hi ▸ h i hi x hx,
     fun h i hi x hx => (e x hx i hi).symm ▸ h x hx i hi⟩

theorem cube_jnorm_open_iff (hv : Convex ℝ s) (hs : IsOpen s)
    (hf : ContDiffOn ℝ k f s) :
    ofNorm.cube k s f r ↔ 0 ≤ r ∧ ∀ x ∈ s, jnorm k f x ≤ r :=
  cube_jnorm_iff hv (.inl hs) (fun _ hx => hf.contDiffAt (hs.mem_nhds hx))

theorem cube_contDiffOn [CompleteSpace E] (hf : ofNorm.cube (k+1) s f r)
    (hs : IsOpen s) : ContDiffOn ℝ k f s :=
  (cube_ofNorm_iff.mp hf).2.contDiffOn zero_lt_one zero_lt_one (.inl hs) (Nat.lt_succ_self _)

theorem cube_jnorm [CompleteSpace E] (hf : ofNorm.cube (k+1) s f r)
    (hs : IsOpen s) {x} (hx : x ∈ s) : jnorm k f x ≤ r := by
  rw [← jnormWithin_of_mem_nhds (hs.mem_nhds hx)]
  refine jnormWithin_le_iff.mpr fun i hi => ?_
  simpa only [one_pow, div_one] using (cube_ofNorm_iff.mp hf).2.deriv_le
    zero_lt_one zero_lt_one (.inl hs) (Nat.lt_succ_of_le hi) hx

end

variable {T : Set ℝ} {X : Set (V 3)} {u : Ground E}

/-- Space-local slab. -/
abbrev slabOn (T : Set ℝ) (X : Set (V 3)) : Set (V 4) :=
  {z | z 0 ∈ T ∧ sp z ∈ X}

theorem isOpen_slabOn (hT : IsOpen T) (hX : IsOpen X) : IsOpen (slabOn T X) :=
  (hT.prod hX).preimage (txCLE 3).symm.continuous

theorem convex_slabOn (hT : Convex ℝ T) (hX : Convex ℝ X) : Convex ℝ (slabOn T X) :=
  (hT.prod hX).linear_preimage (txCLE 3).symm.toLinearEquiv.toLinearMap

@[simp] theorem tx_mem_slabOn {t} {x} : tx t x ∈ slabOn T X ↔ t ∈ T ∧ x ∈ X := by
  rw [slabOn, mem_ofPred, sp_tx]; rfl

private theorem Span.cubeDomain_slabOn (hT : Span T) (hX : IsOpen X) (hv : Convex ℝ X) :
    Ultra.CubeDomain (slabOn T X) := by
  rcases X.eq_empty_or_nonempty with (rfl | ⟨x,hx⟩)
  · left; simp [slabOn]
  obtain ⟨t,ht⟩ := hT.interior_nonempty
  refine .inr ⟨convex_slabOn hT.convex hv, tx t x,
    preimage_interior_subset_interior_preimage (t := T ×ˢ X) (txCLE 3).symm.continuous ?_⟩
  rw [mem_preimage, interior_prod_eq, hX.interior_eq]
  exact (tx_mem_slabOn (T := interior T)).mpr ⟨ht,hx⟩

theorem Span.uniqueDiffOn_slabOn (hT : Span T) (hX : IsOpen X) (hv : Convex ℝ X) :
    UniqueDiffOn ℝ (slabOn T X) :=
  (hT.cubeDomain_slabOn hX hv).uniqueDiffOn

theorem ClassOn.at (hu : u.ClassOn k T X) {z} (hz : z ∈ slabOn T X) :
    ContDiffAt ℝ k u.uncurry z := by
  simpa only [tx_sp] using hu _ hz.1 _ hz.2

theorem ClassOn.contDiffOn (hu : u.ClassOn k T X) :
    ContDiffOn ℝ k u.uncurry (slabOn T X) :=
  fun _ hz => (hu.at hz).contDiffWithinAt

theorem ClassOn.of_le (hu : u.ClassOn k T X) (hk : k' ≤ k) : u.ClassOn k' T X :=
  fun _ ht _ hx => (hu _ ht _ hx).of_le (by exact_mod_cast hk)

theorem Class.onSpace (hu : u.Class k T) : u.ClassOn k T X :=
  fun _ ht _ _ => hu _ ht _

theorem classOn_univ : u.ClassOn k T univ ↔ u.Class k T :=
  ⟨fun h _ ht x => h _ ht x (mem_univ x), Class.onSpace⟩

theorem classOn_of_contDiffOn (hT : IsOpen T) (hX : IsOpen X)
    (hu : ContDiffOn ℝ k u.uncurry (slabOn T X)) : u.ClassOn k T X :=
  fun _ ht _ hx => hu.contDiffAt ((isOpen_slabOn hT hX).mem_nhds (tx_mem_slabOn.mpr ⟨ht,hx⟩))

theorem IsoOn_jnorm_iff (hT : Span T) (hX : IsOpen X) (hv : Convex ℝ X)
    (hu : u.ClassOn k T X) :
    IsoOn k T X u r ↔ 0 ≤ r ∧ ∀ z ∈ slabOn T X, jnorm k u.uncurry z ≤ r :=
  cube_jnorm_iff (convex_slabOn hT.convex hv) (hT.cubeDomain_slabOn hX hv)
    (fun _ hz => hu.at hz)

theorem Iso_jnorm_iff (hT : Span T) (hu : u.Class k T) :
    Iso k T u r ↔ 0 ≤ r ∧ ∀ z, z 0 ∈ T → jnorm k u.uncurry z ≤ r :=
  cube_jnorm_iff (convex_slab hT.convex) (.inr ⟨convex_slab hT.convex,
    hT.interior_slab_nonempty⟩) (fun _ hz => hu.at hz)

section
variable [CompleteSpace E]

theorem IsoOn_class (hu : IsoOn (k+1) T X u r) (hT : IsOpen T) (hX : IsOpen X) :
    u.ClassOn k T X :=
  classOn_of_contDiffOn hT hX (cube_contDiffOn hu (isOpen_slabOn hT hX))

theorem Iso_class (hu : Iso (k+1) T u r) (hT : IsOpen T) : u.Class k T :=
  class_of_contDiffOn hT (cube_contDiffOn hu (hT.preimage (continuous_apply 0)))

theorem IsoOn_jnorm (hu : IsoOn (k+1) T X u r) (hT : IsOpen T) (hX : IsOpen X)
    {z} (hz : z ∈ slabOn T X) : jnorm k u.uncurry z ≤ r :=
  cube_jnorm hu (isOpen_slabOn hT hX) hz

theorem Iso_jnorm (hu : Iso (k+1) T u r) (hT : IsOpen T)
    {z : V 4} (hz : z 0 ∈ T) : jnorm k u.uncurry z ≤ r :=
  cube_jnorm hu (hT.preimage (continuous_apply 0)) hz

end
end

/-! ## Products -/

section
variable {E F ι : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [Fintype ι] {G : ι → Type*} [∀ i, NormedAddCommGroup (G i)]
  {T : Set ℝ} {X : Set (V 3)} {r : ℝ} {k j : ℕ}

private theorem prodGauge :
    ofNorm = (ofNorm.prod ofNorm : Gauge (E × F)) :=
  Gauge.ext fun u r => by change ‖u‖ ≤ r ↔ _; rw [Prod.norm_def]; exact max_le_iff

private theorem piGauge :
    ofNorm = (Gauge.pi fun _ => ofNorm : Gauge ((i : ι) → G i)) :=
  Gauge.ext fun u _ => ⟨fun h =>
    ⟨(norm_nonneg _).trans h, fun i => (norm_le_pi_norm u i).trans h⟩,
    fun h => (pi_norm_le_iff_of_nonneg h.1).mpr h.2⟩

theorem IsoOn_prod_iff {u : Ground (E × F)} :
    IsoOn k T X u r ↔ IsoOn k T X (fun t x => (u t x).1) r ∧
      IsoOn k T X (fun t x => (u t x).2) r := by
  unfold IsoOn
  rw [prodGauge]
  exact cube_prod_iff

theorem IsoOn_pi_iff {u : Ground ((i : ι) → G i)} :
    IsoOn k T X u r ↔ 0 ≤ r ∧ ∀ i, IsoOn k T X (fun t x => u t x i) r := by
  unfold IsoOn
  rw [piGauge]
  exact cube_pi_iff

private theorem slice_prod
    {p : Gauge (V 3 → E)} {q : Gauge (V 3 → F)} {v : Gauge (V 3 → E × F)}
    (h : ∀ f r, v f r ↔ p (fun x => (f x).1) r ∧ q (fun x => (f x).2) r)
    {u : Ground (E × F)} :
    v.cube j T u r ↔ p.cube j T (fun t x => (u t x).1) r ∧
      q.cube j T (fun t x => (u t x).2) r := by
  let L : (V 3 → E × F) →+ (V 3 → E) × (V 3 → F) :=
    ⟨⟨fun f => (fun x => (f x).1, fun x => (f x).2), rfl⟩, fun _ _ => rfl⟩
  have he : v = (p.prod q).pull L := Gauge.ext h
  rw [he, cube_pull_iff]
  exact cube_prod_iff

omit [Fintype ι] in
private theorem slice_pi
    {p : ∀ i, Gauge (V 3 → G i)} {v : Gauge (V 3 → (i : ι) → G i)}
    (h : ∀ f r, v f r ↔ 0 ≤ r ∧ ∀ i, p i (fun x => f x i) r)
    {u : Ground ((i : ι) → G i)} :
    v.cube j T u r ↔ 0 ≤ r ∧ ∀ i, (p i).cube j T (fun t x => u t x i) r := by
  let L : (V 3 → (i : ι) → G i) →+ ((i : ι) → V 3 → G i) :=
    ⟨⟨fun f i x => f x i, rfl⟩, fun _ _ => rfl⟩
  rw [show v = (Gauge.pi p).pull L from Gauge.ext h, cube_pull_iff]
  exact cube_pi_iff

theorem RgOn_prod_iff {u : Ground (E × F)} :
    RgOn k j T X u r ↔ RgOn k j T X (fun t x => (u t x).1) r ∧
      RgOn k j T X (fun t x => (u t x).2) r :=
  slice_prod fun _ _ => by rw [prodGauge]; exact cube_prod_iff

theorem RgOn_pi_iff {u : Ground ((i : ι) → G i)} :
    RgOn k j T X u r ↔ 0 ≤ r ∧ ∀ i, RgOn k j T X (fun t x => u t x i) r :=
  slice_pi fun _ _ => by rw [piGauge]; exact cube_pi_iff

variable [NormedSpace ℝ E] [NormedSpace ℝ F] [∀ i, NormedSpace ℝ (G i)] {s : ℝ}

theorem WS_prod_iff {u : Ground (E × F)} :
    WS s j T u r ↔ WS s j T (fun t x => (u t x).1) r ∧
      WS s j T (fun t x => (u t x).2) r :=
  slice_prod fun _ _ => tor_prod_exact

theorem WS_pi_iff {u : Ground ((i : ι) → G i)} :
    WS s j T u r ↔ 0 ≤ r ∧ ∀ i, WS s j T (fun t x => u t x i) r :=
  slice_pi fun _ _ => tor_pi_exact

theorem Tri_prod_iff {u : Ground (E × F)} :
    Tri s j T u r ↔ Tri s j T (fun t x => (u t x).1) r ∧
      Tri s j T (fun t x => (u t x).2) r := by
  simp only [Tri_iff, WS_prod_iff, imp_and, forall_and]

theorem Tri_pi_iff {u : Ground ((i : ι) → G i)} :
    Tri s j T u r ↔ 0 ≤ r ∧ ∀ i, Tri s j T (fun t x => u t x i) r := by
  simp only [Tri_iff, WS_pi_iff]
  exact ⟨fun h => ⟨(h 0 (Nat.zero_le _)).1, fun i a ha => (h a ha).2 i⟩,
    fun h a ha => ⟨h.1, fun i => h.2 i a ha⟩⟩

end

/-! ## Derivatives and jets -/

section
open SmoothBranching.Extensions
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {T : Set ℝ} {X : Set (V 3)} {k : ℕ} {u : Ground E} {t : ℝ} {x : V 3}

theorem ClassOn.derivSlice (hu : u.ClassOn (k+1) T X) (i : Fin 4) :
    (u.derivSlice i).ClassOn k T X :=
  fun _ ht _ hx => ((hu _ ht _ hx).pd i (by simp)).congr_of_eventuallyEq
    (uncurry_derivSlice_eventuallyEq ((hu.of_le (Nat.succ_pos k)) _ ht _ hx) i)

theorem ClassOn.dx (hu : u.ClassOn (k+1) T X) (i : Fin 3) :
    (u.dx i).ClassOn k T X :=
  derivSlice_succ u i ▸ hu.derivSlice i.succ

theorem ClassOn.dt (hu : u.ClassOn (k+1) T X) : u.dt.ClassOn k T X :=
  hu.derivSlice 0

theorem ClassOn.grad (hu : u.ClassOn 1 T X) (ht : t ∈ T) (hx : x ∈ X) (i) :
    (u.j1 t x).2 i = u.derivSlice i t x := by
  rw [← uncurry_tx (u.derivSlice i)]
  exact (uncurry_derivSlice_eq ((hu _ ht _ hx).differentiableAt (by decide)) i).symm

theorem ClassOn.hess (hu : u.ClassOn 2 T X) (ht : t ∈ T) (hx : x ∈ X) (i j) :
    (u.j2 t x).2 i j = (u.derivSlice j).derivSlice i t x := by
  rw [← (hu.derivSlice j).grad ht hx]
  exact (uncurry_derivSlice_eventuallyEq (hu.of_le (by decide) _ ht _ hx) j).symm.pd_eq

theorem ClassOn.hess_symm (hu : u.ClassOn 2 T X) (ht : t ∈ T) (hx : x ∈ X) (i j) :
    (u.j2 t x).2 i j = (u.j2 t x).2 j i :=
  pd_comm (hu _ ht _ hx) i j

private theorem hess_aux (hc : u.ClassOn 2 T X)
    {P : Ground E → Prop} (congr : ∀ {v w}, P v → (∀ t ∈ T, EqOn (v t) (w t) X) → P w)
    (hd : ∀ a i, P ((u.derivSlice a).dx i)) (a b : Fin 4) (hab : ¬(a = 0 ∧ b = 0)) :
    P (fun t x => (u.j2 t x).2 a b) := by
  cases a using Fin.cases with
  | succ a =>
    refine congr (hd b a) fun t ht x hx => ?_
    rw [hc.hess ht hx, derivSlice_succ]
  | zero =>
    cases b using Fin.cases with
    | zero => exact (hab ⟨rfl,rfl⟩).elim
    | succ b =>
      refine congr (hd 0 b) fun t ht x hx => ?_
      rw [hc.hess_symm ht hx, hc.hess ht hx, derivSlice_succ]

private theorem hessx_aux (hc : u.ClassOn 2 T X)
    {P : Ground E → Prop} (congr : ∀ {v w}, P v → (∀ t ∈ T, EqOn (v t) (w t) X) → P w)
    (zero : P 0)
    (hd : ∀ a i, P ((u.derivSlice a).dx i)) (a b : Fin 4) :
    P (fun t x => (u.j2x t x).2 a b) := by
  change P (fun t x => if a = 0 ∧ b = 0 then 0 else _)
  by_cases hab : a = 0 ∧ b = 0
  · simp only [ite_eq_left hab]; exact zero
  · simp only [ite_eq_right hab]; exact hess_aux hc congr hd a b hab

private theorem hess_tt_aux (hc : u.ClassOn 2 T X)
    {P : Ground E → Prop} (congr : ∀ {v w}, P v → (∀ t ∈ T, EqOn (v t) (w t) X) → P w)
    (htt : P u.dt.dt) {a b : Fin 4}
    (hx : P (fun t x => (u.j2x t x).2 a b)) :
    P (fun t x => (u.j2 t x).2 a b) := by
  by_cases hab : a = 0 ∧ b = 0
  · obtain ⟨rfl,rfl⟩ := hab
    exact congr htt fun _ ht _ hy => (hc.hess ht hy 0 0).symm
  · simpa only [j2x, Function.comp_apply, WJ.noTT_apply, ite_eq_right hab] using hx

end

section
variable [RegAPI]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {u : Ground E} {T : Set ℝ} {X : Set (V 3)} {k j : ℕ} {s r : ℝ}

theorem WS_derivSlice (hu : WS (s+1) j T u r) (ht : WS s j T u.dt r)
    (hc : u.Class 1 T) (a) : WS s j T (u.derivSlice a) r := by
  cases a using Fin.cases with
  | zero => exact ht
  | succ i => rw [derivSlice_succ]; exact WS_dx hu hc i

theorem WS_j1 (hu : WS (s+1) j T u r) (ht : WS s j T u.dt r)
    (hc : u.Class 1 T) : WS s j T u.j1 r :=
  WS_prod_iff.mpr ⟨WS_of_le hu (by linarith) le_rfl, WS_pi_iff.mpr ⟨hu.1, fun i =>
    WS_congr (WS_derivSlice hu ht hc i) fun _ hy => funext fun x => (hc.grad hy x i).symm⟩⟩

omit [RegAPI] [FiniteDimensional ℝ E] in
private theorem WS_congr' {v : Ground E} (hu : WS s j T u r)
    (h : ∀ t ∈ T, EqOn (u t) (v t) univ) : WS s j T v r :=
  WS_congr hu fun _ ht => funext fun _ => h _ ht (mem_univ _)

theorem WS_j2x (hu : WS (s+2) j T u r) (ht : WS (s+1) j T u.dt r)
    (hc : u.Class 2 T) : WS s j T u.j2x r := by
  have hc' := hc.of_le (by decide : 1 ≤ 2)
  refine WS_prod_iff.mpr ⟨?_, WS_pi_iff.mpr ⟨hu.1, fun a =>
    WS_pi_iff.mpr ⟨hu.1, fun b => ?_⟩⟩⟩
  · exact WS_j1 (WS_of_le hu (by linarith) le_rfl) (WS_of_le ht (by linarith) le_rfl) hc'
  · refine hessx_aux (P := fun v => WS s j T v r) hc.onSpace WS_congr'
      (WS_valid.zero_of_nonneg hu.1) ?_ a b
    exact fun i k => WS_dx (WS_derivSlice (WS_of_le hu (by linarith) le_rfl) ht hc' i)
      (hc.derivSlice i) k

theorem WS_j2 (hu : WS (s+2) j T u r) (ht : WS (s+1) j T u.dt r)
    (htt : WS s j T u.dt.dt r) (hc : u.Class 2 T) : WS s j T u.j2 r := by
  have h := WS_prod_iff.mp (WS_j2x hu ht hc)
  exact WS_prod_iff.mpr ⟨h.1, WS_pi_iff.mpr ⟨hu.1, fun a => WS_pi_iff.mpr ⟨hu.1, fun b =>
    hess_tt_aux (P := fun v => WS s j T v r) hc.onSpace WS_congr' htt
      ((WS_pi_iff.mp ((WS_pi_iff.mp h.2).2 a)).2 b)⟩⟩⟩

theorem Tri_j1 (hu : Tri s (j+1) T u r) (hc : u.Class 1 T) (hT : Span T) :
    Tri (s-1) j T u.j1 r :=
  Tri_iff.mpr fun _ hi =>
    WS_j1 (Tri_ws hu (by linarith) (by omega)) (Tri_iff.mp (Tri_dt hu hc hT) _ hi) hc

theorem Tri_j2x (hu : Tri s (j+1) T u r) (hc : u.Class 2 T) (hT : Span T) :
    Tri (s-2) j T u.j2x r :=
  Tri_iff.mpr fun _ hi => WS_j2x (Tri_ws hu (by linarith) (by omega))
    (Tri_ws (Tri_dt hu (hc.of_le (by decide)) hT) (by linarith) hi) hc

theorem Tri_j2 (hu : Tri s (j+2) T u r) (hc : u.Class 2 T) (hT : Span T) :
    Tri (s-2) j T u.j2 r :=
  have ht := Tri_dt hu (hc.of_le (by decide)) hT
  Tri_iff.mpr fun _ hi => WS_j2 (Tri_ws hu (by linarith) (by omega))
    (Tri_ws ht (by linarith) (by omega))
    (Tri_ws (Tri_dt ht hc.dt hT) (by linarith) hi) hc

theorem tor_j2x {t} (hu : TorBall (sob (s+2)) (u t) r) (ht : TorBall (sob (s+1)) (u.dt t) r)
    (hc : u.Class 2 T) (ht' : t ∈ T) :
    TorBall (sob s) (u.j2x t) r :=
  WS_apply (WS_j2x
    (WS_zero_iff.mpr ⟨hu.nonneg, by simpa⟩)
    (WS_zero_iff.mpr ⟨ht.nonneg, by simpa⟩)
    (hc.mono (singleton_subset_iff.mpr ht'))) (mem_singleton t)

theorem RgOn_derivSlice (hu : RgOn (k+1) j T X u r) (ht : RgOn k j T X u.dt r)
    (hc : u.ClassOn 1 T X) (hX : IsOpen X) (a) : RgOn k j T X (u.derivSlice a) r := by
  cases a using Fin.cases with
  | zero => exact ht
  | succ i => rw [derivSlice_succ]; exact RgOn_dx hu hc hX i

theorem RgOn_j1 (hu : RgOn (k+1) j T X u r) (ht : RgOn k j T X u.dt r)
    (hc : u.ClassOn 1 T X) (hX : IsOpen X) : RgOn k j T X u.j1 r :=
  RgOn_prod_iff.mpr ⟨RgOn_of_le hu (by omega) le_rfl, RgOn_pi_iff.mpr ⟨hu.1, fun i =>
    RgOn_congr (RgOn_derivSlice hu ht hc hX i) fun _ hy _ x => (hc.grad hy x i).symm⟩⟩

theorem RgOn_j2x (hu : RgOn (k+2) j T X u r) (ht : RgOn (k+1) j T X u.dt r)
    (hc : u.ClassOn 2 T X) (hX : IsOpen X) : RgOn k j T X u.j2x r := by
  have hc' := hc.of_le (by decide : 1 ≤ 2)
  refine RgOn_prod_iff.mpr ⟨?_, RgOn_pi_iff.mpr ⟨hu.1, fun a =>
    RgOn_pi_iff.mpr ⟨hu.1, fun b => ?_⟩⟩⟩
  · exact RgOn_j1 (RgOn_of_le hu (by omega) le_rfl) (RgOn_of_le ht (by omega) le_rfl) hc' hX
  · refine hessx_aux (P := fun v => RgOn k j T X v r) hc RgOn_congr
      (RgOn_valid.zero_of_nonneg hu.1) ?_ a b
    exact fun i k => RgOn_dx (RgOn_derivSlice hu ht hc' hX i)
      (hc.derivSlice i) hX k

theorem RgOn_j2 (hu : RgOn (k+2) j T X u r) (ht : RgOn (k+1) j T X u.dt r)
    (htt : RgOn k j T X u.dt.dt r) (hc : u.ClassOn 2 T X) (hX : IsOpen X) : RgOn k j T X u.j2 r := by
  have h := RgOn_prod_iff.mp (RgOn_j2x hu ht hc hX)
  exact RgOn_prod_iff.mpr ⟨h.1, RgOn_pi_iff.mpr ⟨hu.1, fun a => RgOn_pi_iff.mpr ⟨hu.1, fun b =>
    hess_tt_aux (P := fun v => RgOn k j T X v r) hc RgOn_congr htt
      ((RgOn_pi_iff.mp ((RgOn_pi_iff.mp h.2).2 a)).2 b)⟩⟩⟩

theorem RgOn_dt (hu : RgOn k (j+1) T X u r) (hc : u.ClassOn 1 T X) (hT : Span T) :
    RgOn k j T X u.dt r :=
  ((RgOn_dt_iff hc hT).mp hu).2

end

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {k : ℕ} {r : ℝ}

private theorem cube_pd_aux {n : ℕ} {s : Set (V n)} {f : V n → E}
    (hf : ofNorm.cube (k+1) s f r) (hc : ∀ x ∈ s, ContDiffAt ℝ 1 f x)
    (hs : Ultra.CubeDomain s) (a : Fin n) :
    ofNorm.cube k s (pd a f) r := by
  have d : ofNorm.cube k s (fderiv ℝ f) r := by
    have hc' : ContDiffOn ℝ 1 f s := fun x hx => (hc x hx).contDiffWithinAt
    refine cube_congr (f := fderivWithin ℝ f s) (cube_ofNorm_iff.mpr ⟨hf.1, ?_⟩) ?_
    · simpa only [div_one] using (cube_ofNorm_iff.mp hf).2.derivWithin
        zero_lt_one zero_lt_one hs (hc'.differentiableOn (by decide))
        (hc'.continuousOn_fderivWithin hs.uniqueDiffOn le_rfl)
    · exact fun x hx => fderivWithin_eq_fderiv (hs.uniqueDiffOn _ hx)
        ((hc x hx).differentiableAt (by decide))
  rw [← one_mul r]
  refine cube_map (ContinuousLinearMap.apply ℝ E (Pi.single a 1 : V n))
    ⟨zero_le_one, fun L _ hL => ?_⟩ d
  exact (L.le_opNorm _).trans (by rw [Pi.norm_single, norm_one, mul_one, one_mul]; exact hL)

theorem cube_pd {n : ℕ} {s : Set (V n)} {f : V n → E}
    (hf : ofNorm.cube (k+1) s f r) (hc : ContDiffOn ℝ 1 f s) (hs : IsOpen s) (a : Fin n) :
    ofNorm.cube k s (pd a f) r :=
  cube_pd_aux hf (fun _ hx => hc.contDiffAt (hs.mem_nhds hx)) (.inl hs) a

variable {u : Ground E} {T : Set ℝ} {X : Set (V 3)}

theorem IsoOn_derivSlice (hu : IsoOn (k+1) T X u r) (hc : u.ClassOn 1 T X)
    (hT : Span T) (hX : IsOpen X) (hv : Convex ℝ X) (a) :
    IsoOn k T X (u.derivSlice a) r :=
  cube_congr (cube_pd_aux hu (fun _ hz => hc.at hz) (hT.cubeDomain_slabOn hX hv) a)
    fun _ hz => (uncurry_derivSlice_eq ((hc.at hz).differentiableAt (by decide)) a).symm

theorem IsoOn_j1 (hu : IsoOn (k+1) T X u r) (hc : u.ClassOn 1 T X)
    (hT : Span T) (hX : IsOpen X) (hv : Convex ℝ X) :
    IsoOn k T X u.j1 r :=
  IsoOn_prod_iff.mpr ⟨IsoOn_of_le hu (by omega), IsoOn_pi_iff.mpr ⟨hu.1, fun i =>
    IsoOn_congr (IsoOn_derivSlice hu hc hT hX hv i)
      fun _ ht _ hx => (hc.grad ht hx i).symm⟩⟩

theorem IsoOn_j2 (hu : IsoOn (k+2) T X u r) (hc : u.ClassOn 2 T X)
    (hT : Span T) (hX : IsOpen X) (hv : Convex ℝ X) :
    IsoOn k T X u.j2 r := by
  have hc' := hc.of_le (by decide : 1 ≤ 2)
  refine IsoOn_prod_iff.mpr ⟨IsoOn_of_le (IsoOn_j1 hu hc' hT hX hv) (by omega),
    IsoOn_pi_iff.mpr ⟨hu.1, fun a => IsoOn_pi_iff.mpr ⟨hu.1, fun b => ?_⟩⟩⟩
  exact IsoOn_congr (IsoOn_derivSlice (IsoOn_derivSlice hu hc' hT hX hv b)
    (hc.derivSlice b) hT hX hv a) fun _ ht _ hx => (hc.hess ht hx a b).symm

theorem Iso_derivSlice (hu : Iso (k+1) T u r) (hc : u.Class 1 T) (hT : Span T) (a) :
    Iso k T (u.derivSlice a) r := by
  rw [← IsoOn_univ] at hu ⊢
  exact IsoOn_derivSlice hu hc.onSpace hT isOpen_univ (convex_univ) a

theorem Iso_j1 (hu : Iso (k+1) T u r) (hc : u.Class 1 T) (hT : Span T) :
    Iso k T u.j1 r := by
  rw [← IsoOn_univ] at hu ⊢
  exact IsoOn_j1 hu hc.onSpace hT isOpen_univ convex_univ

theorem Iso_j2 (hu : Iso (k+2) T u r) (hc : u.Class 2 T) (hT : Span T) :
    Iso k T u.j2 r := by
  rw [← IsoOn_univ] at hu ⊢
  exact IsoOn_j2 hu hc.onSpace hT isOpen_univ convex_univ

end

end Ground
end

/-! ## Slice estimates on wave operators -/

section
namespace Micro
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Micro

open Set Filter Topology Branching.WJ SmoothBranching.WJ Branching.Ground SmoothBranching.Ground
open scoped Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

/-- Deterministic slice estimates for the physical wave operators.

In some estimates, we allow taking the input jet size very weakly,
while assuming qualitative spatial regularity. -/
class WaveRegAPI : Prop where

  bd_physAccel_para {I K : Type} [Fintype I] [NormedRing K]
    [NormedAlgebra ℝ K] [FiniteDimensional ℝ K]
    (st st' : Stencil 3) (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ p : ℕ, ∀ {c d : ParaCfg 3}, c.stencil = st → d.stencil = st' →
      ∀ {l : V 3 → LC I K} {j A B}, TorBall (sob 6) l A → TorBall (sob s) j B →
      (torGauge (sob 5)).mem j →
      TorBall (sob s) ((WaveChoice.para c d).physAccel l j)
        (C * (c.scale + d.scale)^p * A * B)

  bd_physAccel_actual {I K : Type} [Fintype I] [NormedRing K]
    [NormedAlgebra ℝ K] [FiniteDimensional ℝ K]
    {s : ℝ} (hs : 5 ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ {l : V 3 → LC I K} {j A B},
      TorBall (sob s) l A → TorBall (sob s) j B →
      TorBall (sob s) (WaveChoice.actual.physAccel l j) (C * A * B)

  bd_physAccel_diff {I K : Type} [Fintype I] [NormedRing K]
    [NormedAlgebra ℝ K] [FiniteDimensional ℝ K]
    (st st' : Stencil 3) {r s t : ℝ} (hg : ParaGain 3 r s t 0) :
    ∃ C : ℝ, 0 < C ∧ ∃ p : ℕ, ∀ {c d : ParaCfg 3}, c.stencil = st → d.stencil = st' →
      ∀ {l : V 3 → LC I K} {j A B}, TorBall (sob r) l A → TorBall (sob s) j B →
      (torGauge (sob 5)).mem j →
      TorBall (sob t) (WaveChoice.actual.physAccel l j - (WaveChoice.para c d).physAccel l j)
        (C * (c.scale + d.scale)^p * A * B)

  tendsto_physAccel {I K : Type} [Fintype I] [NormedRing K]
    [NormedAlgebra ℝ K] [FiniteDimensional ℝ K]
    (c : WaveChoice 3) {Z : Type} {q : Filter Z}
    {l : Z → V 3 → LC I K} {j : Z → V 3 → Jet2 (I → K)} {l₀ j₀ A B}
    (bl : ∀ᶠ z in q, TorBall (sob 7) (l z) A) (bj : ∀ᶠ z in q, TorBall (sob 6) (j z) B)
    (hl : Tendsto l q (𝓝 l₀)) (hj : Tendsto j q (𝓝 j₀)) :
    Tendsto (fun z => c.physAccel (l z) (j z)) q (𝓝 (c.physAccel l₀ j₀))

namespace WaveChoice
open SmoothBranching.Micro.WaveChoice

export WaveRegAPI (bd_physAccel_para bd_physAccel_actual bd_physAccel_diff tendsto_physAccel)

variable {I K : Type} [Fintype I] [NormedRing K]
  [NormedAlgebra ℝ K] [FiniteDimensional ℝ K]

theorem op_slice (c : WaveChoice 3) (l : Ground (LC I K)) (u : Ground (I → K)) (t x) :
    c.op l u t x =
      -((l t x).a 0 0 • (u.j2 t x).2 0 0) - c.physAccel (l t) (u.j2x t) x := by
  rw [op_apply, resid_apply, Ground.j2x, physAccel_noTT]

theorem op_diff_slice (c c' : WaveChoice 3) (l : Ground (LC I K))
    (u : Ground (I → K)) (t) :
    c.op l u t - c'.op l u t =
      c'.physAccel (l t) (u.j2x t) - c.physAccel (l t) (u.j2x t) := by
  funext x
  rw [Pi.sub_apply, op_slice, op_slice, sub_sub_sub_cancel_left, Pi.sub_apply]

variable [WaveRegAPI]

theorem physAccel_diff_actual (c : WaveChoice 3) {r s t : ℝ} (hg : ParaGain 3 r s t 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ {l : V 3 → LC I K} {j A B},
      TorBall (sob r) l A → TorBall (sob s) j B → (torGauge (sob 5)).mem j →
      TorBall (sob t) (actual.physAccel l j - c.physAccel l j) (C*A*B) := by
  cases c with
  | actual =>
    refine ⟨1,zero_lt_one,fun hl hj _ => ?_⟩
    rw [sub_self, one_mul]
    exact TorBall.zero_of_nonneg (mul_nonneg hl.nonneg hj.nonneg)
  | para c d =>
    obtain ⟨_,hc,_,h⟩ := bd_physAccel_diff (I := I) (K := K) c.stencil d.stencil hg
    exact ⟨_,mul_pos hc (pow_pos (add_pos c.scale_pos d.scale_pos) _), h rfl rfl⟩

variable [RegAPI]

theorem diff_actual (c : WaveChoice 3) {r s t : ℝ} (hg : ParaGain 3 r (s-2) t 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : Set ℝ} {l : Ground (LC I K)} {u : Ground (I → K)} {A B},
      u.Class 2 T → WS r 0 T l A →
      WS s 0 T u B → WS (s-1) 0 T u.dt B →
      (WS 8 0 T).mem u → (WS 7 0 T).mem u.dt →
      WS t 0 T (c.op l u - actual.op l u) (C*A*B) := by
  obtain ⟨C,hC,h⟩ := c.physAccel_diff_actual (I := I) (K := K) hg
  refine ⟨C,hC,?_⟩
  rintro T l u A B hc hl hu hd ⟨a,ha⟩ ⟨b,hb⟩
  have hj := WS_j2x (s := s-2) (by simpa using hu) (WS_of_le hd (by linarith) le_rfl) hc
  have hj' : WS 5 0 T u.j2x (max a b) := WS_j2x
    (WS_valid.mono (WS_of_le ha (by norm_num) le_rfl) (le_max_left ..))
    (WS_valid.mono (WS_of_le hb (by norm_num) le_rfl) (le_max_right ..)) hc
  refine WS_zero_iff.mpr ⟨mul_nonneg (mul_nonneg hC.le hl.1) hu.1, fun y hy => ?_⟩
  rw [Pi.sub_apply, op_diff_slice]
  exact h (WS_apply hl hy) (WS_apply hj hy) ⟨_,WS_apply hj' hy⟩

variable {T : Set ℝ} {l : Ground (LC I K)} {u : Ground (I → K)}

omit [RegAPI] in
theorem continuousOn_physAccel (c : WaveChoice 3)
    {j : Ground (Jet2 (I → K))} (hl : ContinuousOn l T) (hj : ContinuousOn j T)
    (bl : (WS 7 0 T).mem l) (bj : (WS 6 0 T).mem j) :
    ContinuousOn (fun t => c.physAccel (l t) (j t)) T := by
  obtain ⟨_,bl⟩ := bl
  obtain ⟨_,bj⟩ := bj
  exact fun t ht => WaveRegAPI.tendsto_physAccel c
    (mem_of_superset self_mem_nhdsWithin fun _ => WS_apply bl)
    (mem_of_superset self_mem_nhdsWithin fun _ => WS_apply bj) (hl t ht) (hj t ht)

theorem continuousOn_op (c : WaveChoice 3)
    (hl : ContinuousOn l T) (hu : u.Class 2 T) (bl : (WS 7 0 T).mem l)
    (bu : (WS 8 0 T).mem u) (bd : (WS 7 0 T).mem u.dt) : ContinuousOn (c.op l u) T := by
  have jc : u.j2.Class 0 T := hu.j2
  have jct (x) : ContinuousOn (fun t => u.j2 t x) T :=
    fun _ ht => (jc.time ht x).continuousAt.continuousWithinAt
  have jxc : ContinuousOn u.j2x T :=
    continuousOn_pi.mpr fun x =>
      (WJ.noTT (E := I → K)).continuous_of_finiteDimensional.comp_continuousOn (jct x)
  obtain ⟨a,ha⟩ := bu
  obtain ⟨b,hb⟩ := bd
  have bj : WS 6 0 T u.j2x (max a b) := WS_j2x
    (WS_valid.mono (WS_of_le ha (by norm_num) le_rfl) (le_max_left ..))
    (WS_valid.mono (WS_of_le hb (by norm_num) le_rfl) (le_max_right ..)) hu
  have h := c.continuousOn_physAccel hl jxc bl ⟨_,bj⟩
  refine continuousOn_pi.mpr fun x => ?_
  have htt : ContinuousOn (fun t => (l t x).a 0 0) T :=
    (Matrix.entryLinearMap ℝ ℝ 0 0).continuous_of_finiteDimensional.comp_continuousOn
      (continuousOn_pi.mp hl x).fst
  simp only [op_slice]
  exact (htt.smul (continuousOn_pi.mp (continuousOn_pi.mp (jct x).snd 0) 0)).neg.sub
    (continuousOn_pi.mp h x)

end WaveChoice
end Micro
end

namespace Ground
open SmoothBranching SmoothBranching.Ground

open Branching.Micro SmoothBranching.Micro SmoothBranching.Gauge

variable [ParaPhysAPI] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] (st : Stencil 3) {s t : ℝ}

theorem WS_extendPhys (hs : 5 ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ {O}, IsOpen O → ∀ {j T} {u : Ground E} {r}, WS s j T u r →
      WS s j T (fun y => st.extendPhys O (u y)) (C*r) := by
  obtain ⟨C,hC,h⟩ := st.bd_extendPhys (E := E) (s := s) (by norm_num; exact hs)
  exact ⟨C,hC,fun {O} hO _ _ _ _ hu => cube_map (st.extendPhys O) ⟨hC.le,fun _ _ hx => h hO hx⟩ hu⟩

open Filter in
theorem Tri_extendPhys {j : ℕ} (hs : j + 5 ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ {O}, IsOpen O → ∀ {T} {u : Ground E} {r}, Tri s j T u r →
      Tri s j T (fun y => st.extendPhys O (u y)) (C*r) := by
  choose c hc hc' using fun i : Fin (j+1) =>
    WS_extendPhys (E := E) st (s := s-i)
      (by
        have : (i : ℝ) ≤ j := by exact_mod_cast Nat.le_of_lt_succ i.isLt
        linarith)
  have he : ∀ᶠ C : ℝ in atTop, ∀ i, c i ≤ C := eventually_all.mpr fun _ => eventually_ge_atTop _
  obtain ⟨C,hC,h⟩ := ((eventually_gt_atTop 0).and he).exists
  refine ⟨C,hC,fun hO _ _ _ hu => Tri_iff.mpr fun i hi => ?_⟩
  exact WS_valid.mono (hc' ⟨i, by omega⟩ hO (Tri_iff.mp hu i hi))
    (mul_le_mul_of_nonneg_right (h _) hu.1)

theorem Iso_extendPhys [RegAPI] (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {O}, IsOpen O → ∀ {T} {u : Ground E} {r},
      Iso (k+6) T u r → u.Per T → Iso k T (fun y => st.extendPhys O (u y)) (C*r) := by
  obtain ⟨A,hA,a⟩ := Iso_tri (E := E) (k+5)
  obtain ⟨B,hB,b⟩ := Tri_extendPhys (E := E) st (j := k) le_rfl
  obtain ⟨C,hC,c⟩ := Tri_iso (E := E) k
  refine ⟨C*(B*A), by positivity, fun hO _ _ _ hu hp => ?_⟩
  rw [mul_assoc, mul_assoc B]
  exact c (Tri_of_le (b hO (Tri_of_le (a hu hp) (by simp) (by omega))) (by linarith) le_rfl)

theorem WS_smoothPhys (ht : 5 ≤ t) (hle : s ≤ t) :
    ∃ C : ℝ, 0 < C ∧ ∀ k {j T} {u : Ground E} {r}, WS s j T u r →
      WS t j T (fun y => st.smoothPhys k (u y)) (C * dyad k ^ (t-s) * r) := by
  obtain ⟨C,hC,h⟩ := st.bd_smoothPhys (E := E) (by norm_num; exact ht) hle
  exact ⟨C,hC,fun k _ _ _ _ hu => cube_map (st.smoothPhys k)
    ⟨mul_nonneg hC.le (Real.rpow_nonneg (dyad_pos k).le _),fun _ _ hx => h k hx⟩ hu⟩

end Ground

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching
