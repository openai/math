module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationBridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory

/-!
# Tiling, transformations and calculus

Volume and lattice. First extend box manipulation to the full space by
cropping to suitable boxes.

Then prove a tiling formula: full volume obtained by periodizing (using the
full lattice) and integrating over a single cell. Proof via the bridge,
tiling a single large box.

Derive invariances for integration of periodic functions. We
produce them as periodizations via a partition of unity.

Also one-dimensional calculus arguments. Use Rolle and compactness to
obtain the mean value theorem, and derive both directions of FTC. Argue
differentiation under integrals with joint liftability of function and
derivative. Thus volume and periodic integrals of directional derivatives
vanish by translation invariance.

Finally we treat analytic arcs, only assuming pointwise analyticity and
integrable slices. The file finishes the proof of the integration contract.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false

public section
noncomputable section
open scoped FastAdd

section
namespace IntegrationProof
open Ultra ZBox
open Cart (Index coord)

/-! ## Transformations -/

variable [Zoom]
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
variable {C : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]

variable {a b : A}

theorem le_translate (h : Cart.LE a b) (t : A) : Cart.LE (a+t) (b+t) := by
  intro i; rw [coord_add, coord_add]; exact add_le_add (h i) le_rfl

theorem le_smul {c : K} (h : Cart.LE a b) (hc : 0 ≤ c) : Cart.LE (c • a) (c • b) := by
  intro i; rw [coord_smul, coord_smul]; exact mul_le_mul_of_nonneg_left (h i) hc

theorem ge_smul {c : K} (h : Cart.LE a b) (hc : c ≤ 0) : Cart.LE (c • b) (c • a) := by
  intro i; rw [coord_smul, coord_smul]; exact mul_le_mul_of_nonpos_left (h i) hc

theorem gridBox_sub : (gridBoxZ a b).set ⊆ gridZ.set := fun _ hx => hx.1

variable {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
variable [GenericTheory]

section
variable {β S : Type} [Zero β] [Reps β S] {f : A → β}

theorem box_cover (hf : IntegrableZ f volumeZ) :
    ∃ a b, Cart.LE a b ∧ ∀ x, f x ≠ 0 → x ∈ (boxZ a b).set :=
  let ⟨_,hr,hs⟩ := bound_radius hf
  ⟨_, _, cb_le hr.le, fun x hx => cb_of_size (hs x (Set.mem_univ _) hx).le⟩

theorem grid_cover (hf : IntegrableZ f gridZ) :
    ∃ a b, ∀ x, CartInt x → f x ≠ 0 → x ∈ (gridBoxZ a b).set :=
  let ⟨_,_,hs⟩ := bound_radius hf
  ⟨_, _, fun x hi hx => gb_of_size hi (hs x hi hx).le⟩

end

variable {S : Type} [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]

section
variable {f : A → B}

theorem volumeZ_translate [FilterTheory] (t : A) (hf : IntegrableZ f volumeZ) :
    ∫ᶻ x, f (x+t) = integralZ volumeZ f := by
  obtain ⟨a,b,hab,h⟩ := box_cover hf
  rw [volumeZ_eq_boxZ hf.lifts hab h, volumeZ_eq_boxZ
    ((LiftsOn.id.add (.const t)).post hf.lifts) (le_translate hab (-t))]
  · rw [boxZ_translate (hf.lifts.restrict _), neg_add_cancel_right, neg_add_cancel_right]
  · intro x hx
    have := plus_box (h _ hx) (-t)
    rwa [add_neg_cancel_right] at this

theorem gridZ_translate {t : A} (hf : IntegrableZ f gridZ) (ht : CartInt t) :
    ∫ᶻ x, f (x+t) ∂gridZ = integralZ gridZ f := by
  obtain ⟨a,b,h⟩ := grid_cover hf
  rw [gridZ_eq_gridBoxZ hf.lifts h, gridZ_eq_gridBoxZ (a:=a + -t) (b:=b + -t)
    (hf.lifts.comp (LiftsOn.id.add (.const t)) (fun _ hi => CartInt.add hi ht))]
  · rw [gridBoxZ_translate (hf.lifts.mono gridBox_sub) ht, neg_add_cancel_right, neg_add_cancel_right]
  · intro x hi hx
    have := plus_grid (h _ (hi.add ht) hx) ht.neg
    rwa [add_neg_cancel_right] at this

theorem gridZ_neg (hf : IntegrableZ f gridZ) :
    ∫ᶻ x, f (-x) ∂gridZ = integralZ gridZ f := by
  obtain ⟨a,b,h⟩ := grid_cover hf
  rw [gridZ_eq_gridBoxZ hf.lifts h, gridZ_eq_gridBoxZ (a:=-b) (b:=-a)
    (hf.lifts.comp LiftsOn.id.neg (fun _ hi => CartInt.neg hi))]
  · rw [gridBoxZ_neg (hf.lifts.mono gridBox_sub), neg_neg, neg_neg]
  · intro x hi hx
    have := neg_grid (h _ hi.neg hx)
    rwa [neg_neg] at this

theorem volumeZ_scale [FilterTheory] {c : K} (hf : IntegrableZ f volumeZ) (hc : c ≠ 0) :
    (|c| ^ Nat.card (Index A)) • (∫ᶻ x, f (c • x)) = integralZ volumeZ f := by
  obtain ⟨a,b,hab,h⟩ := box_cover hf
  have hl : Lifts (fun x => f (c • x)) := ((LiftsOn.const c).smul .id).post hf.lifts
  have hs (x) (hx : f (c • x) ≠ 0) : x ∈ (boxZ (c⁻¹ • a) (c⁻¹ • b)).set := by
    have := scale_box (h _ hx) c⁻¹
    rwa [inv_smul_smul₀ hc] at this
  rw [volumeZ_eq_boxZ hf.lifts hab h]
  rcases le_total 0 c with h | h
  · rw [abs_of_nonneg h, volumeZ_eq_boxZ hl (le_smul hab (inv_nonneg.mpr h)) hs,
      boxZ_scale (hf.lifts.restrict _), smul_inv_smul₀ hc, smul_inv_smul₀ hc]
  · rw [abs_of_nonpos h, volumeZ_eq_boxZ hl (ge_smul hab (inv_nonpos.mpr h))
      (fun x hx => by rw [box_set_comm]; exact hs x hx)]
    rw [box_reverse (hl.restrict _), smul_smul, ← mul_pow, mul_neg_one, neg_neg,
      boxZ_scale (hf.lifts.restrict _), smul_inv_smul₀ hc, smul_inv_smul₀ hc]

end

variable {T : Type} [Reps C T] [AddCommGroup T] [Module ℝ T] [RepsCart C T]

section
variable {e : A → B} {f : B → C}
include R

theorem volumeZ_reindex [FilterTheory] (he : Cart.Reindex e) (hf : IntegrableZ f volumeZ) :
    ∫ᶻ x, f (e x) = integralZ volumeZ f := by
  obtain ⟨a,b,hab,h⟩ := box_cover hf
  obtain ⟨a,rfl⟩ := he.bijective.2 a
  obtain ⟨b,rfl⟩ := he.bijective.2 b
  rw [volumeZ_eq_boxZ hf.lifts hab h, volumeZ_eq_boxZ (he.lifts.post hf.lifts)
    (he.le_iff.mp hab) (fun _ hx => he.mem_uIcc_iff.mp (h _ hx))]
  exact boxZ_reindex he (hf.lifts.restrict _)

theorem gridZ_reindex (he : Cart.Reindex e) (hf : IntegrableZ f gridZ) :
    ∫ᶻ x, f (e x) ∂gridZ = integralZ gridZ f := by
  obtain ⟨a,b,h⟩ := grid_cover hf
  obtain ⟨a,rfl⟩ := he.bijective.2 a
  obtain ⟨b,rfl⟩ := he.bijective.2 b
  rw [gridZ_eq_gridBoxZ hf.lifts h, gridZ_eq_gridBoxZ
    (hf.lifts.comp (he.lifts.restrict _) (fun _ hi => he.cartInt_iff.mpr hi))
    (fun _ hi hx => he.mem_gridBox_iff.mp (h _ (he.cartInt_iff.mpr hi) hx))]
  exact gridBoxZ_reindex he (hf.lifts.mono gridBox_sub)

end

theorem crop_pair {α R β S : Type} [Reps α R] [Reps β S]
    {μ μ' : MeasureZ α} {ν ν' : MeasureZ β}
    {s : Set α} {t : Set β} (h : μ.Crop s μ') (k : ν.Crop t ν')
    {f : α → β → C} (hf : LiftsOn (Function.uncurry f) (μ.set ×ˢ ν.set))
    (hs : ∀ x ∈ μ.set, ∀ y ∈ ν.set, f x y ≠ 0 → x ∈ s ∧ y ∈ t) :
    (∫ᶻ x, (∫ᶻ y, f x y ∂ν') ∂μ') = ∫ᶻ x, (∫ᶻ y, f x y ∂ν) ∂μ := by
  have := k.finite
  rw [← h.integral ((hf.mono (Set.prod_mono .rfl k.subset)).integralZ_finite)]
  · exact integralZ_congr fun x hx =>
      (k.integral (hf.comp ((LiftsOn.const x).pair .id) (fun _ hy => ⟨hx,hy⟩))
        (fun y hy e => (hs x hx y hy e).2)).symm
  · intro x hx he
    by_contra hn
    apply he
    rw [← integralZ_zero ν']
    exact integralZ_congr fun y hy => not_not.mp fun ne => hn (hs x hx y (k.subset hy) ne).1

variable {f : A × B → C}

theorem volumeZ_prod [FilterTheory] (hf : IntegrableZ f volumeZ) :
    integralZ volumeZ f = ∫ᶻ x, ∫ᶻ y, f (x,y) := by
  obtain ⟨a,b,hab,h⟩ := box_cover hf
  rw [volumeZ_eq_boxZ hf.lifts hab h, boxZ_prod (hf.lifts.restrict _)]
  rw [boxZ_set_prod] at h
  obtain ⟨ha,hb⟩ := Cart.le_prod.mp hab
  exact crop_pair (crop_volume ha .rfl) (crop_volume hb .rfl)
    (hf.lifts.restrict _) (fun x _ y _ => h (x,y))

theorem gridZ_prod (hf : IntegrableZ f gridZ) :
    integralZ gridZ f = ∫ᶻ x, (∫ᶻ y, f (x,y) ∂gridZ) ∂gridZ := by
  obtain ⟨a,b,h⟩ := grid_cover hf
  rw [gridZ_eq_gridBoxZ hf.lifts h, gridBoxZ_prod (hf.lifts.mono gridBox_sub)]
  rw [gridBoxZ_set_prod] at h
  refine crop_pair (crop_grid .rfl) (crop_grid .rfl) ?_
    (fun x hx y hy => h (x,y) (cartInt_prod.mpr ⟨hx,hy⟩))
  rw [← gridZ_set_prod]
  exact hf.lifts

end IntegrationProof
end

section
namespace IntegrationProof
open Ultra ZBox
open Cart (Index coord)

open MeasureTheory Filter

/-! ## Tiling unit cubes -/

section
variable {ι : Type} {u v : ι → ℤ} {x : ι → ℝ}

@[expose] def tiles (u v : ι → ℤ) : Set (ι → ℝ) :=
  Set.univ.pi fun i => Set.Ico (u i) (↑(v i) + 1)

theorem mem_tiles :
    x ∈ tiles u v ↔ (fun i => ⌊x i⌋) ∈ Set.Icc u v := by
  rw [tiles, Set.mem_univ_pi]
  refine Iff.trans (forall_congr' fun i => ?_) forall_and
  rw [Set.mem_Ico, Int.le_floor, ← Int.lt_add_one_iff (a:=⌊x i⌋), Int.floor_lt,
    Int.cast_add, Int.cast_one]

theorem mem_tile :
    x ∈ tiles u u ↔ (fun i => ⌊x i⌋) = u :=
  mem_tiles.trans (by rw [Set.Icc_self, Set.mem_singleton_iff])

variable [Fintype ι]

theorem tiles_ae (u v : ι → ℤ) :
    tiles u v =ᵐ[volume] Set.Icc (castPi u) (castPi v + 1) :=
  Measure.univ_pi_Ico_ae_eq_Icc

variable {g : (ι → ℝ) → ℝ}

theorem shift_integrable (hg : Integrable g) (t : ι → ℝ) : Integrable (fun x => g (x + t)) :=
  (measurePreserving_add_right volume t).integrable_comp_of_integrable hg

theorem unit_shift (t : ι → ℝ) :
    (∫ x in Set.Icc t (t+1), g x) = ∫ x in Set.Icc 0 1, g (x+t) := by
  have e : (fun x => x+t) ⁻¹' Set.Icc t (t+1) = Set.Icc 0 1 :=
    Set.ext fun x => by
      rw [Set.mem_preimage, Set.mem_Icc, Set.mem_Icc,
        le_add_iff_nonneg_left, add_comm t 1, add_le_add_iff_right]
  rw [← e]
  exact ((measurePreserving_add_right volume t).setIntegral_preimage_emb
    (MeasurableEquiv.addRight t).measurableEmbedding g _).symm

variable [DecidableEq ι]

theorem tiles_cover (u v : ι → ℤ) :
    tiles u v = ⋃ z ∈ Finset.Icc u v, tiles z z := by
  ext x
  rw [mem_tiles, Set.mem_iUnion₂]
  constructor
  · exact fun h => ⟨_,Finset.mem_Icc.mpr h,mem_tile.mpr rfl⟩
  · rintro ⟨z,hz,hx⟩
    rw [mem_tile.mp hx]; exact Finset.mem_Icc.mp hz

@[expose] def tileSum (u v : ι → ℤ) (g : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ z ∈ Finset.Icc u v, g (x + castPi z)

theorem tileSum_integrable (u v : ι → ℤ) (hg : Integrable g) :
    Integrable (tileSum u v g) :=
  integrable_finsetSum _ fun _ _ => shift_integrable hg _

theorem tile_integral (u v : ι → ℤ) (hg : Integrable g) :
    (∫ x in Set.Icc (castPi u) (castPi v + 1), g x) =
      ∫ x in Set.Icc 0 1, tileSum u v g x := by
  unfold tileSum
  rw [integral_finsetSum _ (fun _ _ => (shift_integrable hg _).integrableOn),
    ← setIntegral_congr_set (tiles_ae ..), tiles_cover, integral_biUnion_finset]
  · exact Finset.sum_congr rfl (fun _ _ => (setIntegral_congr_set (tiles_ae ..)).trans (unit_shift _))
  · exact fun _ _ => .univ_pi (fun _ => measurableSet_Ico)
  · exact fun _ _ _ _ ne => Set.disjoint_left.mpr fun _ hx hy =>
      ne ((mem_tile.mp hx).symm.trans (mem_tile.mp hy))
  · exact fun _ _ => hg.integrableOn

end

variable [Zoom]
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
variable {C : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]

variable [GenericTheory]

variable {a b : A}

omit [GenericTheory] in
theorem tile_mem {x z : A} (hx : x ∈ unitZ.set) (hz : z ∈ (gridBoxZ a b).set) :
    x + z ∈ (boxZ a (b + Cart.one)).set := by
  intro i
  rw [coord_add, coord_add, Cart.coord_one, Set.mem_uIcc]
  have hi := mem_unitZ_set.mp hx i
  rw [add_comm (coord x i)]
  exact .inl ⟨(hz.2.1 i).trans (le_add_of_nonneg_right hi.1), add_le_add (hz.2.2 i) hi.2⟩

theorem model_tile [Fintype (Index A)] [DecidableEq (Index A)] {u v : Hy (Index A → ℤ)}
    {f : A → K} {g : Hy ((Index A → ℝ) → ℝ)} (h : Ends a b u v)
    (hg : CModels f g (boxZ a (b + Cart.one)).set) :
    CModels (fun x => ∫ᶻ z, f (x + z) ∂gridBoxZ a b) (tileSum u v g) unitZ.set := by
  intro x hx y hy
  refine reads_grid h (g:=fun i => g (y + castPi i)) ?_
  intro z hz i hi
  refine hg (tile_mem hx hz) ?_
  rw [LinearEquiv.map_add]
  exact hy.add hi.reads

section
variable {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
variable {S : Type} [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]

theorem tile_box [FilterTheory] {f : A → B} (ha : CartInt a) (hb : CartInt b) (hab : Cart.LE a b)
    (hf : LiftsOn f (boxZ a (b + Cart.one)).set) :
    integralZ (boxZ a (b + Cart.one)) f =
      ∫ᶻ x, (∫ᶻ z, f (x + z) ∂gridBoxZ a b) ∂unitZ := by
  classical
  let := Fintype.ofFinite (Index A)
  obtain ⟨u,hu⟩ := zrep ha
  obtain ⟨v,hv⟩ := zrep hb
  have hr : Reads (coord (b + Cart.one)) (castPi v + 1) := by
    rw [LinearEquiv.map_add]; exact hv.reads.add reads_cone
  have hle : Ev (castPi u ≤ castPi v + 1) := ev_all fun i =>
    ((hu i).ev_lt (hr i) ((hab i).trans_lt (by
      rw [coord_add, Cart.coord_one]; exact lt_add_one _))).mono fun h => h.le
  refine coord.injective (funext fun i => ?_)
  simp only [Cart.coord_integralZ]
  obtain ⟨g,hg,_,hi⟩ := continuous_model (hf.coord.apply i)
  have hr' := box_ordered reads_czero reads_cone (.of_forall (fun _ => zero_le_one))
    (model_tile (ends_exact hu hv) hg) (hi.mono fun h => tileSum_integrable u v h)
  exact (box_ordered hu.reads hr hle hg hi).eq hr' (hi.mono fun h => tile_integral u v h)

end

theorem size_unit {x : A} (hx : x ∈ unitZ.set) : Cart.size x ≤ 1 :=
  Cart.size_le_iff.mpr ⟨zero_le_one, fun i =>
    let h := mem_unitZ_set.mp hx i
    (abs_of_nonneg h.1).trans_le h.2⟩

theorem size_of_add {x z : A} {r s : K} (hx : Cart.size x ≤ r) (h : Cart.size (x+z) ≤ s) :
    Cart.size z ≤ r + s := by
  have hz := Cart.size_add_le (-x) (x+z)
  rw [neg_add_cancel_left, Cart.size_neg] at hz
  exact hz.trans (add_le_add hx h)

omit [GenericTheory] in
theorem int_const {t : K} (ht : IntK t) : CartInt (Cart.const t : A) := by
  intro i; rw [Cart.coord_const]; exact ht

omit [GenericTheory] in
theorem le_one_more (h : Cart.LE a b) : Cart.LE a (b + Cart.one) := by
  intro i; rw [coord_add, Cart.coord_one]; exact (h i).trans (le_add_of_nonneg_right zero_le_one)

omit [GenericTheory] in
theorem one_more (h : Cart.LE a b) :
    (boxZ a b).set ⊆ (boxZ a (b + Cart.one)).set :=
  fun _ hx => let ⟨hl,hu⟩ := (Cart.mem_uIcc_of_le h).mp hx
              (Cart.mem_uIcc_of_le (le_one_more h)).mpr ⟨hl,le_one_more hu⟩

variable {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
variable {S : Type} [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
variable {f : A → B}

theorem volumeZ_tile [FilterTheory] (hf : IntegrableZ f volumeZ) :
    integralZ volumeZ f = ∫ᶻ x, (∫ᶻ z, f (x + z) ∂gridZ) ∂unitZ := by
  obtain ⟨r,hr,h⟩ := bound_radius hf
  have hs x hx := (h x (Set.mem_univ _) hx).le
  let n := ceilK (1+r)
  have hn : IntK n := ceil_int _
  have hrn : 1+r ≤ n := (ceil_le_iff hn).mp le_rfl
  have hrn' : r ≤ n := (le_add_of_nonneg_left zero_le_one).trans hrn
  have hle := cb_le (A:=A) (hr.le.trans hrn')
  rw [volumeZ_eq_boxZ hf.lifts (le_one_more hle)
      (fun x hx => one_more hle (cb_of_size ((hs x hx).trans hrn'))),
    tile_box (int_const hn.neg) (int_const hn) hle (hf.lifts.restrict _)]
  exact integralZ_congr fun x hx =>
    (grid_cube (((LiftsOn.const x).add .id).post hf.lifts) fun _ _ hz =>
      (size_of_add (size_unit hx) (hs _ hz)).trans hrn).symm

theorem lifts_gridZ_periodize (hf : IntegrableZ f volumeZ) :
    Lifts (fun x => ∫ᶻ z, f (x+z) ∂gridZ) := by
  obtain ⟨_,_,h⟩ := bound_radius hf
  refine LiftsOn.of_price fun p => LiftsOn.integralZ
    (f:=fun x z => f (x+z)) ((LiftsOn.id.fst.add LiftsOn.id.snd).post hf.lifts) ?_
  obtain ⟨q,hq⟩ := exists_lt p
  exact ⟨_, (gb _).compact_set, gb_sub, fun _ hx _ hi hz =>
    gb_of_size hi (size_of_add (size_lt_mon hx.2 hq).le (h _ (Set.mem_univ _) hz).le)⟩

end IntegrationProof
end

section
namespace IntegrationProof
open Ultra ZBox
open Cart (Index coord)

/-! ## Periodic functions -/

variable [Zoom]
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
variable {C : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]

@[expose] def periodize (f : A → B) (x : A) : B := ∫ᶻ z, f (x+z) ∂gridZ

theorem shift_unit (x : A) : ∃ z, CartInt z ∧ x + z ∈ unitZ.set := by
  let z := (coord (A:=A)).symm (fun i => -(coord x i).floor)
  have e : coord z = fun i => -(coord x i).floor := coord.apply_symm_apply _
  refine ⟨z, fun i => ?_,mem_unitZ_set.mpr fun i => ?_⟩
  · rw [e]; exact (IntK.floor _).neg
  · rw [coord_add, e, ← sub_eq_add_neg]
    exact ⟨sub_nonneg.mpr (K.floor_le _), sub_le_iff_le_add'.mpr (K.lt_floor_add_one _).le⟩

variable {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
variable [GenericTheory]

section

variable {β S : Type} [Zero β] [Reps β S] {f : A → β}

theorem integrable_of_size {r : K} (hf : Lifts f) (hs : ∀ x, f x ≠ 0 → Cart.size x ≤ r) :
    IntegrableZ f volumeZ :=
  ⟨hf, _, (cb r).compact_set, Set.subset_univ _, fun x _ hx => cb_of_size (hs x hx)⟩

theorem integrable_add (hf : IntegrableZ f volumeZ) (t : A) :
    IntegrableZ (fun x => f (t + x)) volumeZ :=
  let ⟨_,_,h⟩ := bound_radius hf
  integrable_of_size (((LiftsOn.const t).add .id).post hf.lifts)
    (fun _ hx => size_of_add le_rfl (h _ (Set.mem_univ _) hx).le)

theorem integrable_reflect (hf : IntegrableZ f volumeZ) :
    IntegrableZ (fun x => f (-x)) volumeZ :=
  let ⟨_,_,h⟩ := bound_radius hf
  integrable_of_size (LiftsOn.id.neg.post hf.lifts)
    (fun x hx => (Cart.size_neg x).symm.trans_le (h _ (Set.mem_univ _) hx).le)

theorem integrable_grid (hf : IntegrableZ f volumeZ) : IntegrableZ f gridZ :=
  let ⟨hl,p,hp⟩ := integrableZ_volumeZ.mp hf
  integrableZ_gridZ.mpr ⟨hl.restrict _, p, fun x _ => hp x⟩

end

theorem periodize_positive : ∃ g : A → K, IntegrableZ g volumeZ ∧ ∀ x, 0 < periodize g x := by
  obtain ⟨c,hc⟩ := exists_gt (1 : K)
  let g (x : A) := max 0 (c - Cart.size x)
  have hi : IntegrableZ g volumeZ := integrable_of_size (r:=c)
    ((LiftsOn.const _).max ((LiftsOn.const c).sub Cart.lifts_size))
    (fun _ hx => le_of_not_ge fun h => hx (max_eq_left (sub_nonpos.mpr h)))
  refine ⟨g,hi,fun x => ?_⟩
  obtain ⟨z,hz,h⟩ := shift_unit x
  have hp : 0 < g (x+z) := lt_max_of_lt_right (sub_pos.mpr ((size_unit h).trans_lt hc))
  exact hp.trans_le (le_gridZ (x:=z) (f:=fun y => g (x+y))
    (integrable_grid (integrable_add hi x))
    (fun _ _ => le_max_left ..) hz)

variable {S : Type} [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
variable {f : A → B}

theorem periodic_periodize (hf : IntegrableZ f volumeZ) : PeriodicZ (periodize f) := by
  intro x t ht
  refine Eq.trans ?_ (gridZ_translate (integrable_grid (integrable_add hf x)) ht)
  exact integralZ_congr fun z _ => by rw [add_assoc, add_comm t z]

theorem exists_periodize (hp : PeriodicZ f) (hf : Lifts f) :
    ∃ h : A → B, IntegrableZ h volumeZ ∧ f = periodize h := by
  obtain ⟨g,hg,hpos⟩ := periodize_positive (A:=A)
  let u x := (periodize g x)⁻¹ • f x
  have hu : Lifts u :=
    ((lifts_gridZ_periodize hg).inv (fun x _ => (hpos x).ne')).smul hf
  have hup : PeriodicZ u := by
    intro x z hz
    dsimp only [u]
    rw [hp x z hz, periodic_periodize hg x z hz]
  refine ⟨fun x => g x • u x, hg.smul_right hu, (funext fun x => ?_).symm⟩
  calc
    _ = ∫ᶻ z, g (x+z) • u x ∂gridZ := integralZ_congr fun z hz => by beta_reduce; rw [hup x z hz]
    _ = periodize g x • u x := integralZ_smul_const ..
    _ = f x := smul_inv_smul₀ (hpos x).ne' _

variable [FilterTheory]

theorem unit_periodize (hf : IntegrableZ f volumeZ) :
    integralZ unitZ (periodize f) = integralZ volumeZ f :=
  (volumeZ_tile hf).symm

theorem unitZ_translate (t : A) (hp : PeriodicZ f) (hf : Lifts f) :
    ∫ᶻ x, f (x+t) ∂unitZ = integralZ unitZ f := by
  obtain ⟨g,hg,rfl⟩ := exists_periodize hp hf
  have e : (fun x => periodize g (x+t)) = periodize (fun x => g (t+x)) :=
    funext fun x => integralZ_congr fun z _ =>
      congrArg g ((congrArg (· + z) (add_comm x t)).trans (add_assoc ..))
  rw [e, unit_periodize (integrable_add hg t), unit_periodize hg]
  exact (integralZ_congr (fun x _ => congrArg g (add_comm t x))).trans (volumeZ_translate t hg)

theorem unitZ_neg (hp : PeriodicZ f) (hf : Lifts f) :
    ∫ᶻ x, f (-x) ∂unitZ = integralZ unitZ f := by
  obtain ⟨g,hg,rfl⟩ := exists_periodize hp hf
  have e : (fun x => periodize g (-x)) = periodize (fun x => g (-x)) := by
    funext x
    refine (gridZ_neg (integrable_grid (integrable_add hg (-x)))).symm.trans ?_
    exact integralZ_congr fun z _ => congrArg g (neg_add x z).symm
  rw [e, unit_periodize (integrable_reflect hg), unit_periodize hg]
  simpa only [neg_one_smul, abs_neg, abs_one, one_pow, one_smul]
    using volumeZ_scale hg (neg_ne_zero.mpr one_ne_zero)

end IntegrationProof
end

section
namespace IntegrationProof
open Ultra ZBox
open Cart (Index coord)

open Filter

/-! ## Intervals and the mean value theorem -/

section

variable [Zoom] {a b x : K} {s : Set K}

theorem near_icc (h : x ∈ Set.Ioo a b) : NearZ x (Set.Icc a b) := by
  obtain ⟨p,hp⟩ := exists_mon_lt (lt_min (sub_pos.mpr h.1) (sub_pos.mpr h.2))
  refine ⟨p, fun y hy => ?_⟩
  have ⟨hl,hu⟩ := lt_min_iff.mp ((mem_disc.mp hy).abs_lt_mon.trans hp)
  rw [abs_sub_comm] at hl
  exact ⟨((sub_lt_sub_iff_left x).mp ((le_abs_self _).trans_lt hl)).le,
    ((sub_lt_sub_iff_right x).mp ((le_abs_self _).trans_lt hu)).le⟩

theorem exists_interval (h : NearZ x s) : ∃ a b, x ∈ Set.Ioo a b ∧ Set.Icc a b ⊆ s := by
  obtain ⟨p,hp⟩ := mem_nhdsZ_iff.mp (mem_nhdsZ.mpr h)
  exact ⟨_,_,⟨sub_lt_self x (mon_pos p), lt_add_of_pos_right x (mon_pos p)⟩,
    fun y hy => hp y (.of_mon (abs_sub_le_iff.mpr
      ⟨sub_le_iff_le_add'.mpr hy.2, sub_le_comm.mp hy.1⟩))⟩

variable {f : K → K} {d : K}

theorem fermat (hs : NearZ x s) (hf : IsMaxOn f s x) (hd : HasDifZ f x 1 d) : d = 0 := by
  refine zero_of_price fun p => ?_
  obtain ⟨q,hq⟩ := hd p
  obtain ⟨r,hr⟩ := mem_nhdsZ_iff.mp (mem_nhdsZ.mpr hs)
  let slope t := t⁻¹ * (f (x+t) - f x)
  have test {t} (ht : Price (max q r) t) (hne : t ≠ 0) :
      Price p (slope t - d) ∧ f (x+t) - f x ≤ 0 := by
    have := hq t (ht.mono (le_max_left ..)) hne
    rw [smul_eq_mul t, mul_one] at this
    exact ⟨this, sub_nonpos.mpr (hf (hr _ (by
      rw [add_sub_cancel_left]; exact ht.mono (le_max_right ..))))⟩
  have ht := Price.mon (max q r)
  have ht' := mon_pos (max q r)
  rcases le_total 0 d with h | h
  · have ⟨hp,hle⟩ := test ht ht'.ne'
    exact hp.neg.of_le h (by
      rw [neg_sub]
      exact le_sub_iff_add_le.mpr (add_le_of_nonpos_right
        (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht'.le) hle)))
  · have ⟨hp,hle⟩ := test ht.neg (neg_ne_zero.mpr ht'.ne')
    exact hp.of_abs_le (by
      rw [abs_of_nonpos h, sub_eq_add_neg]
      exact (le_add_of_nonneg_left (mul_nonneg_of_nonpos_of_nonpos
        (inv_nonpos.mpr (neg_nonpos.mpr ht'.le)) hle)).trans (le_abs_self _))

variable [GenericTheory]

theorem compact_icc (h : a ≤ b) : CompactZ (Set.Icc a b) := by
  rw [← Set.uIcc_of_le h, ← boxZ_set_k]
  exact MeasureZ.compact_set _

theorem interior_max (hx : x ∈ Set.Ioo a b) (hf : LiftsOn f (Set.Icc a b))
    (ha : f a ≤ f x) (hb : f b ≤ f x) :
    ∃ y ∈ Set.Ioo a b, IsMaxOn f (Set.Icc a b) y := by
  have hab := (hx.1.trans hx.2).le
  obtain ⟨y,hy,hm⟩ := (compact_icc hab).exists_isMaxOn (Set.nonempty_Icc.mpr hab) hf
  rcases hy.1.eq_or_lt with rfl | h
  · exact ⟨x,hx,fun _ hz => (hm hz).trans ha⟩
  rcases hy.2.eq_or_lt with rfl | h'
  · exact ⟨x,hx,fun _ hz => (hm hz).trans hb⟩
  exact ⟨y,⟨h,h'⟩,hm⟩

variable {f' : K → K}

theorem rolle (hab : a < b) (hf : LiftsOn f (Set.Icc a b))
    (hd : ∀ x ∈ Set.Ioo a b, HasDifZ f x 1 (f' x)) (e : f a = f b) :
    ∃ x ∈ Set.Ioo a b, f' x = 0 := by
  obtain ⟨x,hx⟩ : (Set.Ioo a b).Nonempty := exists_between hab
  rcases le_total (f a) (f x) with h | h
  · obtain ⟨y,hy,hm⟩ := interior_max hx hf h (e.ge.trans h)
    exact ⟨_,hy,fermat (near_icc hy) hm (hd y hy)⟩
  · obtain ⟨y,hy,hm⟩ := interior_max hx hf.neg (neg_le_neg h) (neg_le_neg (h.trans e.le))
    exact ⟨_,hy,neg_eq_zero.mp (fermat (near_icc hy) hm (hd y hy).neg)⟩

theorem mean_valueZ (hab : a < b) (hf : LiftsOn f (Set.Icc a b))
    (hd : ∀ x ∈ Set.Ioo a b, HasDifZ f x 1 (f' x)) :
    ∃ x ∈ Set.Ioo a b, f b - f a = f' x * (b-a) := by
  let c := (f b - f a)/(b-a)
  have e : c * (b-a) = f b - f a := div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')
  obtain ⟨x,hx,h⟩ := rolle hab (hf.sub ((LiftsOn.const c).mul .id))
    (f':=fun x => f' x - c) (fun x hx => (hd x hx).sub
      ((HasDifZ.id.const_smul c).congr_value (mul_one _))) (by
        symm; rw [sub_eq_sub_iff_sub_eq_sub, ← mul_sub, e])
  exact ⟨x,hx,by rw [sub_eq_zero.mp h, e]⟩

end

variable [Zoom]
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
variable {C : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]

variable [GenericTheory]
variable {S : Type} [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]

section
variable {a b : K} {f g : K → B}

theorem endpoints_ordered (hab : a < b) (hf : LiftsOn f (Set.Icc a b))
    (hd : ∀ x ∈ Set.Ioo a b, HasDifZ f x 1 0) :
    f b = f a := by
  refine coord.injective (funext fun i => ?_)
  obtain ⟨_,_,h⟩ := mean_valueZ hab (hf.coord.apply i) (f':=fun _ => 0) (fun x hx => by
    have := (hd x hx).linear coord.toLinearMap
    rw [map_zero] at this
    exact this.apply i)
  exact sub_eq_zero.mp (h.trans (zero_mul _))

theorem endpoints (hf : LiftsOn f (Set.uIcc a b))
    (hd : ∀ x ∈ Set.uIoo a b, HasDifZ f x 1 0) :
    f b = f a := by
  rcases lt_trichotomy a b with h|rfl|h
  · rw [Set.uIcc_of_le h.le] at hf
    rw [Set.uIoo_of_lt h] at hd
    exact endpoints_ordered h hf hd
  · rfl
  · rw [Set.uIcc_of_ge h.le] at hf
    rw [Set.uIoo_of_gt h] at hd
    exact (endpoints_ordered h hf hd).symm

/-! ## Fundamental theorem -/

theorem price_average {α R : Type} [Reps α R] {μ : MeasureZ α} [μ.Finite] {f : α → B} {p : ℝ}
    (hf : LiftsOn f μ.set) (h : ∀ x ∈ μ.set, Price p (f x)) :
    Price p (μ.mass⁻¹ • integralZ μ f) := by
  by_cases hm : μ.mass = 0
  · rw [hm, inv_zero, zero_smul]; exact .zero
  rcases size_integralZ_le_or_zero hf with e | ⟨x,hx,hx'⟩
  · rw [e, smul_zero]; exact .zero
  · refine Cart.price_size.mp ((Cart.price_size.mpr (h x hx)).of_le (Cart.size_nonneg _) ?_)
    rw [Cart.size_smul, abs_inv]
    exact (inv_mul_le_iff₀ (abs_pos.mpr hm)).mpr hx'

theorem price_mean {p : ℝ} {t : K} (hf : LiftsOn f (Set.uIcc b (b+t)))
    (h : ∀ x ∈ Set.uIcc b (b+t), Price p (f x - f b)) (ht : t ≠ 0) :
    Price p (t⁻¹ • integralZ (boxZ b (b+t)) f - f b) := by
  rw [← boxZ_set_k] at hf h
  have := price_average (hf.sub (.const (f b))) h
  rwa [integralZ_sub, integralZ_const, boxZ_mass_k, add_sub_cancel_left,
    smul_sub, inv_smul_smul₀ ht] at this

variable [FilterTheory]

theorem hasDifZ_primitive {s : Set K} (hf : LiftsOn f s) (hs : Set.uIcc a b ⊆ s) (hb : NearZ b s) :
    HasDifZ (fun x => integralZ (boxZ a x) f) b 1 (f b) := by
  obtain ⟨l,r,hb,h⟩ := exists_interval hb
  have hb' := Set.Ioo_subset_Icc_self hb
  obtain ⟨q,hq⟩ := mem_nhdsZ_iff.mp (mem_nhdsZ.mpr (near_icc hb))
  intro p
  obtain ⟨q',hq'⟩ := (compact_icc (hb.1.trans hb.2).le).uniform (hf.mono h) p
  refine ⟨max q q', fun t ht hne => ?_⟩
  have small {x} (hx : x ∈ Set.uIcc b (b+t)) : Price (max q q') (x-b) := by
    have := Set.abs_sub_le_of_uIcc_subset_uIcc (Set.uIcc_subset_uIcc Set.left_mem_uIcc hx)
    rw [add_sub_cancel_left] at this
    exact ht.of_abs_le this
  have sub : Set.uIcc b (b+t) ⊆ Set.Icc l r :=
    fun _ hx => hq _ ((small hx).mono (le_max_left ..))
  beta_reduce
  rw [smul_eq_mul, mul_one, ← boxZ_add_k (hf.mono (Set.union_subset hs (sub.trans h))),
    add_sub_cancel_left]
  exact price_mean (hf.mono (sub.trans h))
    (fun x hx => hq' x (sub hx) b hb' ((small hx).mono (le_max_right ..))) hne

omit [FilterTheory] in
theorem lifts_primitive (hf : LiftsOn f (Set.uIcc a b)) :
    LiftsOn (fun x => integralZ (boxZ a x) f) (Set.uIcc a b) := by
  refine liftsOn_boxZ (f:=fun _ => f) (.const a) .id (hf.comp LiftsOn.id.snd ?_)
  rintro x ⟨hx,hy⟩
  rw [boxZ_set_k] at hy
  exact Set.uIcc_subset_uIcc Set.left_mem_uIcc hx hy

theorem integralZ_eq_sub (hf : LiftsOn f (Set.uIcc a b)) (hg : LiftsOn g (Set.uIcc a b))
    (hd : ∀ x ∈ Set.uIoo a b, HasDifZ f x 1 (g x)) :
    integralZ (boxZ a b) g = f b - f a := by
  have h := endpoints (hf.sub (lifts_primitive hg)) (fun x hx =>
    ((hd x hx).sub (hasDifZ_primitive hg
      (Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.Ioo_subset_Icc_self hx))
      (near_icc hx))).congr_value (sub_self _))
  have e : integralZ (boxZ a a) g = 0 := by
    refine integralZ_eq_zero_of_mass_zero (by rw [boxZ_mass_k, sub_self]) ?_
    rw [boxZ_set_k]
    exact hg.mono (Set.uIcc_subset_uIcc Set.left_mem_uIcc Set.left_mem_uIcc)
  rw [e, sub_zero] at h
  rw [← h, sub_sub_cancel]

end

/-! ## Differentiating under the integral

Can use a local measure, assuming the **derivative** has a fixed compact
support.
-/

section
variable [FilterTheory]
variable {α R : Type} [Reps α R] {μ : MeasureZ α} {f g : K → α → B}
variable {s : Set K} {t : K}

theorem hasDifZ_integral_local [μ.Local] (ht : NearZ t s)
    (hf : LiftsOn (Function.uncurry f) (s ×ˢ μ.set))
    (hg : LiftsOn (Function.uncurry g) (s ×ˢ μ.set))
    (hs : SupportFamilyZ g s μ.set)
    (hd : ∀ y ∈ s, ∀ x ∈ μ.set, HasDifZ (fun z => f z x) y 1 (g y x)) :
    HasDifZ (fun y => integralZ μ (f y)) t 1 (integralZ μ (g t)) := by
  have h : Set.uIcc t t ⊆ s := by
    rw [Set.uIcc_self]
    exact Set.singleton_subset_iff.mpr ht.mem
  have hp := hasDifZ_primitive (LiftsOn.integralZ hg hs) h ht
  refine ((hp.add (.const (integralZ μ (f t)))).congr_value (add_zero _)).congr ?_
  obtain ⟨l,r,hlt,h⟩ := exists_interval ht
  refine (eventually_mem_set.mpr (mem_nhdsZ.mpr (near_icc hlt))).mono fun y hy => ?_
  have sub := (Set.uIcc_subset_Icc (Set.Ioo_subset_Icc_self hlt) hy).trans h
  have sub' : (boxZ t y).set ⊆ s := by rwa [boxZ_set_k]
  have hs' : SupportFamilyZ g (boxZ t y).set μ.set :=
    let ⟨_,hu,hm,h⟩ := hs
    ⟨_,hu,hm,fun z hz => h z (sub' hz)⟩
  beta_reduce
  rw [integralZ_swap (hg.mono (Set.prod_mono sub' .rfl))
      (hs'.uncurry_of_compact (boxZ t y).compact_set),
    ← integralZ_add]
  refine integralZ_congr fun x hx => ?_
  have hm : Set.MapsTo (fun z => (z,x)) (Set.uIcc t y) (s ×ˢ μ.set) :=
    fun _ hz => ⟨sub hz,hx⟩
  exact sub_eq_iff_eq_add.mp (integralZ_eq_sub
    (hf.comp (LiftsOn.id.pair (.const x)) hm) (hg.comp (LiftsOn.id.pair (.const x)) hm)
    (fun z hz => hd z (sub (Set.Ioo_subset_Icc_self hz)) x hx)).symm |>.symm

theorem hasDifZ_integralZ [μ.Finite] (ht : NearZ t s)
    (hf : LiftsOn (Function.uncurry f) (s ×ˢ μ.set))
    (hg : LiftsOn (Function.uncurry g) (s ×ˢ μ.set))
    (hd : ∀ y ∈ s, ∀ x ∈ μ.set, HasDifZ (fun z => f z x) y 1 (g y x)) :
    HasDifZ (fun y => integralZ μ (f y)) t 1 (integralZ μ (g t)) :=
  hasDifZ_integral_local ht hf hg (.of_compact μ.compact_set ..) hd

end

variable {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
variable {f g : A → B} {v : A}

theorem dif_translate [FilterTheory] {μ : MeasureZ A} [μ.Local]
    (hf : Lifts f) (hg : Lifts g) (hd : ∀ x, HasDifZ f x v (g x))
    (hi : ∀ t, (∫ᶻ x, f (x+t) ∂μ) = integralZ μ f)
    (hs : SupportFamilyZ (fun (t : K) x => g (x + t • v)) (disc 0 0) μ.set) :
    integralZ μ g = 0 := by
  have hl : LiftsOn (fun z : K × A => z.2 + z.1 • v) (disc 0 0 ×ˢ μ.set) :=
    LiftsOn.id.snd.add (LiftsOn.id.fst.smul (.const v))
  have h := hasDifZ_integral_local (f:=fun t x => f (x+t • v))
    (g:=fun t x => g (x+t • v)) (.disc 0 0)
    (hl.post hf) (hl.post hg) hs (fun t _ x _ =>
      (hd _).congr_line (.of_forall fun u => by
        rw [smul_eq_mul, mul_one, add_smul, add_assoc]))
  simp only [zero_smul, add_zero, hi] at h
  exact h.uniq (.const _)

theorem unitZ_dif [FilterTheory] (hp : PeriodicZ f) (hf : Lifts f)
    (hg : Lifts g) (hd : ∀ x, HasDifZ f x v (g x)) :
    integralZ unitZ g = 0 :=
  dif_translate hf hg hd (fun t => unitZ_translate t hp hf)
    (.of_compact unitZ.compact_set ..)

theorem volumeZ_dif [FilterTheory] (hf : IntegrableZ f volumeZ) (hg : IntegrableZ g volumeZ)
    (hd : ∀ x, HasDifZ f x v (g x)) :
    integralZ volumeZ g = 0 := by
  obtain ⟨r,_,hs⟩ := bound_radius hg
  refine dif_translate hf.lifts hg.lifts hd (fun t => volumeZ_translate t hf)
    ⟨_, (cb (Cart.size v + r)).compact_set, Set.subset_univ _, fun t ht x _ hx => ?_⟩
  have ht' := (mem_disc.mp ht).abs_lt_mon
  rw [sub_zero, mon_zero] at ht'
  refine cb_of_size (size_of_add (x:=t • v) ?_ ?_)
  · rw [Cart.size_smul]
    exact mul_le_of_le_one_left (Cart.size_nonneg _) ht'.le
  · rw [add_comm]; exact (hs _ (Set.mem_univ _) hx).le

omit [AddCommGroup S] [Module ℝ S] [RepsCart B S] in
theorem integrableZ_volumeZ_dif (hf : IntegrableZ f volumeZ)
    (hg : Lifts g) (hd : ∀ x, HasDifZ f x v (g x)) :
    IntegrableZ g volumeZ := by
  obtain ⟨_,p,h⟩ := integrableZ_volumeZ.mp hf
  refine integrableZ_volumeZ.mpr ⟨hg, p, fun x hx => ?_⟩
  by_contra hn
  apply hx
  refine ((hd x).congr ?_).uniq (.const 0)
  exact (eventually_high_nhdsZ p).mono fun y hy =>
    not_not.mp fun hy' => hn (by
      have := (h y hy').sub hy.price
      rwa [sub_sub_cancel] at this)

end IntegrationProof
end

section
namespace IntegrationProof
open Ultra ZBox
open Cart (Index coord)

open Filter

/-! ## Arcs under the integral -/

variable [Zoom]
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
variable {C : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]

variable [ArcTheory]

theorem simultaneous {ι : Type} [Countable ι] {f : ι → K → B}
    (ha : ∀ i, Arc (f i)) (h : ∀ i, ∃ t ∈ delta, f i t ≠ 0) :
    ∃ t ∈ delta, ∀ i, f i t ≠ 0 := by
  obtain ⟨t,ht,hp⟩ := arc_exists_test ha zero_lt_one
  refine ⟨t, ht.price.high zero_lt_one, fun i he => ?_⟩
  obtain ⟨u,hu,hn⟩ := h i
  refine hn ((ha i).eqOn_of_eventuallyEq (.const 0) ?_ hu)
  refine (eventually_high_nhdsZ 1).mono fun x hx => zero_of_price fun p => ?_
  rw [sub_zero] at hx
  exact hp i p (he.symm ▸ .zero) x hx.price

section
variable {α R : Type} [Reps α R] {μ : MeasureZ α} {f : K → α → B}

theorem arc_common_support {S : Type} [Reps B S] [μ.Exhaust]
    (ha : ∀ x ∈ μ.set, Arc (fun y => f y x)) (hi : ∀ y ∈ delta, IntegrableZ (f y) μ) :
    ∃ s, CompactZ s ∧ s ⊆ μ.set ∧ ∀ y ∈ delta, ∀ x ∈ μ.set, f y x ≠ 0 → x ∈ s := by
  obtain ⟨s,hs,h⟩ := MeasureZ.Exhaust.witness (μ:=μ) (R:=R)
  by_contra hn
  have hb n : ¬ ∀ y ∈ delta, ∀ x ∈ μ.set, f y x ≠ 0 → x ∈ s n :=
    fun ht => hn ⟨_,(hs n).1,(hs n).2,ht⟩
  push Not at hb
  choose y hy x hx hne ho using hb
  obtain ⟨t,ht,ht'⟩ := simultaneous (fun n => ha _ (hx n)) (fun n => ⟨_,hy n,hne n⟩)
  obtain ⟨_,hc,hd,hs⟩ := (hi t ht).support
  obtain ⟨n,hn⟩ := h _ hc hd
  exact ho n (hn (hs _ (hx n) (ht' n)))

variable {S : Type} [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
variable [GenericTheory]

omit [ArcTheory] in
theorem slice_bound {f : α → B} (hf : IntegrableZ f μ) :
    ∃ p, ∀ x : μ.set, Price p (f x) := by
  obtain ⟨_,hc,hd,h⟩ := hf.support
  obtain ⟨p,hp⟩ := hc.exists_price_image (hf.lifts.mono hd)
  refine ⟨p,fun x => ?_⟩
  by_cases hx : f x = 0
  · rw [hx]; exact .zero
  exact hp _ (h _ x.2 hx)

theorem arc_integral_finite [μ.Finite]
    (ha : ∀ x ∈ μ.set, Arc (fun y => f y x)) (hl : ∀ y ∈ delta, LiftsOn (f y) μ.set) :
    Arc (fun y => integralZ μ (f y)) := by
  obtain ⟨q,hq⟩ := exists_price μ.mass
  refine arc_of_linear (fun x : μ.set => ha x x.2)
    (fun y hy => slice_bound (hl y hy).integrableZ)
    (fun p => ⟨p-q, fun n t u c ht hu _ h => ?_⟩)
  have hl' (j) := (LiftsOn.const (c j)).smul (hl _ (hu j))
  have hp := price_integralZ_finite hq ((hl _ ht).sub
    (LiftsOn.sum (s:=Finset.univ) (fun j _ => hl' j))) (fun x hx => h ⟨x,hx⟩)
  rw [add_sub_cancel, integralZ_sub, integralZ_sum] at hp
  simpa only [integralZ_smul] using hp

theorem arc_integralZ_local [μ.Local] {s : Set α}
    (ha : ∀ x ∈ μ.set, Arc (fun y => f y x)) (hl : ∀ y ∈ delta, LiftsOn (f y) μ.set)
    (hs : CompactZ s) (hd : s ⊆ μ.set) (h : ∀ y ∈ delta, ∀ x ∈ μ.set, f y x ≠ 0 → x ∈ s) :
    Arc (fun y => integralZ μ (f y)) := by
  obtain ⟨ν,hν⟩ := MeasureZ.Local.crop hs hd
  have := hν.finite
  exact (arc_integral_finite (μ:=ν) (fun x hx => ha x (hν.subset hx))
    (fun y hy => (hl y hy).mono hν.subset)).congr
    (fun y hy => (hν.integral (hl y hy) (h y hy)).symm)

end

/-- Uniform approximation of derivatives by slopes for pointwise bounded
families of arcs. -/
theorem slope_approx {ι : Type} {f : ι → K → B} (ha : ∀ i, Arc (f i))
    (hb : ∀ t ∈ delta, ∃ p, ∀ i, Price p (f i t)) {t : K} (ht : t ∈ delta) (p : ℝ) :
    ∃ r, ∀ u : K, Price r u → u ≠ 0 → t + u • 1 ∈ delta ∧
      ∀ i, Price p (u⁻¹ • (f i (t + u • 1) - f i t) - difZ (f i) t 1) := by
  have hm : Set.MapsTo (fun u : K => t + u • 1) delta delta := by
    intro u hu
    beta_reduce
    rw [smul_eq_mul, mul_one]
    exact (mem_delta.mp ht).add hu
  have hag i := (ha i).comp (.line ..) hm
  obtain ⟨q,hq⟩ := arc_uniform_price hag (fun u hu => hb _ (hm hu)) zero_lt_one
  refine ⟨max 1 (p-(q-1-1)), fun u hu hne => ?_⟩
  have hu' := hu.mono (le_max_left ..)
  refine ⟨hm (hu'.high zero_lt_one), fun i => ?_⟩
  have hs := (hag i).price_shift_of_bound zero_lt_one (fun v hv => hq v hv i)
  have hp := (hu.mono (le_max_right ..)).smul
    ((hag i).shift.price_shift_of_bound zero_lt_one hs u hu')
  rw [← slopeZ_of_ne _ _ _ hne, ← slopeZ_zero, slopeZ_eq_shiftZ, ← smul_shiftZ]
  rwa [sub_add_cancel] at hp

variable {S : Type} [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
variable [GenericTheory]

section
variable {α R : Type} [Reps α R] {μ : MeasureZ α} {f : K → α → B} {t : K}
variable (ha : ∀ x ∈ μ.set, Arc (fun y => f y x)) (hi : ∀ y ∈ delta, IntegrableZ (f y) μ)
variable (ht : t ∈ delta)
include ha hi ht

theorem slope_step (p : ℝ) :
    ∃ r, ∀ u : K, Price r u → u ≠ 0 →
      t + u • 1 ∈ delta ∧ ∀ x ∈ μ.set,
        Price p (u⁻¹ • (f (t + u • 1) x - f t x) - difZ (fun y => f y x) t 1) :=
  let ⟨_,h⟩ := slope_approx (fun x : μ.set => ha x x.2)
    (fun y hy => slice_bound (hi y hy)) ht p
  ⟨_, fun u hu he => ⟨(h u hu he).1, fun x hx => (h u hu he).2 ⟨x,hx⟩⟩⟩

theorem lifts_dif_one : LiftsOn (fun x => difZ (fun y => f y x) t 1) μ.set :=
  .limit fun p =>
    let ⟨r,h⟩ := slope_step ha hi ht p
    let ⟨hd,h⟩ := h _ (.mon r) (mon_pos _).ne'
    ⟨_, (LiftsOn.const _).smul ((hi _ hd).lifts.sub (hi _ ht).lifts), h⟩

omit hi [GenericTheory] [AddCommGroup S] [Module ℝ S] [RepsCart B S] in
theorem vanishing {x : α} (hx : x ∈ μ.set) (h : ∀ y ∈ delta, f y x = 0) (v : K) :
    difZ (fun y => f y x) t v = 0 :=
  ((ha x hx).hasDifZ ht v).uniq ((HasDifZ.const 0).congr
    ((eventually_mem_set.mpr (mem_nhdsZ.mpr (WideZ.delta.near ht))).mono fun y hy => (h y hy).symm))

omit hi [GenericTheory] [AddCommGroup S] [Module ℝ S] [RepsCart B S] in
theorem dif_dir (v : K) :
    Set.EqOn (fun x => v • difZ (fun y => f y x) t 1) (fun x => difZ (fun y => f y x) t v) μ.set :=
  fun x hx => by beta_reduce; rw [← ((ha x hx).atZ ht).difZ_dir_smul, smul_eq_mul, mul_one]

variable [μ.Exhaust]

theorem integrableZ_difZ_arc (v : K) : IntegrableZ (fun x => difZ (fun y => f y x) t v) μ := by
  obtain ⟨_,hs,hd,h⟩ := arc_common_support ha hi
  refine ⟨((LiftsOn.const v).smul (lifts_dif_one ha hi ht)).congr (dif_dir ha ht v),
    _,hs,hd,fun x hx he => ?_⟩
  by_contra hn
  exact he (vanishing ha ht hx (fun y hy => not_not.mp (mt (h y hy x hx) hn)) v)

variable [μ.Local]

theorem dif_integral_one :
    HasDifZ (fun y => integralZ μ (f y)) t 1 (∫ᶻ x, difZ (fun y => f y x) t 1 ∂μ) := by
  obtain ⟨_,hs,hd,h⟩ := arc_common_support ha hi
  obtain ⟨q,hq⟩ := exists_price_integralZ μ hs hd
  intro p
  obtain ⟨r,hr⟩ := slope_step ha hi ht (p-q)
  refine ⟨r,fun u hu he => ?_⟩
  obtain ⟨ht',hp⟩ := hr u hu he
  beta_reduce
  rw [← integralZ_sub, ← integralZ_smul, ← integralZ_sub, ← add_sub_cancel q p]
  refine hq _ _ (((LiftsOn.const _).smul ((hi _ ht').lifts.sub (hi t ht).lifts)).sub
    (lifts_dif_one ha hi ht)) (fun x hx he => ?_) hp
  by_contra hn
  have hz y hy := not_not.mp (mt (h y hy x hx) hn)
  exact he (by rw [hz _ ht', hz _ ht, vanishing ha ht hx hz, sub_zero, sub_zero, smul_zero])

theorem hasDifZ_integralZ_arc (v : K) :
    HasDifZ (fun y => integralZ μ (f y)) t v (∫ᶻ x, difZ (fun y => f y x) t v ∂μ) := by
  have h := (dif_integral_one ha hi ht).dir_smul v
  rwa [smul_eq_mul, mul_one, ← integralZ_smul, integralZ_congr (dif_dir ha ht v)] at h

end

omit [ArcTheory] [GenericTheory] in
theorem arc_content {a b : K → A} (ha : Arc a) (hb : Arc b) :
    Arc (fun t => Cart.content (a t) (b t)) := by
  classical
  let := Fintype.ofFinite (Index A)
  suffices ∀ s : Finset (Index A), Arc (fun t => ∏ i ∈ s, (coord (b t) i - coord (a t) i)) by
    exact (this Finset.univ).congr fun _ _ => (Cart.content_def ..).symm
  intro s
  induction s using Finset.induction_on with
  | empty => exact (.const _)
  | @insert i s hi ih =>
    exact (((Cart.arc_iff.mp hb i).sub (Cart.arc_iff.mp ha i)).mul ih).congr
      fun _ _ => by beta_reduce; rw [Finset.prod_insert hi]

variable {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

theorem arc_boxZ {f : K → A → B} {a b : K → A} (ha : Arc a) (hb : Arc b)
    (hf : ∀ t ∈ delta, LiftsOn (f t) (boxZ (a t) (b t)).set)
    (h : ∀ x ∈ unitZ.set, Arc (fun t => f t (Cart.boxMap (a t) (b t) x))) :
    Arc (fun t => integralZ (boxZ (a t) (b t)) (f t)) := by
  refine ((arc_content ha hb).smul (arc_integral_finite (μ:=unitZ)
    (f:=fun t x => f t (Cart.boxMap (a t) (b t) x)) h ?_)).congr
    (fun t ht => (boxZ_eq_unitZ (hf t ht)).symm)
  intro t ht
  obtain ⟨_,hg⟩ := c_model (hf t ht)
  exact (hg.affine (.rep _) (.rep _)).lifts

end IntegrationProof
end

theorem makeIntegrationTheory [GenericTheory] [FilterTheory] [ArcTheory] : IntegrationTheory where
  finite_boxZ := IntegrationProof.finite_boxZ
  finite_unitZ := IntegrationProof.finite_unitZ
  finite_gridBoxZ := IntegrationProof.finite_gridBoxZ
  local_volumeZ := IntegrationProof.local_volumeZ
  local_gridZ := IntegrationProof.local_gridZ
  exhaust_volumeZ := IntegrationProof.exhaust_volumeZ
  exhaust_gridZ := IntegrationProof.exhaust_gridZ
  hasCompactSupportZ_iff_bound := IntegrationProof.hasCompactSupportZ_iff_bound
  integrableZ_volumeZ := IntegrationProof.integrableZ_volumeZ
  integrableZ_gridZ := IntegrationProof.integrableZ_gridZ
  volumeZ_eq_boxZ := IntegrationProof.volumeZ_eq_boxZ
  gridZ_eq_gridBoxZ := IntegrationProof.gridZ_eq_gridBoxZ
  gridBoxZ_mass := IntegrationProof.gridBoxZ_mass
  volumeZ_nonneg := IntegrationProof.volumeZ_nonneg
  volumeZ_pos := IntegrationProof.volumeZ_pos
  boxZ_pos := IntegrationProof.boxZ_pos
  gridZ_nonneg := IntegrationProof.gridZ_nonneg
  le_gridZ := IntegrationProof.le_gridZ
  le_gridBoxZ := IntegrationProof.le_gridBoxZ
  price_volumeZ := IntegrationProof.price_volumeZ
  price_gridZ := IntegrationProof.price_gridZ
  boxZ_eq_unitZ := IntegrationProof.boxZ_eq_unitZ
  boxZ_translate := IntegrationProof.boxZ_translate
  boxZ_scale := IntegrationProof.boxZ_scale
  gridBoxZ_translate := IntegrationProof.gridBoxZ_translate
  liftsOn_boxZ := IntegrationProof.liftsOn_boxZ
  liftsOn_gridBoxZ := IntegrationProof.liftsOn_gridBoxZ
  volumeZ_translate := IntegrationProof.volumeZ_translate
  volumeZ_scale := IntegrationProof.volumeZ_scale
  gridZ_translate := IntegrationProof.gridZ_translate
  gridZ_neg := IntegrationProof.gridZ_neg
  boxZ_reindex := IntegrationProof.boxZ_reindex
  gridBoxZ_reindex := IntegrationProof.gridBoxZ_reindex
  volumeZ_reindex := IntegrationProof.volumeZ_reindex
  gridZ_reindex := IntegrationProof.gridZ_reindex
  boxZ_prod := IntegrationProof.boxZ_prod
  gridBoxZ_prod := IntegrationProof.gridBoxZ_prod
  volumeZ_prod := IntegrationProof.volumeZ_prod
  gridZ_prod := IntegrationProof.gridZ_prod
  unitZ_update := IntegrationProof.unitZ_update
  volumeZ_tile := IntegrationProof.volumeZ_tile
  lifts_gridZ_periodize := IntegrationProof.lifts_gridZ_periodize
  unitZ_translate := IntegrationProof.unitZ_translate
  unitZ_neg := IntegrationProof.unitZ_neg
  gridBoxZ_eq_single := IntegrationProof.gridBoxZ_eq_single
  gridZ_eq_single := IntegrationProof.gridZ_eq_single
  reads_gridBoxZ_nat := IntegrationProof.reads_gridBoxZ_nat
  reads_gridBoxZ_k := IntegrationProof.reads_gridBoxZ_k
  reads_gridBoxZ_pi := IntegrationProof.reads_gridBoxZ_pi
  gridBoxZ_telescope := IntegrationProof.gridBoxZ_telescope
  boxZ_symm_k := IntegrationProof.boxZ_symm_k
  boxZ_add_k := IntegrationProof.boxZ_add_k
  mean_valueZ := IntegrationProof.mean_valueZ
  intermediate_valueZ := IntegrationProof.intermediate_valueZ
  hasDifZ_primitive := IntegrationProof.hasDifZ_primitive
  integralZ_eq_sub := IntegrationProof.integralZ_eq_sub
  volumeZ_dif := IntegrationProof.volumeZ_dif
  unitZ_dif := IntegrationProof.unitZ_dif
  integrableZ_volumeZ_dif := IntegrationProof.integrableZ_volumeZ_dif
  hasDifZ_integralZ := IntegrationProof.hasDifZ_integralZ
  arc_integralZ_local := IntegrationProof.arc_integralZ_local
  arc_common_support := IntegrationProof.arc_common_support
  hasDifZ_integralZ_arc v ha hi ht := IntegrationProof.hasDifZ_integralZ_arc ha hi ht v
  integrableZ_difZ_arc v ha hi ht := IntegrationProof.integrableZ_difZ_arc ha hi ht v
  arc_boxZ := IntegrationProof.arc_boxZ

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.ZoomCalc.makeIntegrationTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
