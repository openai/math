module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.AlgebraicCharts
public import Mathlib.Basic.Complex.Basic

/-!
# Universal complex points

For schemes over R, we consider the points over ℂ varying the map R → ℂ,
as a space with the induced Zariski topology.
Access chart opens and coordinates; define regularity at a point.

This will support our algebraic differential forms as actual fields on points.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry Filter Topology

namespace BSD.Common.Sch

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {X Y Z : Sch R}

/-- All complex points, allowing all maps on scalars. -/
structure All (X : Sch R) where
  r : R →+* ℂ
  pt : X.pt r

namespace All

lemma injective_mk (r : R →+* ℂ) : Function.Injective (mk (X := X) r) := by
  intro _ _ h; cases h; rfl

/-- The underlying scheme point. -/
def support (x : X.All) : X.scheme.left := X.support x.pt

instance : TopologicalSpace X.All :=
  .induced support inferInstance

lemma inducing_support : IsInducing (support (X := X)) := ⟨rfl⟩

lemma continuous_support : Continuous (support (X := X)) := inducing_support.continuous

lemma nhds_support (x : X.All) {P : X.All → Prop} (h : ∀ᶠ y in 𝓝 x, P y) :
    ∃ U : X.scheme.left.Opens, x.support ∈ U ∧ ∀ y, y.support ∈ U → P y := by
  obtain ⟨_, h', ⟨u, huo, rfl⟩, hx⟩ := mem_nhds_iff.mp h
  exact ⟨⟨u, huo⟩, hx, fun _ hy ↦ h' hy⟩

end All

namespace NatHom

variable (u : X ⟶ Y)

@[instance_reducible]
def allApp (x : X.All) : Y.All := ⟨x.r, u.app x.r x.pt⟩

lemma allApp_id (x : X.All) : allApp (𝟙 X) x = x := rfl

lemma allApp_comp (v : Y ⟶ Z) (x : X.All) :
    (u ≫ v).allApp x = v.allApp (u.allApp x) := rfl

lemma support_allApp (x : X.All) : (u.allApp x).support = u.scheme.left x.support :=
  support_app u x.pt

lemma continuous_allApp : Continuous u.allApp := by
  rw [All.inducing_support.continuous_iff, Function.comp_def,
    funext u.support_allApp]
  exact u.scheme.left.continuous.comp All.continuous_support

lemma mem_range_allApp (y : Y.All) :
    y ∈ Set.range u.allApp ↔ y.pt ∈ Set.range (u.app y.r) := by
  constructor
  · rintro ⟨x, rfl⟩; exact ⟨x.pt, rfl⟩
  · rintro ⟨x, h⟩; exact ⟨⟨_, x⟩, congrArg (All.mk _) h⟩

lemma injective_allApp [Mono u.scheme.left] : Function.Injective u.allApp := by
  rintro ⟨r, x⟩ ⟨s, y⟩ h
  obtain rfl : r = s := congrArg All.r h
  obtain rfl : x = y := u.app_injective_of_mono _ (All.injective_mk r h)
  rfl

lemma isEmbedding_allApp [IsImmersion u.scheme.left] : IsEmbedding u.allApp := by
  refine ⟨All.inducing_support.of_comp_iff.mp ?_, u.injective_allApp⟩
  rw [Function.comp_def, funext u.support_allApp]
  exact u.scheme.left.isEmbedding.isInducing.comp All.inducing_support

open Limits in
lemma range_allApp [IsImmersion u.scheme.left] :
    Set.range u.allApp = All.support ⁻¹' Set.range u.scheme.left := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    exact ⟨_, (u.support_allApp x).symm⟩
  · rintro y ⟨p, hp⟩
    rw [mem_range_allApp, mem_range_app]
    let f := Y.probe y.pt
    let i := u.scheme.left
    obtain ⟨q, -⟩ := Scheme.Pullback.exists_preimage_pullback p (IsLocalRing.closedPoint ℂ)
      (show i p = f _ from hp)
    have : Surjective (pullback.snd i f) := ⟨fun _ ↦ ⟨q, Subsingleton.elim _ _⟩⟩
    have : IsClosedImmersion (pullback.snd i f) := .of_isPreimmersion _ (by
      rw [(pullback.snd i f).surjective.range_eq]; exact isClosed_univ)
    have := isIso_of_isClosedImmersion_of_surjective (pullback.snd i f)
    change ∃ g, g ≫ i = f
    exact ⟨inv (pullback.snd i f) ≫ pullback.fst i f, by
      rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]⟩

lemma isOpenEmbedding_allApp [IsOpenImmersion u.scheme.left] :
    IsOpenEmbedding u.allApp := by
  refine ⟨u.isEmbedding_allApp, ?_⟩
  rw [range_allApp]
  exact u.scheme.left.isOpenEmbedding.isOpen_range.preimage All.continuous_support

lemma isClosedEmbedding_allApp [IsClosedImmersion u.scheme.left] :
    IsClosedEmbedding u.allApp := by
  refine ⟨u.isEmbedding_allApp, ?_⟩
  rw [range_allApp]
  exact u.scheme.left.isClosedEmbedding.isClosed_range.preimage All.continuous_support

end NatHom

section
variable (X) (a : R →+* S)

/-- Map on all points from base change. -/
@[instance_reducible]
def allProj (x : (X.bc a).All) : X.All := ⟨x.r.comp a, x.pt⟩

lemma support_allProj (x : (X.bc a).All) :
    (X.allProj a x).support = X.bcProj a x.support := (support_bc a x.r x.pt).symm

lemma continuous_allProj : Continuous (X.allProj a) := by
  rw [All.inducing_support.continuous_iff, Function.comp_def, funext (X.support_allProj a)]
  exact (X.bcProj a).continuous.comp All.continuous_support

end

namespace AffChart

variable (c : X.AffChart)

/-- Open of all points lying in the chart. -/
def region : Set X.All := {x | c.contains x.pt}

/-- Function on all points; zero outside the chart. -/
def value (a : c.S) (x : X.All) : ℂ := c.coord a x.pt

lemma mem_region (x : X.All) : x ∈ c.region ↔ c.contains x.pt := .rfl

lemma mem_region' (x : X.All) : x ∈ c.region ↔ x.support ∈ c.opens :=
  c.contains_iff _

lemma isOpen_region : IsOpen c.region :=
  (show c.region = All.support ⁻¹' c.opens from Set.ext c.mem_region') ▸
    (c.opens.isOpen.preimage All.continuous_support)

lemma value_eq {x : X.All} (hx : x ∈ c.region) (a : c.S) :
    c.value a x = c.lift hx a := c.coord_of_contains hx a

@[simp] lemma value_zero : c.value 0 = 0 := by
  funext x
  unfold value coord
  split <;> simp

lemma value_add (a b : c.S) : c.value (a + b) = c.value a + c.value b := by
  funext x
  simp only [Pi.add_apply, value, coord]
  split <;> simp

lemma value_mul (a b : c.S) : c.value (a * b) = c.value a * c.value b := by
  funext x
  simp only [Pi.mul_apply, value, coord]
  split <;> simp

lemma value_sub (a b : c.S) : c.value (a - b) = c.value a - c.value b := by
  funext x
  simp only [Pi.sub_apply, value, coord]
  split <;> simp

lemma value_neg (a : c.S) : c.value (-a) = -c.value a := by
  simpa only [zero_sub, value_zero] using c.value_sub 0 a

lemma value_out {x : X.All} (hx : x ∉ c.region) (a : c.S) :
    c.value a x = 0 := _root_.dite_eq_right hx

lemma value_one {x : X.All} (hx : x ∈ c.region) : c.value 1 x = 1 :=
  (c.value_eq hx 1).trans (map_one _)

lemma value_a {x : X.All} (hx : x ∈ c.region) (r : R) :
    c.value (c.a r) x = x.r r :=
  (c.value_eq hx _).trans (DFunLike.congr_fun (c.lift_a hx) _)

lemma mem_region_away (a : c.S) (x : X.All) :
    x ∈ (c.away a).region ↔ c.value a x ≠ 0 := by
  by_cases h : x ∈ c.region
  · rw [mem_region, contains_away_iff _ _ h, value_eq _ h, isUnit_iff_ne_zero]
  · exact iff_of_false (fun k => h (contains_mono (c.away_le a) k)) (not_not.mpr (c.value_out h a))

lemma region_away (a : c.S) :
    (c.away a).region = {x | c.value a x ≠ 0} := Set.ext (c.mem_region_away a)

lemma region_away_mul (a b : c.S) :
    (c.away (a * b)).region = (c.away a).region ∩ (c.away b).region := by
  ext x; simp only [Set.mem_inter_iff, mem_region_away, value_mul, Pi.mul_apply, mul_ne_zero_iff]

lemma region_away_one : (c.away 1).region = c.region := by
  ext x
  exact ⟨contains_mono (c.away_le _), fun h => by rw [mem_region_away, c.value_one h]; exact one_ne_zero⟩

/-- Point of the chart. -/
def allPoint (i : c.S →+* ℂ) : X.All :=
  ⟨i.comp c.a, X.map i rfl c.pt⟩

lemma allPoint_mem (i : c.S →+* ℂ) : c.allPoint i ∈ c.region := c.contains_map_pt i _

lemma value_allPoint (i : c.S →+* ℂ) (a : c.S) : c.value a (c.allPoint i) = i a :=
  (c.value_eq (c.allPoint_mem i) _).trans (DFunLike.congr_fun (c.lift_map_pt i rfl) _)

lemma region_mono {c d : X.AffChart} (h : d ≤ c) : d.region ⊆ c.region :=
  fun _ hx => contains_mono h hx

lemma value_res {d : X.AffChart} (h : d ≤ c) (a : c.S) {x : X.All} (hx : x ∈ d.region) :
    d.value (res h a) x = c.value a x := by
  rw [value_eq _ hx, value_eq _ (region_mono h hx)]
  exact (DFunLike.congr_fun (lift_mono h hx) a).symm

lemma value_away (a b : c.S) {x : X.All} (hx : x ∈ (c.away a).region) :
    (c.away a).value (algebraMap c.S (Localization.Away a) b) x = c.value b x := by
  rw [← c.res_away]
  exact c.value_res _ _ hx

variable {c} {u : X ⟶ Y} {d : Y.AffChart}

lemma MapsTo.region_mapsTo (h : c.MapsTo u d) :
    Set.MapsTo u.allApp c.region d.region := fun _ hx => h.contains hx

lemma MapsTo.value (h : c.MapsTo u d) (a : d.S) {x : X.All} (hx : x ∈ c.region) :
    d.value a (u.allApp x) = c.value (h.map a) x := h.coord hx _

lemma exists_region {x : X.All} {P : X.All → Prop} (h : ∀ᶠ y in 𝓝 x, P y) :
    ∃ c : X.AffChart, x ∈ c.region ∧ ∀ y ∈ c.region, P y := by
  obtain ⟨U, hx, hu⟩ := x.nhds_support h
  obtain ⟨c, hc, hle⟩ := exists_affChart_le hx
  exact ⟨c, (c.mem_region' x).mpr hc, fun y hy => hu y (hle ((c.mem_region' y).mp hy))⟩

variable (c)

lemma region_mem {x} (hx : x ∈ c.region) : ∀ᶠ y in 𝓝 x, y ∈ c.region :=
  c.isOpen_region.mem_nhds hx

lemma exists_away_region_le {x : X.All} (hx : x ∈ c.region)
    {U : X.scheme.left.Opens} (hu : x.support ∈ U)
    {P : X.All → Prop} (h : ∀ᶠ y in 𝓝 x, P y) :
    ∃ a, x ∈ (c.away a).region ∧ (c.away a).opens ≤ U ∧ ∀ y ∈ (c.away a).region, P y := by
  obtain ⟨V, hx', hv⟩ := x.nhds_support h
  obtain ⟨a, ha, hle⟩ := c.exists_away_le hx (V := U ⊓ V) ⟨hu, hx'⟩
  exact ⟨a, (c.contains_away_iff _ hx).mpr ha, hle.trans inf_le_left,
    fun y hy => hv y (hle ((mem_region' _ y).mp hy)).2⟩

lemma exists_away_region {x : X.All} (hx : x ∈ c.region)
    {P : X.All → Prop} (h : ∀ᶠ y in 𝓝 x, P y) :
    ∃ a, x ∈ (c.away a).region ∧ ∀ y ∈ (c.away a).region, P y :=
  have ⟨a, ha, _, h'⟩ := c.exists_away_region_le hx (U := ⊤) True.intro h
  ⟨a, ha, h'⟩

lemma bc_region (a : R →+* S) :
    (c.bc a).region = X.allProj a ⁻¹' c.region :=
  Set.ext fun x => c.bc_contains a x.pt

lemma bc_value (a : R →+* S) (s : c.S) :
    (c.bc a).value (c.bcMap a s) = c.value s ∘ X.allProj a :=
  funext fun x => c.bc_coord a s x.pt

variable {c} in
lemma Above.region (h : c.Above u d) : c.region = u.allApp ⁻¹' d.region :=
  Set.ext fun x => h.contains_iff x.pt

end AffChart

open AffChart

/-- Regularity of a function on all complex points at a point:
locally represented by a chart coordinate. -/
def AlgAt (f : X.All → ℂ) (x : X.All) : Prop :=
  ∃ (c : X.AffChart) (a : c.S), x ∈ c.region ∧ f =ᶠ[𝓝 x] c.value a

lemma AffChart.algAt (c : X.AffChart) {x : X.All} (hx : x ∈ c.region) (a : c.S) :
    AlgAt (c.value a) x := ⟨_, _, hx, .rfl⟩

namespace AlgAt

variable {x : X.All} {f g : X.All → ℂ}

lemma congr (h : AlgAt f x) (e : g =ᶠ[𝓝 x] f) : AlgAt g x :=
  have ⟨c, a, hx, ha⟩ := h
  ⟨c, a, hx, e.trans ha⟩

lemma eventually (h : AlgAt f x) : ∀ᶠ y in 𝓝 x, AlgAt f y := by
  obtain ⟨c, a, hx, ha⟩ := h
  filter_upwards [c.region_mem hx, ha.eventually_nhds] with y hy h'
  exact ⟨c, a, hy, h'⟩

lemma exists_away (h : AlgAt f x) (c : X.AffChart) (hx : x ∈ c.region) :
    ∃ (s : c.S) (a : (c.away s).S), x ∈ (c.away s).region ∧
      Set.EqOn f ((c.away s).value a) (c.away s).region := by
  obtain ⟨d, b, hd, hb⟩ := h
  obtain ⟨s, hs, hle, h⟩ := c.exists_away_region_le hx ((d.mem_region' x).mp hd) hb
  change c.away s ≤ d at hle
  exact ⟨s, res hle b, hs, fun _ hy => (h _ hy).trans (d.value_res hle b hy).symm⟩

lemma exists_chart (h : AlgAt f x) :
    ∃ (c : X.AffChart) (a : c.S), x ∈ c.region ∧ Set.EqOn f (c.value a) c.region := by
  obtain ⟨c, hc⟩ := X.exists_affChart_contains x.pt
  obtain ⟨s, a, ha⟩ := h.exists_away c hc
  exact ⟨_, _, ha⟩

lemma eventually_ne (h : AlgAt f x) (hx : f x ≠ 0) :
    ∀ᶠ y in 𝓝 x, f y ≠ 0 := by
  obtain ⟨c, a, _, ha⟩ := h
  have : x ∈ (c.away a).region := by rwa [mem_region_away, ← ha.eq_of_nhds]
  filter_upwards [ha, region_mem _ this] with y hy hy'
  rw [hy]
  exact (c.mem_region_away _ _).mp hy'

lemma comp (u : X ⟶ Y) {f : Y.All → ℂ} (h : AlgAt f (u.allApp x)) :
    AlgAt (f ∘ u.allApp) x := by
  obtain ⟨d, a, hx, ha⟩ := h
  obtain ⟨c, hc, e⟩ := exists_mapsTo (u := u) (x := x.pt) hx
  refine ⟨c, e.map a, hc, (ha.comp_tendsto (u.continuous_allApp.tendsto _)).trans ?_⟩
  filter_upwards [c.region_mem (x := x) hc] with y hy using e.value _ hy

lemma proj (a : R →+* S) {x : (X.bc a).All} (h : AlgAt f (X.allProj a x)) :
    AlgAt (f ∘ X.allProj a) x := by
  obtain ⟨c, s, hx, hs⟩ := h
  exact ⟨c.bc a, c.bcMap a s, by rw [bc_region]; exact hx, by
    rw [bc_value]
    exact hs.comp_tendsto ((X.continuous_allProj a).tendsto _)⟩

lemma lift_open (u : X ⟶ Y) [IsOpenImmersion u.scheme.left] (h : AlgAt f x) :
    ∃ g, AlgAt g (u.allApp x) ∧ f =ᶠ[𝓝 x] g ∘ u.allApp := by
  obtain ⟨c, a, hx, ha⟩ := h
  have k := (c.above_openImage u).mapsTo
  refine ⟨_, (c.openImage u).algAt (k.region_mapsTo hx) a, ha.trans ?_⟩
  filter_upwards [c.region_mem hx] with y hy
  rw [Function.comp_apply, k.value a hy, map_openImage]; rfl

lemma comp_open_iff (u : X ⟶ Y) [IsOpenImmersion u.scheme.left] {f : Y.All → ℂ} :
    AlgAt (f ∘ u.allApp) x ↔ AlgAt f (u.allApp x) := by
  refine ⟨fun h => ?_, comp u⟩
  obtain ⟨g, hg, e⟩ := h.lift_open u
  apply hg.congr
  rw [← u.isOpenEmbedding_allApp.map_nhds_eq]
  exact e

lemma scalar (x : X.All) (r : R) : AlgAt (fun y ↦ y.r r) x := by
  obtain ⟨c, hc⟩ := X.exists_affChart_contains x.pt
  refine ⟨c, c.a r, hc, ?_⟩
  filter_upwards [c.region_mem (x := x) hc] with y hy using (c.value_a hy r).symm

lemma zero : AlgAt 0 x := (scalar x 0).congr (Eventually.of_forall fun y ↦ (map_zero y.r).symm)
lemma one : AlgAt 1 x := (scalar x 1).congr (Eventually.of_forall fun y ↦ (map_one y.r).symm)

lemma pair (h : AlgAt f x) (k : AlgAt g x) :
    ∃ (c : X.AffChart) (a b : c.S), x ∈ c.region ∧
      f =ᶠ[𝓝 x] c.value a ∧ g =ᶠ[𝓝 x] c.value b := by
  obtain ⟨c, a, hc, ha⟩ := h
  obtain ⟨s, b, hs, hb⟩ := k.exists_away c hc
  exact ⟨c.away s, res (c.away_le s) a, b, hs,
    ha.trans ((region_mem _ hs).mono fun _ hy => (c.value_res _ _ hy).symm),
    (region_mem _ hs).mono fun _ hy => hb hy⟩

lemma add (h : AlgAt f x) (k : AlgAt g x) : AlgAt (f + g) x := by
  obtain ⟨c, a, b, hx, ha, hb⟩ := h.pair k
  exact ⟨c, a + b, hx, by rw [value_add]; exact ha.add hb⟩

lemma mul (h : AlgAt f x) (k : AlgAt g x) : AlgAt (f * g) x := by
  obtain ⟨c, a, b, hx, ha, hb⟩ := h.pair k
  exact ⟨c, a * b, hx, by rw [value_mul]; exact ha.mul hb⟩

lemma neg (h : AlgAt f x) : AlgAt (-f) x := by
  obtain ⟨c, a, hx, ha⟩ := h
  exact ⟨c, -a, hx, by rw [value_neg]; exact ha.neg⟩

lemma sub (h : AlgAt f x) (k : AlgAt g x) : AlgAt (f - g) x := by
  rw [sub_eq_add_neg]; exact h.add k.neg

lemma inv (h : AlgAt f x) (hx : f x ≠ 0) : AlgAt f⁻¹ x := by
  obtain ⟨c, a, _, ha⟩ := h
  have hx' : x ∈ (c.away a).region := by rwa [mem_region_away, ← ha.eq_of_nhds]
  obtain ⟨b, hb⟩ : ∃ b : (c.away a).S, res (c.away_le a) a * b = 1 := by
    apply isUnit_iff_exists_inv.mp
    rw [res_away]
    exact IsLocalization.Away.algebraMap_isUnit (S := Localization.Away a) a
  refine ⟨_, b, hx', ?_⟩
  filter_upwards [ha, region_mem _ hx'] with y hy hy'
  apply inv_eq_of_mul_eq_one_right
  rw [hy, ← c.value_res (c.away_le a) _ hy', ← Pi.mul_apply,
    ← value_mul, hb, value_one _ hy']

lemma div (h : AlgAt f x) (k : AlgAt g x) (hx : g x ≠ 0) : AlgAt (f / g) x := by
  rw [div_eq_mul_inv]; exact h.mul (k.inv hx)

end AlgAt

end BSD.Common.Sch

namespace BSD.Plate

/-- An affine base smooth (finite presentation) over a field embeddable into ℂ.
The best-behaved case of our algebraic de Rham theory. -/
class GoodBase (R : Type) [CommRing R] : Prop where
  witness : ∃ (K : Type) (_ : Field K) (_ : K →+* ℂ) (a : K →+* R), a.Smooth

namespace GoodBase
variable {R S : Type} [CommRing R] [CommRing S] {K : Type} [Field K]

lemma of_field (r : K →+* ℂ) : GoodBase K :=
  ⟨K, inferInstance, r, .id K, .id _⟩

instance : GoodBase ℂ := of_field (.id _)

lemma smooth [h : GoodBase R] (a : R →+* S) (ha : a.Smooth) : GoodBase S :=
  have ⟨k, _, i, r, hr⟩ := h.witness
  ⟨k, inferInstance, i, a.comp r, hr.comp ha⟩

end GoodBase

end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
