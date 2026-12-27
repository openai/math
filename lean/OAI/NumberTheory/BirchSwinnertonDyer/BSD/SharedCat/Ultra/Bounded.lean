module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra.Basic
import Mathlib.Basic.ENNReal.BigOperators

/-!
# Rank ultralimits: boundedness criteria
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Filter
open scoped ENNReal Topology

universe w v u

variable {I : Type w} {C : I → Type u}
variable [∀ i, Category.{v} (C i)] [∀ i, Abelian (C i)]
variable (U : Ultra C)

variable {U} {X Y Z : ∀ i, C i}

namespace Bounded

lemma ne_top (hX : U.Bounded X) : U.piLen X ≠ ∞ := hX

lemma of_tendsto {a : ℝ≥0∞} (ha : a ≠ ∞)
    (h : Tendsto (fun i => U.L i (X i)) U.u (𝓝 a)) : U.Bounded X := by
  rw [bounded_iff, tendsto_nhds_unique (U.tendsto_piLen X) h]
  exact ha

lemma of_bound {a : ℝ≥0∞} (ha : a ≠ ∞) (h : ∀ᶠ i in U.u, U.L i (X i) ≤ a) :
    U.Bounded X :=
  ne_top_of_le_ne_top ha (le_of_tendsto (U.tendsto_piLen X) h)

lemma exists_bound (hX : U.Bounded X) :
    ∃ a : ℝ≥0∞, a ≠ ∞ ∧ ∀ᶠ i in U.u, U.L i (X i) ≤ a := by
  obtain ⟨a, h, ha⟩ := exists_between (lt_top_iff_ne_top.mpr hX.ne_top)
  exact ⟨a, ha.ne, (U.tendsto_piLen X).eventually (ge_mem_nhds h)⟩

lemma eventually_ne_top (hX : U.Bounded X) : ∀ᶠ i in U.u, U.L i (X i) ≠ ∞ :=
  (U.tendsto_piLen X).eventually (eventually_ne_nhds hX.ne_top)

lemma of_le_tendsto {a : ℝ≥0∞} (ha : a ≠ ∞) {b : I → ℝ≥0∞} (hb : Tendsto b U.u (𝓝 a))
    (h : ∀ᶠ i in U.u, U.L i (X i) ≤ b i) : U.Bounded X :=
  ne_top_of_le_ne_top ha (le_of_tendsto_of_tendsto (U.tendsto_piLen X) hb h)

lemma of_le (hY : U.Bounded Y) (h : ∀ᶠ i in U.u, U.L i (X i) ≤ U.L i (Y i)) :
    U.Bounded X :=
  of_le_tendsto hY.ne_top (U.tendsto_piLen Y) h

lemma of_le_add (hY : U.Bounded Y) (hZ : U.Bounded Z)
    (h : ∀ᶠ i in U.u, U.L i (X i) ≤ U.L i (Y i) + U.L i (Z i)) : U.Bounded X :=
  of_le_tendsto (ENNReal.add_ne_top.mpr ⟨hY.ne_top, hZ.ne_top⟩)
    ((U.tendsto_piLen Y).add (U.tendsto_piLen Z)) h

lemma congr (hX : U.Bounded X) (h : ∀ᶠ i in U.u, X i = Y i) : U.Bounded Y :=
  hX.of_le (h.mono fun _ hi => by rw [hi])

lemma of_eventually_iso (hX : U.Bounded X) (h : ∀ᶠ i in U.u, Nonempty (X i ≅ Y i)) :
    U.Bounded Y :=
  hX.of_le (h.mono fun i hi => ((U.L i).len_iso hi.some).ge)

lemma of_iso (hX : U.Bounded X) (e : ∀ i, X i ≅ Y i) : U.Bounded Y :=
  hX.of_eventually_iso (Eventually.of_forall fun i => ⟨e i⟩)

lemma of_eventually_mono (hY : U.Bounded Y) {f : ∀ i, X i ⟶ Y i}
    (h : ∀ᶠ i in U.u, Mono (f i)) : U.Bounded X :=
  hY.of_le (h.mono fun i _ => (U.L i).len_le_of_mono (f i))

lemma of_mono (hY : U.Bounded Y) (f : ∀ i, X i ⟶ Y i) [h : ∀ i, Mono (f i)] :
    U.Bounded X :=
  hY.of_eventually_mono (Eventually.of_forall h)

lemma of_eventually_epi (hX : U.Bounded X) {f : ∀ i, X i ⟶ Y i}
    (h : ∀ᶠ i in U.u, Epi (f i)) : U.Bounded Y :=
  hX.of_le (h.mono fun i _ => (U.L i).len_le_of_epi (f i))

lemma of_epi (hX : U.Bounded X) (f : ∀ i, X i ⟶ Y i) [h : ∀ i, Epi (f i)] :
    U.Bounded Y :=
  hX.of_eventually_epi (Eventually.of_forall h)

lemma subobject (hX : U.Bounded X) (S : ∀ i, Subobject (X i)) :
    U.Bounded (fun i => S i) :=
  hX.of_mono (fun i => (S i).arrow)

lemma quot (hX : U.Bounded X) (S : ∀ i, Subobject (X i)) :
    U.Bounded (fun i => (S i).quot) :=
  hX.of_epi (fun i => (S i).proj)

lemma kernel (hX : U.Bounded X) (f : ∀ i, X i ⟶ Y i) : U.Bounded (fun i => kernel (f i)) :=
  hX.of_mono (fun i => kernel.ι (f i))

lemma cokernel (hY : U.Bounded Y) (f : ∀ i, X i ⟶ Y i) :
    U.Bounded (fun i => cokernel (f i)) :=
  hY.of_epi (fun i => cokernel.π (f i))

lemma image_source (hX : U.Bounded X) (f : ∀ i, X i ⟶ Y i) :
    U.Bounded (fun i => image (f i)) :=
  hX.of_epi (fun i => factorThruImage (f i))

lemma image_target (hY : U.Bounded Y) (f : ∀ i, X i ⟶ Y i) :
    U.Bounded (fun i => image (f i)) :=
  hY.of_mono (fun i => image.ι (f i))

lemma of_isZero (h : ∀ᶠ i in U.u, IsZero (X i)) : U.Bounded X :=
  of_bound ENNReal.zero_ne_top (h.mono fun i hi => ((U.L i).len_of_isZero hi).le)

open scoped ZeroObject in
lemma zero : U.Bounded (fun _ => 0) :=
  of_isZero (Eventually.of_forall fun _ => isZero_zero _)

lemma biprod (hX : U.Bounded X) (hY : U.Bounded Y) :
    U.Bounded (fun i => X i ⊞ Y i) :=
  hX.of_le_add hY (Eventually.of_forall fun _ => (Len.len_biprod ..).le)

variable {J : Type*}

lemma of_le_sum (s : Finset J) (A : J → ∀ i, C i) (ha : ∀ j ∈ s, U.Bounded (A j))
    (h : ∀ᶠ i in U.u, U.L i (X i) ≤ ∑ j ∈ s, U.L i (A j i)) : U.Bounded X :=
  of_le_tendsto (ENNReal.sum_ne_top.mpr (fun j hj => (ha j hj).ne_top))
    (tendsto_finsetSum s fun j _ => U.tendsto_piLen (A j)) h

lemma biproduct [Finite J] (A : J → ∀ i, C i) (ha : ∀ j, U.Bounded (A j)) :
    U.Bounded (fun i => ⨁ (fun j => A j i)) := by
  cases nonempty_fintype J
  exact of_le_sum Finset.univ A (fun j _ => ha j)
    (Eventually.of_forall fun _ => (Len.len_biproduct ..).le)

lemma bicone [Finite J] {A : J → ∀ i, C i} (ha : ∀ j, U.Bounded (A j))
    {b : ∀ i, Bicone (fun j => A j i)} (hb : ∀ i, (b i).IsBilimit) :
    U.Bounded (fun i => (b i).pt) := by
  cases nonempty_fintype J
  exact of_le_sum Finset.univ A (fun j _ => ha j)
    (Eventually.of_forall fun i => (Len.len_bicone _ (hb i)).le)

lemma of_exact {S : ∀ i, ShortComplex (C i)} (h : ∀ᶠ i in U.u, (S i).Exact)
    (ha : U.Bounded fun i => (S i).X₁) (hc : U.Bounded fun i => (S i).X₃) :
    U.Bounded (fun i => (S i).X₂) :=
  ha.of_le_add hc (h.mono fun _ hi => Len.len_le_of_exact _ hi)

/-- Boundedness checked by a mono in the unrestricted limit. -/
lemma of_mono_raw (hY : U.Bounded Y) (f : U.rawQ.obj X ⟶ U.rawQ.obj Y) [Mono f] :
    U.Bounded X := by
  have k := elen_le_of_mono f
  rw [elen_rawQ, elen_rawQ] at k
  exact ne_top_of_le_ne_top hY.ne_top k

lemma of_epi_raw (hX : U.Bounded X) (f : U.rawQ.obj X ⟶ U.rawQ.obj Y) [Epi f] :
    U.Bounded Y := by
  have k := elen_le_of_epi f
  rw [elen_rawQ, elen_rawQ] at k
  exact ne_top_of_le_ne_top hX.ne_top k

end Bounded

variable (U)

lemma bounded_iff_exists :
    U.Bounded X ↔ ∃ a : ℝ≥0∞, a ≠ ∞ ∧ ∀ᶠ i in U.u, U.L i (X i) ≤ a :=
  ⟨fun h => h.exists_bound, fun ⟨_, ha, h⟩ => Bounded.of_bound ha h⟩


/-- Families uniformly bounded everywhere. -/
def UniformlyBounded : ObjectProperty (∀ i, C i) :=
  fun X => ∃ a : ℝ≥0∞, a ≠ ∞ ∧ ∀ i, U.L i (X i) ≤ a

lemma uniform_le : U.UniformlyBounded ≤ U.Bounded :=
  fun _ ⟨_, ha, h⟩ => Bounded.of_bound ha (Eventually.of_forall h)

open scoped ZeroObject

instance : U.UniformlyBounded.IsSerreClass where
  exists_zero := ⟨(fun _ => 0), Pi.isZero_iff.mpr (fun _ => isZero_zero _),
    0, ENNReal.zero_ne_top, fun i => (U.L i).len_zero.le⟩
  prop_of_mono f hf := by
    have := (Pi.mono_iff f).mp hf
    rintro ⟨_, ha, h⟩
    exact ⟨_, ha, fun i => ((U.L i).len_le_of_mono (f i)).trans (h i)⟩
  prop_of_epi f hf := by
    have := (Pi.epi_iff f).mp hf
    rintro ⟨_, ha, h⟩
    exact ⟨_, ha, fun i => ((U.L i).len_le_of_epi (f i)).trans (h i)⟩
  prop_X₂_of_shortExact h := by
    rintro ⟨_, ha, hx⟩ ⟨_, hb, hz⟩
    exact ⟨_, ENNReal.add_ne_top.mpr ⟨ha, hb⟩, fun i =>
      ((U.L i).len_shortExact ((Pi.shortExact_iff _).mp h i)).le.trans
        (add_le_add (hx i) (hz i))⟩

lemma exists_uniform (h : U.Bounded X) :
    ∃ Y, U.UniformlyBounded Y ∧ ∀ᶠ i in U.u, Y i = X i := by
  obtain ⟨a, ha, hx⟩ := h.exists_bound
  classical
  refine ⟨fun i => if U.L i (X i) ≤ a then X i else 0, ⟨a, ha, ?_⟩, hx.mono fun _ hi => _root_.ite_eq_left hi⟩
  intro i
  dsimp only
  split
  · assumption
  · rw [Len.len_zero]
    exact bot_le

abbrev UniformCat := U.UniformlyBounded.FullSubcategory

def uniformInclusion : U.UniformCat ⥤ U.Bdd :=
  U.Bounded.lift U.UniformlyBounded.ι fun Y => U.uniform_le _ Y.property

instance : PreservesFiniteLimits U.uniformInclusion := by
  unfold uniformInclusion
  infer_instance

instance : PreservesFiniteColimits U.uniformInclusion := by
  unfold uniformInclusion
  infer_instance

lemma uniformInclusion_subobjectSurjective : U.uniformInclusion.SubobjectSurjective := by
  intro Y S
  obtain ⟨T, h⟩ := Subobject.ambient_surjective (X := Y) S.ambient
  refine ⟨T, Subobject.ambient_injective ?_⟩
  rw [Subobject.ambient, ← Subobject.fmap_comp]
  exact h

/-- Limiting length restricted to the everywhere-bounded category. -/
def uniformLen : Len U.UniformCat ℝ :=
  U.bddLen.precomp U.uniformInclusion

/-- The quotient restricted to everywhere-bounded objects. -/
def uniformQ : U.UniformCat ⥤ U.UL :=
  U.uniformInclusion ⋙ U.Q

instance : PreservesFiniteLimits U.uniformQ :=
  comp_preservesFiniteLimits _ _

instance : PreservesFiniteColimits U.uniformQ :=
  comp_preservesFiniteColimits _ _

instance : U.uniformQ.EssSurj where
  mem_essImage X := by
    obtain ⟨Y, hY, h⟩ := U.exists_uniform X.bounded
    exact ⟨⟨Y, hY⟩, ⟨U.identify _ X h⟩⟩

lemma len_uniformQ (X) : len (U.uniformQ.obj X) = U.uniformLen X := U.len_Q _

/-- Thus the same rank limit is obtained with uniform boundedness. -/
instance : U.uniformQ.IsLocalization U.uniformLen.null.isoModSerre := by
  rw [Serre.isLocalization_iff]
  refine ⟨inferInstance,
    U.uniformInclusion_subobjectSurjective.comp U.Q_subobjectSurjective, fun X => ?_⟩
  rw [← len_eq_zero, len_uniformQ]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra
