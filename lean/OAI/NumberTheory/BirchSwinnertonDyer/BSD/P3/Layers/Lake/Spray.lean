module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Layers.Stage
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Functor
public import OAI.NumberTheory.BirchSwinnertonDyer.MapIso


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Lake

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex

open BSDSpec.Laurent Impact BSDSpec.Laurent.Layers

variable {C D : Type 1} [LargeCategory C] [LargeCategory D]
  [Abelian C] [Abelian D]

section

variable {X Y Z : Cpx C} {f : X ⟶ Y}

structure Spray (f : X ⟶ Y) : Prop where
  zero (i) : 2 < i → IsZero (X.X i)
  low (i) : i < 2 → IsIso (homologyMap f i)
  mono : Mono (homologyMap f 2)

namespace Spray

lemma of_crop {P} (h : IsCrop 2 P f) : Spray f :=
  ⟨h.zero, h.hlow, h.hmono _⟩

lemma comp (h : Spray f) (g : Y ⟶ Z)
    (lo : ∀ i, i < 2 → IsIso (homologyMap g i))
    (hi : Mono (homologyMap g 2)) : Spray (f ≫ g) where
  zero := h.zero
  low i hi := by
    have := h.low i hi
    have := lo i hi
    rw [homologyMap_comp]
    infer_instance
  mono := by
    have := h.mono
    rw [homologyMap_comp]
    infer_instance

lemma tail (h : Spray f) (i : ℤ) (hi : 2 < i) : IsZero (X.homology i) := by
  rw [← exactAt_iff_isZero_homology]
  exact ShortComplex.exact_of_isZero_X₂ _ (h.zero i hi)

lemma quasi {g : Z ⟶ Y} (h : Spray f) (k : Spray g)
    (e : imageSubobject (homologyMap f 2) = imageSubobject (homologyMap g 2))
    {u : X ⟶ Z} (c : u ≫ g = f) : QuasiIso u := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have a : homologyMap u i ≫ homologyMap g i = homologyMap f i := by
    rw [← homologyMap_comp, c]
  rcases lt_trichotomy i 2 with hi | rfl | hi
  · have := h.low i hi
    have := k.low i hi
    exact IsIso.of_isIso_fac_right a
  · have := h.mono
    have := k.mono
    have := mono_of_mono_fac a
    have hp : Epi (homologyMap u 2) := by
      rw [← Subobject.image_eq_top_iff]
      apply Subobject.push_injective (homologyMap g 2)
      rw [← Subobject.image_comp, a, e, Subobject.push_top]
    exact isIso_of_mono_of_epi _
  · exact (h.tail i hi).isIso (k.tail i hi) _

end Spray

variable (W : C ⥤ D) [W.Additive] [PreservesFiniteLimits W] [PreservesFiniteColimits W]

lemma Spray.wire (h : Spray f) : Spray ((complexes W).map f) where
  zero i hi := W.map_isZero (h.zero i hi)
  low i hi := by
    have := h.low i hi
    exact IsIso.of_isIso_fac_right (mapHomologyIso_hom_naturality W i f)
  mono := by
    have := h.mono
    exact mono_of_mono_fac (mapHomologyIso_hom_naturality W 2 f)

lemma kernel_shift {A B A' B' : D} {k : A ⟶ B} {k' : A' ⟶ B'}
    (u : A ⟶ A') (v : B ⟶ B') (c : k ≫ v = u ≫ k') [Mono v]
    (h : kernelSubobject k' ≤ imageSubobject u) :
    (kernelSubobject k).push u = kernelSubobject k' := by
  rw [← Subobject.push_pull_of_le h]
  congr 1
  rw [← Subobject.kernel_comp, ← c, Subobject.kernel_comp,
    Subobject.kernel_eq_bot_iff.mpr (inferInstance : Mono v), Subobject.pull_bot]

lemma wire_test (g : Y ⟶ Z)
    (h : imageSubobject (homologyMap f 2) = kernelSubobject (homologyMap g 2)) :
    imageSubobject (homologyMap ((complexes W).map f) 2) =
      kernelSubobject (homologyMap ((complexes W).map g) 2) := by
  apply Subobject.push_injective (Y.mapHomologyIso W 2).hom
  rw [kernel_shift _ _ (mapHomologyIso_hom_naturality W 2 g),
    ← Subobject.image_comp, mapHomologyIso_hom_naturality,
    Subobject.image_comp_epi, ← Subobject.fmap_image, h, Subobject.fmap_kernel]
  exact le_top.trans_eq (Subobject.image_eq_top_iff.mpr inferInstance).symm

end
section

variable {V : Type} [Finite V] {E : Type 1} [LargeCategory E]
  [Preadditive E] {F : V → Type 1} [∀ v, LargeCategory (F v)] [∀ v, Preadditive (F v)]
  {res : ∀ v, E ⥤ F v}
  {S : Finset Nat.Primes} {Q : Type} [Group Q] [TopologicalSpace Q]
  {R : V → Type} [∀ v, Group (R v)] [∀ v, TopologicalSpace (R v)]
  {loc : ∀ v, R v →ₜ* Q}
  {t : Tableau S loc} {r : Rack S loc res} {art pg : Side res D}
  {e : Route art pg} {d : ℤ}
  (s : Stage t r e d) (hd : 2 ≤ d)

include s hd

lemma two_zone (v : V) (x : F v) : Mono (homologyMap ((e.zone v).app x) 2) := by
  rcases hd.eq_or_lt with rfl | hd
  · exact s.zone_top v x
  · have := s.zone_low v x 2 hd
    infer_instance

lemma Spray.zone {v : V} {x : F v} {Z : Cpx D} {f : Z ⟶ (art.zone v).obj x}
    (h : Spray f) : Spray (f ≫ (e.zone v).app x) :=
  h.comp _ (fun _ hi ↦ s.zone_low _ _ _ (hi.trans_le hd)) (two_zone s hd _ _)

/-- Exact effect of a local condition. Evaluation maps on H² of
shifted locals carry the subobject given by *any* encoding into and
onto the subobject given by that encoding after sections.
If d=2 this uses that the latter kernel is in the evaluation image
(local trial bound). -/
lemma section_test {v : V} {x y : F v} {Z : Cpx D} {f : Z ⟶ (art.zone v).obj x}
    (a : x ⟶ y) (ha : Function.Injective ((r.localView v).map a).f)
    (h : imageSubobject (homologyMap f 2) = art.zoneTrial 2 v a) :
    imageSubobject (homologyMap (f ≫ (e.zone v).app x) 2) =
      pg.zoneTrial 2 v a := by
  rw [homologyMap_comp, Subobject.image_comp, h]
  have := two_zone s hd v y
  refine kernel_shift _ (homologyMap ((e.zone v).app y) 2)
    (by rw [← homologyMap_comp, ← homologyMap_comp, (e.zone v).naturality]) ?_
  rcases hd.eq_or_lt with rfl | hd
  · exact s.crown.zone_le v a ha
  · have := s.zone_low v x 2 hd
    exact le_top.trans_eq (Subobject.image_eq_top_iff.mpr inferInstance).symm

end

lemma incoming_image {X Y L M : Cpx D}
    {f : L ⟶ X} {g : M ⟶ Y} {e : X ⟶ Y} {a : L ⟶ M} [QuasiIso a]
    (h : f ≫ e = a ≫ g) (i : ℤ) :
    imageSubobject (homologyMap g i) ≤ imageSubobject (homologyMap e i) := by
  rw [← Subobject.image_comp_epi (homologyMap a i), ← homologyMap_comp, ← h,
    homologyMap_comp]
  exact imageSubobject_comp_le ..

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Lake
