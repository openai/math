module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var
public import OAI.NumberTheory.Langlands.SpacePullback
public import Mathlib.Analysis.Complex.Basic

/-!
# Complex points of spaces over ℂ

With the final topology (and later plot structure) for affine tests. Implemented
directly via families locally parametrized by points of affines with continuous
coordinates.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Betti

open EtaleTheory CategoryTheory NumberTheory.Langlands.AG Space
open Filter Topology

abbrev complexTest := CommAlgCat.of ℤ ℂ
abbrev conjTest : complexTest ⟶ complexTest :=
  CommAlgCat.ofHom (starRingEnd ℂ).toIntAlgHom

@[ext]
structure An (X : Over (spec ℂ)) where
  val : X.left complexTest
  over : X.hom.app val = 𝟙 _

namespace An

open NumberTheory.Langlands

variable {X Y Z : Over (spec ℂ)}

def map (f : X ⟶ Y) (x : An X) : An Y where
  val := f.left.app x.val
  over := by rw [← comp_app, Over.w f, x.over]

@[simp] lemma map_val (f : X ⟶ Y) (x : An X) : (map f x).val = f.left.app x.val := rfl

@[simp] lemma map_id (X : Over (spec ℂ)) : map (𝟙 X) = id := rfl

lemma map_comp (f : X ⟶ Y) (g : Y ⟶ Z) : map (f ≫ g) = map g ∘ map f := rfl


lemma conjTest_sq : conjTest ≫ conjTest = 𝟙 _ := by
  ext z
  exact star_star _

def antiMap (f : X.left ⟶ Y.left) (w : f ≫ Y.hom = X.hom ≫ sp (starRingEnd ℂ))
    (x : An X) : An Y where
  val := Y.left.map conjTest (f.app x.val)
  over := by
    rw [Space.Hom.naturality, ← comp_app, w, comp_app, x.over]
    exact conjTest_sq

/-- Unbundled points also convenient for anti-maps over conjugation. -/
def hom (x : An X) : spec ℂ ⟶ X.left := ofPoint x.val

set_option backward.isDefEq.respectTransparency.types false in
@[simp, reassoc] lemma hom_over (x : An X) : x.hom ≫ X.hom = 𝟙 _ :=
  ext_spec (by simp only [hom, comp_app, ofPoint_id, id_app]; exact x.over)

lemma hom_map (f : X ⟶ Y) (x : An X) : (map f x).hom = x.hom ≫ f.left :=
  (ofPoint_comp ..).symm

lemma hom_antiMap (f : X.left ⟶ Y.left) (w : f ≫ Y.hom = X.hom ≫ sp (starRingEnd ℂ))
    (x : An X) :
    (antiMap f w x).hom = sp (starRingEnd ℂ) ≫ x.hom ≫ f :=
  (ofPoint_map ..).trans (congrArg _ (ofPoint_comp ..).symm)

lemma hom_injective : Function.Injective (hom (X := X)) :=
  fun _ _ h => An.ext ((pointEquiv ..).injective h)

def ofHom (u : spec ℂ ⟶ X.left) (h : u ≫ X.hom = 𝟙 _) : An X where
  val := u.app (𝟙 _)
  over := by erw [← comp_app, h, id_app]

@[simp] lemma hom_ofHom (u : spec ℂ ⟶ X.left) (h : u ≫ X.hom = 𝟙 _) :
    (ofHom u h).hom = u := ofPoint_app_id _

def pointEquiv (X : Over (spec ℂ)) : An X ≃ (Over.mk (𝟙 _) ⟶ X) where
  toFun x := Over.homMk x.hom x.hom_over
  invFun f := ofHom f.left (Over.w f)
  left_inv _ := hom_injective (hom_ofHom ..)
  right_inv _ := Over.OverMorphism.ext (hom_ofHom ..)

def prodEquiv {l : Z ⟶ X} {r : Z ⟶ Y} (sq : IsPullback l.left r.left X.hom Y.hom) :
    An Z ≃ An X × An Y :=
  Equiv.ofBijective (fun z => (map l z, map r z)) (by
    constructor
    · intro m n h
      exact An.ext (sq.app_ext (congrArg (val ∘ Prod.fst) h) (congrArg (val ∘ Prod.snd) h))
    · rintro ⟨x,y⟩
      obtain ⟨z,h,h'⟩ := sq.exists_app x.val y.val (x.over.trans y.over.symm)
      exact ⟨⟨z, by rw [← Over.w l, comp_app, h, x.over]⟩, Prod.ext (An.ext h) (An.ext h')⟩)

lemma prodEquiv_apply {l : Z ⟶ X} {r : Z ⟶ Y} (sq : IsPullback l.left r.left X.hom Y.hom)
    (z : An Z) : prodEquiv sq z = (map l z, map r z) := rfl


/-- Coordinate regularity predicates used to implement final structures. -/
structure Regular (T : Type) [TopologicalSpace T] where
  atPt : (T → ℂ) → T → Prop
  cont {f t} : atPt f t → ContinuousAt f t
  congr {f g t} : atPt f t → f =ᶠ[𝓝 t] g → atPt g t
  const (z t) : atPt (fun _ => z) t
  add {f g t} : atPt f t → atPt g t → atPt (f+g) t
  neg {f t} : atPt f t → atPt (-f) t
  mul {f g t} : atPt f t → atPt g t → atPt (f*g) t
  inv {f t} : atPt f t → f t ≠ 0 → atPt f⁻¹ t

@[instance_reducible] def topRegular (T : Type) [TopologicalSpace T] : Regular T where
  atPt := ContinuousAt
  cont h := h
  congr h e := h.congr e
  const _ _ := continuousAt_const
  add := ContinuousAt.add
  neg := ContinuousAt.neg
  mul := ContinuousAt.mul
  inv := ContinuousAt.inv₀

variable {T : Type} [TopologicalSpace T] {R : Regular T}
  {p : T → An X} {t : T}

def FamilyAt (R : Regular T) (p : T → An X) (t : T) : Prop :=
  ∃ (A : CommAlgCat.{0} ℤ) (x : X.left A) (v : T → (A ⟶ complexTest)),
    ∀ᶠ s in 𝓝 t, X.left.map (v s) x = (p s).val ∧
      ∀ a, R.atPt (fun u => v u a) s

namespace FamilyAt

lemma const (R : Regular T) (x : An X) (t : T) : FamilyAt R (fun _ => x) t :=
  ⟨_, x.val, fun _ => 𝟙 _, Eventually.of_forall fun s => ⟨X.left.map_id _, fun _ => R.const _ s⟩⟩

lemma congr {q} (h : FamilyAt R p t) (e : p =ᶠ[𝓝 t] q) : FamilyAt R q t := by
  obtain ⟨A,x,v,h⟩ := h
  refine ⟨A,x,v, ?_⟩
  filter_upwards [h,e] with s hs he
  rwa [← he]

lemma eventually (h : FamilyAt R p t) : ∀ᶠ s in 𝓝 t, FamilyAt R p s := by
  obtain ⟨A,x,v,h⟩ := h
  filter_upwards [eventually_eventually_nhds.mpr h] with _ hs
  exact ⟨A,x,v,hs⟩

lemma top (h : FamilyAt R p t) : FamilyAt (topRegular T) p t := by
  obtain ⟨A,x,v,h⟩ := h
  exact ⟨A,x,v,h.mono (fun _ hs => ⟨hs.1, fun _ => R.cont (hs.2 _)⟩)⟩

lemma map (f : X ⟶ Y) (h : FamilyAt R p t) : FamilyAt R (map f ∘ p) t := by
  obtain ⟨A,x,v,h⟩ := h
  refine ⟨A,f.left.app x,v, ?_⟩
  filter_upwards [h] with s hs
  rw [← Hom.naturality, hs.1]
  exact ⟨rfl, hs.2⟩

variable {S : Type} [TopologicalSpace S] {R' : Regular S} {g : S → T} {s : S}

lemma comp (h : FamilyAt R p (g s)) (gc : ContinuousAt g s)
    (hg : ∀ᶠ u in 𝓝 s, ∀ φ, R.atPt φ (g u) → R'.atPt (φ ∘ g) u) :
    FamilyAt R' (p ∘ g) s := by
  obtain ⟨A,x,v,h⟩ := h
  refine ⟨A,x,v ∘ g, ?_⟩
  filter_upwards [gc.eventually h,hg] with u hu hφ
  exact ⟨hu.1, fun _ => hφ _ (hu.2 _)⟩

lemma anti (f : X.left ⟶ Y.left) (w : f ≫ Y.hom = X.hom ≫ sp (starRingEnd ℂ))
    (h : FamilyAt R p (g s)) (gc : ContinuousAt g s)
    (hg : ∀ᶠ u in 𝓝 s, ∀ φ, R.atPt φ (g u) → R'.atPt (star ∘ φ ∘ g) u) :
    FamilyAt R' (antiMap f w ∘ p ∘ g) s := by
  obtain ⟨A,x,v,h⟩ := h
  refine ⟨A,f.app x,fun u => v (g u) ≫ conjTest, ?_⟩
  filter_upwards [gc.eventually h,hg] with u hu hφ
  rw [Space.map_comp, ← Hom.naturality, hu.1]
  exact ⟨rfl, fun _ => hφ _ (hu.2 _)⟩

end FamilyAt

variable {A : CommAlgCat.{0} ℤ}

/-- Coordinate on test. -/
def coord {u : Spec A ⟶ spec ℂ} (a : A) (x : An (Over.mk u)) : ℂ :=
  let z : A ⟶ complexTest := x.val; z a

lemma familyAt_spec {u : Spec A ⟶ spec ℂ} {p : T → An (Over.mk u)} :
    FamilyAt R p t ↔ ∀ᶠ s in 𝓝 t, ∀ a, R.atPt (coord a ∘ p) s := by
  constructor
  · rintro ⟨B,x,v,h⟩
    change (A ⟶ B) at x
    filter_upwards [eventually_eventually_nhds.mpr h] with s hs a
    apply R.congr ((mem_of_mem_nhds hs).2 (x a))
    filter_upwards [hs] with t ht
    exact congrArg (fun z : A ⟶ complexTest => z a) ht.1
  · intro h
    exact ⟨A,𝟙 _,fun s => (p s).val,h.mono (fun _ hs => ⟨rfl, hs⟩)⟩

/-- Final test topology. -/
def Open (s : Set (An X)) := ∀ ⦃T : Type⦄ [TopologicalSpace T] {p : T → An X} {t : T},
    FamilyAt (topRegular T) p t → p t ∈ s → ∀ᶠ u in 𝓝 t, p u ∈ s

instance : TopologicalSpace (An X) where
  IsOpen := Open
  isOpen_univ := by intro _ _ _ _ _ _; exact Eventually.of_forall fun _ => trivial
  isOpen_inter _ _ hs ht _ _ _ _ hp hx := (hs hp hx.1).and (ht hp hx.2)
  isOpen_sUnion _ h _ _ _ _ hp hx := by
    obtain ⟨s,hs,hx⟩ := hx
    exact (h _ hs hp hx).mono fun _ hu => ⟨s,hs,hu⟩

lemma FamilyAt.continuousAt (h : FamilyAt R p t) : ContinuousAt p t := by
  rw [ContinuousAt, tendsto_nhds]
  intro s hs hx
  exact (show Open s from hs) h.top hx

lemma continuous_of_family {S : Type*} [TopologicalSpace S] (f : An X → S)
    (h : ∀ {T : Type} [TopologicalSpace T] {p : T → An X} {t},
      FamilyAt (topRegular T) p t → ContinuousAt (f ∘ p) t) :
    Continuous f :=
  continuous_def.mpr fun s hs => by
    intro T _ p t hp hx
    exact (h hp) (hs.mem_nhds hx)

lemma continuous (f : X ⟶ Y) : Continuous (map f) :=
  continuous_of_family _ fun h => (h.map f).continuousAt

lemma continuous_anti (f : X.left ⟶ Y.left)
    (w : f ≫ Y.hom = X.hom ≫ sp (starRingEnd ℂ)) :
    Continuous (antiMap f w) := by
  apply continuous_of_family
  intro T _ p t hp
  exact (hp.anti (R' := topRegular T) (g := id) f w continuousAt_id
    (Eventually.of_forall fun _ _ h => ContinuousAt.star h)).continuousAt

lemma continuous_coord {u : Spec A ⟶ spec ℂ} (a : A) :
    Continuous (coord (u := u) a) :=
  continuous_of_family _ fun h => mem_of_mem_nhds (familyAt_spec.mp h) a

lemma continuous_spec {u : Spec A ⟶ spec ℂ} {p : T → An (Over.mk u)} :
    Continuous p ↔ ∀ a, Continuous (coord a ∘ p) := by
  refine ⟨fun h _ => (continuous_coord _).comp h, fun h => continuous_iff_continuousAt.mpr fun _ =>
    FamilyAt.continuousAt (R := topRegular T) (familyAt_spec.mpr ?_)⟩
  exact Eventually.of_forall fun _ a => (h a).continuousAt

lemma isEmbedding_spec (u : Spec A ⟶ spec ℂ) :
    IsEmbedding (fun x : An (Over.mk u) => fun a => coord a x) := by
  let i (x : An (Over.mk u)) (a) := coord a x
  refine ⟨⟨le_antisymm (continuous_iff_le_induced.mp
    (continuous_pi (fun a => continuous_coord a))) ?_⟩, ?_⟩
  · rw [← continuous_id_iff_le]
    let t := TopologicalSpace.induced i inferInstance
    have hc : Continuous[t, _] i := continuous_induced_dom
    exact (@continuous_spec _ t _ _ id).mpr fun a => (continuous_apply a).comp hc
  · intro x y h
    refine An.ext ?_
    change (_ : A ⟶ complexTest) = _
    ext a
    exact congrFun h a

end An
end OAI.AlgebraicGeometry.Langlands.Betti
