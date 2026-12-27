module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Skylark.Kit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Cylinder
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank

/-! Independently of pairing isomorphisms, appending two sensors
is given by intersecting inflated subobjects. -/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Skylark

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory
open BSDSpec.Skylark P2 SharedCat

-- Definitional equality of the two recursive tensorPi's
set_option smartUnfolding false

variable {I J K : Type} [Finite I] [Finite J] [Finite K]
variable (C : Type 1) [SmallCategory C] [MonoidalCategory C]
  [SymmetricCategory C] (e : (I ⊕ J) ≃ K)

public theorem pairing_nonempty : Nonempty (Pairing C e) := by
  refine ⟨⟨fun X => (tensorPi.byTwo e X).symm, ?_⟩⟩
  intro X Y u
  change (tensorPi.byTwo e X).inv ≫ tensorPi.map u =
    (tensorPi.map _ ⊗ₘ tensorPi.map _) ≫ (tensorPi.byTwo e Y).inv
  rw [Iso.eq_comp_inv, Category.assoc, Iso.inv_comp_eq]
  exact tensorPi.byTwo_naturality ..

variable {C e} (f : Pairing C e)

def retie (X : K → C) : tensorPi X ≅ tensorPi X :=
  tensorPi.byTwo e X ≪≫ f.iso X

lemma natural_retie {X Y : K → C} (u : ∀ k, X k ⟶ Y k) :
    tensorPi.map u ≫ (retie f Y).hom = (retie f X).hom ≫ tensorPi.map u := by
  unfold retie
  rw [Iso.trans_hom, Iso.trans_hom, Category.assoc, ← Category.assoc (tensorPi.map u),
    tensorPi.byTwo_naturality, Category.assoc]
  exact congrArg (_ ≫ ·) (f.natural u).symm

variable [Abelian C] (X : K → C)

lemma retie_box (x : ∀ k, Subobject (X k)) :
    (Subobject.tensorAll x).push (retie f X).hom = Subobject.tensorAll x := by
  rw [Subobject.tensorAll_def, ← Subobject.image_comp, natural_retie,
    Subobject.image_comp_epi]

variable [TensorExact C] [Length C] [Length.Multiplicative C] [Length.Complete C]
  {α : Type*} (v : ∀ k, α → Score (Subobject (X k)))

lemma retie_sensor {x} (hx : IsSensor (Sensor.rect X v) x) :
    x.push (retie f X).hom = x := by
  let i := Subobject.pushOrderIso (retie f X).hom
  have hi := Score.IsMap.of_orderIso i
  have h : (fun a => (Sensor.rect X v a).map i hi) = Sensor.rect X v :=
    funext fun _ => Score.ext fun _ => retie_box ..
  refine hx.induction ?_ (isClosed_eq (continuous_push _) continuous_id)
  rintro _ ⟨g, rfl⟩
  change ((g.eval (Sensor.rect X v)).map i hi).level 0 = _
  rw [g.map_eval _ i hi i.map_inf i.map_sup, h]

public abbrev fst (e : (I ⊕ J) ≃ K) : I ↪ K :=
  Function.Embedding.inl.trans e.toEmbedding

public abbrev snd (e : (I ⊕ J) ≃ K) : J ↪ K :=
  Function.Embedding.inr.trans e.toEmbedding

public theorem pair_eq (x y)
    (hs : IsSensor (Sensor.rect X v)
      (Subobject.inflate (fst e) X x ⊓ Subobject.inflate (snd e) X y)) :
    (f.pair X x y : Subobject (tensorPi X)) =
      Subobject.inflate (fst e) X x ⊓ Subobject.inflate (snd e) X y := by
  refine Eq.trans ?_ (retie_sensor f X v hs)
  have h : (Subobject.inflate (fst e) X x ⊓ Subobject.inflate (snd e) X y).push
      (tensorPi.byTwo e X).hom = x.tensor y :=
    Subobject.push_inter_byTwo ..
  rw [retie, Iso.trans_hom, Subobject.push_comp, h]
  rw [Pairing.pair, Subobject.image_comp]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Skylark
