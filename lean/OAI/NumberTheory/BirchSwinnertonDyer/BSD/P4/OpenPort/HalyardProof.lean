module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Halyard
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wake
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WideBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slice.Exact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Pull
import OAI.NumberTheory.BirchSwinnertonDyer.Presentation
import OAI.NumberTheory.BirchSwinnertonDyer.LongExact
import Mathlib.CategoryTheory.Linear.FunctorCategory
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Matrices


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat P3.Paired Rope

variable {S : Set Nat.Primes} {C D : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
  [Category* D] [Abelian D] {M : Entries S ⥤ Pair C ℤ} (H : C ⥤ D) [H.Additive]

lemma Halyard.descend {E : Type*} [Category* E] [Abelian E]
    (K : D ⥤ E) [K.Full] [K.Faithful] [K.Additive]
    [PreservesFiniteLimits K] [PreservesFiniteColimits K]
    (h : Halyard M (H ⋙ K)) : Halyard M H := by
  obtain ⟨A,_,_,_,⟨r⟩⟩ := h
  have pack (n) : ∃ g : A ⥤ D, Nonempty (g ⋙ K ≅ r.get n) := by
    have hi (x) : K.essImage ((r.get n).obj x) := by
      obtain ⟨x,rfl⟩ := r.surj x
      exact ⟨_,⟨(cohoThrough K H n).app (M.obj x) ≪≫ r.iso n x⟩⟩
    exact ⟨_,⟨Functor.essImage.liftFunctorCompIso _ _ hi⟩⟩
  choose g hg using pack
  let i (n) := (hg n).some
  refine ⟨A,_,_,_,⟨{
    send := r.send
    surj := r.surj
    send_add := inferInstance
    get := g
    get_add n := ?_
    carry f g d := .reflect K ((r.carry f g d).iso (fun n => (i n).symm))
    iso n x := K.preimageIso ((cohoThrough K H n).app (M.obj x) ≪≫ r.iso n x ≪≫
      (i n).symm.app (r.send.obj x))
    natural := ?_
  }⟩⟩
  · have := Functor.additive_of_iso (i n).symm
    exact Functor.additive_of_comp_faithful _ K
  · intro n x y z f
    apply K.map_injective
    simp only [K.map_comp,Functor.preimageIso_hom,K.map_preimage,
      Iso.trans_hom,Iso.app_hom]
    change (coho H n ⋙ K).map _ ≫ _ = _ ≫ (g n ⋙ K).map _
    rw [(cohoThrough K H n).hom.naturality_assoc, ← Category.assoc ((coho _ n).map _),
      r.natural]
    simp only [Category.assoc, (i n).symm.hom.naturality]

open P3.Stars

variable {P : Config} (m : Muster P M)

public structure Muster.Strung (m : Muster P M) : Prop where
  id (x) (a) : (m.op (𝟙 x)).app a = 𝟙 _
  comp {x y z} (f : x ⟶ y) (g : y ⟶ z) (a) :
    (m.op (f ≫ g)).app a = (m.op f).app a ≫ (m.op g).app a
  add {x y} (f g : x ⟶ y) (a) : (m.op (f + g)).app a = (m.op f).app a + (m.op g).app a
  split {x y z : Entries S} (f : x ⟶ y) (g : y ⟶ z) (h : Coeff.Designated f.hom.hom g.hom.hom) (a) :
    Wide.Splits ((m.op f).app a) ((m.op g).app a)

namespace Muster

variable {q : Aster ℕ Unit → Prop}
    (dq : Domain base q) (le : q ≤ short P) (hm : m.Strung)

abbrev star (x : Entries S) : Slice.Test q ⥤ C :=
  ((m.laws x).toLaws.restrict le).system

/-- Intermediate stage: objects are entries, maps are transformations on stars. -/
abbrev Stage := InducedCategory _ (m.star le)

abbrev send (hm : m.Strung) : Entries S ⥤ m.Stage le where
  obj x := x
  map f := InducedCategory.homMk (((m.op f).slice.restrict le).toNat _ _)
  map_id x := InducedCategory.hom_ext (NatTrans.ext (funext fun _ => hm.id x _))
  map_comp f g := InducedCategory.hom_ext (NatTrans.ext (funext fun _ => hm.comp f g _))

instance : (m.send le hm).Additive where
  map_add := InducedCategory.hom_ext (NatTrans.ext (funext fun _ => hm.add ..))

section inPro
variable [HasLimitsOfSize.{0,0} D]

abbrev atSpan : Wake q (Entries S) D := (m.wake H).restrict le

open Slice

abbrev deck (dq : Domain base q) : m.Stage le ⥤ Completed q D where
  obj x := ⟨(m.atSpan H le).system x, (m.atSpan H le).laws x,
    FaceLimit.chosen dq ((m.atSpan H le).laws x).subdivision⟩
  map f := InducedCategory.homMk (Functor.whiskerRight f.hom H)
  map_id _ := InducedCategory.hom_ext (NatTrans.ext (funext fun _ => H.map_id _))
  map_comp _ _ := InducedCategory.hom_ext (NatTrans.ext (funext fun _ => H.map_comp ..))

instance : (m.deck H le dq).Additive where
  map_add := InducedCategory.hom_ext (NatTrans.ext (funext fun _ => H.map_add ..))

abbrev formal := m.deck H le dq ⋙ Completed.formal

variable [AB5StarOfSize.{0,0} D]

lemma ses {x y z : Entries S} (f : x ⟶ y) (g : y ⟶ z)
    (d : Coeff.Designated f.hom.hom g.hom.hom) :
    IsSES ((m.formal H dq le).map ((m.send le hm).map f))
      ((m.formal H dq le).map ((m.send le hm).map g)) := by
  apply Completed.isSES_formal dq
  intro a
  obtain ⟨s⟩ := hm.split f g d (a.incl le)
  let t : (ShortComplex.mk _ _ s.zero).Splitting := ⟨s.r,s.s,s.i_r,s.s_p,s.total⟩
  exact (t.map H).shortExact.ses

abbrev get (n : ℤ) := m.formal H dq le ⋙ HomologicalComplex.homologyFunctor D _ n

lemma carry {x y z : Entries S} (f : x ⟶ y) (g : y ⟶ z)
    (d : Coeff.Designated f.hom.hom g.hom.hom) :
    CarriesLES (m.get H dq le) ((m.send le hm).map f) ((m.send le hm).map g) := by
  let T := m.formal H dq le
  have s := m.ses H dq le hm f g d
  refine ⟨s.les, fun x y z h₁ h₂ => s.ladder s (T.map x) (T.map y) (T.map z) ?_ ?_⟩
  · rw [← T.map_comp,h₁,T.map_comp]
  · rw [← T.map_comp,h₂,T.map_comp]

include dq le hm

lemma halyard_aux : Halyard M H := by
  let F (x : Entries S) : (m.atSpan H le).Face x := ((m.deck H le dq).obj x).completion
  let r (n) : FromFace (m.atSpan H le) M H n :=
    (m.fromFace H n).restrict (domain P) dq le
  refine ⟨m.Stage le,_,_,_,⟨{
    send := m.send le hm
    send_add := inferInstance
    surj := fun x => ⟨x,rfl⟩
    get := m.get H dq le
    get_add n := inferInstance
    carry := m.carry H dq le hm
    iso n x := ((r n).iso x (F x)).symm
    natural := ?_
  }⟩⟩
  intro n x y z f
  rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  exact ((r n).natural (F x) (F y) z f).symm

end inPro

include dq le hm

/-- Pass the designated sequences through formal faces on the domain q. -/
public lemma halyard : Halyard M H := by
  have : HasLimitsOfSize.{0,0} (Pro D) := ⟨fun _ _ => inferInstance⟩
  have : AB5StarOfSize.{0,0} (Pro D) := ⟨fun _ _ _ => inferInstance⟩
  exact (m.halyard_aux (H ⋙ Pro.const) dq le hm).descend H Pro.const

end Muster
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort
