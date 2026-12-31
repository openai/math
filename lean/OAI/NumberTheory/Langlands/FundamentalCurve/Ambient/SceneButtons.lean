module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.SceneCart
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Lens.LensRoof
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.CoverInduction
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Away

/-!
A bare test over a pointed local fppf-closed ring is a button.
In its presence, pointed realized tests are bare,
and any roof over the test of a pointed local ring has
a pointed branch with a further bare refinement (injective on rings),
by lifting through the tree of basic covers.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ambient

open CategoryTheory
open Sites

open Function Opposite Limits
variable {k l : Type} [Field k] [Field l]
variable {C : Type 2} [Category.{1} C]
variable {D : Display k}
variable {X Y : D.Test}

lemma basic_split (m : Minimal X.base) (r : Retracts X.base) (c : BasicCover X) :
    ∃ i, ∃ g, g ≫ c.f i = 𝟙 _ := by
  suffices ∃ i, ∃ p, p ≫ baseMap (c.f i) = 𝟙 _ by
    obtain ⟨i,p,h⟩ := this
    obtain ⟨g,hg,_⟩ := (c.cartesian i).exists_lift (𝟙 X) p (by rw [h,baseMap_id])
    exact ⟨i,g,hg⟩
  rcases c.basic with ⟨a,ha,h⟩|⟨⟨⟨i⟩,_⟩,h⟩
  · obtain ⟨e,u⟩ := m
    obtain ⟨i,hi⟩ : ∃ i, e (a i) ≠ 0 := by
      by_contra! hn
      have : Ideal.span (Set.range a) ≤ RingHom.ker e :=
        Ideal.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hn _)
      have h : e 1 = 0 := this (by rw [ha]; trivial)
      simp at h
    obtain ⟨p,hp⟩ := IsPrincipal.exists_lift (f := (baseMap (c.f i)).unop)
      (h i) (𝟙 _) (u _ hi)
    exact ⟨i,p.op,congrArg Quiver.Hom.op hp⟩
  · exact ⟨i,r _ _ (h i)⟩

variable [IsSite D]

lemma branch (m : Minimal X.base) (r : Retracts X.base)
    {P : ∀ ⦃Z⦄, (Z ⟶ Y) → Prop} (h : Locally Y P) (f : X ⟶ Y) :
    ∃ Z, ∃ p : Z ⟶ Y, VFlat p ∧ P p ∧ ∃ u, u ≫ p = f := by
  let goal := ∃ Z, ∃ p : Z ⟶ Y, VFlat p ∧ P p ∧ ∃ u, u ≫ p = f
  refine h.induction (fun _ p => ∀ u, u ≫ p = f → goal)
    (fun _ p hp k u hu => ⟨_,p,hp,k,u,hu⟩) ?_ f (Category.comp_id _)
  intro Z p _ c ih u hu
  obtain ⟨i,g,hg⟩ := basic_split m r (c.pull u)
  refine ih i (g ≫ c.snd u i) ?_
  rw [Category.assoc, ← (c.square u i).w_assoc, ← Category.assoc,hg,hu,Category.id_comp]

lemma at_id (m : Minimal X.base) (r : Retracts X.base)
    {P : ∀ ⦃Z⦄, (Z ⟶ X) → Prop} (h : Locally X P) : P (𝟙 X) := by
  let s := whereSieve X P
  obtain ⟨Z,p,_,hp,u,e⟩ := branch m r (Locally.of_sieve (S := s) h (fun _ _ => id)) (𝟙 X)
  rw [← e]
  exact Locally.holds (s.downward_closed hp u)

lemma flat_inj {U P : Aff k} (p : U ⟶ P) (hp : IsFlatMap p)
    (e : dot k ⟶ U) (m : ∀ x, coeff (e ≫ p) x ≠ 0 → IsUnit x) :
    Injective (coeff p) := by
  let := (coeff p).toRingHom.toAlgebra
  have : Module.Flat P.unop U.unop := hp
  have : Module.FaithfullyFlat P.unop U.unop := by
    constructor
    intro I h
    rw [Ideal.smul_top_eq_map, Ne, Submodule.restrictScalars_eq_top_iff]
    have H : I.map (algebraMap P.unop U.unop) ≤ RingHom.ker (coeff e) := by
      rw [Ideal.map_le_iff_le_comap]
      intro x hx
      change coeff (e ≫ p) x = 0
      by_contra hn
      exact h.ne_top (I.eq_top_of_isUnit_mem hx (m x hn))
    intro w
    have : (coeff e 1 : k) = 0 := H (by rw [w]; trivial)
    exact one_ne_zero ((map_one (coeff e)).symm.trans this)
  exact FaithfulSMul.algebraMap_injective P.unop U.unop

namespace Scene

variable (S : Scene D C)

lemma pointed {Q} (m : Minimal Q) : Point (S.aff.obj Q) := by
  obtain ⟨e,_⟩ := m
  exact fun A => ⟨(S.aff_terminal dot_terminal).from A ≫ S.aff.map (CommAlgCat.ofHom e).op⟩

lemma button (Q) (m : Minimal Q) (r : Retracts Q) : Button (S.aff.obj Q) := by
  refine ⟨S.pointed m, fun {_} t f => ?_⟩
  obtain ⟨i,u,e⟩ := at_id (X := S.low Q) m r (S.lift_roof t f)
  exact ⟨i,u,e.trans (by erw [S.map_id,Category.id_comp])⟩

lemma bare_of_point (pk : Probe k) (h : Point (S.obj X)) : Bare X := by
  obtain ⟨Q,_,m,r,_⟩ := pk
  obtain ⟨f⟩ := h (S.obj (S.low Q))
  obtain ⟨a,_⟩ := at_id (X := S.low Q) m r (S.full f)
  exact S.floor.close (S.bare Q) a

lemma peel (pk : Probe k) (A : C) :
    ∃ t : Roof A, ∀ i, Point (t.obj i) → S.aff.essImage (t.obj i) := by
  refine ⟨S.probes A, ?_⟩
  rintro ⟨X,f⟩ h
  have := S.port_iso (S.bare_of_point pk h)
  exact ⟨_,⟨(asIso (S.port X)).symm⟩⟩

lemma refineRoof (pk : Probe k) (P) (h : Minimal P) (t : Roof (S.aff.obj P)) :
    ∃ i, Point (t.obj i) ∧ ∃ U, ∃ j : U ⟶ P, Injective (coeff j) ∧ ∃ v, v ≫ t.p i = S.aff.map j := by
  obtain ⟨Q,_,m,r,_⟩ := pk
  obtain ⟨e,he⟩ := h
  let a : Q ⟶ P := dot_terminal.from Q ≫ (CommAlgCat.ofHom e).op
  obtain ⟨Z,p,hp,⟨i,g,eq⟩,u,hu⟩ := branch (X := S.low Q) m r
    (S.lift_roof t (𝟙 (S.obj (S.low P)))) (S.send a)
  have := S.port_iso (S.floor.close (S.bare Q) u)
  refine ⟨i,fun A => (S.pointed m A).map (· ≫ S.map u ≫ g),
    _,baseMap p, ?_, inv (S.port Z) ≫ g, ?_⟩
  · obtain ⟨b,_⟩ := m
    apply flat_inj _ hp.flat ((CommAlgCat.ofHom b).op ≫ baseMap u)
    rw [Category.assoc, ← baseMap_comp, hu, S.base_send]
    unfold a
    rw [← Category.assoc,dot_terminal.hom_ext (_ ≫ _) (𝟙 _),Category.id_comp]
    exact he
  · apply (cancel_epi (S.port Z)).mp
    rw [Category.assoc,IsIso.hom_inv_id_assoc,eq, ← S.port_nat,S.port_low]

end Scene
end OAI.NumberTheory.Langlands.FundamentalCurve.Ambient
