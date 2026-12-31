module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Bound.Hub
import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Lens.LensRoof

/-!
Conclusion of the extension principle.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Bound
open CategoryTheory Sites

open Ambient Opposite

namespace Hub

variable {s : Size} {k : Type} [Field k] {C : Type 2} [Category.{1} C]
variable {F : Baff s k ⥤ C} {I : Type} (r : I → Side F)

set_option backward.isDefEq.respectTransparency false

lemma realize {T : (site r).Test} (j : I) (B : (small s (r j).D).Test)
    (z : (grid T).H.obj ((r j).L.obj B)) :
    ∃! f : T ⟶ (view r j).obj (val B), (r j).trace (wire f) (𝟙 _) = z := by
  let p := (grid T).read ((grid T).H.map ((r j).port B) z)
  obtain ⟨w,⟨e,h⟩,u⟩ :=
    (r j).trace_spec ((r j).d.id (val B)) p z (by rw [Side.path_id, Category.comp_id])
  refine ⟨wire.symm w, by dsimp only; rw [Equiv.apply_symm_apply]; exact h, fun f hf => wire.injective ?_⟩
  change (r j).trace (wire f) _ = _ at hf
  rw [Equiv.apply_symm_apply]
  have q := (r j).trace_over (wire f) (A := B) (𝟙 _)
  rw [hf,Side.path_id] at q
  exact u _ ⟨(q.trans (Category.comp_id _)).symm,hf⟩

variable (i j : I)

/-- First hit: on each small test from any side. -/
lemma hit (A : (small s (r j).D).Test) :
    Covered (fun T => ∃ X, (view r i).obj X = T) ((view r j).obj (val A)) := by
  let G := (send s (r j).D).functor ⋙ (view r j).functor
  have : G.IsContinuous (small s (r j).D).J (site r).J :=
    Functor.isContinuous_comp _ _ _ (r j).D.J _
  refine along G ((r j).L.lift_roof ((r i).L.probes _) (𝟙 ((r j).L.obj A))) (𝟙 _) ?_
  rintro T f A' b a ⟨⟨B,q⟩,p,e⟩ w
  rw [Category.comp_id] at e w
  change p ≫ q = _ at e
  obtain ⟨g,hg,_⟩ := realize r i (T := G.obj A') B (Scope.mk (r j).L (𝟙 _) p)
  obtain ⟨h,hh,_⟩ := realize r j (T := (view r i).obj (val B)) A
    (Scope.mk (r i).L (𝟙 _) q)
  have eq : g ≫ h = G.map a := by
    apply (realize r j (T := G.obj A') A (Scope.mk (r j).L (𝟙 _) ((r j).L.map a))).unique
    · rw [wire_comp,Side.trace_comp,hh]
      change (wire g).push.app _ (Scope.mk _ _ _) = _
      have t := Scope.app_mk (r i).L (H := (r j).H (val A')) (wire g).push (𝟙 _) q
      refine t.trans ((congrArg (((r j).H (val A')).map q) hg).trans ?_)
      exact (Scope.mk_map _ _ p q).trans (congrArg _ e)
    · change (r j).trace (wire ((view r j).map (valMap a))) _ = _
      rw [wire_view,Side.trace_wire,Category.comp_id]
      simpa only [Category.id_comp,Category.comp_id] using!
        Scope.mk_move (r j).L (𝟙 _) a (𝟙 _)
  exact ⟨_, ⟨_,rfl⟩, b ≫ g, h, by rw [Category.assoc,eq,w]⟩

/-- Every view to the hub is dense. -/
instance : IsDenseView (view r i) where
  full := full _ _
  faithful := faithful _ _
  cover T := by
    obtain ⟨j,Y,rfl⟩ := enters r T
    obtain ⟨A,g,h,t⟩ := (r j).d.hit Y
    have e := (closed r i).covered (hit r i j A) (cartesian r j h)
      (by rw [View.base_map]; exact t)
    refine Locally.mono e ?_
    rintro _ _ ⟨_,⟨X,rfl⟩,_,_,rfl⟩
    exact ⟨X,_,_,rfl⟩

/-- On the hub we have the observables from all sides together. -/
def witness : (site r).Testᵒᵖ ⥤ C ⥤ Type 1 where
  obj T := (grid T.unop).H
  map f := (wire f.unop).push
  map_id _ := by rw [unop_id,wire_id]; rfl
  map_comp _ _ := by rw [unop_comp,wire_comp]; rfl

def embed : C ⥤ (site r).Sh :=
  (witness r).flip ⋙ presheafToSheaf _ _

open Functor

def wk :
    Scope.pre (r i).L ≅
      (witness r).flip ⋙ (whiskeringLeft _ _ _).obj (view r i).functor.op :=
  NatIso.ofComponents (fun U => NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro X Y f
    change _ ≫ 𝟙 _ = 𝟙 _ ≫ (wire ((view r i).map f.unop)).push.app U
    rw [Category.comp_id,Category.id_comp,wire_view]; rfl))
  (by
    intro U V f
    ext X x
    rfl)

abbrev compare := (view r i).restrictSheaf (Type 1)

instance : (compare r i).IsEquivalence :=
  (view r i).restrictSheaf_isEquivalence _

/-- All inclusions to the full sites are realized by the *same*
embedding through the hub. Thus comparison on the small sites
extends to comparison on the full ones. -/
def throughIso :
    (r i).L.observe ⋙ includeSheaf s _ ≅ embed r ⋙ compare r i :=
  isoWhiskerLeft _ (spreadIso s _) ≪≫
    isoWhiskerRight (wk r i) _ ≪≫
    isoWhiskerLeft (witness r).flip
      ((view r i).functor.pushforwardContinuousSheafificationCompatibility _ _ _)

theorem extend (p : (small s (r i).D).Sh ⥤ (small s (r j).D).Sh)
    (a : (r i).L.observe ⋙ p ≅ (r j).L.observe) : Extends p := by
  let q := (compare r i).inv ⋙ compare r j
  let b : (embed r ⋙ compare r i) ⋙ (compare r i).inv ≅ embed r :=
    isoWhiskerLeft _ (compare r i).asEquivalence.unitIso.symm
  refine ⟨q,inferInstance,⟨?_⟩⟩
  apply ((whiskeringLeft _ _ _).obj (r i).L.observe).preimageIso
  exact isoWhiskerRight (throughIso r i) q ≪≫
    isoWhiskerRight b (compare r j) ≪≫
    (throughIso r j).symm ≪≫
    isoWhiskerRight a.symm _

end Hub

theorem extend {s : Size} {k : Type} [Field k] {C : Type 2} [Category.{1} C]
    {F : Baff s k ⥤ C} (x y : Side F)
    (p : (small s x.D).Sh ⥤ (small s y.D).Sh) (a : x.L.observe ⋙ p ≅ y.L.observe) :
    Extends p :=
  Hub.extend (fun b : Bool => if b then y else x) false true p a

end OAI.NumberTheory.Langlands.FundamentalCurve.Bound
