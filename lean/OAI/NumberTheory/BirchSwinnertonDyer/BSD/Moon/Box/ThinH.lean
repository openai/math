module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Thin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.fan.FanH
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Cohom
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.DerivedPush
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.RightImpl

/-!
# Derived cartesian criterion for thin maps
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Moon

open Plate

namespace Box

variable {X Y : Land} {f : Y ⟶ X}
  {A A' : Box X} {B B' : Box Y}
  {e : Box.pull f A ⟶ B} {i j : ℤ} {x : X.Pt}

namespace Deg

variable (d : Deg i e)

/-- Coordinate on cohomology stalks. -/
abbrev coord (y) (p : f y = x) : (A.H.stalk x).Hom (B.H.stalk y) i :=
  d.closed_Hmap.coord (A := A.H) y p

/-- Comparison yielding the stalk formula. -/
abbrev peek (x) : (A.H.stalk x).Hom (fan f B.H.stalk x) i :=
  d.closed_Hmap.peek (A := A.H) x

theorem coord_apply (y) (p : f y = x) (t) :
    d.coord y p t = Hmap e y (A.H.castStalk p.symm t) := rfl

theorem coord_rfl (y t) : d.coord y rfl t = Hmap e y t := rfl

theorem peek_coord (y) (p : f y = x) (t) :
    fan.coord y p (d.peek x t) = d.coord y p t := rfl

theorem coord_sq {e' : pull f A' ⟶ B'} (d' : Deg j e')
    {u : A ⟶ A'} {v : B ⟶ B'} (h : Box.pb f u ≫ e' = e ≫ v)
    (y) (p : f y = x) (t) :
    d'.coord y p (Hmap u x t) = Hmap v y (d.coord y p t) := by
  subst x
  rw [d.coord_rfl,d'.coord_rfl,← Hmap_comp_apply,← h,Hmap_comp_apply,Hmap_pb_apply]
  rfl

end Deg

theorem Cart.coord_lift {r : pull f A' ⟶ B}
    (k : Cart f r j) (d : Deg i e)
    (y) (p : f y = x) (t) :
    k.deg.coord y p (Hmap (k.lift e) x t) = d.coord y p t := by
  subst x
  erw [k.deg.coord_rfl,d.coord_rfl,
    ← Hmap_pb_apply f (k.lift e) y,← Hmap_comp_apply,k.lift_fac]

theorem Cart.peek_lift {r : pull f A' ⟶ B}
    (k : Cart f r j) (d : Deg i e) (x t) :
    k.deg.peek x (Hmap (k.lift e) x t) = d.peek x t :=
  fan.ext fun y p ↦ k.coord_lift d y p t

variable {u : (Box.pull f A).raw B}

namespace RawMap.Closed

variable (c : u.Closed i)

theorem coord_dcl (y) (p : f y = x) :
    c.deg_dcl.coord y p = (c.coord y p).H := by
  subst x
  exact c.hAt_dcl y

theorem peek_dcl (x t) :
    c.deg_dcl.peek x t = fan.co f B.stalk x ((c.peek x).H t) := by
  refine fan.ext (fun y p ↦ ?_)
  erw [c.deg_dcl.peek_coord,c.coord_dcl,fan.coord_co]
  obtain ⟨a,d,rfl⟩ := (A.stalk x).exists_cl t
  erw [DG.Hom.H_cl,DG.Hom.H_cl,DG.Hom.H_cl]
  rfl

end RawMap.Closed

variable (hf : Thin f)
include hf

theorem RawCart.hmap_thin (k : RawCart f u) :
    RawCart f (A := A.H) (Hmap (dcl u)) := by
  refine (rawCart_thin_iff hf k.closed.deg_dcl.closed_Hmap).mpr (fun x ↦ ?_)
  change Function.Bijective (k.closed.deg_dcl.peek x)
  rw [show ⇑(k.closed.deg_dcl.peek x) = fan.co f B.stalk x ∘ (k.closed.peek x).H
    from funext (k.closed.peek_dcl x)]
  exact (fan.co_bij hf.fin x).comp ((k.closed.peek x).qi_of_bijective (k.peek_bij hf x))

private theorem test_of_inj
    (k : RawCart f u) (hb : B.Inj) {r : B ⟶ B'} [IsIso r] (d : Deg 0 r) :
    ∃ (A : Box X) (e : pull f A ⟶ B'),
      Cart f e ∧ RawCart f (A := A.H) (Hmap e) := by
  refine ⟨A,_,(k.cart hb).total₀ d,?_⟩
  rw [Hmap_comp]
  exact (k.hmap_thin hf).post d.closed_Hmap (bij_Hmap _)

private theorem exists_test (B : Box Y) :
    ∃ (A : Box X) (r : pull f A ⟶ B),
      Cart f r ∧ RawCart f (A := A.H) (Hmap r) :=
  test_of_inj hf (cartPush f B.resolve) B.inj_resolve B.closed_embed.deg_dcl.inv₀

theorem cart_thin_iff (d : Deg i e) :
    Cart f e i ↔ ∀ x, Function.Bijective (d.peek x) := by
  obtain ⟨A',r,k,c⟩ := exists_test hf B
  rw [k.iff_isIso_lift d,(k.deg_lift₀ d).iso_iff]
  refine forall_congr' fun x ↦ ?_
  have eq : k.deg.peek x ∘ Hmap (k.lift e) x = d.peek x :=
    funext (k.peek_lift d x)
  have bij : Function.Bijective (k.deg.peek x) := c.peek_bij hf x
  rw [← eq]
  exact (bij.of_comp_iff' _).symm

theorem cart_thin_iff₀ (d : Deg 0 e) :
    Cart f e ↔ RawCart f (A := A.H) (Hmap e) :=
  (cart_thin_iff hf d).trans (rawCart_thin_iff hf d.closed_Hmap).symm

theorem Cart.hmap_thin (k : Cart f e) :
    RawCart f (A := A.H) (Hmap e) :=
  (cart_thin_iff₀ hf k.deg).mp k

theorem RawCart.cart_thin (k : RawCart f u) : Cart f (dcl u) :=
  (cart_thin_iff₀ hf k.closed.deg_dcl).mpr (k.hmap_thin hf)

theorem cart_revPush (B : Box Y) : Cart f (dcl (revPush f B)) :=
  (cartPush f B).cart_thin hf

namespace Cart

variable (k : Cart f e i)

theorem peek_bij (x) : Function.Bijective (k.deg.peek x) :=
  (cart_thin_iff hf k.deg).mp k x

theorem coord_ext {s t : A.H.stalk x}
    (h : ∀ y p, k.deg.coord y p s = k.deg.coord y p t) : s = t :=
  (k.peek_bij hf x).1 (fan.ext h)

theorem exists_coords (a : ∀ y, f y = x → B.H.stalk y) :
    ∃ t, ∀ y p, k.deg.coord y p t = a y p := by
  obtain ⟨s,r⟩ := fan.exists_coords hf.fin a
  obtain ⟨t,rfl⟩ := (k.peek_bij hf x).2 s
  exact ⟨t,r⟩

include k

theorem epic_thin : (Hmap e).Epic := by
  intro y b
  obtain ⟨s,r⟩ := (k.peek_bij hf (f y)).2 (fan.ins f B.H.stalk y b)
  exact ⟨s,(congrArg (fan.coord y rfl) r).trans (fan.coord_ins_same ..)⟩

theorem isIso_thin (inj : Function.Injective f) : IsIso e := by
  refine k.deg.iso_of_Hmap (fun y ↦ ⟨fun _ _ h ↦ ?_, k.epic_thin hf y⟩)
  exact k.coord_ext hf (fun _ p ↦ by obtain rfl := inj p; exact h)

theorem empty_thin (h : x ∉ Set.range f) (t : A.H.stalk x) : t = 0 :=
  k.coord_ext hf fun y p ↦ (h ⟨y,p⟩).elim

theorem vanishes_thin_iff (j) : A.Vanishes j ↔ B.Vanishes (j+i) := by
  constructor
  · exact fun h ↦ (k.epic_thin hf).vanishes k.deg.deg_Hmap
      (by rw [add_sub_cancel_right]; exact (h.pull f).raw)
  · exact fun h x t d ↦ k.coord_ext hf (fun y p ↦
      (h y ((k.deg.coord y p).map_deg d)).trans (map_zero _).symm)

end Cart

theorem vanishes_R_thin_iff : (R f B).Vanishes i ↔ B.Vanishes i := by
  rw [(cartR f B).vanishes_thin_iff hf,add_zero]

theorem ge_R_thin_iff : (R f B).GE i ↔ B.GE i := by
  rw [ge_iff,ge_iff]
  simp only [vanishes_R_thin_iff hf]

theorem le_R_thin_iff : (R f B).LE i ↔ B.LE i := by
  rw [le_iff,le_iff]
  simp only [vanishes_R_thin_iff hf]

theorem single_R_thin_iff : (R f B).Single i ↔ B.Single i := by
  rw [single_iff,single_iff,ge_R_thin_iff hf,le_R_thin_iff hf]

theorem Vanishes.R_thin (h : B.Vanishes i) : (Box.R f B).Vanishes i :=
  (vanishes_R_thin_iff hf).mpr h

theorem LE.R_thin (h : B.LE i) : (Box.R f B).LE i :=
  (le_R_thin_iff hf).mpr h

theorem Single.R_thin (h : B.Single i) : (Box.R f B).Single i :=
  (single_R_thin_iff hf).mpr h

omit hf

abbrev RCoord (f : Y ⟶ X) (B : Box Y) (y) (p : f y = x) :
    ((R f B).H.stalk x).Hom (B.H.stalk y) :=
  (deg_rev f B).coord y p

theorem RCoord_rm (f : Y ⟶ X) (v : B ⟶ B') (y) (p : f y = x) (t) :
    RCoord f B' y p (Hmap (rm f v) x t) = Hmap v y (RCoord f B y p t) :=
  (deg_rev f B).coord_sq (deg_rev f B') (rev_nat f v) ..

theorem RCoord_adj (d : Deg i e) (y) (p : f y = x) (t) :
    RCoord f B y p (Hmap (adj f e) x t) = d.coord y p t :=
  (cartR f B).coord_lift d ..

theorem RCoord_unit (f : Y ⟶ X) (A : Box X) (y) (p : f y = x) (t) :
    RCoord f (pull f A) y p (Hmap (runit f A) x t) =
      A.H.castStalk p.symm t := by
  rw [← adj_id,RCoord_adj (deg_id _),Deg.coord_apply,Hmap_id]
  rfl

include hf

theorem RCoord_ext {s t : (R f B).H.stalk x}
    (h : ∀ y p, RCoord f B y p s = RCoord f B y p t) : s = t :=
  (cartR f B).coord_ext hf h

theorem exists_RCoord (a : ∀ y, f y = x → B.H.stalk y) :
    ∃ t, ∀ y p, RCoord f B y p t = a y p :=
  (cartR f B).exists_coords hf a

end Box
end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
