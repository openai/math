module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.EtSections
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.UC

/-!
# Proper pushforward is detected on geometric fibers
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Moon

open Plate

namespace Box

variable {X Y V W : Land} {a : W ⟶ Y} {b : V ⟶ X} {f : Y ⟶ X} {g : W ⟶ V}
  {A A' : Box X} {B B' : Box Y} {i : ℤ} {x : X.Pt}
  {e : (pull f A).raw B} {e' : (pull f A').raw B'}

namespace RawMap.Closed

variable (d : e.Closed i)

/-- Coordinate of the candidate stalk formula for pushforward. -/
def coord (y) (h : f y = x) : (A.stalk x).Hom (B.stalk y) i :=
  (d.hom y).composeRight (A.castStalk h.symm)

theorem coord_apply (y) (h : f y = x) (t) :
    d.coord y h t = e y (A.castStalk h.symm t) := rfl

theorem coord_rfl (y t) : d.coord y rfl t = e y t := rfl

theorem coord_cast {x'} (m : x = x') (y) (h : f y = x') (t) :
    d.coord y h (A.castStalk m t) = d.coord y (h.trans m.symm) t := by
  cases m; rfl

theorem coord_sq {j} (d' : e'.Closed j) {u : A.raw A'} {v : B.raw B'}
    (sq : e'.comp (Box.rp f u) = v.comp e)
    (y) (h : f y = x) (t) :
    d'.coord y h (u x t) = v y (d.coord y h t) := by
  subst x
  exact DFunLike.congr_fun (DFunLike.congr_fun sq y) t

theorem coord_shift (sq : a ≫ f = g ≫ b) {v} (w) (h : g w = v)
    (p : f (a w) = b v) (t) :
    (d.shiftRawCart sq).coord w h t = d.coord (a w) p t := by
  subst v
  exact shiftRawCart_at (e := e) sq w t

/-- Comparison to the product over the geometric fiber. -/
def peek (x : X.Pt) : (A.stalk x).Hom (fan f B.stalk x) i :=
  DG.prodAll.lift fun j ↦ d.coord _ j.property

theorem peek_coord (y) (h : f y = x) (t) :
    fan.coord y h (d.peek x t) = d.coord y h t := rfl

end RawMap.Closed

namespace RawCart

variable (k : RawCart f e)

theorem coord_sec (s : A.sec) (y) (h : f y = x) :
    k.closed.coord y h (s x) = k.sec s y := by subst x; rfl

theorem coord_bc (pb : PB a g f b) (hb : Et b)
    {v} (w) (h : g w = v) (p : f (a w) = b v) (t) :
    (k.bc pb hb).closed.coord w h t = k.closed.coord (a w) p t :=
  k.closed.coord_shift ..

theorem uc_sec (c : UC f) (s : A.sec)
    (z : ∀ y, f y = x → k.sec s y = 0) : s x = 0 := by
  obtain ⟨U,h⟩ := c.core_open (openLocus (fun y ↦ k.sec s y = 0))
  have mx := (h x).mpr (fun y e ↦ ((k.sec s).gl.locus y).mpr (z y e))
  have mem y : y.top ∈ U ↔ y ∈ Set.range (X.ι U) := by rw [X.range_ι]; rfl
  have hu := (X.op_ι U).et
  obtain ⟨W,l,r,pb⟩ := hu.ft.pb f
  have t : A.res (X.ι U) s = 0 := by
    apply (k.bc pb.flip hu).bijective_sec.1
    rw [k.sec_res pb.flip hu, map_zero]
    exact Box.sec.ext fun w ↦ openLocus.of_mem ((h _).mp
      ((mem _).mpr ⟨_,rfl⟩) (r w) (pb.apply w).symm)
  obtain ⟨v,rfl⟩ := (mem _).mp mx
  exact DFunLike.congr_fun t v

theorem uc_zero (c : UC f) :
    ∀ x t, (∀ y h, k.closed.coord y (x := x) h t = 0) → t = 0 := by
  refine A.display.germ_ind _ ?_
  intro V b hb s v z
  obtain ⟨W,g,a,pb⟩ := hb.ft.pb f
  exact (k.bc pb.flip hb).uc_sec (c.bc pb.flip) s
    (fun w e ↦ by
      rw [← coord_sec _ s w e, k.coord_bc pb.flip hb w e (by rw [← e]; exact (pb.apply w).symm)]
      exact z _ _)

theorem uc_injective (c : UC f) (x) : Function.Injective (k.closed.peek x) :=
  (injective_iff_map_eq_zero _).mpr (fun t h ↦ k.uc_zero c x t
    (fun _ _ ↦ by rw [← RawMap.Closed.peek_coord, h, map_zero]))

end RawCart

variable (f)

abbrev pushCoord (B : Box Y) (y) (h : f y = x) :
    ((push f B).stalk x).Hom (B.stalk y) :=
  (cartPush f B).closed.coord y h

theorem pushCoord_apply (B : Box Y) (y) (h : f y = x) (t) :
    pushCoord f B y h t = revPush f B y ((push f B).castStalk h.symm t) := rfl

theorem pushCoord_map (u : B.raw B') (y) (h : f y = x) (t) :
    pushCoord f B' y h (pushMap f u x t) = u y (pushCoord f B y h t) :=
  RawMap.Closed.coord_sq _ _ (rev_pushMap f u) _ _ _

theorem pushCoord_unit (A : Box X) (y) (h : f y = x) (t) :
    pushCoord f (pull f A) y h (pushUnit f A x t) = A.castStalk h.symm t := by
  subst x
  exact DFunLike.congr_fun (DFunLike.congr_fun (rev_pushUnit f A) y) t

variable {f}

theorem pushCoord_zero (c : UC f) (t : (push f B).stalk x)
    (h : ∀ y e, pushCoord f B y e t = 0) : t = 0 :=
  (cartPush f B).uc_zero c x t h

theorem pushCoord_ext (c : UC f) {t s : (push f B).stalk x}
    (h : ∀ y e, pushCoord f B y e t = pushCoord f B y e s) : t = s :=
  (cartPush f B).uc_injective c x (fan.ext h)


theorem RawCart.coord_lift (k : RawCart f e) {d : (pull f A').raw B} (c : d.Closed i)
    (y) (h : f y = x) (t) :
    k.closed.coord y h (k.lift d x t) = c.coord y h t := by
  subst x
  exact DFunLike.congr_fun (DFunLike.congr_fun (k.fac d) y) t

theorem RawCart.peek_lift (k : RawCart f e) {d : (pull f A').raw B} (c : d.Closed i)
    (x t) :
    k.closed.peek x (k.lift d x t) = c.peek x t :=
  fan.ext (fun _ h ↦ k.coord_lift c _ h t)

theorem rawCart_of_peek (c : UC f) (d : e.Closed 0)
    (h : ∀ x, Function.Bijective (d.peek x)) :
    RawCart f e := by
  have k := cartPush f B
  refine (rawCart_iff d).mpr fun x ↦ ?_
  constructor
  · intro t s eq
    exact (h x).1 (by rw [← k.peek_lift d, ← k.peek_lift d, eq])
  · intro t
    obtain ⟨s,g⟩ := (h x).2 (k.closed.peek x t)
    exact ⟨s,k.uc_injective c x ((k.peek_lift d x s).trans g)⟩

end Box
end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
