module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Sap.Panel

/-! # The raw splitter rides the β-row -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Sap
open _root_.CategoryTheory LatticeModifications PIT Shuttle Filter

variable {I : Type} {M : Machine I} {H : Hedge M} {V : Viewer M}
variable {X : Type} [Category.{0} X] {Y : Yoke H V}
    {J : Raw H V ⥤ X} {S : X ⥤ X}
    {D : Metal} {E : X ⥤ D.C.Obj} {Hot : Raw H V → Prop}

variable {T : X ⥤ X} {N : Type} {β : N → (S ⟶ T)}

section
variable {Z : Type} [Category.{0} Z] {x y z : X} {F : X ⥤ Z}

/-- On β-rows, can find compatible target arrow. -/
def Ride (β : N → (S ⟶ T)) (F : X ⥤ Z) {x y : X}
    (f : F.obj (S.obj x) ⟶ F.obj (S.obj y)) : Prop :=
  ∃ g, ∀ m, F.map ((β m).app x) ≫ g = f ≫ F.map ((β m).app y)

lemma Ride.comp {f : F.obj (S.obj x) ⟶ F.obj (S.obj y)}
    {g : F.obj (S.obj y) ⟶ F.obj (S.obj z)}
    (a : Ride β F f) (b : Ride β F g) : Ride β F (f ≫ g) := by
  obtain ⟨f', hf⟩ := a
  obtain ⟨g', hg⟩ := b
  exact ⟨f' ≫ g', fun m => by rw [← Category.assoc, hf, Category.assoc, hg, Category.assoc]⟩

lemma Ride.map (f : x ⟶ y) : Ride β F (F.map (S.map f)) :=
  ⟨F.map (T.map f), fun m => by rw [← F.map_comp, ← F.map_comp, (β m).naturality]⟩
end

namespace Panel
variable {P : Panel J D E Hot} {a : Laden Y J S}
  {W : ∀ {v}, Hot v → Hot (Y.L v)} {v : Raw H V}

/-- As Ride but group data, working through a chosen presentation of the row sources. -/
structure Lift {x x' y y' u u' : X}
    (D : Metal) (E : X ⥤ D.C.Obj) (f : N → (x ⟶ y)) (f' : N → (x' ⟶ y'))
    (i : x ≅ u) (i' : x' ≅ u') (k : E.obj u ⟶ E.obj u') : Prop where
  ride : ∃ g, ∀ n, E.map (f n) ≫ g = (E.map i.hom ≫ k ≫ E.map i'.inv) ≫ E.map (f' n)

structure Gleam (D : Metal) (E : X ⥤ D.C.Obj) {x y : X} (f : N → (x ⟶ y)) : Prop where
  bright : Bright D (fun n => E.map (f n))

structure Safe (P : Panel J D E Hot) (a : Laden Y J S)
    (W : ∀ {v}, Hot v → Hot (Y.L v)) (β : N → (S ⟶ T)) : Prop where
  ride {v w : Raw H V} (hv : Hot v) (hw : Hot w) (f : Shoot M v.grain w.grain)
    (ew : v.grain.w = w.grain.w) (ed : v.grain.width = w.grain.width) :
    Lift D E (fun n => (β n).app (J.obj v)) (fun n => (β n).app (J.obj w))
      (a.iso v) (a.iso w) (P.line (W hv) (W hw) (f.spectate Y.d))
  bright {v : Raw H V} (hv : Hot v) : Gleam D E (fun m => (β m).app (J.obj v))

namespace Safe

variable (e : P.Safe a W β)
include e

variable {Y' : Yoke H V} {S' : X ⥤ X} (a' : Laden Y' J S')
    (W' : ∀ {v}, Hot v → Hot (Y'.L v))

lemma ridesUp (hv : Hot v) k :
    Ride β E (E.map (a.b a' v) ≫ E.map (S'.map (a.iso v).hom) ≫ P.up a' W' (W hv) k ≫
      E.map (a.iso v).inv) := by
  have h : a.b a' v ≫ S'.map (a.iso v).hom ≫ (a'.iso (Y.L v)).hom =
      S.map (a'.iso v).hom ≫ (a.iso (Y'.L v)).hom ≫ J.map (Y.spin Y' v) :=
    (a.b_two a' v).trans (Category.assoc ..)
  rw [up, Category.assoc, ← Category.assoc (E.map (S'.map _)), ← E.map_comp,
    ← Category.assoc, ← E.map_comp, h, E.map_comp, E.map_comp, Category.assoc]
  apply Ride.comp (.map _)
  rw [Category.assoc, ← Category.assoc (E.map (J.map _)),
    Yoke.spin, P.caught (W (W' hv)) (W' (W hv)), P.line_seq, Y'.graft.spin_up]
  exact (e.ride (W' hv) hv _ rfl rfl).ride

lemma ridesDown (hv : Hot v) k :
    Ride β E (E.map (a.iso v).hom ≫ P.down a' W' (W hv) k ≫
      E.map (S'.map (a.iso v).inv) ≫ E.map (a'.b a v)) := by
  have h : (a'.iso (Y.L v)).inv ≫ S'.map (a.iso v).inv ≫ a'.b a v =
      J.map (Y'.spin Y v) ≫ (a.iso (Y'.L v)).inv ≫ S.map (a'.iso v).inv := by
    rw [← Category.assoc]
    exact show (a'.two a v).inv ≫ _ = _ from by rw [Laden.b, Iso.inv_hom_id_assoc]; rfl
  rw [down, Category.assoc, ← E.map_comp, ← E.map_comp, h, E.map_comp, E.map_comp,
    Yoke.spin, P.caught (W' (W hv)) (W (W' hv)), ← Category.assoc (P.line _ _ _),
    P.line_seq, Y'.graft.spin_down, ← Category.assoc (P.line _ _ _), ← Category.assoc]
  exact Ride.comp (y := J.obj (Y'.L v)) (e.ride hv (W' hv) _ rfl rfl).ride (.map _)

variable [Preadditive X] [J.Additive] [S.Additive] [E.Additive]

def drops : Drops J β D E Hot where
  n := Y.graft.n
  up := P.up a W
  down := P.down a W
  total := P.total a W
  upNatural := P.upNatural a W
  downNatural := P.downNatural a W
  bright hv := (e.bright hv).bright

variable [S'.Additive] {a' W'} {T' : X ⥤ X} {β' : N → (S' ⟶ T')}

lemma carries (e' : P.Safe a' W' β') :
    Carries a.base (a.twist a') β e'.drops where
  ridesUp hv _ k := e.ridesUp a' W' hv k
  ridesDown hv _ k := e.ridesDown a' W' hv k

end Safe
end Panel
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Sap
