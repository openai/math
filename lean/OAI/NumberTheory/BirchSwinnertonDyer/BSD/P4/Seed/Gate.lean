module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Fence.Stile
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Pins.Pins
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Helm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip.Couple.Cut
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.SquareSky
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Flex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ForestMap

/-!
# Through the gate

After opening both apertures and projecting to the two sectors, the
Stile lifts agree with the natural inclusion on windows.
-/
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed

open _root_.CategoryTheory CategoryTheory Category Limits SharedCat P2 P3 Log
open Odd.Trip.Couple Fence

variable {R : Realization} [R.World] {p : Nat.Primes}

/-- Parameters for the two masks. -/
structure Gate (R : Realization) (p : Nat.Primes) where
  q : Odd.Trip.Couple
  n : ℕ
  s : ℝ
  d : NNReal
  b : NNReal
  J : Skin p
  K : Skin p


omit [R.World] in
lemma Loom.fits_track (w : Loom R p) (s d : ℝ) : w.Fits s (track p s d) := by
  refine ⟨fun x _ => ?_, w.peg_eq s⟩
  simp [track,pane,PlaceOver.lab,Pole.atBase_apply,x.property,arch]

namespace Gate
variable (a : Gate R p)

abbrev x : Loom R p := ⟨a.q.x,a.d,a.d.2⟩
abbrev y : Loom R p := ⟨a.q.y,a.b,a.b.2⟩
abbrev t := a.q.sight R p a.n

abbrev X := a.x.pocket a.s
abbrev Y := a.y.pocket 0

abbrev pair := (a.q.K R).obj a.X a.Y

abbrev sheet (d b) := Fence.sheet R p a.q a.s d b

abbrev rx (d) := (a.x.pane a.s).read (a.q.wx R) (track p a.s d)
abbrev ry (b) := (a.y.pane 0).read (a.q.wy R) (track p 0 b)

abbrev rows (d b) : a.sheet d b ⟶ a.pair :=
  (a.q.K R).map (a.rx d) (a.ry b)

abbrev α := a.x.tap a.n a.s (coin a.J)
abbrev β := a.y.tap a.n 0 (coin a.K)

abbrev square := a.t.tensor.obj (a.x.caseP a.n a.s) (a.y.caseP a.n 0)

abbrev window : a.t.test.obj a.pair ≅ a.square :=
  (a.t.compare.app a.X a.Y).symm

abbrev focus : a.t.test.obj a.pair ⟶ a.square :=
  a.window.hom ≫ a.t.tensor.map a.α a.β

lemma regular : QSlot.Regular (a.t.S.X 1) (Pins.pair p a.d a.b) := by
  apply (a.t.S.isPMat 1).toIsSheaf.regular
  apply (a.t.S.flex 1).clean

  rw [Pins.pair_eq]
  let f (i : Bool) := STw.width p i (cond i a.b a.d)
  change LegTwist.Forest _ _ ([false,true].map f)
  refine Forest.marks _ (by decide) (fun i _ => ?_)
  let z := cond i a.b a.d
  let c : Cut (RefinedPole p) :=
    ⟨RefinedPole.ofDuration (Duration.const p z), _root_.map_nonneg _ (_root_.map_nonneg _ z.2)⟩
  change LegTwist.Mark true i (LegTwist.pinCut (S := Seam) (L := Leg) i c)
  exact .pin c

lemma step_width (i : Bool) (d) : step i (STw.width p () d) = STw.width p i d := by
  apply Subtype.ext
  rw [coe_step,STw.coe_width, LegTwist.extend_unary, STw.coe_width]
  rfl

lemma desc : a.t.Desc [a.x.peg] [a.y.peg] (Pins.pair p a.d a.b) := by
  refine a.t.descBoth a.regular (fun c => ?_)
  rw [Pins.pair_eq,Loom.peg,Loom.peg,step_width,step_width]
  simp; rfl


lemma regX : QSlot.Regular (a.t.SX.X 1) [a.x.peg] :=
  QSlot.regular_singleton.mpr (a.t.SX.reg _ _)

lemma regY : QSlot.Regular (a.t.SY.X 1) [a.y.peg] :=
  QSlot.regular_singleton.mpr (a.t.SY.reg _ _)

abbrev links {q : Odd.Trip.Couple} (t : q.Sight R p) : TMap₂ (STw p Unit) (STw p Unit) (STw p Bool) := t.join

abbrev rail :
    Stack a.t.tensor.day (links a.t)
      (QSlot (a.t.SX.X 1) [a.x.peg]) (QSlot (a.t.SY.X 1) [a.y.peg])
      (Pins.slot a.t.S a.d a.b) := a.t.square.qslot a.desc

abbrev H : End (QSlot (a.t.SX.X 1) [a.x.peg]) := a.x.humid a.n (coin a.J)
abbrev G : End (QSlot (a.t.SY.X 1) [a.y.peg]) := a.y.humid a.n (coin a.K)
abbrev M := Pins.spray a.t.S a.d a.b false a.J
abbrev N := Pins.spray a.t.S a.d a.b true a.K

lemma left : a.rail.NatRel a.rail a.H (𝟙 _) a.M :=
  a.t.SX.square_sky_left xE yE a.t.xSub a.t.ySub a.t.sep a.regX a.regY a.regular
    (a.t.square.natRel_π a.desc) () (Mist.red p a.n (coin a.J)) ((a.x.moored a.n).live 1)
    ((Pins.moored a.t.S a.d a.b false).live 1)

lemma right : a.rail.NatRel a.rail (𝟙 _) a.G a.N :=
  a.t.SX.square_sky_right xE yE a.t.xSub a.t.ySub a.t.sep a.regX a.regY a.regular
    (a.t.square.natRel_π a.desc) () (Mist.red p a.n (coin a.K)) ((a.y.moored a.n).live 1)
    ((Pins.moored a.t.S a.d a.b true).live 1)


abbrev proj := Pins.project a.t.S a.d a.b a.J a.K



section
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Preadditive C] [Preadditive D] [Preadditive E]

private lemma diagonal {m : BiAdd C D E} {x : C} {y : D} {z : E}
    {e : m.obj x y ⟶ z} {f : x ⟶ x} {g : y ⟶ y} {a b : z ⟶ z}
    (l : m.map f (𝟙 _) ≫ e = e ≫ a)
    (r : m.map (𝟙 _) g ≫ e = e ≫ b) :
    m.map f g ≫ e = e ≫ a ≫ b := by
  rw [← assoc, ← l, assoc, ← r,BiAdd.comp_map_assoc, comp_id,id_comp]
end

lemma both (u v) :
    a.t.tensor.day.map ((Γmap a.H).app u) ((Γmap a.G).app v) ≫ (a.rail.app u v).hom =
      (a.rail.app u v).hom ≫ a.proj ((links a.t).toFun u v) := by
  have l := a.left u v
  have r := a.right u v
  simp only [Γmap,CategoryTheory.Functor.map_id,NatTrans.id_app] at l r
  exact diagonal l r

section Sight
variable {q : Odd.Trip.Couple} (t : q.Sight R p)
    {X : RawOver (q.left R)} {Y : RawOver (q.right R)}
    (f : End (t.SX.breezeOver.obj X)) (g : End (t.SY.breezeOver.obj Y))

abbrev turn : End (t.test.obj ((q.K R).obj X Y)) :=
  (t.compare.app X Y).inv ≫ t.tensor.map f g ≫ (t.compare.app X Y).hom

private lemma flip_nat {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) {x y : C} {z : D}
    {f : x ⟶ x} {g : z ⟶ z} {e : z ≅ F.obj x} (a : x ≅ y)
    (h : g ≫ e.hom = e.hom ≫ F.map f) :
    F.map (a.inv ≫ f ≫ a.hom) ≫ ((e ≪≫ F.mapIso a).symm).hom =
      ((e ≪≫ F.mapIso a).symm).hom ≫ g := by
  rw [← cancel_epi ((e ≪≫ F.mapIso a).symm).inv, Iso.inv_hom_id_assoc]
  rw [← cancel_mono ((e ≪≫ F.mapIso a).symm).inv]
  rw [assoc, assoc, Iso.hom_inv_id, comp_id]
  simp only [Iso.symm_inv,Iso.trans_hom,Functor.mapIso_hom]
  rw [assoc,← Functor.map_comp,Iso.hom_inv_id_assoc,Functor.map_comp,
    ← assoc g,h,assoc]

lemma turn_cleave :
    (reps _).map (turn t f g) ≫ (t.cleave X Y).hom =
      (t.cleave X Y).hom ≫ t.tensor.day.map ((reps _).map f) ((reps _).map g) := by
  exact flip_nat (reps _) (t.compare.app X Y) (t.tensor.dayReps.naturality f g)

private lemma twin {A B C : Type*} [Category* A] [Category* B] [Category* C]
    [Preadditive A] [Preadditive B] [Preadditive C]
    {x x' : A} {y y' : B} {w z : C} {m : BiAdd A B C}
    {iw : w ≅ m.obj x y} {ix : x ≅ x'} {iy : y ≅ y'} {iz : m.obj x' y' ≅ z}
    {α : x ⟶ x} {β : y ⟶ y} {α' : x' ⟶ x'} {β' : y' ⟶ y'} {h : z ⟶ z} {k : w ⟶ w}
    (hw : k ≫ iw.hom = iw.hom ≫ m.map α β)
    (hx : α ≫ ix.hom = ix.hom ≫ α')
    (hy : β ≫ iy.hom = iy.hom ≫ β')
    (hz : m.map α' β' ≫ iz.hom = iz.hom ≫ h) :
    k ≫ (iw ≪≫ m.iso ix iy ≪≫ iz).hom = (iw ≪≫ m.iso ix iy ≪≫ iz).hom ≫ h := by
  simp only [Iso.trans_hom,BiAdd.iso_hom,assoc]
  rw [← assoc k, hw,assoc,BiAdd.comp_map_assoc,hx,hy,BiAdd.map_comp,assoc,hz]


variable {A : Sight.Rooms t.SX} {B : Sight.Rooms t.SY} {C : t.Halls}
    (s : Stack t.tensor.day (links t) A B C)
    {v w : Pole}
    (ix : t.δx.obj X ≅ (Γ A).obj (STw.path p v))
    (iy : t.δy.obj Y ≅ (Γ B).obj (STw.path p w))

lemma stamp {D} (e : D = shape p v w) (h : ∀ d, End ((Γ C).obj d)) {α β}
    (hx : (reps _).map f ≫ ix.hom = ix.hom ≫ α)
    (hy : (reps _).map g ≫ iy.hom = iy.hom ≫ β)
    (hz : t.tensor.day.map α β ≫ (s.app _ _).hom = (s.app _ _).hom ≫ h _) :
    (reps _).map (turn t f g) ≫ (t.display s ix iy e).hom =
      (t.display s ix iy e).hom ≫ h D := by
  cases t.join_eq e
  rw [Sight.display_join]
  exact twin (turn_cleave t f g) hx hy hz

end Sight


abbrev spot : a.t.δ.obj a.pair ⟶ a.t.δ.obj a.pair :=
  (reps _).map (turn a.t a.α a.β)

variable {D : STw p Bool} {c y : ℝ}
    (e : D = shape p (track p a.s c) (track p 0 y))

abbrev aperture :
    a.t.δ.obj a.pair ≅ (Γ (Pins.slot a.t.S a.d a.b)).obj D :=
  a.t.openBoth e (a.x.fits_track _ _) (a.y.fits_track _ _) a.desc

lemma spot_aperture :
    a.spot ≫ (a.aperture e).hom = (a.aperture e).hom ≫ a.proj D := by
  exact stamp a.t a.α a.β a.rail
    (a.t.SX.breeze.flashIso (a.x.fits_track a.s c))
    (a.t.SY.breeze.flashIso (a.y.fits_track 0 y)) e a.proj
    (α := (Γmap a.H).app _) (β := (Γmap a.G).app _)
    (a.x.tap_flash _ (a.x.fits_track a.s c) (coin a.J))
    (a.y.tap_flash _ (a.y.fits_track 0 y) (coin a.K))
    (a.both _ _)


abbrev wide := a.t.tube e

abbrev π := Γmap (QSlot.π (a.t.S.X 1) (Pins.pair p a.d a.b))

lemma rows_aperture :
    a.t.δ.map (a.rows c y) ≫ (a.aperture e).hom = (a.wide e).hom ≫ a.π.app D :=
  a.t.read_openBoth e (a.x.fits_track _ _) (a.y.fits_track _ _) a.desc

omit [R.World] in
include e in
lemma leg : D.leg = 0 := by
  rw [e]; simp [shape]


private lemma thru {C : Type*} [Category* C] [Preadditive C]
    {A D X M D' X' M' : C} {f g : A ⟶ D} {i : D ≅ D'} {m : M ⟶ D'} {k : A ⟶ M}
    {x : D ⟶ X} {y : X ⟶ X} {j : X ≅ X'} {x' : D' ⟶ X'} {y' : X' ⟶ X'}
    {m' : M' ⟶ X'} {n : M ⟶ M'}
    (a : (f - g) ≫ i.hom = k ≫ m)
    (b : x ≫ j.hom = i.hom ≫ x') (c : y ≫ j.hom = j.hom ≫ y')
    (d : m ≫ x' = n ≫ m') (z : m' ≫ y' = 0) :
    f ≫ x ≫ y = g ≫ x ≫ y := by
  rw [← sub_eq_zero,← Preadditive.sub_comp,← cancel_mono j.hom,assoc,assoc,c,
    ← assoc x,b,assoc,← assoc,a,assoc,← assoc m,d,assoc,z, comp_zero,comp_zero,zero_comp]

lemma rise_rows {c' y'} (i : c' ≤ c) (j : y' ≤ y) :
    rise R p a.q a.s i j ≫ a.rows c y = a.rows c' y' := by
  erw [rise,rows,← Kronecker.map_comp,rx,ry,
    Pane.go_read (R.binary_sWire _) (a.x.fits_track _ _).fits,
    Pane.go_read (R.binary_sWire _) (a.y.fits_track _ _).fits]


private lemma undo {A B C : Type*} [Category* A] [Category* B] [Category* C]
    (F : A ⥤ B) (G : B ⥤ C) [G.Faithful]
    {X Y D P : A} {Z : B} {x : X ⟶ D} {g : X ⟶ Y} {y : Y ⟶ D}
    {a : X ⟶ P} {b : Y ⟶ P} {d : D ⟶ P}
    (e : Z ≅ F.obj P) (p : Z ⟶ Z)
    (i : x ≫ d = a) (j : y ≫ d = b)
    (h : (F ⋙ G).map x ≫ (F ⋙ G).map d ≫ G.map (e.inv ≫ p ≫ e.hom) =
      (F ⋙ G).map (g ≫ y) ≫ (F ⋙ G).map d ≫ G.map (e.inv ≫ p ≫ e.hom)) :
    F.map (g ≫ b) ≫ e.inv ≫ p = F.map a ≫ e.inv ≫ p := by
  rw [← assoc, ← Functor.map_comp,i] at h
  rw [← assoc ((F ⋙ G).map (g ≫ y)), ← Functor.map_comp,assoc,j] at h
  rw [← cancel_mono e.hom,assoc,assoc,assoc,assoc]
  apply G.map_injective
  rw [Functor.map_comp,Functor.map_comp _ (F.map a)]
  exact h.symm


theorem crossed {h} (E : Cut Seam) (hc : E.val.Compact)
    (heavy : ∀ z : PhasePair p, z.1 ∈ a.J.1 → z.2 ∈ a.K.1 → E.val.Heavy a.d a.b z)
    {g : a.sheet a.d a.b ⟶ a.sheet h y}
    (pass : Pass R p a.q g E.val a.t) :
    a.t.test.map (g ≫ a.rows h y) ≫ a.focus =
      a.t.test.map (a.rows a.d a.b) ≫ a.focus := by
  obtain ⟨_,i,j,k,D,W,e,w,wave,_,z⟩ := pass
  have eq := thru z (a.rows_aperture e) (a.spot_aperture e)
    (a.π.naturality (homOfLE w))
    (Pins.vanishes a.t.S a.d a.b a.J a.K E hc heavy wave w (a.leg e))
  exact undo a.t.test (reps _) (a.t.compare.app a.X a.Y) (a.t.tensor.map a.α a.β)
    (a.rise_rows i j) (a.rise_rows k le_rfl) eq

end Gate
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed
