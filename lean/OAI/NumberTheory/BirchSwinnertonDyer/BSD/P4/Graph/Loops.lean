module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coil
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SumFrame.SumFrameTools

/-!
# Loops in a flight

We transport an algebraic graph reduction through:

* ordinary additive functors
* full subcategories (to restrict to nonnegative depths)
* lane-by-lane folding

For the last one we conclude the analytic volume equality
when the folded graph pivot is ghost and the folded output
has finite rank.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4.Graph

open P3.Paired

variable {C D : Type*} [Category* C] [Preadditive C]
  [Category* D] [Preadditive D] (F : C ⥤ D) [F.Additive]

namespace LaneCut

variable {X Y : C} (t : LaneCut X Y)

@[instance_reducible]
def image : LaneCut (F.obj X) (F.obj Y) where
  h := F.map t.h
  k := F.map t.k
  eEcho := F.map t.eEcho
  eHead := F.map t.eHead
  rEcho := F.map t.rEcho
  rHead := F.map t.rHead
  echo_h := by rw [← F.map_comp, t.echo_h, F.map_zero]
  h_head := by rw [← F.map_comp, t.h_head, F.map_zero]
  er_echo := by rw [← F.map_comp, t.er_echo, F.map_id]
  er_head := by rw [← F.map_comp, t.er_head, F.map_id]
  total_echo := by rw [← F.map_comp, t.total_echo, F.map_sub, F.map_id, F.map_comp]
  total_head := by rw [← F.map_comp, t.total_head, F.map_sub, F.map_id, F.map_comp]

lemma image_ofFrame {Z : C} (p q : SumFrame X Y Z) (a : X ≅ X) :
    (ofFrame p q a).image F = ofFrame (p.image F) (q.image F) (F.mapIso a) := by
  simp only [ofFrame,image,F.map_comp]
  rfl

end LaneCut

variable {I : Type*} [AddCommGroup I] [One I] {X S N : I → C}

namespace Schur

variable (G : Schur X N)

@[instance_reducible]
def image : Schur (fun i => F.obj (X i)) (fun i => F.obj (N i)) :=
  ⟨fun i => (G.lane i).image F⟩

lemma map_out (x : Blocks X) :
    (G.out x).map F = (G.image F).out (x.map F) := by
  simp only [Blocks.map,out,F.map_comp,F.map_sub]
  rfl

end Schur

namespace Flight

variable (G : Flight X S N)

@[instance_reducible]
def image : Flight (fun i => F.obj (X i)) (fun i => F.obj (S i)) (fun i => F.obj (N i)) where
  D i := F.obj (G.D i)
  F i := F.obj (G.F i)
  Z i := F.obj (G.Z i)
  base i := (G.base i).image F
  plus i := (G.plus i).image F
  core i := (G.core i).image F
  A i := F.mapIso (G.A i)
  u i := F.map (G.u i)
  v i := F.map (G.v i)

lemma fits_image {x : Blocks X} (h : G.Fits x) :
    (G.image F).Fits (x.map F) := by
  intro i
  have e := congrArg F.map (h i)
  rw [F.map_comp,F.map_comp,F.map_add,F.map_comp] at e
  exact e

lemma map_stable (x : Blocks X) :
    (G.stable x).map F = (G.image F).stable (x.map F) := by
  simp only [Blocks.map,stable,BinSum.image_map,F.map_zero,F.map_id]
  rfl

section
omit [AddCommGroup I] [One I]

lemma image_both (i) : (G.both i).image F = (G.image F).both i :=
  SumFrame.image_assoc ..

lemma image_head (i) : (G.head i).image F = (G.image F).head i := by
  rw [show G.head i = steer (G.both i) (G.lower i) from rfl,
    Skew.image_steer,image_both,lower,F.map_comp]
  rfl

lemma image_echo (i) : (G.echo i).image F = (G.image F).echo i := by
  rw [show G.echo i = (steer (G.both i).swap (G.upper i)).swap from rfl,
    SumFrame.image_swap,Skew.image_steer,SumFrame.image_swap,image_both,upper,F.map_comp]
  rfl

lemma image_schur : G.schur.image F = (G.image F).schur := by
  simp only [schur, Schur.image, LaneCut.image_ofFrame, image_head, image_echo]
  rfl

end

lemma map_red (x : Blocks X) : (G.red x).map F = (G.image F).red (x.map F) := by
  rw [red,red,Schur.map_out,image_schur,map_stable]

end Flight
end BSD.P4.Graph


/-! ## A strip of objects -/

namespace BSD.P4.Graph

open P3.Paired Rec

variable {C : Type*} [Category* C] [Preadditive C]

/-- A full subcategory, with definitionally unchanged Homs. -/
structure Strip (p : C → Prop) where
  val : C
  good : p val

namespace Strip

variable {p : C → Prop}

instance : Category (Strip p) where
  Hom x y := x.val ⟶ y.val
  id x := 𝟙 x.val
  comp {x y _} f g := show x.val ⟶ _ from (show x.val ⟶ y.val from f) ≫ g
  id_comp {x y} f := Category.id_comp (show x.val ⟶ y.val from f)
  comp_id {x y} f := Category.comp_id (show x.val ⟶ y.val from f)
  assoc _ _ _ := Category.assoc ..

instance : Preadditive (Strip p) where
  homGroup x y := inferInstanceAs (AddCommGroup (x.val ⟶ y.val))
  add_comp _ _ _ _ _ _ := Preadditive.add_comp ..
  comp_add _ _ _ _ _ _ := Preadditive.comp_add ..

variable (p) in
@[instance_reducible]
def valF : Strip p ⥤ C where
  obj := val
  map f := f

instance : (valF p).Additive where
  map_add := rfl

variable {I : Type*} [AddCommGroup I] [One I] {X S N : I → C}

@[instance_reducible]
def frame (a b c : Strip p) (f : SumFrame a.val b.val c.val) :
    SumFrame a b c where
  inl := f.inl
  inr := f.inr
  fst := f.fst
  snd := f.snd
  inl_fst := f.inl_fst
  inl_snd := f.inl_snd
  inr_fst := f.inr_fst
  inr_snd := f.inr_snd
  total := f.total

@[instance_reducible]
def iso (a b : Strip p) (e : a.val ≅ b.val) : a ≅ b where
  hom := e.hom
  inv := e.inv
  hom_inv_id := e.hom_inv_id
  inv_hom_id := e.inv_hom_id

abbrev pin (h : ∀ i, p (X i)) (i : I) : Strip p := ⟨_,h i⟩

@[instance_reducible]
def blocks (h : ∀ i, p (X i)) (x : Blocks X) : Blocks (pin h) where
  a := x.a
  b := x.b
  c := x.c
  p := x.p


lemma isDiff (h : ∀ i, p (X i)) {x : Blocks X} (q : IsDiff x) :
    IsDiff (blocks h x) := ⟨q.aa,q.ab,q.pa,q.pb⟩

structure Zone (p : C → Prop) (R : Slots C) : Prop where
  lane : ∀ i, p (R.lane i)
  term : ∀ i, p (R.term i)

namespace Zone

variable {R : Slots C} (h : Zone p R)

@[instance_reducible]
def here : Slots (Strip p) where
  lane := pin h.lane
  sum i := (frame _ _ (pin h.term i) (R.sum i).fixed).bin

def rise (d : Rising R) : Rising h.here := d

lemma blocks_ofD (d : Rising R) :
    blocks h.lane (.ofD R.sum d) = .ofD h.here.sum (h.rise d) := by
  have e := Blocks.map_ofD h.here.sum (valF p) (h.rise d)
  exact congrArg (blocks h.lane) e.symm

lemma d0 (i) : h.here.d0 i = h.rise R.d0 i :=
  h.here.map_d0 (valF p) i

lemma echo_here (i) :
    (valF p).map (echo h.here.sum i) = echo R.sum i :=
  image_echo ..

@[instance_reducible]
def layers {A B : Slots C} (a : Zone p A) (b : Zone p B) (L : Layers A B R) :
    Layers a.here b.here h.here :=
  ⟨fun i => frame _ _ _ (L.lane i)⟩

end Zone

structure Skyline (p : C → Prop) (G : Flight X S N) : Prop where
  initial : ∀ i, p (X i)
  stable : ∀ i, p (S i)
  final : ∀ i, p (N i)
  port : ∀ i, p (G.D i)
  resi : ∀ i, p (G.F i)
  aux : ∀ i, p (G.Z i)

namespace Skyline

variable {G : Flight X S N} (h : Skyline p G)

@[instance_reducible]
def here : Flight (pin h.initial) (pin h.stable) (pin h.final) where
  D := pin h.port
  F := pin h.resi
  Z := pin h.aux
  base i := frame _ _ _ (G.base i)
  plus i := frame _ _ _ (G.plus i)
  core i := frame _ _ _ (G.core i)
  A i := iso _ _ (G.A i)
  u := G.u
  v := G.v

lemma red (x : Blocks X) :
    blocks h.final (G.red x) = h.here.red (blocks h.initial x) := rfl

lemma fits {x : Blocks X} (q : G.Fits x) : h.here.Fits (blocks h.initial x) := q

end Skyline
end Strip
end BSD.P4.Graph


/-! ## Folding the reduction -/

namespace BSD.P4.Graph

open P3 Paired Vol Fold Dyad Depth

variable {P : Probe} [P.Saturated] {𝕜 : Type} [RCLike 𝕜]

namespace Flight

variable {s : Speed} {X S N : ℤ → PropCat (Ban 𝕜 P)}

/-- Input for folding. -/
structure Transit (G : Flight X S N) (s : Speed) : Prop where
  base : ∃ g, Fan s G.base g
  plus : ∃ g, Fan s G.plus g
  core : ∃ g, Fan s G.core g
  u : Foldable G.D G.Z s s .id G.u
  v : Foldable G.Z G.D s s .id G.v
  A : Foldable G.D G.D s s .id (fun n => (G.A n).hom)
  back : Foldable G.D G.D s s .id (fun n => (G.A n).inv)

namespace Transit

variable {G : Flight X S N} (h : Transit G s)

@[instance_reducible]
def fly : Flight (stacked X) (stacked S) (stacked N) where
  D := stacked G.D
  F := stacked G.F
  Z := stacked G.Z
  base := h.base.choose
  plus := h.plus.choose
  core := h.core.choose
  u := folded G.D G.Z s s .id G.u
  v := folded G.Z G.D s s .id G.v
  A i := {
    hom_inv_id := (h.A.comp h.back).transfer (.id ..) (fun n => (G.A n).hom_inv_id) i
    inv_hom_id := (h.back.comp h.A).transfer (.id ..) (fun n => (G.A n).inv_hom_id) i
    hom := _
    inv := _
  }

lemma base_fan : Fan s G.base h.fly.base := h.base.choose_spec
lemma plus_fan : Fan s G.plus h.fly.plus := h.plus.choose_spec
lemma core_fan : Fan s G.core h.fly.core := h.core.choose_spec

lemma folds_u : Folds G.D G.Z s s .id G.u h.fly.u := h.u
lemma folds_v : Folds G.Z G.D s s .id G.v h.fly.v := h.v
lemma folds_A : Folds G.D G.D s s .id (fun n => (G.A n).hom) (fun i => (h.fly.A i).hom) := h.A
lemma folds_inv : Folds G.D G.D s s .id (fun n => (G.A n).inv) (fun i => (h.fly.A i).inv) := h.back

lemma both : Fan s G.both h.fly.both :=
  h.plus_fan.assoc h.base_fan h.core_fan

lemma head : Fan s G.head h.fly.head :=
  (h.both.swap.shear (h.folds_u.comp h.core_fan.inr)).swap

lemma echo : Fan s G.echo h.fly.echo :=
  h.both.shear (h.core_fan.snd.comp h.folds_v)

lemma fits {x : Blocks X} {y : Blocks (stacked X)}
    (hx : Wraps s x y) (q : G.Fits x) : h.fly.Fits y :=
  (h.base_fan.inl.comp (hx.p.comp h.base_fan.fst)).transfer
    (h.folds_A.add (h.folds_u.comp h.folds_v)) q


lemma stable {x : Blocks X} {y : Blocks (stacked X)}
    (hx : Wraps s x y) : Wraps s (G.stable x) (h.fly.stable y) := by
  rintro (_|_|_|_)
  · exact h.plus_fan.map h.plus_fan hx.a (.zero ..)
  · exact h.plus_fan.map h.plus_fan hx.b (.zero ..)
  · exact h.plus_fan.map h.plus_fan hx.c (.zero ..)
  · exact h.plus_fan.map h.plus_fan hx.p (.id ..)

lemma pivot : Folds S S s s .id (fun n => (G.schur.lane n).h)
    (fun i => (h.fly.schur.lane i).h) :=
  h.echo.fst.comp (h.folds_inv.comp h.head.inl)

lemma out {x : Blocks S} {y : Blocks (stacked S)}
    (hx : Wraps s x y) : Wraps s (G.schur.out x) (h.fly.schur.out y) := by
  rintro (_|_|_|_)
  · exact h.echo.inr.comp ((hx.a.sub (hx.a.comp (h.pivot.comp hx.p))).post h.echo.snd)
  · exact h.echo.inr.comp ((hx.b.sub (hx.a.comp (h.pivot.comp hx.c))).post h.head.snd)
  · exact h.head.inr.comp ((hx.c.sub (hx.p.comp (h.pivot.comp hx.c))).post h.head.snd)
  · exact h.head.inr.comp ((hx.p.sub (hx.p.comp (h.pivot.comp hx.p))).post h.echo.snd)

lemma red {x : Blocks X} {y : Blocks (stacked X)}
    (hx : Wraps s x y) : Wraps s (G.red x) (h.fly.red y) :=
  h.out (h.stable hx)


end Transit
end Flight

variable {X S N : ℤ → PropCat (Ban 𝕜 P)}

/-- Whenever a fast analytic winding is available, it is
acyclic with the given torsion. -/
def Measure (s : Speed) (x : Blocks X) (c : ℝ) : Prop :=
  ∀ y hy, Wraps s x y → FastPair (pairOf y hy) → Volume (pairOf y hy) c

variable {s : Speed} {c : ℝ}

lemma Measure.winding {x : Pair (PropCat (Ban 𝕜 P)) ℤ}
    (h : Measure s x.blocks c) (w : Winding x s) : Volume w.pair c :=
  h w.blocks _ w.wraps w.fastPair

theorem Flight.Transit.measure {G : Flight X S N} (h : Transit G s)
    {x : Blocks X} (q : G.Fits x)
    (n : ∀ i, (stacked N i).Finite)
    (a : ∀ i, Ghost (folded G.D G.D s s .id (fun n => (G.A n).hom) i))
    (m : Measure s (G.red x) c) :
    Measure s x c := by
  intro y hy w f
  exact (h.fly.motion y (fun _ => (exists_bin ..).some) (fun _ => (exists_bin ..).some)
    hy (h.fits w q) f n a).mpr (m _ _ (h.red w) (fun _ _ => .finite_source (n _)))

end BSD.P4.Graph

end OAI.NumberTheory.BirchSwinnertonDyer
