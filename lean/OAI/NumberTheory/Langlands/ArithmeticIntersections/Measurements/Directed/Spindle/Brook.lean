module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.Faucet
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.Float
public import OAI.NumberTheory.Langlands.Ribbon.Arith
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.Motor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Cut

/-! Sharing the integral passage among all decks. Mask leaves the generic object of each target bundle defeq motor target while giving literal tensor/unit bundle compatibility. Gush is an extension of this shared integral reading on generic arrows. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle
open scoped Ac
open Arith
variable {I : Type} {c : Clock I}
variable {A : Arith} {R : I → Arith} {S : Arith}
variable {J : Ribbon A.B} {G : ∀ i, TFun A.B (R i).B} {p : Passage c.U R S}
variable {F : Frame c S.B}

abbrev flood (c : Clock I) (A : Arith) : Marks I A.B := fun X e ↦
  Size c.timer (fun i => Bundle.rank (X i)) e ∧
    ∃ r, ∀ᶠ i in c.timer.fl, FitsBand (X i) (r * c.timer.N i)

abbrev Tree (c : Clock I) (A : Arith) := Node c (flood c A)

structure Mask {S : Arith} (x : S.G) where
  obj : S.C
  iso : IsoA (S.η obj) x
  isBundle : IsBundle obj

abbrev Mask.bundle {x : S.G} (m : Mask x) : S.B :=
  ⟨m.obj, x, m.iso, m.isBundle⟩

abbrev Mask.of (X : S.Bundle) : Mask X.gen := ⟨X.obj, X.iso, X.isBundle⟩

section
variable (F : Frame c S.B) (l : Jug (flood c A) → S.B)

abbrev shadow : Tree c A → S.G :=
  Node.ind (motive := fun _ => S.G) (tUnit S.G)
    (fun a => S.gen (F a.wire)) (fun x => S.gen (l x))
    (fun _ _ x y => x ⊗ₒ y)

abbrev mask (X : Tree c A) : Mask (shadow F l X) :=
  Node.ind (motive := fun X => Mask (shadow F l X))
    (.of (tUnit S.B)) (fun a => .of (F a.wire)) (fun x => .of (l x))
    (fun _ _ x y => .of (x.bundle ⊗ₒ y.bundle)) X

end

structure Brook (J : Ribbon A.B) (G : ∀ i, TFun A.B (R i).B)
    (p : Passage c.U R S) (F : Frame c S.B) extends Float J G p F where
  leaf : Jug (flood c A) → S.B
  drop (X : Tree c A) : Cord J G p X.obj X.energy (mask F leaf X).bundle
  one : drop .one = .unit
  hor (a) : drop (.hor a) = toFloat.cord a
  pair (X Y) : drop (X.pair Y) = (drop X).pair (drop Y)

namespace Brook
variable (b : Brook J G p F)

abbrev bed (X : Tree c A) := (mask F b.leaf X).bundle

abbrev drip {X Y : Tree c A} := (b.drop X).send (b.drop Y)

lemma drip_assoc (X Y Z) :
    b.drip (X := .pair (.pair X Y) Z) (Y := .pair X (.pair Y Z))
      (fun i => (tAssoc (X.obj i) (Y.obj i) (Z.obj i)).hom) =
      (tAssoc (b.bed X) (b.bed Y) (b.bed Z)).hom := by
  unfold drip
  rw [b.pair, b.pair, b.pair, b.pair]
  exact Cord.assoc ..

lemma drip_braid (X Y) :
    b.drip (X := .pair X Y) (Y := .pair Y X)
      (fun i => (tBraid (X.obj i) (Y.obj i)).hom) =
      (tBraid (b.bed X) (b.bed Y)).hom := by
  unfold drip
  rw [b.pair, b.pair]
  exact Cord.braid ..

lemma drip_lunit (X) :
    b.drip (X := .pair .one X) (Y := X) (fun i => (tLUnit (X.obj i)).hom) =
      (tLUnit (b.bed X)).hom := by
  unfold drip
  rw [b.pair, b.one]
  exact Cord.lunit _

lemma drip_runit (X) :
    b.drip (X := .pair X .one) (Y := X) (fun i => (tRUnit (X.obj i)).hom) =
      (tRUnit (b.bed X)).hom := by
  unfold drip
  rw [b.pair, b.one]
  exact Cord.runit _

lemma drip_matrix (x y : Cable c) (e : x.energy = y.energy) (m) :
    b.drip (X := .hor x) (Y := .hor y) (x.send y m) = F.map _ _ m := by
  unfold drip
  rw [b.hor, b.hor]
  exact b.toFloat.matrix _ _ e m

lemma drip_fuse (x y : Cable c) :
    b.drip (X := .pair (.hor x) (.hor y)) (Y := .hor (x.pair y)) (fun _ => aid _) =
      (F.mul x.wire y.wire).hom := by
  unfold drip
  rw [b.pair, b.hor, b.hor, b.hor]
  exact b.toFloat.fuse ..

end Brook
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle

end
end

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle
open scoped Ac
open Arith
variable {I : Type} {c : Clock I}
variable {A : Arith} {R : I → Arith} {S : Arith}
variable {J : Ribbon A.B} {G : ∀ i, TFun A.B (R i).B} {p : Passage c.U R S}
variable {F : Frame c S.B}

variable {b : Brook J G p F}
variable [BandAPI A] {W : Set A.Place}
local notation "T" => Arbor c (genKit W)

structure Gush (W : Set A.Place) (b : Brook J G p F) where
  send (X Y : Arbor c (genKit W)) : Arr X.obj Y.obj → Mor (S.gen (b.bed X)) (S.gen (b.bed Y))
  integral {X Y : Arbor c (genKit W)} (f : Arr (Node.obj (C := A.B) X) (Node.obj (C := A.B) Y)) :
    X.energy = Y.energy →
    send X Y (fun i => (high W).map (f i)) = S.gen.map (b.drip (X := X) (Y := Y) f)
  cong {X Y} {f g} (hf : SafeMap X Y f) (h : ∀ᶠ i in c.timer.fl, f i = g i) :
    send X Y f = send X Y g
  add {X Y} {f g} (hf : SafeMap X Y f) (hg : SafeMap X Y g) :
    send X Y (f + g) = send X Y f + send X Y g
  seq {X Y Z} {f g} (hf : SafeMap X Y f) (hg : SafeMap Y Z g) :
    send X Z (fun i ↦ f i ≫ₐ g i) = send X Y f ≫ₐ send Y Z g
  tensor {X Y Z P} {f g} (hf : SafeMap X Y f) (hg : SafeMap Z P g) :
    send (X.pair Z) (Y.pair P) (fun i ↦ f i ⊗ₐ g i) =
    send X Y f ⊗ₐ send Z P g

namespace Gush
variable (h : Gush W b)

def motor : Motor (genKit W) (F.push S.genT) where
  vert x := S.gen (b.leaf x)
  send := h.send

private lemma trans {X Y : T} (e : X.energy = Y.energy) {f}
    {u : Mor (b.bed X) (b.bed Y)} (hu : b.drip (X := X) (Y := Y) f = u)
    {g} (hg : ∀ i, (high W).map (f i) = g i)
    {z} (hz : S.gen.map u = z) :
    h.motor.send X Y g = z := by
  rw [← hz, ← hu, ← funext hg]
  exact h.integral _ e

lemma law : h.motor.Law where
  cong := h.cong
  add := h.add
  id _ := by
    exact h.trans rfl (Cord.id _) (fun _ => (high W).id _) (S.gen.map_aid _)
  seq := h.seq
  tensor := h.tensor
  assoc X Y Z := by
    exact h.trans (add_assoc X.energy Y.energy Z.energy)
      (b.drip_assoc X Y Z) (fun _ => (high W).assoc ..) (Bundle.map_tAssoc_hom ..)
  braid X Y := by
    exact h.trans (add_comm X.energy Y.energy)
      (b.drip_braid X Y) (fun _ => (high W).braid ..) (Bundle.map_tBraid_hom ..)
  lunit X := by
    exact h.trans (zero_add X.energy)
      (b.drip_lunit X) (fun _ => (high W).lunit _) (Bundle.map_tLUnit_hom _)
  runit X := by
    exact h.trans (add_zero X.energy)
      (b.drip_runit X) (fun _ => (high W).runit _) (Bundle.map_tRUnit_hom _)
  fuse x y := by
    exact h.trans (X := .pair (.hor x) (.hor y)) (Y := .hor (x.pair y)) rfl (b.drip_fuse x y) (fun _ => (high W).id _) (S.G.id_seq (S.gen.map (F.mul x.wire y.wire).hom)).symm
  matrix x y e m := by
    exact h.trans (X := .hor x) (Y := .hor y) e (b.drip_matrix x y e m) (fun _ => @Faucet.mat _ _ _ (high W) _ (inferInstanceAs (QLinear (A.boundCat W))) ..) rfl

end Gush

open Filter

omit [BandAPI A] in
lemma Brook.bulk (b : Brook J G p F) (j : J.Valid)
    (r : ∀ i X, Bundle.rank (G i X) = Bundle.rank X) (X : Tree c A) :
    Bundle.rank (b.bed X) =
    limUnder c.U.f (fun i => Bundle.rank (X.obj i) * Real.exp (-(X.energy i))) := by
  symm
  apply Tendsto.limUnder_eq
  refine (b.drop X).bridge.tendsto_rank.congr (fun i => ?_)
  have e (x y : A.B) (u : IsoA x y) : Bundle.rank x = Bundle.rank y :=
    A.rank_iso (A.gen.iso u)
  exact calc
    _ = Bundle.rank (G i ((b.drop X).stack i)) :=
      (R i).rank_iso ((R i).gen.iso ((b.drop X).tether i).iso)
    _ = _ := by
      rw [r, e _ _ ((b.drop X).tie i).iso, ← j.rank]
      exact A.rank_tensor _ _

lemma Gush.mass (h : Gush W b) (j : J.Valid)
    (r : ∀ i X, Bundle.rank (G i X) = Bundle.rank X)
    (X) : len S.G (h.motor.obj X) = X.mass := b.bulk j r X

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle

end
end
