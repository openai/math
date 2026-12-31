module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.ArithKit
public import OAI.NumberTheory.Langlands.Tensor.OnStamp
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.BoxAlg
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.WireLaw
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.SafeBasic

/-! Mapping integral arrows into the ambient larger arrow categories. `Spray` gives local structural-isometry and matrix rules by comparison on recoloring vertical leaves to zero (takes dom principle on integral arrows). -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle
open scoped Ac
variable {C : Ac.{0}} [Tensor C] {D : Tensor.OnStamp (Tensor.stamp C)}

set_option backward.isDefEq.respectTransparency.types false in
structure Faucet (D : Tensor.OnStamp (Tensor.stamp C)) where
  map {X Y : C} : Mor X Y → Mor (C := D.cat) X Y
  id (X : C) : map (aid X) = aid _
  add {X Y : C} (f g : Mor X Y) : map (f+g) = map f + map g
  seq {X Y Z : C} (f : Mor X Y) (g : Mor Y Z) : map (f ≫ₐ g) = map f ≫ₐ map g
  tensor {X Y Z W : C} (f : Mor X Y) (g : Mor Z W) : map (f ⊗ₐ g) = map f ⊗ₐ map g
  fst (X Y : C) : map (bip.fst (X := X) (Y := Y)) = bip.fst
  snd (X Y : C) : map (bip.snd (X := X) (Y := Y)) = bip.snd
  assoc (X Y Z : C) : map (tAssoc X Y Z).hom = (tAssoc (C := D.cat) X Y Z).hom
  braid (X Y : C) : map (tBraid X Y).hom = (tBraid (C := D.cat) X Y).hom
  lunit (X : C) : map (tLUnit X).hom = (tLUnit (C := D.cat) X).hom
  runit (X : C) : map (tRUnit X).hom = (tRUnit (C := D.cat) X).hom

namespace Faucet
variable (a : Faucet D)

private def toAF : AF C D.cat where
  obj X := X
  map := a.map
  map_add := a.add
  map_seq := a.seq
  map_aid := a.id

lemma proj (b : Box) (i) : a.map (b.proj C i) = b.proj _ i := by
  induction b with
  | zero => cases i
  | one => exact a.id _
  | sum x y hx hy =>
      cases i with
      | inl i =>
        change a.map (bip.fst ≫ₐ x.proj C i) = _
        rw [a.seq, a.fst, hx]
        rfl
      | inr i =>
        change a.map (bip.snd ≫ₐ y.proj C i) = _
        rw [a.seq, a.snd, hy]
        rfl
  | prod x y hx hy =>
      obtain ⟨i, j⟩ := i
      rw [Box.proj_prod, Box.proj_prod, a.seq, a.lunit, a.tensor, hx, hy]

      rfl

lemma incl (b : Box) (i) : a.map (b.incl C i) = b.incl _ i := by
  apply (b.basis D.cat).ext_in
  intro j
  change a.map (b.incl C i) ≫ₐ b.proj _ j = _
  erw [← a.proj, ← a.seq]
  change a.map ((b.basis C).incl i ≫ₐ (b.basis C).proj j) =
    (b.basis D.cat).incl i ≫ₐ (b.basis D.cat).proj j
  by_cases e : i = j
  · rw [e, BiproData.diag, a.id, BiproData.diag]
    rfl
  · rw [BiproData.off _ e, BiproData.off _ e]
    exact a.toAF.map_zero _ _

lemma mat [QLinear C] [QLinear D.cat] (x y : Box) (m) :
    a.map (x.mat C y m) = x.mat _ y m := by
  apply (Box.eq_mat_iff D.cat x y m _).mpr
  intro j i
  erw [← a.incl, ← a.proj, ← a.seq, ← a.seq, Box.mat_spec]
  change a.toAF.map _ = _
  erw [AF.map_qsmul, AF.map_aid]
  rfl

end Faucet

open Arith
variable {R : Arith}

def high (W : Set R.Place) :
    Faucet (C := R.B) (Tensor.onStamp (R.boundCat W)) where
  map f := (R.bound W).incl.map f
  id := (R.bound W).incl.map_aid
  add := (R.bound W).incl.map_add
  seq := (R.bound W).incl.map_seq
  tensor _ _ := Subtype.ext (Bundle.map_tensor ..)
  fst _ _ := Subtype.ext (Bundle.map_fst ..)
  snd _ _ := Subtype.ext (Bundle.map_snd ..)
  assoc _ _ _ := Subtype.ext (Bundle.map_tAssoc_hom ..)
  braid _ _ := Subtype.ext (Bundle.map_tBraid_hom ..)
  lunit _ := Subtype.ext (Bundle.map_tLUnit_hom ..)
  runit _ := Subtype.ext (Bundle.map_tRUnit_hom ..)

def low [SlopeTensor R] (v : R.Place) [v.Central] :
    Faucet (C := R.B) (Tensor.onStamp v.L) where
  map f := v.atL.map f
  id := v.atL.map_aid
  add := v.atL.map_add
  seq := v.atL.map_seq
  tensor _ _ := v.atL_tensor_map ..
  fst _ _ := rfl
  snd _ _ := rfl
  assoc _ _ _ := rfl
  braid _ _ := rfl
  lunit _ := rfl
  runit _ := rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle

end
end

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle
open scoped Ac
open Arith
variable {I H : Type} {t : Timer I} [Zero H]
variable {A : Arith} [SlopeTensor A] [BandAPI A]
variable {W : Set A.Place} {v : A.Place} [v.Central]
variable {g : Deck I (A.boundCat W) H} {l : Deck I v.L H}

abbrev pale {V : Type} (x : Rack I V H) := x.place (fun _ => 0) id

def Spray (t : Timer I) (g : Deck I (A.boundCat W) H) (l : Deck I v.L H) :=
  ∀ {x y : Rack I v.L H}, x.Valid t (localKit v) → y.Valid t (localKit v) →
  x.energy = y.energy →
  ∀ f : Arr (Rack.obj (C := A.B) x) (Rack.obj (C := A.B) y),
  g.clean (pale x) (pale y) (fun i => (high W).map (f i)) →
  l.clean x y (fun i => (low v).map (f i))

set_option backward.isDefEq.respectTransparency.types false in
private lemma Faucet.inv {C : Ac.{0}} [Tensor C] {D : Tensor.OnStamp (Tensor.stamp C)}
    (a : Faucet D) {X Y : C} {b : IsoA X Y} {i : IsoA (C := D.cat) X Y}
    (e : a.map b.hom = i.hom) : a.map b.inv = i.inv := by
  have q : a.map b.inv ≫ₐ i.hom = aid _ := by
    rw [← e, ← a.seq, b.inv_hom, a.id]
  calc
    _ = (a.map b.inv ≫ₐ i.hom) ≫ₐ i.inv := by simp
    _ = _ := by rw [q]; simp

namespace Spray
variable (s : Spray t g l) (h : g.Law t (genKit W))

include s
omit [Zero H] in
lemma matrix {d} (hw : g.WireLaw t (genKit W) d)
    {X Y} {e} (hx : WireSize t X e) (hy : WireSize t Y e)
    (m : ∀ i, Matrix (Y i).Ix (X i).Ix ℚ) (a : H) :
    l.clean (.hor X e a) (.hor Y e a) (fun i => (X i).mat v.L (Y i) (m i)) := by
  have j := s (Rack.valid_hor _ hx a) (Rack.valid_hor _ hy a) rfl
    (fun i => (X i).mat A.B (Y i) (m i))
  have hi := @Faucet.mat _ _ _ (high W) _ (inferInstanceAs (QLinear (A.boundCat W)))
  have lo := @Faucet.mat _ _ _ (low v) _ (inferInstanceAs (QLinear v.L))
  erw [funext (fun i => hi (X i) (Y i) (m i)), funext (fun i => lo (X i) (Y i) (m i))] at j
  exact j (hw.matrix hx hy m a)

omit [Zero H] in
private lemma iso {x y} (hx : x.Valid t (localKit v)) (hy : y.Valid t (localKit v))
    (e : x.energy = y.energy)
    (b : ∀ i, IsoA (Rack.obj (C := A.B) x i) (Rack.obj (C := A.B) y i))
    {u w}
    (ok : g.isometry (pale x) (pale y) u)
    (hi : ∀ i, (high W).map (b i).hom = (u i).hom)
    (lo : ∀ i, (low v).map (b i).hom = (w i).hom) :
    l.isometry x y w := by
  have j := s hx hy e (fun i => (b i).hom)
  have r := s hy hx e.symm (fun i => (b i).inv)
  erw [funext hi, funext lo] at j
  erw [funext (fun i => (high W).inv (hi i)), funext (fun i => (low v).inv (lo i))] at r
  exact ⟨j ok.1, r ok.2⟩

variable {x y z : Rack I v.L H}

omit s [Zero H] in
private lemma pg (hx : x.Valid t (localKit v)) : (pale x).Valid t (genKit W) := hx

include h

lemma assoc (hx : x.Valid t (localKit v)) (hy : y.Valid t (localKit v))
    (hz : z.Valid t (localKit v)) :
    l.isometry ((x.pair y).pair z) (x.pair (y.pair z)) (fun _ => tAssoc _ _ _) :=
  s.iso ((hx.pair hy).pair hz) (hx.pair (hy.pair hz)) (add_assoc x.energy y.energy z.energy)
    (fun i => tAssoc (Rack.obj (C := A.B) x i) (Rack.obj (C := A.B) y i) (Rack.obj (C := A.B) z i))
    (h.assoc (pg hx) (pg hy) (pg hz)) (fun _ => (high W).assoc ..) (fun _ => (low v).assoc ..)

lemma braid (hx : x.Valid t (localKit v)) (hy : y.Valid t (localKit v)) :
    l.isometry (x.pair y) (y.pair x) (fun _ => tBraid _ _) :=
  s.iso (hx.pair hy) (hy.pair hx) (add_comm x.energy y.energy)
    (fun i => tBraid (Rack.obj (C := A.B) x i) (Rack.obj (C := A.B) y i))
    (h.braid (pg hx) (pg hy)) (fun _ => (high W).braid ..) (fun _ => (low v).braid ..)

lemma lunit (hx : x.Valid t (localKit v)) :
    l.isometry (.pair .one x) x (fun _ => tLUnit _) :=
  s.iso ((Rack.valid_one ..).pair hx) hx (zero_add x.energy)
    (fun i => tLUnit (Rack.obj (C := A.B) x i))
    (h.lunit (pg hx)) (fun _ => (high W).lunit _) (fun _ => (low v).lunit _)

lemma runit (hx : x.Valid t (localKit v)) :
    l.isometry (.pair x .one) x (fun _ => tRUnit _) :=
  s.iso (hx.pair (Rack.valid_one ..)) hx (add_zero x.energy)
    (fun i => tRUnit (Rack.obj (C := A.B) x i))
    (h.runit (pg hx)) (fun _ => (high W).runit _) (fun _ => (low v).runit _)

lemma fuse_wire {X Y} {a b} (ha : WireSize t X a) (hb : WireSize t Y b) (z : H) :
    l.isometry (.pair (.hor X a z) (.hor Y b z))
      (.hor (fun i => (X i).prod (Y i)) (a+b) z) (fun _ => .refl _) :=
  s.iso ((Rack.valid_hor _ ha z).pair (Rack.valid_hor _ hb z))
    (Rack.valid_hor _ (ha.prod hb) z) rfl (fun _ => .refl _)
    (h.fuse_wire ha hb z) (fun _ => (high W).id _) (fun _ => (low v).id _)

end Spray
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle

end
end
