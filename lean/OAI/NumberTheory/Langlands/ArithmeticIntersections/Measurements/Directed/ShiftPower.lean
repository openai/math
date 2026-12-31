module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Shift
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Raw
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.PortsBasic
import OAI.NumberTheory.Langlands.AcBasic

/-! Specialization preserves batch transpose, and the property of running a process. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open scoped Ac

set_option backward.isDefEq.respectTransparency.types false in
/-- Strict, identity-on-objects, additive symmetric monoidal functor. -/
structure Strict (C : Ac.{0}) [Tensor C] (D : Tensor.OnStamp (Tensor.stamp C)) where
  map {X Y : C} : Mor X Y → Mor (C := D.cat) X Y
  map_id (X : C) : map (aid X) = aid _
  map_add {X Y} (f g : Mor X Y) : map (f+g) = map f + map g
  map_seq {X Y Z} (f : Mor X Y) (g : Mor Y Z) : map (f ≫ₐ g) = map f ≫ₐ map g
  map_tensor {X Y Z W} (f : Mor X Y) (g : Mor Z W) : map (f ⊗ₐ g) = map f ⊗ₐ map g
  map_assoc (X Y Z) : map (tAssoc X Y Z).hom = (tAssoc _ _ _).hom
  map_braid (X Y) : map (tBraid X Y).hom = (tBraid _ _).hom
  map_lunit (X) : map (tLUnit X).hom = (tLUnit _).hom
  map_runit (X) : map (tRUnit X).hom = (tRUnit _).hom

variable {C : Ac.{0}} [Tensor C] {W X Y Z : C} {A B : Ports C}

theorem Kit.free_structural (k : Kit C) {e : IsoA X Y} (he : StructuralIso e) :
    k.Free e.hom ∧ k.Free e.inv := by
  induction he with
  | refl => exact ⟨k.free_id _, k.free_id _⟩
  | symm _ h => exact h.symm
  | trans _ _ h g => exact ⟨k.free_seq h.1 g.1, k.free_seq g.2 h.2⟩
  | tensor _ _ h g => exact ⟨k.free_tensor h.1 g.1, k.free_tensor h.2 g.2⟩
  | assoc => exact k.free_assoc ..
  | braid => exact k.free_braid ..
  | lunit => exact k.free_lunit ..
  | runit => exact k.free_runit ..

variable {D : Tensor.OnStamp (Tensor.stamp C)}

namespace Strict

variable (φ : Strict C D)

abbrev func : AF C D.cat := ⟨id, φ.map, φ.map_id, φ.map_seq, φ.map_add⟩
abbrev iso (e : IsoA X Y) : IsoA (C := D.cat) X Y := φ.func.iso e

set_option backward.isDefEq.respectTransparency.types false in
theorem map_zero : φ.map (0 : Mor X Y) = 0 := φ.func.map_zero X Y

theorem iso_refl (X : C) : φ.iso (.refl X) = .refl _ := IsoA.ext (φ.map_id X)

theorem iso_symm (e : IsoA X Y) : φ.iso e.symm = (φ.iso e).symm := rfl

theorem iso_trans (e : IsoA X Y) (f : IsoA Y Z) :
    φ.iso (e.trans f) = (φ.iso e).trans (φ.iso f) := IsoA.ext (φ.map_seq e.hom f.hom)

theorem iso_tensor (e : IsoA W X) (f : IsoA Y Z) :
    φ.iso (e.tensor f) = (φ.iso e).tensor (φ.iso f) := IsoA.ext (φ.map_tensor e.hom f.hom)

theorem iso_assoc (X Y Z : C) :
    φ.iso (tAssoc X Y Z) = tAssoc _ _ _ :=
  IsoA.ext (φ.map_assoc X Y Z)

theorem iso_braid (X Y : C) :
    φ.iso (tBraid X Y) = tBraid _ _ :=
  IsoA.ext (φ.map_braid X Y)

theorem iso_lunit (X : C) :
    φ.iso (tLUnit X) = tLUnit _ :=
  IsoA.ext (φ.map_lunit X)

theorem iso_runit (X : C) :
    φ.iso (tRUnit X) = tRUnit _ :=
  IsoA.ext (φ.map_runit X)

theorem iso_interchange (W X Y Z : C) :
    φ.iso (tInterchange W X Y Z) = tInterchange _ _ _ _ := by
  simp only [tInterchange, iso_trans, iso_assoc, iso_tensor, iso_refl, iso_symm, iso_braid]
  rfl

theorem iso_shapeMul (s : Shape) (X Y : s.pos → C) :
    φ.iso (s.mul X Y) = s.mul (C := D.cat) X Y := by
  induction s with
  | one => exact φ.iso_lunit _
  | leaf => exact φ.iso_refl _
  | pair s t hs ht =>
    change φ.iso ((tInterchange ..).trans ((s.mul (fun i => X (.inl i)) (fun i => Y (.inl i))).tensor
      (t.mul (fun i => X (.inr i)) (fun i => Y (.inr i)))) ) = _
    rw [iso_trans, iso_interchange, iso_tensor, hs, ht]
    rfl

theorem iso_shapeUnit (s : Shape) : φ.iso (s.unit C) = s.unit D.cat := by
  induction s with
  | one | leaf => exact φ.iso_refl _
  | pair s t hs ht =>
    change φ.iso ((tLUnit _).symm.trans ((s.unit C).tensor (t.unit C))) = _
    rw [iso_trans, iso_symm, iso_lunit, iso_tensor, hs, ht]
    rfl

theorem iso_batch (A : Ports C) (s : Shape) :
    φ.iso (A.batch s) = A.batch (C := D.cat) s := by
  induction A using Ports.induction with
  | one => exact φ.iso_shapeUnit _
  | leaf => exact φ.iso_refl _
  | pair A B hA hB =>
    change φ.iso (((A.batch s).tensor (B.batch s)).trans
      (s.mul (fun _ => A.obj) (fun _ => B.obj))) = _
    rw [iso_trans, iso_tensor, hA, hB, iso_shapeMul]
    rfl

theorem map_shape (s : Shape) {X Y : s.pos → C} (f : ∀ i, Mor (X i) (Y i)) :
    φ.map (s.map f) = s.map fun i => φ.map (f i) := by
  induction s with
  | one => exact φ.map_id _
  | leaf => rfl
  | pair s t hs ht =>
    rw [Shape.map_pair, φ.map_tensor, hs, ht]
    rfl

theorem map_batch (A B : Ports C) (s : Shape) (f : s.pos → Mor A.obj B.obj) :
    φ.map (batch A B s f) = batch (C := D.cat) A B s (φ.map ∘ f) := by
  erw [batch, batch, φ.map_seq, φ.map_seq, map_shape,
    ← iso_batch, ← iso_batch]
  rfl

theorem map_powEntries (A B : Ports C) (s : Shape) {L : Type} (f : L → Mor A.obj B.obj) (j) :
    φ.map (powEntries A B s f j) = powEntries (C := D.cat) A B s (φ.map ∘ f) j :=
  φ.map_batch A B s _

theorem rewire {e : IsoA A.obj B.obj} (he : Rewire A B e) :
    Rewire (C := D.cat) A B (φ.iso e) := by
  induction he with
  | refl => erw [iso_refl]; exact .refl _
  | symm _ h => exact .symm h
  | trans _ _ h g => erw [iso_trans]; exact .trans h g
  | tensor _ _ h g => erw [iso_tensor]; exact .tensor h g
  | assoc => erw [iso_assoc]; exact .assoc ..
  | braid => erw [iso_braid]; exact .braid ..
  | lunit => erw [iso_lunit]; exact .lunit ..
  | runit => erw [iso_runit]; exact .runit ..

theorem runs {f : Mor A.obj B.obj} (hf : Runs A B f) :
    Runs (C := D.cat) A B (φ.map f) := by
  induction hf with
  | zero => erw [φ.map_zero]; exact .zero ..
  | add _ _ h g => erw [φ.map_add]; exact .add h g
  | tensor _ _ h g => erw [φ.map_tensor]; exact .tensor h g
  | seq _ _ h g => erw [φ.map_seq]; exact .seq h g
  | forward h => exact .forward h
  | rewire h => exact .rewire (φ.rewire h)

end Strict

namespace Shift

variable {k : Kit C} {k' : Kit D.cat} (φ : Shift k k')

abbrev strict : Strict C D := { φ with }

set_option backward.isDefEq.respectTransparency.types false in
theorem map_zero : φ.map (0 : Mor X Y) = 0 := φ.strict.map_zero

theorem runs {f : Mor A.obj B.obj} (hf : Runs A B f) :
    Runs (C := D.cat) A B (φ.map f) := φ.strict.runs hf

theorem map_batch (A B : Ports C) (s : Shape) (f : s.pos → Mor A.obj B.obj) :
    φ.map (batch A B s f) = batch (C := D.cat) A B s (φ.map ∘ f) :=
  φ.strict.map_batch ..

theorem map_powEntries (A B : Ports C) (s : Shape) {L : Type} (f : L → Mor A.obj B.obj) (j) :
    φ.map (powEntries A B s f j) = powEntries (C := D.cat) A B s (φ.map ∘ f) j :=
  φ.strict.map_powEntries ..

end Shift

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
