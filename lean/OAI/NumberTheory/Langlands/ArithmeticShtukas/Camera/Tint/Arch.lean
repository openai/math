module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.Tint

/-!
# Entering a tint

Extend from active wires to the whole active category.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera

open CategoryTheory Limits Filter UpperHalfPlane
open LatticeModifications Replay ArithmeticGeometry.Langlands.Slot
open scoped Ac

namespace Tint

variable {K : Ac.{0}} [Tensor K] {S : Store} {W : Stock K S} {x : K} {M A : Type}


variable [W.Sound] {D : TriCat.{0}} (T : Tint W D)

def iso (X Y : K) (i : IsoA (W.F X) (W.F Y)) : T.obj X ≅ T.obj Y where
  hom := T.send i.hom
  inv := T.send i.inv
  hom_inv_id := by rw [← T.send_seq, i.hom_inv, T.send_aid]
  inv_hom_id := by rw [← T.send_seq, i.inv_hom, T.send_aid]

variable (K) in
def form (U : W.C) : K :=
  Classical.choose (W.essSurj U)

def see (U : W.C) : IsoA (W.F (form K U)) U :=
  Classical.choice (Classical.choose_spec (W.essSurj U))

@[instance_reducible]
def enter : AF W.C D.ac where
  obj X := D.pack (T.obj (form K X))
  map {X Y} f := D.packMor (T.send ((see X).hom ≫ₐ f ≫ₐ (see Y).inv))
  map_aid X := congrArg D.packMor (show T.send (_ ≫ₐ _ ≫ₐ _) = 𝟙 _ from by simp [T.send_aid])
  map_seq {X Y Z} f g := congrArg D.packMor (show T.send (_ ≫ₐ _ ≫ₐ _) =
    T.send _ ≫ T.send _ from by simp [← T.send_seq])
  map_add {X Y} f g := congrArg D.packMor (show T.send (_ ≫ₐ _ ≫ₐ _) =
    T.send _ + T.send _ from by rw [Mor.add_seq, Mor.seq_add, T.send_add]; rfl)

def exposed (X : K) : D.unpack (T.enter (W.F X)) ≅ T.obj X :=
  T.iso _ _ (see (W.F X))

lemma arrives {X Y : K} (f : W.arr X Y) :
    (T.enter.map f).untri ≫ (T.exposed Y).hom = (T.exposed X).hom ≫ T.send f := by
  change T.send ((see (W.F X)).hom ≫ₐ f ≫ₐ (see (W.F Y)).inv) ≫
    T.send (see (W.F Y)).hom = T.send (see (W.F X)).hom ≫ T.send f
  simp [← T.send_seq]

lemma rates_enter {q : Price D} {d : ℝ} (h : T.Rates q d) (U : W.C) :
    q.Icc 0 0 (D.unpack (T.enter U)) ∧ q.mass (D.unpack (T.enter U)) ≤ d * len W.C U := by
  rw [← (len _).iso (see U), W.len_eq]
  exact h _
