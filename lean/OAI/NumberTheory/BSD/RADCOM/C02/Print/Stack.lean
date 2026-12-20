module

public import OAI.NumberTheory.BSD.RADCOM.C02.Print.Tensor
import OAI.NumberTheory.BSD.RADCOM.C02.Print.Center
import OAI.NumberTheory.HeckeWeil.T.Basic.Norm
import OAI.NumberTheory.HeckeWeil.T.Basic.Gen

/-!
# Slots on decks
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Print
open OAI.NumberTheory.HeckeWeil.T OAI.NumberTheory.HeckeWeil.G Stamp Filter Printer
open scoped Classical Kronecker

variable {I : Type 1} (K : Type) [Field K] (P : Slots) (A : Rows I)

def slotMat (j : P) : RowsMat K A (copies P A) :=
  sendMat K fun _ a => (j, a)

theorem slotMat_mul (j : P) (i) {X : Type} (m : Matrix (A i) X K) (b : P × A i) (x : X) :
    (slotMat K P A j i * m) b x = if b.1 = j then m b.2 x else 0 := by
  rcases b with ⟨k, a⟩
  by_cases h : k = j <;> simp [slotMat, sendMat, Matrix.mul_apply, h]

def glBlock (g : P.GLQ) : Matrix P P K :=
  Matrix.of fun i j => (entry P g i j : K)

def mixMat (g : P.GLQ) : RowsMat K (copies P A) (copies P A) :=
  RowsMat.prod (A := Rows.copy I P) (fun _ => glBlock K P g) (fun _ => 1)

theorem mixMat_mul (g : P.GLQ) (i) {X : Type} (m : Matrix (P × A i) X K)
    (b : P × A i) (x : X) :
    (mixMat K P A g i * m) b x = ∑ j, (entry P g b.1 j : K) * m (j, b.2) x := by
  simp [mixMat, RowsMat.prod, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, glBlock]


theorem stackGen_eq (x : P → Slip K A) :
    (fun i => stackGen P (fun j => x j i)) =
      fun i => Gen.concat ∅ (fun j => (x j i).left (slotMat K P A j i)) := by
  funext i
  let l := stackGen P (fun j => x j i)
  let r := Gen.concat ∅ (fun j => (x j i).left (slotMat K P A j i))
  change l.set l.T = l.set r.T
  apply congrArg l.set
  ext a b
  exact (slotMat_mul ..).symm

theorem mixGen_eq (g : P.GLQ) (x : Slip K (copies P A)) :
    (fun i => mixGen P g (x i)) = fun i => (x i).left (mixMat K P A g i) := by
  funext i
  unfold mixGen Gen.left
  congr 1
  ext a b
  exact (mixMat_mul ..).symm

variable [CharZero K]

theorem glBlock_eq (g : P.GLQ) :
    glBlock K P g = (Rat.castHom K).mapMatrix (LinearMap.toMatrix' g.toLinearMap) := by
  ext
  simp [glBlock, entry, LinearMap.toMatrix'_apply]

theorem glBlock_inv (g : P.GLQ) : glBlock K P g.symm * glBlock K P g = 1 := by
  have e : g.symm.toLinearMap.comp g.toLinearMap = LinearMap.id :=
    LinearMap.ext (g.symm_apply_apply)
  rw [glBlock_eq, glBlock_eq, ← map_mul, ← LinearMap.toMatrix'_comp, e,
    LinearMap.toMatrix'_id, map_one]

theorem mixMat_inv (g : P.GLQ) (i) : mixMat K P A g.symm i * mixMat K P A g i = 1 := by
  simp [mixMat, RowsMat.prod, ← Matrix.mul_kronecker_mul, glBlock_inv]


variable {K P A} {S : Setup K I}
namespace Table
variable (T : Table S)

theorem stk_eq (P : Slots) (x : P → T.X A) :
    T.stk P x = Finset.univ.sup' Finset.univ_nonempty
      (fun j => T.push (slotMat K P A j) (x j)) := by
  have h := (T.deck_stack P (fun j => T.back (x j)) (fun j => T.near_back _)).symm
  simp only [T.deck_back] at h
  rw [h, stackGen_eq K P A]
  exact T.deck_concat_sup'
    (fun j i => (T.back (x j) i).left (slotMat K P A j i))
    (fun j => (T.near_back _).left _) .empty

theorem mix_eq (P : Slots) (g : P.GLQ) (x : T.X (copies P A)) :
    T.mix P g x = T.push (mixMat K P A g) x := by
  obtain ⟨x, hx, rfl⟩ := T.repr x
  rw [← T.deck_mix P g hx, T.push_deck _ hx, mixGen_eq K P A]

theorem mix_mono (P : Slots) (g : P.GLQ) : Monotone (T.mix P (A := A) g) := by
  intro x y h
  rw [T.mix_eq, T.mix_eq]
  exact T.push_mono _ h

theorem mix_cancel (P : Slots) (g : P.GLQ) (x : T.X (copies P A)) :
    T.mix P g.symm (T.mix P g x) = x := by
  rw [T.mix_eq, T.mix_eq, ← T.push_comp, funext (mixMat_inv K P A g)]
  refine Eq.trans (b := _) ?_ (T.push_id x)
  congr 1
  funext i
  ext
  simp [Matrix.one_apply]


theorem mix_o (P : Slots) (g : P.GLQ) :
    T.mix P g (T.X (copies P A)).o = (T.X (copies P A)).o := by
  have h (f : P.GLQ) : T.mix P f (T.X (copies P A)).o ≤ (T.X (copies P A)).o := by
    rw [T.mix_eq]
    refine T.push_o fun ε hε => ?_
    filter_upwards [eventually_all.mpr (fun a =>
      eventually_all.mpr (fun b => S.rat (entry P f a b) _ hε))] with i hi
    rintro ⟨a, x⟩ ⟨b, y⟩
    by_cases h : x = y
    · simpa [mixMat, RowsMat.prod, glBlock, h] using hi a b
    · simp [mixMat, RowsMat.prod, h]
  exact le_antisymm (h g) ((T.mix_cancel P g.symm _).ge.trans (T.mix_mono P g (h _)))

theorem stk_o (P : Slots) :
    T.stk P (fun _ => (T.X A).o) = (T.X (copies P A)).o := by
  rw [← T.deck_wire, ← T.deck_wire,
    ← T.deck_stack P (fun _ _ => Gen.wire K _ 0) (fun _ => .wire)]
  refine T.deck_iso (.stack (fun _ => .wire)) (.of_forall fun i => ?_)
  refine ⟨⟨fun ⟨a, x⟩ => (a, x), fun (a, x) => ⟨a, x⟩, fun _ => rfl, fun _ => rfl⟩,
    ?_, fun _ => rfl, ?_⟩

  · rintro p ⟨a, x⟩ ⟨b, y⟩
    change (p ∈ Gen.tags ∅ (fun _ : P => Gen.wire K (A i) 0) → ∃ e : b = a, _) ↔
      (p = 0 → (a, x) = (b, y))
    rw [Gen.tags_eq (fun _ => Gen.in_wire (Finset.mem_insert_self ..))]
    simp only [Finset.coe_empty, Set.mem_insert_iff, Set.notMem_empty, or_false, Prod.mk.injEq]
    refine imp_congr_right fun hp => ⟨?_, ?_⟩
    · rintro ⟨rfl, h⟩
      exact ⟨rfl, h hp⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨rfl, fun _ => rfl⟩
  · rintro ⟨a, x⟩ ⟨b, y⟩
    simp [stackGen, Gen.wire, Matrix.one_apply]
    rw [← ite_and]


variable {B : Rows I}

theorem slot_prod (P : Slots) (j : P) (x : T.X A) (y : T.X B) :
    T.perm (.assoc _ _ _) (T.prod (T.push (slotMat K P A j) x) y) =
      T.push (slotMat K P (A.prod B) j) (T.prod x y) := by
  rw [T.push_prod]
  refine (T.perm_push (.refl _) _ _ (slotMat K P (A.prod B) j) ?_ _).trans ?_
  · rintro i ⟨⟨k, a⟩, b⟩ ⟨a', b'⟩
    simp [RowsMat.prod, slotMat, sendMat, Rows.Gate.refl, Rows.Gate.assoc, Matrix.one_apply]
    split_ifs <;> simp_all
  · rw [T.perm_refl]

theorem stk_prod (P : Slots) (x : P → T.X A) (y : T.X B) :
    T.perm (.assoc _ _ _) (T.prod (T.stk P x) y) =
      T.stk P (fun j => T.prod (x j) y) := by
  let f : T.X (copies P A) → T.X (copies P (A.prod B)) :=
    fun z => T.perm (.assoc _ _ _) (T.prod z y)
  have h (a b) : f (a ⊔ b) = f a ⊔ f b := by simp only [f, T.sup_prod, T.perm_sup]
  rw [T.stk_eq, T.stk_eq]
  change f _ = _
  rw [Finset.apply_sup'_eq_sup'_comp _ _ h]
  simp only [f, Function.comp_def, T.slot_prod]


theorem mix_prod (P : Slots) (g : P.GLQ) (x : T.X (copies P A)) (y : T.X B) :
    T.perm (.assoc _ _ _) (T.prod (T.mix P g x) y) =
      T.mix P g (T.perm (.assoc _ _ _) (T.prod x y)) := by
  rw [T.mix_eq, T.mix_eq, T.push_prod]
  apply T.perm_push
  rintro i ⟨⟨j, a⟩, b⟩ ⟨⟨k, a'⟩, b'⟩
  simp [mixMat, RowsMat.prod, Matrix.one_apply, Rows.Gate.assoc]
  split_ifs <;> simp_all


end Table

namespace Printer.Before

theorem mix (g : P.GLQ) {x y : Slip K (copies P A)} (h : Before S x y) :
    Before S (A := copies P A)
      (fun i => mixGen P g (x i)) (fun i => mixGen P g (y i)) := by
  rw [mixGen_eq K P A, mixGen_eq K P A]
  exact h.left _

theorem stack {x y : P → Slip K A} (h : ∀ j, Before S (x j) (y j)) :
    Before S (A := copies P A)
      (fun i => stackGen P (fun j => x j i)) (fun i => stackGen P (fun j => y j i)) := by
  rw [stackGen_eq K P A, stackGen_eq K P A]
  have hy (j : P) := (h j).near_in.left (slotMat K P A j)
  exact .concat (.concat hy .empty) (fun j =>
    ((h j).left _).trans (.branch hy .empty j)) .empty

end Printer.Before
end OAI.NumberTheory.BSD.RADCOM.Print
