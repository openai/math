module
public import OAI.NumberTheory.HeckeWeil.Prism.Bell.Extra
public import OAI.NumberTheory.HeckeWeil.Prism.Stock

/-!
# Functoriality under replication

Independent repetitions of a packet can be expressed on the bell level:
pull to the new label type and multiply.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.HeckeWeil.Prism.Bell

open T
open scoped Classical

variable {K L M N : Type} [Field K] {T : Tariff K} {P : Price Site T}

/-- Algebra homomorphism precomposing with a map of rows. -/
def pullAlg (K : Type) [Field K] (f : M → L) : (L → K) →ₐ[K] (M → K) where
  toFun y := y ∘ f
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- Send a bell along the row pullback. -/
def pull (f : M → L) (x : Bell P (L → K)) : Bell P (M → K) :=
  x.send (pullAlg K f)

lemma bell_rows (F : Packet K L) (f : M → L) :
    bell P (F.rows f) = pull f (bell P F) :=
  (Bell.send_bell (pullAlg K f) F).symm

lemma pull_mono (f : M → L) : Monotone (pull (P := P) f) := Bell.send_mono _

lemma pull_pull (f : M → L) (g : N → M) (x : Bell P (L → K)) :
    pull g (pull f x) = pull (f ∘ g) x := by
  rw [pull, pull, Bell.send_comp, pull]
  rfl

variable [Quiet T] [SaleAPI]

lemma pull_mul (f : M → L) (x y : Bell P (L → K)) :
    pull f (x * y) = pull f x * pull f y := Bell.send_mul _ _ _

lemma pull_cash (f : M → L) (b : ℝ) :
    pull (P := P) f (Bell.cash b) = Bell.cash b := Bell.send_cash _ _

/-- External product, using Cartesian product of row sets. -/
def tensor (x : Bell P (L → K)) (y : Bell P (M → K)) : Bell P (L × M → K) :=
  pull Prod.fst x * pull Prod.snd y

lemma bell_tensor (F : Packet K L) (G : Packet K M) :
    bell P (F.tensor G) = tensor (bell P F) (bell P G) := by
  rw [tensor, ← bell_rows, ← bell_rows, ← Bell.bell_mul]
  rfl

lemma tensor_mul (x x' : Bell P (L → K)) (y y' : Bell P (M → K)) :
    tensor (x * x') (y * y') = tensor x y * tensor x' y' := by
  rw [tensor, pull_mul, pull_mul, mul_mul_mul_comm]; rfl

lemma tensor_cash (x : Bell P (L → K)) (y : Bell P (M → K)) (r : ℝ) :
    tensor (x * Bell.cash r) y = tensor x y * Bell.cash r := by
  rw [tensor, pull_mul, pull_cash, mul_right_comm]; rfl

variable (I : Type) [Fintype I]

/-- A product of copies on independent row coordinates. -/
def batch (x : Bell P (L → K)) : Bell P ((I → L) → K) :=
  ∏ i : I, pull (fun z => z i) x

lemma bell_stretch (F : Packet K L) :
    bell P (F.stretch I) = batch I (bell P F) := by
  simp_rw [batch, ← bell_rows, ← Bell.bell_prod]
  exact Bell.eq_congr id Function.surjective_id (fun _ _ _ => Iff.rfl) (fun _ => rfl)
    (fun x => funext fun z => (Finset.prod_apply z Finset.univ
      (fun i y => F.val (x i) (y i))).symm)

lemma batch_mono : Monotone (batch (P := P) (L := L) I) :=
  fun _ _ h => Finset.prod_le_prod fun _ _ => pull_mono _ h

lemma pull_prod (f : M → L) (x : I → Bell P (L → K)) :
    pull f (∏ i, x i) = ∏ i, pull f (x i) := by simp [pull, Bell.send_prod]

lemma pull_batch (x : Bell P (L → K)) (f : M → I → L) :
    pull f (batch I x) = ∏ i : I, pull (fun z => f z i) x := by
  rw [batch, pull_prod]
  simp only [pull_pull, Function.comp_def]

lemma batch_pull (x : Bell P (L → K)) (f : M → L) :
    batch I (pull f x) = pull (fun z => f ∘ z) (batch I x) := by
  rw [pull_batch, batch]
  exact Finset.prod_congr rfl fun _ _ => pull_pull _ _ _

lemma batch_tensor (x : Bell P (L → K)) (y : Bell P (M → K)) :
    batch I (tensor x y) = pull (Equiv.arrowProdEquivProdArrow I (fun _ => L) (fun _ => M))
      (tensor (batch I x) (batch I y)) := by
  rw [tensor, tensor, pull_mul, pull_pull, pull_pull, pull_batch, pull_batch,
    ← Finset.prod_mul_distrib, batch]
  refine Finset.prod_congr rfl fun _ _ => ?_
  rw [pull_mul, pull_pull, pull_pull]
  rfl

end OAI.NumberTheory.HeckeWeil.Prism.Bell
