module
public import OAI.NumberTheory.Langlands.EN.Thermo
public import OAI.NumberTheory.Langlands.EN.ReadLineParts
public import OAI.NumberTheory.Langlands.FPi
import OAI.NumberTheory.Langlands.EntropyTensorBasic
import OAI.NumberTheory.Langlands.CAT0Basic

/-!
# Thermals in product coordinates
-/

public section

namespace OAI.NumberTheory.Langlands.EN

open Lab

variable (G : Geo finiteKit) {A : Type} [AddCommGroup A] [Finite A]
variable (S T : AddSubgroup A) {a : ℝ}

lemma thermo_zero : thermo G S T 0 = 0 := by
  simp [thermo, interp_self]

lemma Piece.coset_eq (x y : A) :
    coset S x = coset S y ↔ x - y ∈ S :=
  QuotientAddGroup.eq_iff_sub_mem

lemma push_thermo {B : Type} [AddCommGroup B] [Finite B] (S' T' : AddSubgroup B)
    (e : Gate (.ofFinite A) (.ofFinite B))
    (hs : ∀ x y : A, x - y ∈ S ↔ (e x : B) - e y ∈ S')
    (ht : ∀ x y : A, x - y ∈ T ↔ (e x : B) - e y ∈ T')
    (ha : 0 ≤ a) :
    push e (thermo G S T a) = thermo G S' T' a := by
  have h : 0 ≤ 2 * a := by positivity
  rw [thermo, thermo, push_warm, push_interp, push_readLine G e _ (.coset S') _ h,
    push_readLine G e _ (.coset T') _ h]
  · exact fun x y => (Piece.coset_eq ..).trans ((ht x y).trans (Piece.coset_eq ..).symm)
  · exact fun x y => (Piece.coset_eq ..).trans ((hs x y).trans (Piece.coset_eq ..).symm)

variable {ι : Type*} [Fintype ι]

lemma thermo_tensPi {B : ι → Type} [∀ i, AddCommGroup (B i)] [∀ i, Finite (B i)]
    (p : Parts (.ofFinite A) (fun i => .ofFinite (B i)))
    (U V : ∀ i, AddSubgroup (B i))
    (hs : ∀ x y : A, x - y ∈ S ↔ ∀ i, (p.get i x : B i) - p.get i y ∈ U i)
    (ht : ∀ x y : A, x - y ∈ T ↔ ∀ i, (p.get i x : B i) - p.get i y ∈ V i)
    (ha : 0 ≤ a) :
    thermo G S T a = tensPi p (fun i => thermo G (U i) (V i) a) := by
  unfold thermo
  have h : 0 ≤ 2 * a := by positivity
  rw [readLine_parts_of_eq G (.coset S) p (fun i => .coset (U i)) _ h,
    readLine_parts_of_eq G (.coset T) p (fun i => .coset (V i)) _ h, interp_tensPi, warm_tensPi]
  · exact fun x y => (Piece.coset_eq ..).trans ((ht x y).trans <|
      forall_congr' fun i => (Piece.coset_eq ..).symm)
  · exact fun x y => (Piece.coset_eq ..).trans ((hs x y).trans <|
      forall_congr' fun i => (Piece.coset_eq ..).symm)

lemma thermo_pi {κ : Type} [Fintype κ] {B : κ → Type}
    [∀ i, AddCommGroup (B i)] [∀ i, Finite (B i)]
    (U V : ∀ i, AddSubgroup (B i)) (ha : 0 ≤ a) :
    thermo G (.pi Set.univ U) (.pi Set.univ V) a =
      tensPi (.fpi (fun i => .ofFinite (B i))) (fun i => thermo G (U i) (V i) a) :=
  thermo_tensPi G _ _ _ _ _
    (fun _ _ => (AddSubgroup.mem_pi _).trans ⟨fun h i => h i trivial, fun h i _ => h i⟩)
    (fun _ _ => (AddSubgroup.mem_pi _).trans ⟨fun h i => h i trivial, fun h i _ => h i⟩) ha

variable {L : ι → Lab finiteKit}
variable (p : Parts (.ofFinite A) L) (s t : Set ι) [DecidablePred (· ∈ s)] [DecidablePred (· ∈ t)]

lemma readLine_coset_parts
    (hs : ∀ x y : A, x - y ∈ S ↔ ∀ i ∈ s, p.get i x = p.get i y)
    (ha : 0 ≤ a) :
    readLine G (.coset S) a = tensPi p (fun i => anchor G _ (if i ∈ s then a else 0)) :=
  readLine_tensPi G _ p s (fun x y => (Piece.coset_eq ..).trans (hs x y)) ha

/-- Thermals in adapted coordinates; also valid without nesting. -/
lemma thermo_parts'
    (hs : ∀ x y : A, x - y ∈ S ↔ ∀ i ∈ s, p.get i x = p.get i y)
    (ht : ∀ x y : A, x - y ∈ T ↔ ∀ i ∈ t, p.get i x = p.get i y)
    (ha : 0 ≤ a) :
    thermo G S T a = tensPi p (fun i => anchor G _
      (a * ((if i ∈ s then (1 : ℝ) else 0) + (if i ∈ t then 1 else 0) - 1))) := by
  have h : 0 ≤ 2 * a := by positivity
  rw [thermo, readLine_coset_parts G _ p s hs h, readLine_coset_parts G _ p t ht h,
    interp_tensPi, warm_tensPi]
  refine congrArg _ (funext fun i => ?_)
  rw [interp_anchor _ _ _ _ (by norm_num) (by norm_num), warm_anchor]
  refine congrArg _ ?_
  split_ifs <;> ring

/-- Hot/cold formula in adapted coordinates. -/
lemma thermo_parts
    (hs : ∀ x y : A, x - y ∈ S ↔ ∀ i ∈ s, p.get i x = p.get i y)
    (ht : ∀ x y : A, x - y ∈ T ↔ ∀ i ∈ t, p.get i x = p.get i y)
    (h : t ⊆ s) (ha : 0 ≤ a) :
    thermo G S T a = tensPi p (fun i => anchor G _
      (if i ∈ t then a else if i ∈ s then 0 else -a)) := by
  rw [thermo_parts' G S T p s t hs ht ha]
  refine congrArg _ (funext fun i => congrArg (anchor G (L i)) ?_)
  by_cases hi : i ∈ t
  · simp [hi, h hi]
  · by_cases hj : i ∈ s <;> simp [hi, hj]

end OAI.NumberTheory.Langlands.EN
