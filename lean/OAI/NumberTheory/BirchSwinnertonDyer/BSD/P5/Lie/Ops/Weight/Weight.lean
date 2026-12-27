module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops.WeightDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops.WeightFrame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic

/-!
# Weight estimates for approximation operators
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {p : Nat.Primes} {O : Ops p}
variable {I : Type*} {a b c : I → Type} [∀ i, Finite (a i)] [∀ i, Finite (b i)]
  {u v w z : I → ℝ} {X Y : ∀ i, Matrix (a i) (b i) O.R}

namespace Weight

theorem reindex (h : O.Weight u w X) {J : Type*} (r : J → I) :
    O.Weight (fun j => u (r j)) (fun j => w (r j)) (fun j => X (r j)) := by
  obtain ⟨P, hp⟩ := h
  exact ⟨P, fun j => hp (r j)⟩

theorem congr (h : O.Weight u w X) (h' : ∀ i, X i = Y i) : O.Weight u w Y :=
  funext h' ▸ h

variable [O.Laws] [O.Complete]

theorem mono (h : O.Weight u w X) (hu : Poly v u) :
    O.Weight v w X :=
  of_arrow (h.arrow.mono hu)

theorem of_le (h : O.Weight u w X) (hw : ∀ i, w i ≤ z i) :
    O.Weight u z X :=
  of_arrow (h.arrow.of_le hw)

theorem of_le_add (h : O.Weight u w X) (hv : Poly u v) (hw : ∀ i, w i ≤ z i + v i) :
    O.Weight u z X :=
  of_arrow (h.arrow.of_le_add hv hw)

theorem zero : O.Weight u w (fun i => (0 : Matrix (a i) (b i) O.R)) :=
  of_arrow .zero

theorem neg (h : O.Weight u w X) : O.Weight u w (fun i => -X i) :=
  of_arrow h.arrow.neg

theorem add (h : O.Weight u w X) (h' : O.Weight u w Y) :
    O.Weight u w (fun i => X i + Y i) :=
  of_arrow (h.arrow.add h'.arrow)

theorem sub (h : O.Weight u w X) (h' : O.Weight u w Y) :
    O.Weight u w (fun i => X i - Y i) :=
  of_arrow (h.arrow.sub h'.arrow)

theorem mul [∀ i, Fintype (c i)]
    {X : ∀ i, Matrix (a i) (c i) O.R} {Y : ∀ i, Matrix (c i) (b i) O.R}
    (h : O.Weight u w X) (h' : O.Weight u z Y) :
    O.Weight u (fun i => w i + z i) (fun i => X i * Y i) := by
  apply of_arrow
  simp only [arrow_mul]
  exact (h'.arrow.comp h.arrow).of_le fun i => (add_comm ..).le

theorem smul (h : O.Weight u w X) {r : I → ℝ} (hr : ∀ i, |r i| ≤ Real.exp (v i)) :
    O.Weight u (fun i => v i + w i) (fun i => r i • X i) :=
  of_arrow (h.arrow.smul (a := r) hr)

theorem smul_moderate (h : O.Weight u w X) {r : I → ℝ} (hr : Moderate u r) :
    O.Weight u w (fun i => r i • X i) :=
  of_arrow (h.arrow.smul_moderate (a := r) hr.abs)

theorem sum_finset {J : Type*} (s : Finset J)
    {X : ∀ i, J → Matrix (a i) (b i) O.R}
    (h : ∀ j ∈ s, O.Weight u w (fun i => X i j)) :
    O.Weight u w (fun i => ∑ j ∈ s, X i j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact add (h j (by simp)) (ih fun j' hj' => h j' (by simp [hj']))

theorem sum_fixed {J : Type*} [Fintype J]
    {X : ∀ i, J → Matrix (a i) (b i) O.R}
    (h : ∀ j, O.Weight u w (fun i => X i j)) :
    O.Weight u w (fun i => ∑ j, X i j) :=
  sum_finset _ (fun j _ => h j)

theorem of_surjective {J : Type*} {r : J → I} (hr : Function.Surjective r)
    (h : O.Weight (fun j => u (r j)) (fun j => w (r j)) (fun j => X (r j))) :
    O.Weight u w X :=
  of_arrow (.of_surjective hr h.arrow)

theorem cases (q : I → Prop)
    (ht : O.Weight (fun i : Subtype q => u i) (fun i => w i) (fun i => X i))
    (hf : O.Weight (fun i : { i // ¬q i } => u i) (fun i => w i) (fun i => X i)) :
    O.Weight u w X :=
  of_arrow (.cases q ht.arrow hf.arrow)

theorem ite (q : I → Prop) [DecidablePred q] (h : O.Weight u w X) (h' : O.Weight u w Y) :
    O.Weight u w (fun i => if q i then X i else Y i) :=
  of_arrow (.ite q h.arrow h'.arrow)

theorem of_seq (h : ∀ r : ℕ → I,
    O.Weight (fun j => u (r j)) (fun j => w (r j)) (fun j => X (r j))) :
    O.Weight u w X :=
  of_arrow (.of_seq fun r => (h r).arrow)

theorem tame (h : O.Weight u w X) (hw : Poly u w) : O.Tame u X :=
  h.of_le_add hw fun _ => (zero_add _).ge

theorem tmul [∀ i, Fintype (c i)]
    {X : ∀ i, Matrix (a i) (c i) O.R} {Y : ∀ i, Matrix (c i) (b i) O.R}
    (h : O.Tame u X) (h' : O.Weight u w Y) :
    O.Weight u w (fun i => X i * Y i) :=
  (h.mul h').of_le fun _ => (zero_add _).le

theorem mult [∀ i, Fintype (c i)]
    {X : ∀ i, Matrix (a i) (c i) O.R} {Y : ∀ i, Matrix (c i) (b i) O.R}
    (h : O.Weight u w X) (h' : O.Tame u Y) :
    O.Weight u w (fun i => X i * Y i) :=
  (h.mul h').of_le fun _ => (add_zero _).le

theorem of_cost_zero (h : ∀ i, O.cost (X i) (w i) = 0) : O.Weight u w X :=
  of_arrow (.of_ocost_zero h)

theorem wiring [∀ i, DecidableEq (b i)] (h : ∀ i, O.Wiring (X i)) : O.Tame u X :=
  of_cost_zero fun i => Laws.cost_wire (h i)

theorem one [∀ i, DecidableEq (a i)] :
    O.Tame u (fun i => (1 : Matrix (a i) (a i) O.R)) :=
  wiring fun _ j => .inr ⟨j, fun k => by simp only [Matrix.one_apply, eq_comm]⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops.Weight
