module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Wire.Partition
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Wire.Switch
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Wire.Triangle

/-!
# Splitting powers of the triangle
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open OAI.NumberTheory.Langlands.Tensor
open scoped Classical

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Wire

open Real

namespace Split

variable {K α : Type} [Field K]

def label (w : α → Hop) (i : α) : Bool := (w i).isSome

def single (i : α) (j : α) : Bool := if j=i then true else false

lemma single_inj : Function.Injective (single (α := α)) := by
  intro i j e
  simpa [single, eq_comm] using congrFun e i

def move (s : Bool × α) (j : α) : Hop := if j=s.2 then some s.1 else none

lemma single_range (w : α → Hop) :
    label w ∈ Set.range single ↔ w ∈ Set.range move := by
  constructor
  · rintro ⟨i,e⟩
    have : (w i).isSome := by simpa [single,label] using congrFun e.symm i
    obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp this
    refine ⟨(b,i), ?_⟩
    funext j
    by_cases h : j=i
    · simp [move,h,hb]
    · have : w j = none := by simpa [single,h,label] using congrFun e.symm j
      simp [move,h,this]
  · rintro ⟨s,rfl⟩
    refine ⟨s.2, ?_⟩
    funext j
    by_cases h : j=s.2 <;> simp [move,single,label,h]

variable (J a : ℝ)

lemma hop_score (i : Hop) :
    (hop J a).score i = if i.isSome then -a*J else 0 := by
  rcases i with _|(_|_) <;> simp [hop, triangle, hub, edge, bath]

lemma hop_eq (x : ℂ) (i j) :
    (hop J a).fmt.eqAt x i j ↔
      (x = J → (i=none ↔ j=none)) ∧
      ∀ b, x = dest b → (i=some b ↔ j=some b) := by
  simp [hop, Hop, Option.forall, triangle, hub, bath, edge, dest]

variable (α) [Fintype α]

def batch := Tape.pi (fun _ : α => hop J a)

lemma sites_batch : (batch α J a).fmt.On (sites J) := by
  intro x hx i j k
  simp only [mem_sites, not_or] at hx
  simp [hop_eq,hx,dest]

variable {α}

lemma move_eq (x : ℂ) (s t : Bool × α) :
    (batch α J a).fmt.eqAt x (move s) (move t) ↔
    (Tape.switch α (J:ℂ) dest).fmt.eqAt x s t := by
  have aux (b : Bool) :
      (∀ k, move s k = some b ↔ move t k = some b) ↔
        s.1=t.1 ∧ (s.1=b → s.2=t.2) := by
    rcases s with ⟨_|_,i⟩ <;> rcases t with ⟨_|_,j⟩ <;> cases b <;>
      simp [move, ite_eq_iff]
  have aux₀ : (∀ k, move s k = none ↔ move t k = none) ↔ s.2=t.2 := by simp [move, not_iff_not]
  simp only [batch, Tape.pi_fmt, Format.pi_eqAt, hop_eq, Tape.switch_eqAt]
  rw [forall_and]
  simp_rw [← aux, ← aux₀]
  exact and_congr forall_comm (forall_comm.trans (forall_congr' fun _ => forall_comm))

lemma joined (p : Fare K) (α : Type) [Fintype α] [Nonempty α] :
    p.piece (batch α J a) {w | label w ∈ Set.range single} =
      ↑(p.cost (.switch α (J:ℂ) dest) + -a*J) := by
  rw [← p.cost_bump]
  refine p.cost_piece _ _ _ move single_range (move_eq J a) (fun s => ?_)
  simp [batch,hop_score,move]

def unit (b : Bool) := if b then log 2 + -a*J else 0

lemma hop_piece (p : Fare K) (b : Bool) :
    p.piece (hop J a) {i | i.isSome=b} = ↑(unit J a b) := by
  cases b
  · have e : unit J a false = p.cost (.thread 0 0 Unit) := by simp [unit,p.cost_thread]
    rw [e]
    refine p.cost_piece _ _ _ (fun _ => none) ?_ ?_ ?_
    · rintro (_|_) <;> simp
    · rintro x ⟨⟩ ⟨⟩; simp
    · simp [Tape.thread,hop_score]
  · have e : unit J a true = p.cost ((Tape.thread 0 Complex.I Bool).bump (-a*J)) := by
      simp [unit,p.cost_bump,p.cost_thread,Nat.card_eq_fintype_card]
    rw [e]
    refine p.cost_piece _ _ _ some ?_ ?_ ?_
    · rintro (_|_) <;> simp
    · rintro x (_|_) (_|_) <;> simp [hop_eq,dest,Tape.thread]
    · simp [Tape.thread,hop_score]


lemma batch_piece (p : Fare K) (b : α → Bool) :
    mass (J+1) (p.piece (batch α J a) {w | label w=b}) =
      ∏ i, exp (unit J a (b i) / (J+1)) := by
  let s i := {k : Hop | k.isSome = b i}
  have e : {w | label w=b} = {w | ∀ i, w i ∈ s i} :=
    Set.ext fun _ => funext_iff
  rw [batch, e, p.piece_pi]
  unfold s
  simp_rw [hop_piece, ← WithBot.coe_sum, mass_real, Finset.sum_div, exp_sum]

lemma single_piece (p : Fare K) (i : α) :
    mass (J+1) (p.piece (batch α J a) {w | label w=single i}) =
      exp ((log 2 + -a*J) / (J+1)) := by
  rw [batch_piece, Finset.prod_eq_single i]
  · simp [unit,single]
  · intro j _ h; simp [unit,single,h]
  · simp

end Split

namespace Fare

open Split

variable {K : Type} [Field K] (p : Fare K)

lemma split_bound (α : Type) [Fintype α] [Nonempty α]
    (a : ℝ) {J : ℝ} (hJ : 0 ≤ J) :
    exp ((Nat.card α * p.cost (hop J a)) / (J+1)) +
      Nat.card α * exp ((log 2 + -a*J) / (J+1)) ≤
    exp ((p.ask α J + J*logN α + -a*J) / (J+1)) +
      (1 + exp ((log 2 + -a*J) / (J+1))) ^ Nat.card α := by
  have h := p.part_join (batch α J a) label single_inj hJ (sites_batch ..)
  simp_rw [joined, mass_real, single_piece, batch_piece] at h

  rw [← Fintype.prod_sum (fun _ : α => fun b => exp (unit J a b / (J+1)))] at h
  rw [ask, sub_add_cancel]
  simpa [Nat.card_eq_fintype_card,batch,p.cost_pi,unit,add_comm] using h

end Fare
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Wire
