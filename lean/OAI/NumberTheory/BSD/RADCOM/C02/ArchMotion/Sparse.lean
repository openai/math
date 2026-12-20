module

public import OAI.NumberTheory.RankCircuits.PriceGeometry.Splice
import all OAI.NumberTheory.RankCircuits.PriceGeometry.Splice
import all OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Exterior
import all OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Cut

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.TPM.Motion

open Real OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.RankCircuits Geo Knot
open scoped Classical

variable {S : Type} {v : AbsoluteValue ℂ ℝ} {na : Bool} {k : ℝ}
    (p : QPrice S v na k) {τ d : ℝ} {site : Knot → S}
    {X Y : Type}

/-- Integral sparsity of four-terminal tensors. -/
public structure Sparse (V : Quad X Y → ℂ) : Prop where
  sign : ∀ z, V z = 0 ∨ V z = 1 ∨ V z = -1
  unique (x : X × X) (r t u : Y) : V (x,r,t) ≠ 0 → V (x,r,u) ≠ 0 → t = u

private lemma sparseZero : Sparse (0 : Quad X Y → ℂ) :=
  ⟨fun _ => Or.inl rfl, fun _ _ _ _ h => (h rfl).elim⟩

private lemma sparseWire : Sparse (tmul (wire X ℂ) (wire Unit ℂ)) := by
  refine ⟨?_, fun _ _ _ _ _ _ => Subsingleton.elim ..⟩
  rintro ⟨⟨i,j⟩,⟨⟩,⟨⟩⟩
  by_cases h : i = j <;> simp [wire,h]


variable [Fintype X] [Nonempty X]

omit [Nonempty X] in
public lemma Sparse.normSum [Fintype Y] {V : Quad X Y → ℂ} (h : Sparse V) :
    ∑ z, ‖V z‖ ≤ (Nat.card X : ℝ)^2 * (Nat.card Y : ℝ) := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type (α₁ := Y)]
  rw [show (Nat.card X : ℝ)^2 * (Nat.card Y : ℝ) =
    ∑ _ : X × X, ∑ _ : Y, (1:ℝ) by simp [Nat.card_eq_fintype_card, sq]]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun r _ => ?_
  by_cases he : ∃ t, V (x,r,t) ≠ 0
  · obtain ⟨t,ht⟩ := he
    rw [Finset.sum_eq_single_of_mem t (Finset.mem_univ _)]
    · rcases h.sign (x,r,t) with h' | h' | h' <;> simp [h']
    · exact fun u _ hne => norm_eq_zero.mpr (by
        by_contra h'
        exact hne (h.unique x r u t h' ht))
  push Not at he
  simp [he]

/-- Exact wire distances along the three-point segment. -/
@[expose] public def ExactSegment (site : Knot → S) (τ d : ℝ) : Prop :=
  ∀ i j, p.dist (site i) (site j) = |coord τ i - coord τ j| * d

omit [Nonempty X] in
private lemma routesCharge (hτ : τ ∈ Set.Icc 0 1) (hex : ExactSegment p site τ d)
    [Fintype Y] {s u : ℝ} {q q' : Knot}
    (hq : (q = L ∧ q' = R ∧ (u - vol Y)*d ≤ s) ∨
          (q = R ∧ q' = L ∧ (u - vol Y)*d ≤ -s))
    {V : Quad X Y → ℂ}
    (hv : ∀ x y, p.val ((Layout.wire x y X).prod (Layout.wire (site R) (site L) Y)) V ≤
      ↑(charge p.dist x y (site q') (site q) x y (vol X) (vol Y) u)) :
    Routes p V site τ s 0 q := by
  intro i j hj
  refine (hv _ _).trans (WithBot.coe_le_coe.mpr ?_)
  have rl : p.dist (site R) (site L) = d := by rw [hex]; simp [coord]
  rw [rl, add_zero, charge, hex, hex, hex, hex, hex]
  simp only [sub_self, abs_zero, zero_mul, add_zero, mul_zero, zero_add]
  exact ideal hτ hq i j hj

open OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint


section cuts

variable {Q b : ℕ} (v : AbsoluteValue ℂ ℝ) (e : X ≃ Fin Q)

private def plus : Cut v X (Level Q (b+1)) (Level Q (b+2)) :=
  ⟨fun i r k => create ℂ (e i) k r,
    fun j t k => contract ℂ (e j) t k,
    fun _ _ _ => v_create .., fun _ _ _ => v_contract ..⟩

private def minus : Cut v X (Level Q (b+1)) (Level Q b) :=
  ⟨fun i t k => create ℂ (e i) t k,
    fun j r k => contract ℂ (e j) k r,
    fun _ _ _ => v_create .., fun _ _ _ => v_contract ..⟩

omit [Fintype X] [Nonempty X]

private lemma plus_entry (i j : X) (r t : Level Q (b+1)) :
    (plus v e).eval ((i,j),r,t) =
      (contract (b:=b+1) ℂ (e j) * create (b:=b+1) ℂ (e i)) t r := by
  rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

private lemma minus_entry (i j : X) (r t : Level Q (b+1)) :
    ((minus v e).eval ∘ flipY) ((i,j),r,t) =
      (create (b:=b) ℂ (e i) * contract (b:=b) ℂ (e j)) t r := rfl

private lemma cut_sum :
    (plus (b:=b) v e).eval + (minus v e).eval ∘ flipY = tmul (wire X ℂ) (wire _ ℂ) := by
  funext ⟨⟨i,j⟩,r,t⟩
  rw [Pi.add_apply, plus_entry, minus_entry, ← Matrix.add_apply, anticommutator]
  by_cases h : i = j
  · simp [h, Matrix.one_apply, wire, eq_comm]
  · simp [h, wire]

private lemma sparse_plus : Sparse ((plus (b:=b) v e).eval) := by
  constructor
  · rintro ⟨⟨i,j⟩,r,t⟩
    rw [plus_entry, contract_create_entry]
    split
    · right; rw [← sq_eq_one_iff, mul_pow]; simp [sq]
    · exact Or.inl rfl
  · rintro ⟨i,j⟩ r t u
    simp only [plus_entry, contract_create_entry]
    intro ht hu
    split at ht
    · rename_i h
      split at hu
      · rename_i h'
        exact Subtype.ext (h.2.2.trans h'.2.2.symm)
      · contradiction
    · contradiction

private lemma sparse_minus : Sparse ((minus (b:=b) v e).eval ∘ flipY) := by
  constructor
  · rintro ⟨⟨i,j⟩,r,t⟩
    rw [minus_entry, create_contract_entry]
    split
    · right; rw [← sq_eq_one_iff, mul_pow]; simp [sq]
    · exact Or.inl rfl
  · rintro ⟨i,j⟩ r t u
    simp only [minus_entry, create_contract_entry]
    intro ht hu
    split at ht
    · rename_i h
      split at hu
      · rename_i h'
        exact Subtype.ext (h.2.2.trans h'.2.2.symm)
      · contradiction
    · contradiction

end cuts

private lemma levelVol (Q b : ℕ) [Nonempty (Level Q b)] :
    vol (Level Q b) ≤ Q := by
  have h : (Nat.card (Level Q b) : ℝ) ≤ 2 ^ Q := by
    rw [Nat.card_eq_fintype_card, card_level]
    exact_mod_cast Nat.choose_le_two_pow Q b
  apply (log_le_log (by exact_mod_cast Nat.card_pos) h).trans
  rw [log_pow]
  exact mul_le_of_le_one_right (by positivity) (by
    exact (log_le_sub_one_of_pos (by norm_num)).trans (by norm_num))

/-- Sparse four-terminal decomposition for exact wire distances. -/
public lemma sparse_splice (hτ : τ ∈ Set.Icc 0 1)
    (hex : ExactSegment p site τ d) (s : ℝ) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y) (V V' : Quad X Y → ℂ),
      V + V' = tmul (wire X ℂ) (wire Y ℂ) ∧ Sparse V ∧ Sparse V' ∧
      vol Y ≤ exp (vol X) ∧
      Routes p V site τ s 0 L ∧ Routes p V' site τ s 0 R := by
  have unit (q) (hq : q = L ∧ vol X * d ≤ s ∨ q = R ∧ vol X * d ≤ -s) :
      Routes p (tmul (wire X ℂ) (wire Unit ℂ)) site τ s 0 q := by
    have hn : Near p.dist site τ d 0 0 := fun i j => by rw [hex]; simp
    simpa using routes_id p hτ hq hn (vol_nonneg X) (by simp)
  have hu : vol Unit ≤ exp (vol X) := by
    rw [show vol Unit = 0 by simp [vol]]; positivity
  rcases le_or_gt (vol X * d) s with hl | hl
  · exact ⟨Unit, inferInstance, inferInstance, _, 0, add_zero _,
      sparseWire, sparseZero, hu, unit L (.inl ⟨rfl,hl⟩), routes_zero p _ _ _ _ _⟩
  rcases le_or_gt (vol X * d) (-s) with hr | hr
  · exact ⟨Unit, inferInstance, inferInstance, 0, _, zero_add _,
      sparseZero, sparseWire, hu, routes_zero p _ _ _ _ _, unit R (.inr ⟨rfl,hr⟩)⟩
  let Q := Nat.card X
  let e : X ≃ Fin Q := Finite.equivFin X
  obtain ⟨b,hb,hp,hm⟩ := exists_level Q Nat.card_pos
    (show |s| < d * log Q by rw [mul_comm]; exact max_lt hl hr)
  have : Nonempty (Level Q (b+1)) := nonempty_Level (by omega)
  have : Nonempty (Level Q (b+2)) := nonempty_Level hb
  have : Nonempty (Level Q b) := nonempty_Level (by omega)
  rw [mul_comm] at hp hm
  refine ⟨Level Q (b+1), inferInstance, inferInstance, _, _, cut_sum v e,
    sparse_plus v e, sparse_minus v e, ?_, ?_, ?_⟩
  · rw [show exp (vol X) = Q from exp_log (by exact_mod_cast Nat.card_pos)]
    exact levelVol ..
  · exact routesCharge p hτ hex (.inl ⟨rfl,rfl,hp⟩)
      (fun _ _ => estimate p (plus v e) ..)
  · exact routesCharge p hτ hex (.inr ⟨rfl,rfl,hm⟩)
      (fun _ _ => estimate_flip p (minus v e) ..)

end OAI.NumberTheory.BSD.RADCOM.TPM.Motion
