module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.Spray
public import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.Rate
import Mathlib.Tactic.Module

/-! # Flags as tariff machines -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open scoped ENNReal

open Pad Binomial MPoly MvPolynomial
namespace Desk

variable {D : Desk} {S : Type} [AddCommGroup S]
variable (F : Shape D.B S)

/-- One tariff move: payment and gain. Used on positive bands. -/
def Move (a : D.R) (c : D.U) (s : S) : Prop :=
  ∀ ⦃I : Band⦄, I.Pos → ∀ ⦃d t v⦄,
    v ∈ F.level I d t → a*v ∈ F.level I (c+d) (s+t)

/-- Additive subgroup of operators making one move. -/
def moves (c : D.U) (s : S) : AddSubgroup D.R where
  carrier := {a | Move F a c s}
  zero_mem' := by
    intro _ _ _ _ _ _
    rw [zero_mul]
    exact AddSubgroup.zero_mem _
  add_mem' := by
    intro _ _ h g _ hI _ _ _ hv
    rw [add_mul]
    exact AddSubgroup.add_mem _ (h hI hv) (g hI hv)
  neg_mem' := by
    intro _ h _ hI _ _ _ hv
    rw [neg_mul]
    exact AddSubgroup.neg_mem _ (h hI hv)

variable {F} {a b : D.R} {c d : D.U} {s t : S}

theorem Move.mul (h : Move F a c s) (g : Move F b d t) : Move F (a*b) (c+d) (s+t) := by
  intro I hi _ _ _ hv
  rw [mul_assoc,add_assoc,add_assoc]
  exact h hi (g hi hv)

theorem move_one (F : Shape D.B S) : Move F 1 0 0 := by
  intro _ _ _ _ _ hv; simpa using hv

variable [Module ℝ S] {i : ℕ} {f g : Film}

/-- The indicated polynomial has the given unit price and gain, at all scales. -/
structure Tariff (F : Shape D.B S) (i : ℕ) (f : Film) (c : D.U) (s : S) : Prop where
  int : Integral f
  move {r : ℝ} : 0 ≤ r → Move F (D.T i f r) (r • c) (r • s)

variable [Lattice S] [IsOrderedAddMonoid S] [PosSMulMono ℝ S]
variable (hf : F.Regular)
include hf

theorem Move.weaken (h : Move F a c s) (hc : c ≤ d) (hs : t ≤ s) :
    Move F a d t :=
  fun _ hi _ _ _ hv => hf.mono le_rfl (add_le_add hc le_rfl) (add_le_add hs le_rfl) (h hi hv)

theorem Ok.move (h : D.Ok a c) : Move F a c 0 := by
  intro I hi _ _ _ hv
  rw [zero_add]
  exact hf.static_mul_mem h.static h.mem (.inl hi) hv

theorem Twin.move (h : D.Twin a b) (g : Move F b c s) : Move F a c s := by
  obtain ⟨w,hw,rfl⟩ := h
  simpa using g.mul (hw.ok.move hf)

theorem move_closed (hc : 0 ≤ d) (hs : 0 ≤ t)
    (h : ∀ ε : ℝ, 0 < ε → Move F a (c+ε • d) (s-ε • t)) :
    Move F a c s := by
  intro _ hi _ _ _ hv
  apply hf.closed hc hs
  intro ε hε
  rw [add_right_comm, add_sub_right_comm]
  exact h ε hε hi hv

namespace Tariff

theorem weaken (h : Tariff F i f c s) (hc : c ≤ d) (hs : t ≤ s) :
    Tariff F i f d t :=
  ⟨h.int,fun hr => (h.move hr).weaken hf
    (smul_le_smul_of_nonneg_left hc hr) (smul_le_smul_of_nonneg_left hs hr)⟩

theorem mono (h : Tariff F i f c s) (hc : c ≤ d) : Tariff F i f d s :=
  h.weaken hf hc le_rfl

theorem mul (h : Tariff F i f c s) (k : Tariff F i g d t) :
    Tariff F i (f*g) (c+d) (s+t) := by
  refine ⟨h.int.mul k.int,fun hr => ?_⟩
  rw [smul_add,smul_add]
  exact (D.T_mul i h.int k.int hr).move hf ((h.move hr).mul (k.move hr))

theorem of_ok (hg : Integral f) (h : ∀ r : ℝ, 0 ≤ r → D.Ok (D.T i f r) (r • c)) :
    Tariff F i f c 0 := by
  refine ⟨hg, fun hr => ?_⟩
  rw [smul_zero]
  exact (h _ hr).move hf

theorem base (i : ℕ) (hg : Integral f) : Tariff F i f (D.bill i f) 0 :=
  of_ok hf hg fun _ => D.T_ok i hg

theorem id_move (h : Tariff F i 1 c s) {r : ℝ} (hr : 0 ≤ r) : Move F 1 (r • c) (r • s) :=
  (D.T_one i hr).symm.move hf (h.move hr)

theorem one (i : ℕ) : Tariff F i 1 0 0 :=
  ⟨integral_one,fun hr => by
    rw [smul_zero,smul_zero]
    exact (D.T_one i hr).move hf (move_one F)⟩

theorem marked (i x : ℕ) : Tariff F i (X x) (D.sh (i,x)) 0 :=
  of_ok hf (integral_X _) fun _ hr => (D.T_X i x hr).ok

theorem constant (i : ℕ) {v : K} (hv : IsIntegral ℤ v) (hne : v ≠ 0) :
    Tariff F i (C v) (poi i (D.pin (Pin.log v))) 0 :=
  of_ok hf (integral_C hv) fun _ hr => (D.T_constant i hv hne hr).ok

/-- Removing a paid polynomial factor. -/
theorem remove (hf' : Integral f) (hg : Integral g)
    (h : Tariff F i (f*g) c s) (hk : ∀ r : ℝ, 0 ≤ r → D.Paid (D.T i f r) (r • d)) :
    Tariff F i g (c-d) s := by
  refine ⟨hg, ?_⟩
  intro r hr
  obtain ⟨w,e,hw⟩ := (hk _ hr).undo
  have h₁ := (D.T_mul i hf' hg hr).symm.move hf (h.move hr)
  have h₂ := (hw.ok.move hf).mul h₁
  rw [← mul_assoc,e,one_mul,zero_add,← sub_eq_neg_add,← smul_sub r c d] at h₂
  exact h₂

theorem pow (h : Tariff F i f c s) (n : ℕ) :
    Tariff F i (f^n) ((n:ℝ) • c) ((n:ℝ) • s) := by
  refine ⟨h.int.pow _, ?_⟩
  intro r hr
  rw [smul_smul,smul_smul]
  exact (D.T_pow i h.int hr n).move hf (h.move (by positivity))

theorem add (h : Tariff F i f c s) (k : Tariff F i g c s) :
    Tariff F i (f+g) (c + drip f g • D.H i) s := by
  refine ⟨h.int.add k.int,?_⟩
  intro r hr
  let d := (D.dress i f ⊔ D.dress i g) - c
  apply move_closed hf (posPart_nonneg d) (posPart_nonneg s)
  intro ε hε
  apply D.spray i h.int k.int hr hε (moves F _ _)
  intro r₁ r₂ δ h₁ h₂ hδ he hδε w hw
  have h' := ((h.move h₁).mul (k.move h₂)).mul (hw.move hf)
  rw [add_zero, ← add_smul, ← add_smul r₁ r₂ c] at h'
  refine h'.weaken hf ?_ ?_
  · have hub : δ • d ≤ ε • d⁺ :=
      (smul_le_smul_of_nonneg_left (le_posPart _) hδ).trans
        (smul_le_smul_of_nonneg_right hδε (posPart_nonneg _))
    apply le_trans _ (add_le_add le_rfl hub)
    apply le_of_eq
    dsimp [d]
    rw [← he]
    module
  · have hub : δ • s ≤ ε • s⁺ :=
      (smul_le_smul_of_nonneg_left (le_posPart _) hδ).trans
        (smul_le_smul_of_nonneg_right hδε (posPart_nonneg _))
    rw [sub_le_iff_le_add,← he,add_smul (r₁+r₂) δ s]
    exact add_le_add le_rfl hub

end Tariff
end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Local
