module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.BoundedGerbeExponent.Press
public import OAI.AlgebraicGeometry.FunctionFieldBSD.BoundedGerbeExponent.Arithmetic

/-!
# Synthesis

Choosing the impossible scale after all detector and compression constants
yields a uniform bound for the generic order, hence arithmetic exclusion.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Synthesis

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open Surf BFlag

variable {k : Type} [Field k] [IsAlgClosed k] {d : ℕ}


open Panel Board Filter

private lemma sum_bd {x y n i : ℕ} (hn : 2 ≤ n) (hx : x ≤ n^i) (hy : y ≤ n^i) :
    x+y ≤ n^(i+1) := by
  rw [pow_succ]
  exact (Nat.add_le_add hx hy).trans (by rw [← mul_two]; gcongr)

private lemma room (d m w c : ℕ) : ∀ᶠ n in atTop,
    ∀ R, n^40 ≤ R → R ≤ n^41 → Room d m n w R (82 + 52*c) c := by
  let D := Fintype.card (Mark d)
  filter_upwards [eventually_ge_atTop 6, eventually_ge_atTop d, eventually_ge_atTop m,
    eventually_ge_atTop w, eventually_ge_atTop D] with n hn hd hm hw hD
  intro R lo hi
  have h : 2 ≤ n := by omega
  have h₁ : 1 ≤ n := by omega
  have hm42 : R*m ≤ n^42 := by rw [pow_succ]; gcongr
  refine ⟨⟨by omega,?_,?_⟩,?_,?_,?_⟩
  · exact (Nat.pow_le_pow_left hi 2).trans (by rw [← pow_mul]; gcongr; omega)
  · have hx : 6*n^2+n^3 ≤ n^4 := sum_bd h (by rw [pow_succ' n 2]; gcongr) le_rfl
    calc
      _ ≤ R*n*n^4*n*n^20 := by gcongr
      _ = R*n^26 := by ring
      _ ≤ R^2 := by rw [sq]; gcongr; exact le_trans (by gcongr; decide) lo
  · have hx := sum_bd h hm42 (hn.trans (Nat.le_self_pow (by decide) _))
    calc
      _ ≤ n*n^(42+1) := Nat.mul_le_mul hd hx
      _ ≤ _ := by rw [← pow_succ']; gcongr; decide
  · exact (sum_bd h (by rw [pow_succ]; gcongr) hm42).trans (by gcongr; decide)
  · have h₅₁ := sum_bd h (hm42.trans (by gcongr; decide)) (le_refl (n^50))
    have h₅₂ := sum_bd h h₅₁ (show n^30 ≤ _ by gcongr; decide)
    exact (Nat.pow_le_pow_left h₅₂ c).trans (by rw [← pow_mul]; gcongr; omega)

variable [ExpansionLaw] [PushLaw] [Coding.Theorem] [MasterGap]

theorem boundedExponent [Fact (ringChar k).Prime] {q : ℕ}
    (B : Board k d q) : BoundedExponent B := by
  intro c
  obtain ⟨A,T,b,w,hA,_,_,_,test,δ,hδ,h⟩ := MasterGap.gap B
  obtain ⟨n₀,good⟩ := eventually_atTop.1 (h.and (room d (q*A) w c))
  obtain ⟨n,hn,closed⟩ := scale test hδ (82 + 52*c) n₀
  obtain ⟨⟨R,lo,hi,U,o,wc,h⟩,r⟩ := good n hn
  have : NeZero R := ⟨U.pos.ne'⟩
  exact ⟨2^n, press h (r R lo hi) o (Nat.mul_pos B.Q.pos hA) closed⟩

instance exclusion [Fld.Generic] [Carrier.Compression] [GeometricDeformation] :
    SurfaceTate.Exclusion :=
  exclusion_of_boundedExponent boundedExponent

end OAI.AlgebraicGeometry.FunctionFieldBSD.Synthesis
