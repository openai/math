module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Sameness.Packet
import OAI.LinearAlgebra.Langlands.PermCycles.Trace
import OAI.NumberTheory.Langlands.PiBoxBasic
import OAI.NumberTheory.Langlands.FRep.Continuous
import OAI.NumberTheory.Langlands.FRep.UnitaryCriterion
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Cyclic tensor packet

For kernel conjugation θ and a packet for θ^n, cyclically tensor to get
a packet for θ. The trace formula can then transport transfer of packets
along powering.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Sameness

open LinearAlgebra.Langlands

open PiTensorProduct

local notation "End" => Module.End ℂ
local notation "tr" => LinearMap.trace ℂ _

section
variable {V I : Type} [AddCommGroup V] [Module ℂ V]

private lemma pass (s : Equiv.Perm I) (x : I → End V) :
    map x ∘ₗ (reindex ℂ (fun _ => V) s).toLinearMap =
      (reindex ℂ (fun _ => V) s).toLinearMap ∘ₗ map (fun i => x (s i)) := by
  ext v
  simp

variable [FiniteDimensional ℂ V]

private lemma trace_map [Fintype I] (t : I → End V) :
    tr (map t) = ∏ i, tr (t i) := by
  have cycles : PermCycles (1 : Equiv.Perm I) (fun _ : I => 1) id :=
    ⟨fun _ => Nat.zero_lt_one, by simp,
      by
        constructor
        · rintro ⟨i, k⟩ ⟨j, l⟩ h
          have : i = j := by simpa using h
          subst j
          rw [Subsingleton.elim k l]
        · intro i; exact ⟨⟨i, 0⟩, by simp⟩⟩
  have h := cycles.trace t (fun i n => t i ^ n) (fun _ => pow_zero _) (by simp [pow_succ'])
  rw [show (1 : Equiv.Perm I) = Equiv.refl I from rfl, reindex_refl] at h
  simpa using h

end

section
variable {m : ℕ}
local notation "I" => Fin (m+1)
local notation "s" => finRotate (m+1)

private lemma partWay (k : ℕ) (hk : k < m+1) :
    (s^k) 0 = ⟨k, hk⟩ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega)]
    exact finRotate_of_lt (by omega)

private lemma whole : (s^(m+1)) 0 = 0 := by
  rw [pow_succ', Equiv.Perm.mul_apply, partWay m (by omega)]
  exact finRotate_last

private lemma cycle : PermCycles s (fun _ : Unit => m+1) (fun _ => 0) := by
  refine ⟨fun _ => Nat.succ_pos _, fun _ => whole, ?_, ?_⟩
  · rintro ⟨⟨⟩, k⟩ ⟨⟨⟩, j⟩ h
    dsimp only at h
    rw [partWay _ k.isLt, partWay _ j.isLt] at h
    rw [show k = j from h]
  · exact fun k => ⟨⟨(), k⟩, partWay _ k.isLt⟩

variable {V : Type} [AddCommGroup V] [Module ℂ V]

private def walk (t : I → End V) : ℕ → End V
  | 0 => 1
  | n+1 => t ((s^n) 0) * walk t n

private lemma trace_walk [FiniteDimensional ℂ V] (t : I → End V) :
    tr ((reindex ℂ (fun _ => V) s).toLinearMap ∘ₗ map t) = tr (walk t (m+1)) := by
  simpa using cycle.trace t (fun _ => walk t) (fun _ => rfl) (fun _ _ => rfl)

private lemma twisted_walk {H : Type} [Group H] (θ : H → H)
    (ρ : I → H →* End V) (t : I → End V)
    (h : ∀ i x, t i * ρ i x = ρ (s i) (θ x) * t i) (x : H) (n : ℕ) :
    walk (fun i => ρ (s i) x * t i) n =
      ρ ((s^n) 0) (Frame.spin θ x n) * walk t n := by
  induction n with
  | zero => simp [walk, Frame.spin]
  | succ n ih =>
    rw [walk, ih, walk, pow_succ', Equiv.Perm.mul_apply, Frame.spin, map_mul]
    rw [mul_assoc, ← mul_assoc (t _), h]
    simp [mul_assoc]

private lemma walk_last (t : I → End V) (h : ∀ i, i ≠ Fin.last m → t i = 1) :
    walk t (m+1) = t (Fin.last m) := by
  have w k (hk : k ≤ m) : walk t k = 1 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [walk, ih (by omega), mul_one, partWay k (by omega)]
      exact h _ (Fin.ne_of_val_ne (by simpa using (Nat.lt_of_succ_le hk).ne))
  rw [walk, w m le_rfl, mul_one, partWay m (by omega)]
  rfl

end

/-- Tensoring the packet cyclically. -/
lemma Packet.cycle {Γ : Type} [Group Γ] [TopologicalSpace Γ] [T2Space Γ] {G : Roof Γ}
    {χ t : G.ker → ℂ} (g : G) (n : ℕ) (hn : 0 < n) (q : Packet (ad (g^n)) χ t) :
    Packet (ad g)
      (fun h => ∏ i : Fin n, χ (ad ((g^i.val)⁻¹) h))
      (fun h => t (Frame.spin (ad g) h n)) := by
  obtain _|m := n
  · omega
  obtain ⟨X, u, hx, hu, rfl, rfl⟩ := q
  let s := finRotate (m+1)
  let a (i : Fin (m+1)) := ad ((g^i.val)⁻¹)
  let D : G.ker →* (Fin (m+1) → G.ker) := MonoidHom.pi (fun i => (a i).toMonoidHom)
  let Y := (X.boxPower (m+1)).comp D
  have hy : Y.UNITARY := by
    apply FRep.IsContinuous.unitary
    exact (FRep.isContinuous_piBox (fun _ => hx.isContinuous)).comp D
      (continuous_pi (fun i => (a i).continuous))
  let ρ (i) := X.ρ.comp (a i).toMonoidHom
  have start h : ρ 0 h = X.ρ h := by
    change X.ρ (ad _ h) = _
    simp [ad_one]
  let arrow (i : Fin (m+1)) := if i = Fin.last m then u else LinearEquiv.refl ℂ X
  let e i := (arrow i).toLinearMap
  have last : e (Fin.last m) = u.toLinearMap := by simp [e, arrow]
  have mid i (hi : i ≠ Fin.last m) : e i = 1 := by
    unfold e arrow
    rw [ite_eq_right hi]
    rfl
  have slide i h : e i * ρ i h = ρ (s i) (ad g h) * e i := by
    by_cases hi : i = Fin.last m
    · subst i
      rw [last, show s _ = _ from finRotate_last, start]
      change _ * X.ρ (ad ((g^m)⁻¹) h) = _
      apply LinearMap.ext; intro v
      rw [Module.End.mul_apply, hu, ← ad_mul, pow_succ', mul_inv_cancel_right]
      rfl
    · rw [mid i hi, one_mul, mul_one]
      change X.ρ (ad _ h) = X.ρ (ad ((g^(s i).val)⁻¹) (ad g h))
      rw [← ad_mul, show (s i).val = i.val+1 from coe_finRotate_of_ne_last hi,
        pow_succ', mul_inv_rev, inv_mul_cancel_right]
  let R := reindex ℂ (fun _ => X.V) s
  refine ⟨Y, (PiTensorProduct.congr arrow).trans R, hy, ?_, ?_, ?_⟩
  · intro h
    have eq : (R.toLinearMap ∘ₗ map e) ∘ₗ map (fun i => ρ i h) =
        map (fun i => ρ i (ad g h)) ∘ₗ (R.toLinearMap ∘ₗ map e) := by
      rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc (map e), pass,
        LinearMap.comp_assoc, ← map_comp, ← map_comp]
      congr 2
      exact funext (fun i => slide i h)
    exact DFunLike.congr_fun eq
  · exact funext fun h => (trace_map (fun i => ρ i h)).symm
  · funext h
    symm
    change tr (map (fun i => ρ i h) ∘ₗ R.toLinearMap ∘ₗ map e) = _
    rw [← LinearMap.comp_assoc, pass, LinearMap.comp_assoc, ← map_comp, trace_walk]
    change tr (walk (fun i => ρ (s i) h * e i) (m+1)) = _
    rw [twisted_walk _ ρ e slide, whole, walk_last e mid, last, start]
    rfl

end OAI.NumberTheory.Langlands.BlochKato.GCC.Sameness
