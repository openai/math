module

public import OAI.ArithmeticGeometry.Langlands.Lubin.Perfection
import OAI.ArithmeticGeometry.Langlands.PeriodInertia
import Mathlib.FieldTheory.Galois.Infinite

/-!
# Idempotents in the crystalline coefficient tensor

`gate p u` selects the component over the degree-f unramified subfield
corresponding to arithmetic degree `u : ZMod f`. Frobenius rotates gates.
-/

open OAI.NumberTheory.Langlands

@[expose] public section
set_option autoImplicit false

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Lubin

variable {p : ℕ} [Fact p.Prime]

local notation "k" => QpBar p
local notation "S" => Cris p

open Multiplicative AbsGal IntermediateField

def deg (f : ℕ) [NeZero f] (g : Gp p) : ZMod f :=
  ZHat.toZMod f (degree ℚ_[p] g).toAdd

variable {f : ℕ} [NeZero f]

theorem deg_mul (g h : Gp p) : deg f (g*h) = deg f g + deg f h := by
  rw [deg, map_mul, toAdd_mul, map_add]; rfl

theorem deg_inv (g : Gp p) : deg f g⁻¹ = -deg f g := by
  rw [deg, map_inv, toAdd_inv, map_neg]; rfl

private theorem surj (u : ZMod f) : ∃ g : Gp p, deg f g = u := by
  obtain ⟨t,ht⟩ := ZHat.toZMod_surjective f u
  obtain ⟨g,hg⟩ := degree_surjective ℚ_[p] (ofAdd t)
  exact ⟨g, by rw [deg, hg]; exact ht⟩


private theorem exists_separator (u v : ZMod f) (hne : u ≠ v) :
    ∃ (x : periodUnram p) (a b : k), a ≠ b ∧
      (∀ σ : Gp p, deg f σ = u → σ a = x) ∧ (∀ σ : Gp p, deg f σ = v → σ b = x) := by
  obtain ⟨g,hg⟩ := surj (p := p) u
  obtain ⟨h,hh⟩ := surj (p := p) v
  let H : Subgroup (Gp p) := {
    carrier := {σ | deg f σ = 0}
    one_mem' := by change deg f 1 = _; simp [deg]
    mul_mem' := fun ha hb => (deg_mul ..).trans ((congrArg₂ _ ha hb).trans (add_zero 0))
    inv_mem' := fun ha => (deg_inv _).trans ((congrArg _ ha).trans neg_zero)
  }
  have hc : Continuous (deg (p := p) f) :=
    (ZHat.continuous_toZMod f).comp (continuous_toAdd.comp (degree ℚ_[p]).continuous)
  have hfix : (fixedField H).fixingSubgroup = H :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H, isClosed_eq hc continuous_const⟩
  have hen : g * h⁻¹ ∉ (fixedField H).fixingSubgroup := by
    rw [hfix]
    change deg f _ ≠ 0
    rw [deg_mul, deg_inv, hg, hh, ← sub_eq_add_neg]
    exact sub_ne_zero.mpr hne
  rw [IntermediateField.mem_fixingSubgroup_iff] at hen
  push Not at hen
  obtain ⟨x,hx,hne⟩ := hen
  replace hx := (mem_fixedField_iff _ _).mp hx
  have hu : x ∈ periodUnram p := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup (periodUnram p),
      periodUnram.fixingSubgroup_eq, mem_fixedField_iff]
    intro s hs
    apply hx
    change deg f _ = _
    change degree ℚ_[p] s = 1 at hs
    rw [deg, hs, toAdd_one, map_zero]
  refine ⟨⟨x,hu⟩, g.symm x, h.symm x, fun e => hne ?_, fun σ hσ => hx (σ * g⁻¹) ?_,
    fun σ hσ => hx (σ * h⁻¹) ?_⟩
  · change g (h.symm x) = x
    rw [← e, g.apply_symm_apply]
  · change deg f _ = _
    rw [deg_mul, deg_inv, hg, hσ, add_neg_cancel]
  · change deg f _ = _
    rw [deg_mul, deg_inv, hh, hσ, add_neg_cancel]


variable [PeriodRings] [PeriodRingFacts]

private theorem exists_factor (u v : ZMod f) (hne : u ≠ v) :
    ∃ x : S, phi p x = act (aFrob ℚ_[p]) x ∧
      (∀ σ, deg f σ = u → eval σ x = 1) ∧ (∀ σ, deg f σ = v → eval σ x = 0) := by
  obtain ⟨x,a,b,hab,ha,hb⟩ := exists_separator (p := p) u v hne
  refine ⟨(ofCris p (BCris.unram p x) - algebraMap _ _ b) * algebraMap _ _ (a-b)⁻¹,
    ?_, fun σ h => ?_, fun σ h => ?_⟩
  · simp only [map_mul, map_sub, AlgEquiv.commutes, AlgHom.commutes, phi_ofCris, act_ofCris,
      BCris.phi_unram (periodUnram.isFrob_aFrob p)]
  · rw [map_mul, map_sub, eval_ofCris, BCris.map_unram, eval_algebraMap, eval_algebraMap,
      ← ha σ h, ← map_sub, ← map_sub, ← map_mul, ← map_mul,
      mul_inv_cancel₀ (sub_ne_zero.mpr hab), map_one, map_one]
  · rw [map_mul, map_sub, eval_ofCris, BCris.map_unram, eval_algebraMap, hb σ h, sub_self, zero_mul]


private theorem exists_gate (u : ZMod f) :
    ∃ x : S, phi p x = act (aFrob ℚ_[p]) x ∧
      ∀ σ, eval σ x = if deg f σ = u then 1 else 0 := by
  choose X hX h1 h0 using fun v : {v // u ≠ v} => exists_factor (p := p) u v v.prop
  refine ⟨∏ v, X v, by simp only [map_prod, hX], fun σ => ?_⟩
  rw [map_prod]
  split_ifs with h
  · exact Finset.prod_eq_one fun v _ => h1 v σ h
  · apply Finset.prod_eq_zero (Finset.mem_univ (⟨deg f σ, Ne.symm h⟩ : {v // u ≠ v}))
    exact h0 _ σ rfl

variable (p) in
@[no_expose] def gate (u : ZMod f) : S := (exists_gate u).choose

theorem eval_gate (σ : Gp p) (u : ZMod f) :
    eval σ (gate p u) = if deg f σ = u then 1 else 0 :=
  (exists_gate u).choose_spec.2 σ

theorem act_gate (g : Gp p) (u : ZMod f) :
    act g (gate p u) = gate p (u + deg f g) := by
  apply eval_ext
  intro σ
  rw [eval_act, eval_gate, eval_gate, deg_mul, deg_inv, add_comm _ (deg f σ),
    ← sub_eq_add_neg]
  simp only [sub_eq_iff_eq_add]
  split_ifs <;> simp only [smul_zero, smul_one]


variable (p) in
theorem phi_gate (u : ZMod f) :
    phi p (gate p u) = gate p (u + 1) := by
  have h : phi p (gate p u) = act (aFrob ℚ_[p]) (gate p u) :=
    (exists_gate u).choose_spec.1
  rw [h, act_gate, deg, degree_aFrob, toAdd_ofAdd, map_one]

theorem gate_ext {x y : S} (h : ∀ u : ZMod f, gate p u * x = gate p u * y) : x = y := by
  apply eval_ext
  intro σ
  simpa only [map_mul, eval_gate, ite_true, one_mul] using congrArg (eval σ) (h (deg f σ))

theorem gate_mul {x y : S} (u : ZMod f)
    (h : ∀ σ, deg f σ = u → eval σ x = eval σ y) :
    gate p u * x = gate p u * y := by
  apply eval_ext
  intro σ
  rw [map_mul, map_mul, eval_gate]
  split_ifs with hσ
  · rw [h σ hσ]
  · rw [zero_mul, zero_mul]

theorem exists_glue (x : ZMod f → S) : ∃ y : S, ∀ σ, eval σ y = eval σ (x (deg f σ)) := by
  refine ⟨∑ u, gate p u * x u, fun σ => ?_⟩
  simp only [map_sum, map_mul, eval_gate, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

end OAI.ArithmeticGeometry.Langlands.Lubin
end
end

/-!
# Projection of φ^f periods
-/

@[expose] public section
set_option autoImplicit false

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Lubin

variable [PeriodRings] [PeriodRingFacts] {p : ℕ} [Fact p.Prime]

local notation "k" => QpBar p
local notation "S" => Cris p

variable {f : ℕ} [NeZero f]


omit [PeriodRingFacts] in
theorem regular_equiv (σ : S ≃ₐ[k] S) {x : S} (hx : IsRegular x) : IsRegular (σ x) := by
  rw [Commute.isRegular_iff fun _ => mul_comm ..]
  intro y z h
  obtain ⟨y, rfl⟩ := σ.surjective y
  obtain ⟨z, rfl⟩ := σ.surjective z
  beta_reduce at h
  rw [← map_mul, ← map_mul] at h
  exact congrArg σ (hx.left (σ.injective h))

theorem regular_eval {x : S} (h : ∀ σ, eval σ x ≠ 0) : IsRegular x := by
  rw [Commute.isRegular_iff fun _ => mul_comm ..]
  intro y z e
  apply eval_ext
  intro σ
  beta_reduce at e
  exact mul_left_cancel₀ (h σ) (by rw [← map_mul, ← map_mul, e])

private theorem glue (a : k) (w : Gp p → ℤ) (g : Gp p) (hg : deg f g = 0)
    (x : ZMod f → S)
    (hφ : ∀ u, phi p (x u) = algebraMap k S a * x (u+1))
    (hfil : ∀ σ, eval σ (x (deg f σ)) ∈ BdR.fil p (w σ))
    (hreg : ∀ u, IsRegular (x u))
    (hfix : ∀ u, act g (x u) = x u) :
    ∃ y, OnLine a w y ∧ IsRegular y ∧ act g y = y := by
  obtain ⟨y,hy⟩ := exists_glue x
  have he (u) : gate p u * y = gate p u * x u :=
    gate_mul _ fun σ h => by rw [hy, h]
  refine ⟨y, ⟨?_, fun σ => by rw [hy]; exact hfil _⟩, ?_, ?_⟩

  · apply gate_ext (f := f)
    intro u
    have E := congrArg (phi p) (he (u-1))
    rw [map_mul, map_mul, phi_gate, hφ, sub_add_cancel] at E
    rw [E, mul_left_comm, ← he, mul_left_comm]
  · rw [Commute.isRegular_iff fun _ => mul_comm ..]
    intro z t H
    apply gate_ext (f := f)
    intro u
    apply (hreg u).left
    beta_reduce at H ⊢
    rw [← mul_assoc, ← mul_assoc, mul_comm (x u), ← he, mul_assoc, mul_assoc, H]
  · apply gate_ext (f := f)
    intro u
    have E := congrArg (act g) (he u)
    rw [map_mul, map_mul, act_gate, hg, add_zero, hfix] at E
    rw [E, ← he]

omit [PeriodRingFacts] [NeZero f] in
private theorem periodic {x : S} {a : k} (ha : a ≠ 0)
    (hφ : (phi p ^ f) x = algebraMap k S (a ^ f) * x) :
    Function.Periodic (fun n : ℕ => algebraMap k S (a^n)⁻¹ * (phi p ^ n) x) f := by
  intro n
  beta_reduce
  rw [pow_add, pow_add, AlgEquiv.mul_apply, hφ, map_mul, AlgEquiv.commutes,
    ← mul_assoc, ← map_mul, mul_inv, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ ha), mul_one]


theorem project {x : S} {a : k} (ha : a ≠ 0)
    (hφ : (phi p ^ f) x = algebraMap k S (a ^ f) * x)
    (hreg : IsRegular x)
    (hint : ∀ σ (n : ℕ), eval σ ((phi p ^ n) x) ∈ BdR.fil p 0)
    {w : Gp p → ℤ} (hfil : ∀ σ, eval σ x ∈ BdR.fil p (w σ))
    (r : ZMod f) (hw : ∀ σ, deg f σ ≠ r → w σ = 0)
    (g : Gp p) (hg : deg f g = 0) (hx : act g x = x) :
    ∃ y, OnLine a w y ∧ IsRegular y ∧ act g y = y := by
  let t (n : ℕ) := algebraMap k S (a^n)⁻¹ * (phi p ^ n) x
  refine glue a w g hg (fun u => t (u-r).val) ?_ ?_ ?_ ?_
  · intro u
    have e : t (u+1-r).val = t ((u-r).val+1) := by
      rw [show u+1-r = (( (u-r).val+1 : ℕ) : ZMod f) by
          rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]; abel, ZMod.val_natCast]
      exact (periodic ha hφ).map_mod_nat _
    rw [e]
    unfold t
    rw [map_mul, AlgEquiv.commutes, ← mul_assoc, ← map_mul, pow_succ, mul_inv_rev,
      ← mul_assoc a, mul_inv_cancel₀ ha, one_mul, pow_succ', AlgEquiv.mul_apply]
  · intro σ
    unfold t
    by_cases h : deg f σ = r
    · simpa only [h, sub_self, ZMod.val_zero, pow_zero, inv_one, map_one, one_mul,
        AlgEquiv.one_apply] using hfil σ
    · rw [hw σ h, map_mul, eval_algebraMap]
      exact BdR.mul_mem_fil (m := 0) (n := 0) (BdR.bar_mem_fil _) (hint ..)
  · intro u
    unfold t
    exact (((isUnit_iff_ne_zero.mpr ha).pow _).inv.map (algebraMap k S)).isRegular.mul (regular_equiv _ hreg)
  · have h (n : ℕ) : act g ((phi p ^ n) x) = (phi p ^ n) x := by
      induction n with
      | zero => simpa only [pow_zero, AlgEquiv.one_apply] using hx
      | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, ← phi_act, ih]
    intro u
    unfold t
    rw [map_mul, AlgHom.commutes, h]

end OAI.ArithmeticGeometry.Langlands.Lubin
