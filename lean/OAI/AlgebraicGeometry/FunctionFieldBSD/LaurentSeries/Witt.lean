module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentSeries.Periodic

/-!
# Constants
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.La
open Function OAI.NumberTheory.Transcendence Crystal
variable (p : ℕ) [Fact p.Prime]

lemma regular_witt (R : Type) [CommRing R] [CharP R p] [PerfectRing R p] :
    IsRegular (p:WittVector p R) := by
  rw [← isLeftRegular_iff_isRegular]
  intro x y e
  rw [← sub_eq_zero]
  apply WittVector.eq_zero_of_p_mul_eq_zero
  rw [mul_comm, mul_sub]; exact sub_eq_zero.mpr e

lemma reduction_witt (R : Type) [CommRing R] [CharP R p] [PerfectRing R p] :
    Reduction p (WittVector.constantCoeff : WittVector p R →+* R) :=
  ⟨WittVector.constantCoeff_surjective p, fun {x} =>
    (WittVector.mem_span_p_iff_coeff_zero_eq_zero x).symm.trans Ideal.mem_span_singleton⟩

def rW : W p →+* k p := WittVector.constantCoeff

lemma reduction_rW : Reduction p (rW p) := reduction_witt p _

lemma regular_W : IsRegular (p:W p) := regular_witt p _

lemma rW_a (x : W p) : rW p (aW p x) = ak p (rW p x) := by
  rw [aW, WittVector.frobeniusEquiv_apply]
  exact WittVector.coeff_frobenius_charP p x 0

lemma aW_z (x : ℤ_[p]) : aW p (zW p x) = zW p x :=
  DFunLike.congr_fun (ext_z ((aW p).toRingHom.comp (zW p)) _) x

lemma aWn_z (n : ℕ) (x : ℤ_[p]) : aWn p n (zWn p n x) = zWn p n x := by
  rw [zWn, RingHom.comp_apply, aWn_mk, aW_z]

lemma ak_fixed {x : k p} (h : ak p x = x) : ∃ y, ck p y = x :=
  (bot_le (a := (ck p).fieldRange)) ((Subfield.mem_bot_iff_pow_eq_self _ p).mpr h)

open Polynomial in
lemma lang_ak : Lang (ak p) := by
  intro d hd y
  have h : 1 < p^d := one_lt_pow₀ (Fact.out : p.Prime).one_lt hd.ne'
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root (X^(p^d) - X + C y) (by
    apply ne_of_gt
    rw [← natDegree_pos_iff_degree_pos, natDegree_add_C,
      FiniteField.X_pow_card_sub_X_natDegree_eq _ h]
    omega)
  refine ⟨x, ?_⟩
  have e : (ak p)^[d] x = x ^ (p ^ d) := iterate_frobenius p d x
  simp only [IsRoot, eval_add, eval_sub, eval_pow, eval_X, eval_C] at hx
  dsimp only; rw [e]
  linear_combination (norm := abel) -hx

lemma lang_φk : Lang (φk p) := (lang_ak p).inv (ak p).symm_apply_apply

lemma lang_aW : Lang (aW p) :=
  lang_complete _ (reduction_rW p) (lang_ak p) (rW_a p)

lemma lang_aWn (n : ℕ) : Lang (aWn p n) :=
  (lang_aW p).map (ModPower.mk p n) (fun _ => (aWn_mk ..).symm) (ModPower.mk_surjective p n)

lemma lang_φWn (n : ℕ) : Lang (φWn p n) :=
  (lang_aWn p n).inv (aWn p n).symm_apply_apply

lemma periodic_W (x : W p) : x ∈ periodic p (aW p) := by
  refine periodic_all (reduction_rW p) (fun b => ?_) x
  obtain ⟨y,e,hy⟩ := lang_returns_lift (lang_aW p) (reduction_rW p) (rW_a p) (returns_k p b)
  exact ⟨y,hy.periodic_mem p,e⟩

lemma returns_Wn (n : ℕ) (x : Wn p n) : Returns (aWn p n) x := by
  obtain ⟨x,rfl⟩ := ModPower.mk_surjective p n x
  exact (mem_periodic ..).mp (periodic_W p x) n

lemma zW_apply (y : ℤ_[p]) :
    zW p y = WittVector.map (ck p) ((WittVector.equiv p).symm y) := by
  rw [zW, zWitt, RingHom.comp_apply, Subsingleton.elim (ZMod.castHom ..) (ck p)]
  rfl

lemma aW_fixed {x : W p} (h : aW p x = x) : ∃ y, zW p y = x := by
  rw [aW, WittVector.frobeniusEquiv_apply] at h
  choose y hy using fun n => ak_fixed p (x := x.coeff n) (by
    change x.coeff n ^ p = _
    rw [← WittVector.coeff_frobenius_charP, h])
  refine ⟨WittVector.equiv p (WittVector.mk p y), ?_⟩
  rw [zW_apply, RingEquiv.symm_apply_apply]
  ext n; rw [WittVector.map_coeff]; exact hy n

lemma zW_injective : Injective (zW p) := by
  intro x y h
  rw [zW_apply, zW_apply] at h
  apply (WittVector.equiv p).symm.injective
  exact WittVector.map_injective _ (ck p).injective h

lemma aWn_fixed (n : ℕ) {x : Wn p n} (h : aWn p n x = x) :
    ∃ y, zWn p n y = x := by
  obtain ⟨x,rfl⟩ := ModPower.mk_surjective p n x
  rw [aWn_mk, ModPower.mk_eq_mk] at h
  obtain ⟨b,hb⟩ := h
  obtain ⟨c,rfl⟩ := lang_aW p 1 Nat.zero_lt_one b
  obtain ⟨y,e⟩ := aW_fixed p (x := x + p^n*c) (by
    rw [map_add, map_mul, map_pow, map_natCast]
    rw [iterate_one, mul_sub] at hb
    linear_combination (norm := abel) hb)
  refine ⟨y, ?_⟩
  rw [zWn, RingHom.comp_apply, e, map_add, map_mul, map_pow, map_natCast,
    ModPower.pow_eq_zero, zero_mul, add_zero]

lemma zWn_zero (n : ℕ) (x : ℤ_[p]) :
    zWn p n x = 0 ↔ (p:ℤ_[p])^n ∣ x := by
  rw [zWn, RingHom.comp_apply, ModPower.mk_eq_zero]
  constructor
  · rintro ⟨y,e⟩
    obtain ⟨z,rfl⟩ := aW_fixed p (x := y) (by
      apply ((regular_W p).pow n).1
      change (p:W p)^n * _ = (p:W p)^n * _
      rw [← e]
      simpa only [aW_z, map_mul, map_pow, map_natCast] using congrArg (aW p) e.symm)
    exact ⟨z,zW_injective p (by rw [e, map_mul, map_pow, map_natCast])⟩
  · intro h; simpa only [map_pow,map_natCast] using map_dvd (zW p) h

lemma reduction_z (n : ℕ) : Reduction (p^n) (PadicInt.toZModPow (p := p) n) :=
  ⟨ZMod.ringHom_surjective _, fun {x} => by
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton,
      Nat.cast_pow]⟩

def znWn (n : ℕ) : ZMod (p^n) →+* Wn p n :=
  (reduction_z p n).lift (zWn p n) (by rw [Nat.cast_pow, ModPower.pow_eq_zero])

lemma znWn_toZModPow (n : ℕ) (x : ℤ_[p]) :
    znWn p n (PadicInt.toZModPow n x) = zWn p n x :=
  Reduction.lift_π ..

lemma znWn_injective (n : ℕ) : Injective (znWn p n) := by
  rw [injective_iff_map_eq_zero]
  intro x
  obtain ⟨x,rfl⟩ := (reduction_z p n).surjective x
  rw [znWn_toZModPow, zWn_zero, (reduction_z p n).eq_zero, Nat.cast_pow]
  exact id

lemma exact_φWn (n : ℕ) :
    Exact (znWn p n) (fun x => x - φWn p n x) := by
  intro x
  change x - (aWn p n).symm x = 0 ↔ _
  rw [sub_eq_zero, RingEquiv.eq_symm_apply]
  constructor
  · intro h
    obtain ⟨y,rfl⟩ := aWn_fixed p n h
    exact ⟨_, znWn_toZModPow ..⟩
  · rintro ⟨y,rfl⟩
    exact DFunLike.congr_fun (Subsingleton.elim
      ((aWn p n).toRingHom.comp (znWn p n)) (znWn p n)) y

lemma surjective_sub_φWn (n : ℕ) : Surjective (fun x => x - φWn p n x) := by
  simpa only [iterate_one] using lang_φWn p n 1 Nat.zero_lt_one

lemma exists_eigen_aWn (n : ℕ) {m : ℕ} (hm : 0 < m) :
    ∃ x : Wn p n, IsUnit x ∧ aWn p n x = (1+p^m) * x := by
  have h : Surjective (fun x => (1+p^m)*x - aW p x) := by
    apply complete_surj (reduction_rW p) (fun x y => by rw [map_add,mul_add]; abel)
    intro b
    obtain ⟨b,rfl⟩ := lang_ak p 1 Nat.zero_lt_one b
    obtain ⟨x,rfl⟩ := (reduction_rW p).surjective b
    refine ⟨x, ?_⟩
    simp [rW_a, hm.ne']
  obtain ⟨x,hx⟩ := h (-1)
  dsimp only at hx
  refine ⟨ModPower.mk p n (1+p^m*x), ?_, ?_⟩
  · rw [map_add,map_one,map_mul,map_pow,map_natCast]
    apply IsNilpotent.isUnit_one_add
    refine ⟨n, ?_⟩
    rw [mul_pow, pow_right_comm, ModPower.pow_eq_zero, zero_pow hm.ne', zero_mul]
  · have e : aW p (1+p^m*x) = (1+p^m)*(1+p^m*x) := by
      rw [map_add,map_one,map_mul,map_pow,map_natCast]
      linear_combination -(p:W p)^m * hx
    rw [aWn_mk,e,map_mul, map_add, map_one, map_pow, map_natCast]

end OAI.AlgebraicGeometry.FunctionFieldBSD.La
