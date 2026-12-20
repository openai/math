module

public import OAI.NumberTheory.BSD.C09.Wave.Phase
public import OAI.NumberTheory.BSD.C12.QBasis

/-!
# Standard phase groups

A `PhaseGroup` is `Standard` if full or Pin(2), the normalizer of the
standard torus. We define these by commutation up to sign (resp. exactly)
with the first imaginary unit.
-/

@[expose] public section
noncomputable section

open scoped Quaternion

namespace OAI.NumberTheory.BSD

def qbU (i : Fin 4) : UQuat := .mk (qb i) (qb.norm_eq_one i)

theorem coe_qbU (i : Fin 4) : (qbU i : ℍ) = qb i := rfl

theorem qbU_zero : qbU 0 = 1 := UQuat.ext qb_zero

theorem qbU_sq (i : Fin 4) : qbU i ^ 2 = if i = 0 then 1 else -1 := by
  apply UQuat.ext
  rw [UQuat.coe_pow, coe_qbU, qb_sq]
  split <;> rfl

theorem qbU_inv (i : Fin 4) :
    (qbU i)⁻¹ = if i = 0 then 1 else -qbU i := by
  apply UQuat.ext
  rw [UQuat.coe_inv, UQuat.inv_eq_star, coe_qbU, star_qb]
  split <;> rfl

def torus : PhaseGroup where
  carrier := {g | g * qbU 1 = qbU 1 * g}
  one_mem' := (one_mul _).trans (mul_one _).symm
  mul_mem' {a b} ha hb := show Commute _ _ from Commute.mul_left ha hb
  inv_mem' ha := show Commute _ _ from Commute.inv_left ha
  isClosed' := isClosed_eq (by fun_prop) (by fun_prop)

theorem mem_torus {g : UQuat} : g ∈ torus ↔ g * qbU 1 = qbU 1 * g := Iff.rfl

theorem mem_torus_iff {g : UQuat} :
    g ∈ torus ↔ (g : ℍ).imJ = 0 ∧ (g : ℍ).imK = 0 := by
  rw [mem_torus, ← UQuat.coe_inj, UQuat.coe_mul, UQuat.coe_mul, coe_qbU, qb_one]
  constructor
  · intro h
    have h₁ := congrArg (fun x : ℍ => x.imJ) h
    have h₂ := congrArg (fun x : ℍ => x.imK) h
    simp at h₁ h₂
    constructor <;> linarith
  · rintro ⟨h₁,h₂⟩
    ext <;> simp [h₁, h₂]

theorem mem_torus_iff_complex {g : UQuat} :
    g ∈ torus ↔ ∃ z : ℂ, (g : ℍ) = z := by
  rw [mem_torus_iff]
  constructor
  · rintro ⟨h₁,h₂⟩
    refine ⟨⟨(g : ℍ).re, (g : ℍ).imI⟩, ?_⟩
    ext <;> simp [h₁, h₂]
  · rintro ⟨z,h⟩
    rw [h]; exact ⟨rfl,rfl⟩

theorem mul_comm_of_mem_torus {g h : UQuat} (hg : g ∈ torus) (hh : h ∈ torus) :
    g * h = h * g := by
  obtain ⟨x, hx⟩ := mem_torus_iff_complex.mp hg
  obtain ⟨y, hy⟩ := mem_torus_iff_complex.mp hh
  apply UQuat.ext
  rw [UQuat.coe_mul, UQuat.coe_mul, hx, hy]
  change Quaternion.ofComplex x * Quaternion.ofComplex y = _
  rw [← map_mul, mul_comm, map_mul]
  rfl

theorem neg_one_mem_torus : (-1 : UQuat) ∈ torus := mem_torus.mpr (by simp)

theorem qb_one_mem_torus : qbU 1 ∈ torus := mem_torus.mpr rfl

def pin : PhaseGroup where
  carrier := {g | g * qbU 1 = qbU 1 * g ∨ g * qbU 1 = (-qbU 1) * g}
  one_mem' := .inl <| mem_torus.mp (torus.one_mem)
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    rcases hb with h | h
    · rw [mul_assoc, h, ← mul_assoc]
      rcases ha with h' | h'
      · left; rw [h', mul_assoc]
      · right; rw [h', mul_assoc]
    · rw [mul_assoc, h, ← mul_assoc, mul_neg]
      rcases ha with h' | h'
      · right; rw [h', neg_mul, mul_assoc, neg_mul]
      · left; rw [h', neg_mul, mul_assoc, neg_mul, neg_neg]
  inv_mem' {a} h := by
    simp only [Set.mem_ofPred_eq] at *
    rcases h with h | h
    · left
      exact Commute.inv_left h
    · right
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, mul_neg, h, neg_mul, mul_inv_cancel_right, neg_neg]
  isClosed' := (isClosed_eq (by fun_prop) (by fun_prop)).union (isClosed_eq (by fun_prop) (by fun_prop))

theorem mem_pin {g : UQuat} :
    g ∈ pin ↔ g * qbU 1 = qbU 1 * g ∨ g * qbU 1 = (-qbU 1) * g := Iff.rfl

theorem torus_le_pin : torus ≤ pin := fun _ hg => mem_pin.mpr (.inl (mem_torus.mp hg))

theorem qbU_two_mul_one :
    qbU 2 * qbU 1 = (-qbU 1) * qbU 2 := by
  apply UQuat.ext
  rw [UQuat.coe_mul, UQuat.coe_mul, UQuat.coe_neg, coe_qbU, coe_qbU,
    qb_mul_two_one, neg_mul, qb_mul_one_two]

theorem qb_mem_pin (i : Fin 4) : qbU i ∈ pin := by
  have h₁ := torus_le_pin qb_one_mem_torus
  have h₂ := mem_pin.mpr (.inr qbU_two_mul_one)
  rcases show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega with rfl | rfl | rfl | rfl
  · rw [qbU_zero]; exact pin.one_mem
  · exact h₁
  · exact h₂
  · rw [show qbU 3 = qbU 1 * qbU 2 from UQuat.ext qb_mul_one_two.symm]
    exact pin.mul_mem h₁ h₂

theorem mem_pin_iff {g : UQuat} :
    g ∈ pin ↔ g ∈ torus ∨ ∃ t ∈ torus, g = t * qbU 2 := by
  constructor
  · intro h
    rcases mem_pin.mp h with h | h
    · exact .inl (mem_torus.mpr h)
    · right
      refine ⟨g * (qbU 2)⁻¹, mem_torus.mpr ?_, (inv_mul_cancel_right _ _).symm⟩
      rw [qbU_inv, ite_eq_right (by decide), mul_assoc, neg_mul, qbU_two_mul_one,
        neg_mul, neg_neg, ← mul_assoc, h]
      simp only [mul_assoc, neg_mul, mul_neg]
  · rintro (h | ⟨t, ht, rfl⟩)
    · exact torus_le_pin h
    · exact pin.mul_mem (torus_le_pin ht) (qb_mem_pin _)

theorem qb_two_mul_of_mem_torus {t : UQuat} (ht : t ∈ torus) :
    qbU 2 * t = t⁻¹ * qbU 2 := by
  obtain ⟨h₁,h₂⟩ := mem_torus_iff.mp ht
  apply UQuat.ext
  rw [UQuat.coe_mul, UQuat.coe_mul, coe_qbU, qb_two, UQuat.coe_inv, UQuat.inv_eq_star]
  ext <;> simp [h₁,h₂]

theorem sq_mem_torus_of_mem_pin {g : UQuat} (hg : g ∈ pin) : g ^ 2 ∈ torus := by
  rcases mem_pin_iff.mp hg with h | ⟨t,ht,rfl⟩
  · exact torus.pow_mem h 2
  · rw [pow_two, ← mul_assoc, mul_assoc t, qb_two_mul_of_mem_torus ht, mul_inv_cancel_left,
      ← pow_two, qbU_sq, ite_eq_right (by decide)]
    exact neg_one_mem_torus

def PhaseGroup.Standard (G : PhaseGroup) : Prop := G = ⊤ ∨ G = pin

theorem pin_le_of_standard {G : PhaseGroup} (h : G.Standard) : pin ≤ G := by
  rcases h with rfl | rfl
  · exact le_top
  · exact le_rfl

theorem torus_le_of_standard {G : PhaseGroup} (h : G.Standard) : torus ≤ G :=
  torus_le_pin.trans (pin_le_of_standard h)

theorem PhaseGroup.Standard.qb_mem {G : PhaseGroup} (h : G.Standard) (i : Fin 4) :
    qbU i ∈ G := pin_le_of_standard h (qb_mem_pin i)

namespace UQuat

theorem normSq_val (g : UQuat) : Quaternion.normSq (g : ℍ) = 1 := by
  rw [Quaternion.normSq_eq_norm_mul_self, norm_coe, one_mul]

theorem coords_sq (g : UQuat) :
    (g : ℍ).re^2 + (g : ℍ).imI^2 + (g : ℍ).imJ^2 + (g : ℍ).imK^2 = 1 :=
  (Quaternion.normSq_def' _).symm.trans g.normSq_val

theorem torus_sq (g : UQuat) (hg : g ∈ torus) :
    (g : ℍ).re^2 + (g : ℍ).imI^2 = 1 := by
  obtain ⟨h₁,h₂⟩ := mem_torus_iff.mp hg
  simpa [h₁,h₂] using g.coords_sq

theorem abs_re_le (g : UQuat) : |(g : ℍ).re| ≤ 1 := by
  rw [abs_le]
  constructor <;> nlinarith [g.coords_sq]

theorem re_inv (g : UQuat) : ((g⁻¹ : UQuat) : ℍ).re = (g : ℍ).re := by
  rw [coe_inv, inv_eq_star, Quaternion.re_star]

theorem re_conj (q g : UQuat) : ((q * g * q⁻¹ : UQuat) : ℍ).re = (g : ℍ).re := by
  rw [coe_mul, qre_mul_comm, ← coe_mul, inv_mul_cancel_left]

theorem exists_torus (a b : ℝ) (h : a^2 + b^2 = 1) :
    ∃ t : UQuat, t ∈ torus ∧ (t : ℍ).re = a ∧ (t : ℍ).imI = b := by
  let x : ℍ := ⟨a,b,0,0⟩
  have hx : Quaternion.normSq x = 1 := by simp [Quaternion.normSq_def', x, h]
  rw [Quaternion.normSq_eq_norm_mul_self] at hx
  have hx' : ‖x‖ = 1 := by nlinarith [norm_nonneg x]
  exact ⟨.mk x hx', mem_torus_iff.mpr ⟨rfl,rfl⟩, rfl, rfl⟩

theorem exists_torus_re (a : ℝ) (ha : |a| ≤ 1) :
    ∃ t : UQuat, t ∈ torus ∧ (t : ℍ).re = a := by
  have hb : a^2 + Real.sqrt (1-a^2)^2 = 1 := by
    rw [Real.sq_sqrt (by rw [abs_le] at ha; nlinarith)]
    ring
  obtain ⟨t,ht,h,_⟩ := exists_torus _ _ hb
  exact ⟨t,ht,h⟩

theorem exists_conj_torus (g : UQuat) :
    ∃ q : UQuat, q * g * q⁻¹ ∈ torus := by
  obtain ⟨t,ht,he⟩ := exists_torus_re _ g.abs_re_le
  let x : ℍ := (t : ℍ) - ((g⁻¹ : UQuat) : ℍ)
  by_cases hx : x = 0
  · have et : t = g⁻¹ := UQuat.ext (sub_eq_zero.mp hx)
    have hg := torus.inv_mem ht
    rw [et, inv_inv] at hg
    exact ⟨1, by rw [one_mul, inv_one, mul_one]; exact hg⟩
  have e : x = (g : ℍ) - ((t⁻¹ : UQuat) : ℍ) := by
    unfold x
    simp only [coe_inv, inv_eq_star]
    ext <;> simp [he, add_comm]
  have eq : x * (g : ℍ) = (t : ℍ) * x := by
    calc
      _ = (t : ℍ) * g - 1 := by
        unfold x; rw [sub_mul, ← coe_mul (g⁻¹), inv_mul_cancel, coe_one]
      _ = _ := by rw [e, mul_sub, ← coe_mul t (t⁻¹), mul_inv_cancel, coe_one]
  have hn : ‖‖x‖⁻¹ • x‖ = 1 := by simp [norm_smul, hx]
  let q : UQuat := .mk _ hn
  have hq : q * g = t * q := by
    apply UQuat.ext
    rw [coe_mul, coe_mul]
    unfold q
    rw [coe_mk, smul_mul_assoc, mul_smul_comm, eq]
  exact ⟨q, by rw [hq, mul_inv_cancel_right]; exact ht⟩

end UQuat

end OAI.NumberTheory.BSD
