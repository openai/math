module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.BV


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile

variable (p q : Profile)

/-- Mixed difference of `A`. -/
def contact : ℝ :=
  p.mu * q.nu + q.mu * p.nu - p.cross q

lemma contact_comm : p.contact q = q.contact p := by
  unfold contact
  rw [add_comm, cross_comm]

@[simp] lemma contact_zero : p.contact 0 = 0 := by simp [contact]
@[simp] lemma zero_contact : contact 0 p = 0 := by simp [contact]

lemma contact_self : p.contact p = 2 * (p.mu * p.nu - p.energy) := by
  rw [contact, cross_self]
  ring

@[simp] lemma contact_transpose : p.transpose.contact q.transpose = p.contact q := by
  simp only [contact, mu_transpose, nu_transpose, cross, ← transpose_add, energy_transpose]
  ring

@[simp] lemma contact_left (z : TimeAxis) : (p.left z).contact (q.left z) = z.R * p.contact q := by
  simp only [contact, mu_left, nu_left, cross, ← left_add, energy_left]
  ring

@[simp] lemma contact_right (z : TimeAxis) : (p.right z).contact (q.right z) = z.R * p.contact q := by
  simp only [contact, mu_right, nu_right, cross, ← right_add, energy_right]
  ring

@[simp] lemma contact_U (z : TimeAxis) : (p.U z).contact (q.U z) = p.contact q := by
  have h (a b : ℝ) : Real.exp (-z.t/2) * a * (Real.exp (z.t/2) * b) = a * b := by
    rw [mul_mul_mul_comm, ← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero, one_mul]
  simp only [contact, mu_U, nu_U, cross, ← U_add, energy_U, h]

variable {p q} {r : Profile}

lemma contact_congr_of_null (h : (p - q).IsNull)
    (hm : p.mu = q.mu) (hn : p.nu = q.nu) (r : Profile) :
    p.contact r = q.contact r := by
  have h' : ((p+r) - (q+r)).IsNull := by rwa [add_sub_add_right_eq_sub]
  simp only [contact, cross, hm, hn, h.energy_eq, h'.energy_eq]

namespace BV

lemma contact_add_left (hp : p.BV) (hq : q.BV) (hr : r.BV) :
    (p+q).contact r = p.contact r + q.contact r := by
  simp only [contact, mu_add, nu_add, hp.cross_add_left hq hr]
  ring

lemma contact_add_right (hp : p.BV) (hq : q.BV) (hr : r.BV) :
    p.contact (q+r) = p.contact q + p.contact r := by
  rw [contact_comm, hq.contact_add_left hr hp, contact_comm q, contact_comm r]

lemma contact_smul_left (hp : p.BV) (hq : q.BV) (a : ℝ) :
    (a • p).contact q = a * p.contact q := by
  simp only [contact, mu_smul, nu_smul, hp.cross_smul_left hq]
  ring

lemma contact_smul_right (hp : p.BV) (hq : q.BV) (a : ℝ) :
    p.contact (a • q) = a * p.contact q := by
  rw [contact_comm, hq.contact_smul_left hp, contact_comm]

lemma contact_neg_left (hp : p.BV) (hq : q.BV) :
    (-p).contact q = -p.contact q := by
  simpa using hp.contact_smul_left hq (-1)

lemma contact_neg_right (hp : p.BV) (hq : q.BV) :
    p.contact (-q) = -p.contact q := by
  simpa using hp.contact_smul_right hq (-1)

lemma contact_sub_left (hp : p.BV) (hq : q.BV) (hr : r.BV) :
    (p-q).contact r = p.contact r - q.contact r := by
  rw [sub_eq_add_neg, hp.contact_add_left hq.neg hr, hq.contact_neg_left hr, sub_eq_add_neg]

lemma contact_sub_right (hp : p.BV) (hq : q.BV) (hr : r.BV) :
    p.contact (q-r) = p.contact q - p.contact r := by
  rw [contact_comm, hq.contact_sub_left hr hp, contact_comm q, contact_comm r]

variable {ι : Type*} {s : Finset ι} {f : ι → Profile}

lemma contact_sum_right (hp : p.BV) (hf : ∀ i ∈ s, (f i).BV) :
    p.contact (∑ i ∈ s, f i) = ∑ i ∈ s, p.contact (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.forall_mem_insert] at hf
    rw [Finset.sum_insert ha, hp.contact_add_right hf.1 (sum hf.2), Finset.sum_insert ha, ih hf.2]

lemma contact_sum_left (hf : ∀ i ∈ s, (f i).BV) (hp : p.BV) :
    (∑ i ∈ s, f i).contact p = ∑ i ∈ s, (f i).contact p := by
  rw [contact_comm, hp.contact_sum_right hf]
  simp_rw [contact_comm p]

end BV
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile
