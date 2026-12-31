module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.Roof
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Globe

/-! # Unary needles at integral centers -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open scoped ENNReal

open Pad Binomial MPoly MvPolynomial
namespace Desk

/-- Unary needle. -/
def stamp (x : Q) (a : Intpt) : Needle where
  x := x
  n := 1
  pos := Nat.one_pos
  z := C (a : K)
  free := by simp [width_C]
  good := integral_C a.prop

@[simp] theorem stamp_x (x a) : (stamp x a).x = x := rfl
@[simp] theorem stamp_i (x a) : (stamp x a).i = x.1 := rfl
@[simp] theorem stamp_n (x a) : (stamp x a).n = 1 := rfl
@[simp] theorem stamp_z (x a) : (stamp x a).z = C (a : K) := rfl
@[simp] theorem stamp_f (x a) : (stamp x a).f = X x.2 - C (a : K) := by simp [Needle.f]

variable (D : Desk) (x : Q) {v : D.R} {s t : ℝ}

theorem mon_stamp (a t) : D.mon (stamp x a) t = D.T x.1 (X x.2 - C (a : K)) t := by
  simp [mon]

theorem mon_origin (t) : D.mon (stamp x 0) t = D.T x.1 (X x.2) t := by
  simp [mon_stamp]

theorem paid_origin (ht : 0 ≤ t) : D.Paid (D.mon (stamp x 0) t) (t • D.sh x) := by
  rw [D.mon_origin]
  exact D.T_X x.1 x.2 ht

theorem may_origin (ht : 0 ≤ t) (L : ℝ) :
    D.may (stamp x 0) t L = D.curb x (L-t) := by
  have hp := D.paid_origin x ht
  apply le_antisymm
  · intro v h
    obtain ⟨u,hu,rfl⟩ := (D.mem_may _).mp h
    rw [sub_eq_neg_add]
    exact curb_mul (hp.ok.curb x (by simp)) hu
  · obtain ⟨y,e,hy⟩ := hp.2
    intro v h
    refine (D.mem_may _).mpr ⟨y*v, ?_, by rw [← mul_assoc,e,one_mul]⟩
    have hc : y ∈ D.curb x t := hy.curb x (by simp)
    simpa using curb_mul hc h

theorem twin_neg_one (i : ℕ) (ht : 0 ≤ t) :
    D.Twin (D.T i (-1) t) 1 := by
  have hneg : Pin.log (-1) = 0 := Voice.ext fun _ => by simp
  have h := D.T_constant i (a := -1) isIntegral_one.neg (by simp) ht
  rw [hneg,map_zero,map_zero,smul_zero,map_neg,map_one] at h
  exact ⟨_,h,(one_mul _).symm⟩

theorem twin_neg (i : ℕ) {f : Film} (hf : Integral f) (ht : 0 ≤ t) :
    D.Twin (D.T i (-f) t) (D.T i f t) := by
  rw [← neg_one_mul f]
  apply (D.T_mul i integral_one.neg hf ht).trans
  simpa using (D.twin_neg_one i ht).mul (D.twin_refl (D.T i f t))

theorem stamp_bezout {a b : Intpt} (hab : a ≠ b) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    1 ∈ D.may (stamp x a) s 0 ⊔ D.may (stamp x b) t 0 := by
  let p := stamp x a
  let q := stamp x b
  let r := s+t+1
  have hr : 0 ≤ r := by unfold r; positivity
  have f : C ((b : K) - (a : K)) = p.f + -q.f := by
    simp only [p,q,stamp_f,map_sub]
    ring
  obtain ⟨y,e,hy⟩ := (D.T_constant x.1 (IsIntegral.sub b.prop a.prop)
    (sub_ne_zero.mpr fun h => hab (Subtype.ext h.symm)) hr).2
  have yc : y ∈ D.curb x 0 := hy.curb x (by simp)
  rw [f] at e
  rw [← e]
  apply D.spray_mul _ p.int q.int.neg hr zero_lt_one
  intro u v w hu hv _ he hw z hz
  obtain ⟨m,hm,em⟩ := D.twin_neg x.1 q.int hv
  have zc : z ∈ D.curb x 0 := hz.curb x (by simp)
  have h : m * (z*y) ∈ D.curb x 0 :=
    curb_mul_left (hm.ok.curb x (by simp)) (curb_mul_left zc yc)
  have ep : D.mon p u = D.T x.1 p.f u := by simp [p,mon]
  have eq : D.mon q v = D.T x.1 q.f v := by simp [q,mon]
  rw [em,← ep,← eq]
  simp only [mul_assoc]
  by_cases hsu : s ≤ u
  · exact AddSubgroup.mem_sup_left (D.may_mono p hs hsu le_rfl
      (D.may_mon p u (curb_mul_left (D.curb_mon x q hv) h)))
  · have htv : t ≤ v := by dsimp [r] at he; linarith only [he,hw,hsu]
    rw [mul_left_comm]
    exact AddSubgroup.mem_sup_right (D.may_mono q ht htv le_rfl
      (D.may_mon q v (curb_mul_left (D.curb_mon x p hu) h)))

variable {D x}

theorem may_stamp_cancel {a b : Intpt} (hab : a ≠ b) (hs : 0 ≤ s) (ht : 0 ≤ t)
    {L} (hv : v ∈ D.curb x L)
    (h : D.mon (stamp x a) s * v ∈ D.may (stamp x b) t L) :
    v ∈ D.may (stamp x b) t L := by
  obtain ⟨u,hu,w,hw,e⟩ := AddSubgroup.mem_sup.mp (D.stamp_bezout x hab hs ht)
  obtain ⟨z,hz,rfl⟩ := (D.mem_may _).mp hu
  rw [← one_mul v, ← e, add_mul,mul_comm _ z,mul_assoc,mul_comm w v]
  exact AddSubgroup.add_mem _ (by simpa using may_left (p := stamp x b) hz h)
    (by simpa using may_left (p := stamp x b) hv hw)

/-- Joint division without increasing the lower charge, subtracting
the total order from the upper. -/
theorem stamp_joint {I : Band} {z : D.U} (ha : D.lo x z = 0)
    (S : Finset Intpt) (r : Intpt → ℝ) (hp : ∀ a ∈ S, 0 ≤ r a)
    {L M : ℝ} (hv : v ∈ D.curb x L) (hr : v ∈ D.roof x I z M)
    (hd : ∀ a ∈ S, v ∈ D.may (stamp x a) (r a) L) :
    ∃ u ∈ D.curb x L, u ∈ D.roof x I z (M - ∑ a ∈ S, r a) ∧
      (∏ a ∈ S, D.mon (stamp x a) (r a)) * u = v := by
  classical
  induction S using Finset.induction_on generalizing v M with
  | empty => exact ⟨v,hv,by simpa,by simp⟩
  | @insert a S hna ih =>
    simp only [Finset.forall_mem_insert] at hp hd
    obtain ⟨w,hw,rw',rfl⟩ := may_roof (p := stamp x a) ha hp.1 hr hd.1
    obtain ⟨u,hu,ru,rfl⟩ := ih hp.2 hw rw' fun b hb => may_stamp_cancel
      (fun he : a = b => hna (he ▸ hb)) hp.1 (hp.2 b hb) hw (hd.2 b hb)
    rw [Finset.sum_insert hna,Finset.prod_insert hna,← sub_sub]
    exact ⟨u,hu,ru,mul_assoc ..⟩

end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Local
