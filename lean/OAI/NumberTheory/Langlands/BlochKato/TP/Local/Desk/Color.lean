module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk

/-! # Actor charges and their inverses -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open scoped ENNReal

open Pad Binomial MPoly MvPolynomial
namespace Desk

variable (D : Desk)

/-- Actor costs. -/
def Ok := Bills.ok D.B D.E

/-- Paid unit. -/
def Paid (a : D.R) (c : D.U) : Prop :=
  D.Ok a c ∧ ∃ b, a * b = 1 ∧ D.Ok b (-c)

/-- Up to zero-cost units. -/
def Twin (a b : D.R) := ∃ w, D.Paid w 0 ∧ a = b * w

theorem ok_one : D.Ok 1 0 :=
  ⟨D.B.static_one,D.B.smul_one D.E,D.B.one_mem⟩

theorem paid_one : D.Paid 1 0 :=
  ⟨D.ok_one,1,mul_one _,by simpa using D.ok_one⟩

theorem twin_refl (a) : D.Twin a a := ⟨1,D.paid_one,(mul_one _).symm⟩

variable {D} {a b a' b' : D.R} {c d : D.U}

theorem Ok.static (h : D.Ok a c) : D.B.Static a := h.1
theorem Ok.fixed (h : D.Ok a c) (m : D.E.M) : m • a = a := h.2.1 m
theorem Ok.mem (h : D.Ok a c) : a ∈ D.B.box c := h.2.2

theorem Ok.mono (h : D.Ok a c) (he : c ≤ d) : D.Ok a d :=
  ⟨h.static,h.2.1,D.B.box_mono he h.mem⟩

theorem Ok.mul (h : D.Ok a c) (g : D.Ok b d) : D.Ok (a*b) (c+d) :=
  ⟨h.static.mul g.static,
    fun _ => by rw [D.B.smul_mul D.E,h.fixed,g.fixed],D.B.mul_mem h.mem g.mem⟩

theorem Paid.ok (h : D.Paid a c) : D.Ok a c := h.1

theorem Paid.mul (h : D.Paid a c) (g : D.Paid b d) : D.Paid (a*b) (c+d) := by
  obtain ⟨h,u,hu,hu'⟩ := h
  obtain ⟨g,v,hv,hv'⟩ := g
  exact ⟨h.mul g,u*v,by rw [mul_mul_mul_comm,hu,hv,mul_one],by
    rw [neg_add]; exact hu'.mul hv'⟩

theorem Paid.undo (h : D.Paid a c) : ∃ w, w * a = 1 ∧ D.Paid w (-c) := by
  obtain ⟨h,w,hw,hw'⟩ := h
  replace hw := (mul_comm ..).trans hw
  exact ⟨w,hw,hw',a,hw,by rwa [neg_neg]⟩

theorem Twin.symm (h : D.Twin a b) : D.Twin b a := by
  obtain ⟨w,hw,rfl⟩ := h
  obtain ⟨u,hu,hu'⟩ := hw.undo
  exact ⟨u,by simpa using hu',by rw [mul_assoc, mul_comm w,hu,mul_one]⟩

theorem Twin.trans (h : D.Twin a b) (g : D.Twin b a') : D.Twin a a' := by
  obtain ⟨w,hw,rfl⟩ := h
  obtain ⟨u,hu,rfl⟩ := g
  exact ⟨_,by simpa using hu.mul hw,mul_assoc ..⟩

theorem Twin.paid (h : D.Twin a b) (g : D.Paid b c) : D.Paid a c := by
  obtain ⟨w,hw,rfl⟩ := h
  simpa using g.mul hw

theorem Twin.ok (h : D.Twin a b) (g : D.Ok b c) : D.Ok a c := by
  obtain ⟨w,hw,rfl⟩ := h
  simpa using g.mul hw.ok

theorem Twin.mul (h : D.Twin a b) (g : D.Twin a' b') : D.Twin (a*a') (b*b') := by
  obtain ⟨w,hw,rfl⟩ := h
  obtain ⟨u,hu,rfl⟩ := g
  exact ⟨w*u,by simpa using hw.mul hu,mul_mul_mul_comm ..⟩

theorem Ok.ribbon {I : Band} {s : D.U} (h : D.Ok a c) (g : b ∈ D.B.ribbon I s d) :
    a*b ∈ D.B.ribbon I s (c+d) :=
  D.B.static_mul_mem_ribbon h.static h.mem g

theorem Ok.box (h : D.Ok a c) (g : b ∈ D.B.box d) : a*b ∈ D.B.box (c+d) :=
  D.B.mul_mem h.mem g

section

variable (D) (i : ℕ) {f g : Film} {s t : ℝ}

theorem T_zero (hf : Integral f) : D.T i f 0 = 1 := (D.ink i).write_at_zero _ hf

theorem T_mul (hf : Integral f) (hg : Integral g) (ht : 0 ≤ t) :
    D.Twin (D.T i (f*g) t) (D.T i f t * D.T i g t) := (D.ink i).write_mul _ _ hf hg _ ht

theorem T_add (hf : Integral f) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    D.Twin (D.T i f (s+t)) (D.T i f s * D.T i f t) := (D.ink i).write_both _ hf _ _ hs ht

theorem T_one (ht : 0 ≤ t) : D.Twin (D.T i 1 t) 1 := (D.ink i).write_one _ ht

def bill (f : Film) : D.U := Bills.up D.pin i (rate f) (widthVec f)

theorem T_ok (hf : Integral f) (ht : 0 ≤ t) : D.Ok (D.T i f t) (t • D.bill i f) :=
  (D.ink i).limit _ hf _ ht

theorem T_constant {a : K} (ha : IsIntegral ℤ a) (hne : a ≠ 0) (ht : 0 ≤ t) :
    D.Paid (D.T i (C a) t) (t • poi i (D.pin (Pin.log a))) :=
  (D.ink i).scalar _ ha hne _ ht

theorem T_X (x : ℕ) (ht : 0 ≤ t) : D.Paid (D.T i (X x) t) (t • D.sh (i,x)) :=
  (D.ink i).marker x _ ht

theorem T_pow (hf : Integral f) (ht : 0 ≤ t) (n : ℕ) :
    D.Twin (D.T i (f^n) t) (D.T i f (t*n)) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,mul_zero,D.T_zero i hf,pow_zero]
    exact D.T_one i ht
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, mul_add, mul_one]
    exact ((D.T_mul i (hf.pow n) hf ht).trans (ih.mul (D.twin_refl _))).trans
      (D.T_add i hf (by positivity) ht).symm

/-- Factor off quantity s. -/
theorem peel (hf : Integral f) (hs : 0 ≤ s) (hst : s ≤ t) :
    ∃ w, D.Ok w ((t-s) • D.bill i f) ∧ D.T i f t = D.T i f s * w := by
  obtain ⟨u,hu,e⟩ := D.T_add i hf hs (sub_nonneg.mpr hst)
  rw [add_sub_cancel,mul_assoc] at e
  exact ⟨_,by simpa using (D.T_ok i hf (sub_nonneg.mpr hst)).mul hu.ok, e⟩

end

variable (D)

/-- Marker charge part only. -/
def stripe (i : ℕ) (w : ℕ →₀ ℝ) : D.U := (0,Bills.row i w)

@[simp] theorem stripe_fst (i w) : (D.stripe i w).1 = 0 := rfl
@[simp] theorem hi_stripe (x i w) :
    D.hi x (D.stripe i w) = if i = x.1 then w x.2 else 0 := rfl
@[simp] theorem lo_stripe (x i w) : D.lo x (D.stripe i w) = 0 := rfl

theorem up_eq (i r w) :
    Bills.up D.pin i r w = D.stripe i w + r • D.H i :=
  Prod.ext (by simp [H,Finsupp.smul_single]) (by simp [Bills.up,stripe,H])

theorem eq_of {c d : D.U} (hf : c.1 = d.1)
    (hh : ∀ x, D.hi x c = D.hi x d) (hl : ∀ x, D.lo x c = D.lo x d) : c = d :=
  Prod.ext hf (Finsupp.ext fun x => Prod.ext (hh x) (hl x))

theorem stripe_smul (i w) (r : ℝ) : D.stripe i (r • w) = r • D.stripe i w := by
  refine D.eq_of (by simp) (fun x => ?_) (by simp)
  simp

theorem stripe_mono (i) : Monotone (D.stripe i) := by
  intro u w h
  refine D.le_of le_rfl (fun x => ?_) (by simp)
  simp; split
  · exact h _
  · exact le_rfl

theorem stripe_sup (i u w) :
    D.stripe i (u ⊔ w) = D.stripe i u ⊔ D.stripe i w := by
  refine D.eq_of (by simp) (fun x => ?_) (by simp)
  simp; split <;> simp

def dress (i : ℕ) (f : Film) : D.U := D.stripe i (widthVec f)

@[simp] theorem dress_fst (i f) : (D.dress i f).1 = 0 := rfl
@[simp] theorem hi_dress (x i f) :
    D.hi x (D.dress i f) = if i = x.1 then width f x.2 else 0 := by
  rw [dress, hi_stripe, widthVec_apply]
@[simp] theorem lo_dress (x i f) : D.lo x (D.dress i f) = 0 := rfl

theorem bill_eq (i f) : D.bill i f = D.dress i f + rate f • D.H i :=
  D.up_eq ..

@[simp] theorem lo_bill (x i f) : D.lo x (D.bill i f) = 0 := rfl

theorem dress_nonneg (i f) : 0 ≤ D.dress i f := by
  refine D.le_of le_rfl (fun x => ?_) (by simp)
  simp; split
  · exact width_nonneg _ _
  · exact le_rfl

theorem bill_nonneg (i f) : 0 ≤ D.bill i f := by
  rw [D.bill_eq]
  exact add_nonneg (D.dress_nonneg ..) (smul_nonneg (rate_nonneg _) (D.H_nonneg _))

theorem dress_C (i a) : D.dress i (C a) = 0 :=
  D.eq_of rfl (by simp [width_C]) (by simp)

theorem dress_X (i x) : D.dress i (X x) = D.top (i,x) := by
  refine D.eq_of rfl ?_ (by simp)
  rintro ⟨j,y⟩
  simp [width_X]
  by_cases hi : i = j
  · subst j; simp [eq_comm]
  · simp [hi]

theorem dress_neg (i f) : D.dress i (-f) = D.dress i f :=
  D.eq_of rfl (by simp [width_neg]) (by simp)

theorem dress_add (i f g) : D.dress i (f+g) ≤ D.dress i f ⊔ D.dress i g := by
  refine D.le_of (by simp) (fun x => ?_) (by simp)
  rw [hi_sup,hi_dress,hi_dress,hi_dress]
  split
  · exact width_add_le f g _
  · simp

theorem dress_mul (i f g) : D.dress i (f*g) ≤ D.dress i f + D.dress i g := by
  refine D.le_of (by simp) (fun x => ?_) (by simp)
  rw [map_add,hi_dress,hi_dress,hi_dress]
  split
  · exact width_mul_le f g _
  · simp

theorem dress_pow (i f) (n : ℕ) : D.dress i (f ^ n) ≤ (n : ℝ) • D.dress i f := by
  induction n with
  | zero => simpa using (D.dress_C i 1).le
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ,add_smul (n:ℝ) 1 (D.dress i f),one_smul]
    exact (D.dress_mul ..).trans (add_le_add ih le_rfl)

end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Local
