module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock.Bench

/-!
# Issuing a row from a pivot

Readiness ensures tokens are small drivers fitting their rate.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock.Bench
open Binomial MPoly

variable {g : Speed} {ι R : Type} [CommRing R] (B : Bench g ι R)

structure Ready (f : Film) (X : Label) (F : ℝ) : Prop where
  integral : Integral f
  raw : rawCost f ≤ X
  nonneg : 0 ≤ X
  bounded : env B.read X ≤ pad (2*g.N*g.H)
  deg : 0 ≤ F

variable {B} {f : Film} {X : Label} {F J : ℝ}

lemma Ready.shift (h : B.Ready f X F) :
    B.r.shift (B.token f) ((B.part:ℝ) • env B.read X) := by
  apply B.r.laws.mono (B.v.shifts _ h.integral _ B.part_pos.le)
  rw [map_smul]
  exact smul_le_smul_of_nonneg_left (env_mono _ h.raw) B.part_pos'.le

lemma Ready.small (h : B.Ready f X F) : Small g B.r (B.token f) := by
  apply B.r.laws.mono h.shift
  refine (smul_le_smul_of_nonneg_left h.bounded B.part_pos'.le).trans ?_
  rw [← pad_mul, B.part_eq]
  exact pad_mono B.frame.token_small

lemma Ready.cap (h : B.Ready f X F) (J : ℝ) :
    B.shop.cap.has (B.token f) ((B.part:ℝ) • B.tag X F J false) := by
  refine ⟨B.r.laws.mono h.shift ?_,fun _ => ?_⟩
  · exact le_add_of_nonneg_right (pad_nonneg (mul_nonneg
      (mul_nonneg B.part_pos'.le h.deg) g.err_nonneg))
  · simp [tag]

variable {P : Goal ι R} {r : ℝ} {a : ℚ} {k : ℕ}

lemma issue (h : B.Ready f X F) (hj : 0 ≤ J)
    (ha : 0 < a) (ha' : a ≤ 1) (hk : B.Match a k)
    (hr : 1 ≤ r) (leak : (a:ℝ)*J ≤ r*g.pulse)
    (pivot : ∀ b W, B.shop.base ≤ W → P b W →
      W.has (B.token f ^ k) ((a:ℝ) • B.tag X F J b)) :
    B.shop.Earn r P (B.row f X F J) := by
  refine Shop.earn_pivot _ (hk.pos ha) (mul_nonneg B.part_pos'.le hj)
    (smul_nonneg B.part_pos'.le (B.tag_nonneg h.nonneg h.deg J)) ?_
    hr ?_ ?_ h.small (h.cap J) ?_
  · apply le_of_eq
    simp [tag,debt]
  · exact (Nat.cast_le (α := ℝ) |>.mpr (hk.le ha')).trans
      (le_mul_of_one_le_left (Nat.cast_nonneg _) hr)
  · rw [← mul_assoc, ← hk.cast]
    exact leak
  · intro b W hbase hP
    rw [← hk.cost]
    exact pivot b W hbase hP

lemma issue_plain (h : B.Ready f X F)
    (ha : 0 < a) (ha' : a ≤ 1) (hk : B.Match a k)
    (pivot : ∀ b W, B.shop.base ≤ W → P b W →
      W.has (B.token f ^ k) ((a:ℝ) • B.tag X F 0 b)) :
    B.shop.Earn 1 P (B.row f X F 0) :=
  issue h le_rfl ha ha' hk le_rfl (by simpa using g.pulse_pos'.le) pivot

/-- Payable proxy for a principal. -/
def Proxy (B : Bench g ι R) (P : Goal ι R)
    (f : Film) (a : ℚ) (X : Label) (F J : ℝ) : Prop :=
  ∃ y, B.r.Twin (B.v.write f a) y ∧
    ∀ b W, P b W → W.has y ((a:ℝ) • B.tag X F J b)

variable {X' : Label} {F' J' : ℝ}

lemma proxy_in (hf : Integral f) (hk : B.Match a k)
    (pay : ∀ b W, P b W → B.row f X F J b W) :
    B.Proxy P f a X F J :=
  ⟨_,hk.twin hf,fun b W h => hk.paid (pay b W h)⟩

lemma Proxy.mul {f' : Film} (h : B.Proxy P f a X F J)
    (h' : B.Proxy P f' a X' F' J')
    (hf : Integral f) (hf' : Integral f') (ha : 0 ≤ a) :
    B.Proxy P (f*f') a (X+X') (F+F') (J+J') := by
  obtain ⟨y,hy,py⟩ := h
  obtain ⟨y',hy',py'⟩ := h'
  refine ⟨_, (B.v.product _ _ hf hf' _ ha).trans (hy.mul hy'), ?_⟩
  intro b W hp
  rw [B.tag_add,smul_add]
  exact W.mul (py _ _ hp) (py' _ _ hp)

lemma Proxy.pow (h : B.Proxy P f a X F J)
    (hf : Integral f) (ha : 0 ≤ a) (n : ℕ) :
    B.Proxy P (f^n) a ((n:ℝ) • X) (n*F) (n*J) := by
  obtain ⟨y,hy,py⟩ := h
  refine ⟨_, (B.twin_pow hf ha n).trans (hy.pow n), ?_⟩
  intro b W hp
  rw [B.tag_smul,smul_comm,Nat.cast_smul_eq_nsmul]
  exact W.pow (py _ _ hp) n

lemma Proxy.mono (h : B.Proxy P f a X F J) (ha : 0 ≤ a)
    (hx : X ≤ X') (hd : F ≤ F') (hj : J' ≤ J) :
    B.Proxy P f a X' F' J' := by
  obtain ⟨y,hy,py⟩ := h
  exact ⟨y,hy,fun b W hp => W.mono (py _ _ hp)
    (smul_le_smul_of_nonneg_left (B.tag_mono hx hd hj) (Rat.cast_nonneg.mpr ha))⟩

lemma issue_proxy (h : B.Ready f X F')
    (ha : 0 < a) (ha' : a ≤ 1) (hk : B.Match a k)
    (pv : B.Proxy P f a X F 0) (hd : a*F+1 ≤ a*F') :
    B.shop.Earn 2 P (B.row f X F' 0) := by
  obtain ⟨y,hy,py⟩ := pv
  obtain ⟨c,_,hc,_,_,eq⟩ := (hk.twin h.integral).symm.trans hy
  have buy := Shop.earn_driver (s := B.shop) (small_of_zero _ _ hc)
  rw [show (2:ℝ)=1+1 by norm_num]
  apply buy.of_top.remember.trans
  refine issue_plain h ha ha' hk ?_
  intro b W _ hp
  rw [eq]
  exact W.mono (W.mul (py _ _ hp.1) hp.2) (B.tag_pay hd)

end OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock.Bench
