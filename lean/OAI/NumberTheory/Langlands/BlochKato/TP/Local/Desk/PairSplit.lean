module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.Div
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.PinFare
public import OAI.NumberTheory.Langlands.BlochKato.TP.Joint
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.Tariff.Stack

/-! # Diagonal splitting between two distinct centers -/

@[expose] public section

noncomputable section

/-! ## Shaped panels and diagonal splits -/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open scoped ENNReal

open Pad Binomial MPoly MvPolynomial
namespace Desk

variable {D : Desk} {I : Band} {a c d : D.U} {w : ℝ} {v : D.R}
variable {F G : Shape D.B ℝ}

theorem panel_unary (hd : 0 ≤ d) (hw : 0 ≤ w) (I : Band) (a c) :
    panel (.unary D.B d) I a c w = D.B.ribbon I a (c - w • d) := by
  unfold panel Shape.unary
  rw [(Shape.flat_regular D.closed).pay_family (Shape.rate_smul hd) _ (I.lip_const w),
    Shape.flat_family,posPart_of_nonneg hw]
  simp only [add_sub_assoc]

/-- Diagonal splitting criterion. -/
theorem panel_triangle (hf : F.Regular) (hg : G.Regular)
    (hv : v ∈ D.B.ribbon I a c)
    (split : ∀ s t, 0 ≤ s → 0 ≤ t → s+t=w →
      v ∈ panel F I a c s ⊔ panel G I a c t) :
    v ∈ panel (F.triangle G) I a c w := by
  refine ⟨hv.1, fun J hj d u hd hu => mem_tri.mpr ⟨?_,?_,?_⟩⟩
  · rw [hf.zero]
    exact hv.2 J hj d hd
  · rw [hg.zero]
    exact hv.2 J hj d hd
  · intro s t hs ht hst
    have hle : s+t ≤ w := ((lt_max_iff.mp (hst.trans_le (hu _ J.lo_mem))).resolve_right
      (add_nonneg hs ht).not_gt).le
    have ht' : t ≤ w-s := by linarith
    obtain ⟨x,hx,y,hy,rfl⟩ := AddSubgroup.mem_sup.mp
      (split _ _ hs (ht.trans ht') (add_sub_cancel ..))
    rw [map_add]
    exact AddSubgroup.add_mem_sup (hx.2 J hj d s hd (fun _ _ => le_posPart _))
      (hy.2 J hj d t hd (fun _ _ => ht'.trans (le_posPart _)))

/-- Ability to split triangle panels. -/
structure Diagonal (F G : Shape D.B ℝ) : Prop where
  reg : (F.triangle G).Regular
  split {I : Band} : I.Pos → ∀ (a c : D.U) {s t}, 0 ≤ s → 0 ≤ t →
    panel (F.triangle G) I a c (s+t) ≤ panel F I a c s ⊔ panel G I a c t

end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Local

/-! ## Unary div panels -/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open scoped ENNReal

open Pad Binomial MPoly MvPolynomial
namespace Desk

variable (D : Desk) (x : Q)

/-- The div flag at an integral center. -/
abbrev jet (b : Intpt) := D.div (stamp x b)

theorem jet_regular (b) : (D.jet x b).Regular := D.div_regular _

theorem tariff_jet (b) :
    Tariff (D.jet x b) x.1 (stamp x b).f (D.top x + seedFee b • D.H x.1) 1 := by
  have h := D.tariff_div (stamp x b)
  simp only [stamp_n,Nat.cast_one,one_smul] at h
  exact h.mono (D.jet_regular x b) (add_le_add le_rfl (D.dust_stamp x b))

theorem tariff_stamp {F : Shape D.B ℝ} (hf : F.Regular) (b) :
    Tariff F x.1 (stamp x b).f (D.top x + seedFee b • D.H x.1) 0 := by
  refine (Tariff.base hf x.1 (stamp x b).int).mono hf ?_
  have h := D.bill_rod (stamp x b)
  simp only [stamp_n,Nat.cast_one,one_smul] at h
  exact h.trans (add_le_add le_rfl (D.dust_stamp x b))

@[simp] theorem wid_fare (i P) : D.wid x (D.fare i P) = 0 := by simp [wid_eq]

variable {D x} {I : Band} {a c : D.U} {s t : ℝ} {v : D.R}

theorem meet_curb (ha : D.lo x a = 0) (hv : v ∈ D.B.ribbon I a c)
    (hc : v ∈ D.curb x (D.lo x c - t)) :
    v ∈ D.B.ribbon I a (c - t • D.bot x) := by
  obtain ⟨d,hd,hr⟩ := curb_to_ribbon ha hc hv.1
  rw [sub_eq_add_neg, ← neg_smul t (D.bot x)]
  exact D.rmono (D.le_add_bot inf_le_left
    ((D.lo_mono x inf_le_right).trans (by rwa [← sub_eq_add_neg]))) (D.rinf hv hr)

theorem panel_origin (h : I.Pos) (ha : D.lo x a = 0) (ht : 0 ≤ t) (c) :
    panel (D.jet x 0) I a c t = D.B.ribbon I a (c - t • D.bot x) := by
  rw [jet,panel_div h (p := stamp x 0) ha ht,D.may_origin x ht]
  refine le_antisymm (fun _ hv => meet_curb ha hv.1 hv.2)
    (le_inf (D.rmono (sub_le_self _ (smul_nonneg ht (D.bot_nonneg x)))) ?_)
  intro v hv
  simpa using curb_ribbon ha hv

theorem gone_joint (h : I.Pos) (hp : D.Plate x a)
    (hv : v ∈ D.B.ribbon I a c) (S : Finset Intpt) (r : Intpt → ℝ)
    (hr : ∀ b ∈ S, 0 ≤ r b) (hw : D.wid x c ≤ ∑ b ∈ S, r b)
    (hm : ∀ b ∈ S, v ∈ D.may (stamp x b) (r b) (D.lo x c)) :
    v = 0 := by
  obtain ⟨u,hc,hu,rfl⟩ := stamp_joint hp.lo S r hr (curb_ribbon hp.lo hv)
    ⟨_,le_rfl,hv⟩ hm
  rw [wid_eq] at hw
  rw [kill_roof h hp hu hc (by linarith), mul_zero]

/-- At a nonzero center, uniqueness still holds when restricting to
a frequency subinterval by cutting from below. -/
theorem gone_origin (h : I.Pos) (hp : D.Plate x a) {b : Intpt} (hb : b ≠ 0)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hw : D.wid x c ≤ s+t)
    (hv : v ∈ D.B.ribbon I a (c - t • D.bot x))
    (hm : v ∈ D.may (stamp x b) s (D.lo x c)) : v = 0 := by
  classical
  apply gone_joint h hp (D.rmono (sub_le_self _ (smul_nonneg ht (D.bot_nonneg x))) hv)
    {b,0} (fun i => if i = b then s else t)
  · intro i _; split <;> assumption
  · simpa [hb,hb.symm]
  · simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, ite_true,
      ite_eq_right hb.symm, D.may_origin x ht]
    exact ⟨hm, by simpa using curb_ribbon hp.lo hv⟩

end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Local

/-! ## Diagonal splitting between two distinct centers -/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open scoped ENNReal

open Pad Binomial MPoly MvPolynomial
namespace Desk

variable {D : Desk} {x : Q} {I : Band} {a c : D.U} {w s t : ℝ} {b e : Intpt}

/-- Our only diagonal hypothesis here: exact triangles for unary flags. -/
def HasPairs (D : Desk) : Prop :=
  ∀ x b e, Diagonal (D.jet x b) (D.jet x e)

theorem pair_tri (diag : D.HasPairs) (hbe : b ≠ e)
    (hi : I.Pos) (hp : D.Plate x a) (hw : D.wid x c = w) (h0 : 0 ≤ w) :
    D.B.ribbon I a c ≤ panel ((D.jet x b).triangle (D.jet x e))
      I a (c + w • D.fare x.1 (pairFare b e)) w := by
  have hb := D.jet_regular x b
  have he := D.jet_regular x e
  have hf := (diag x b e).reg
  obtain ⟨hone,hx⟩ := tariff_pair hf (x := x) hbe
    (by simpa only [add_zero] using Tariff.triangle hb he zero_le_one le_rfl
          (D.tariff_jet x b) (D.tariff_stamp x he b))
    (by simpa only [zero_add] using Tariff.triangle hb he le_rfl zero_le_one
          (D.tariff_stamp x hb e) (D.tariff_jet x e))
  have := exhaust hf hi (hp.cuts hi) hone hx h0 hw
  rwa [smul_add, ← add_assoc,sub_add_cancel,smul_eq_mul,mul_one] at this

theorem pair_split (diag : D.HasPairs) (hbe : b ≠ e)
    (hi : I.Pos) (hp : D.Plate x a) (hw : D.wid x c = w)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s+t=w) :
    D.B.ribbon I a c ≤
      panel (D.jet x b) I a (c + w • D.fare x.1 (pairFare b e)) s ⊔
      panel (D.jet x e) I a (c + w • D.fare x.1 (pairFare b e)) t := by
  rw [← hst] at hw ⊢
  exact (pair_tri diag hbe hi hp hw (add_nonneg hs ht)).trans ((diag x b e).split hi _ _ hs ht)

end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Local
