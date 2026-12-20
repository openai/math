module
public import OAI.NumberTheory.EllipticRank.XTR.Transport.Network

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096
variable {G H : Scale} {κ : HX.Sig G} {C : HX G κ} {κ₂ : HX.Sig H} {E : HX H κ₂}
variable {V : E.Obj} {O : C.Obj} (v : Vertical ledgerD V O)

open ScaleSeq

namespace Plateau
variable {v} {tokens : V.Sector → Prop} (p : Plateau v tokens)

def drop (x : V.Sector × V.Sector) := 1 - v.flow x.1 x.2 / p.F
def coef := (1 + p.F) / p.F

theorem flow_pos : 0 < p.F := by linarith [p.flow_big]
theorem coef_range : 0 ≤ p.coef ∧ p.coef ≤ 3 := by
  have h := p.flow_pos
  unfold coef; constructor
  · positivity
  rw [div_le_iff₀ h]; linarith [p.flow_big]

theorem pay {x} (u : p.Near 5 x) :
    p.drop x ≤ p.coef *
      (p.A * (p.P x.1 - p.P p.h) + p.B * (p.Qfee x.2 - p.Qfee p.l) + 2*rent G) := by
  have h := p.tangent_weak u
  have i : p.drop x = p.coef * (p.volume p.s - p.volume x) := by
    unfold drop coef volume
    change _ = _ * (p.F / _ - _)
    have := p.flow_pos
    field_simp
  rw [i]
  apply mul_le_mul_of_nonneg_left _ p.coef_range.1
  rw [energy,energy] at h
  change p.volume p.s + p.A * p.P p.h + p.B * p.Qfee p.l ≤ _ at h
  linarith only [h]

variable {T : Scale} (lo : QS 100 ≤ T) (hi : T ≤ QS 509999900)
include lo hi

theorem budget :
    T ≤ G ∧ T.Tiny (rent G).val ∧ T.Mod p.A.val ∧ T.Mod p.B.val := by
  have c := v.coarse
  have a := p.Ar; have b := p.Br
  unfold fineRate at a b
  have k := rent_dust c
  unfold ledgerD at c
  rtrop

theorem fair {x} (u : p.Near 5 x)
    (tiny : T.Tiny (p.excess x).val) :
    (p.drop x).val ≤ₐ[T.v] 0 := by
  have t : T.Tiny (p.P x.1 - p.P p.h).val ∧ T.Tiny (p.Qfee x.2 - p.Qfee p.l).val := by
    unfold excess at tiny
    rtrop only [tiny]
  rtrop only [t,p.pay u,p.coef_range,p.budget lo hi]

/-- Anchor high by spanning; low by pinching overlap. -/
def strict (a b c) := ((p.span a b c).1,(p.jam a b).2)

theorem channel {a b c}
    (u : p.Label 2 a) (w : p.Label 2 b) (z : p.Label 2 c)
    (ta : T.Tiny (1 - v.mass (a ⊔ b ⊔ c)).val)
    (tb : T.Tiny (v.mass (a ⊓ b)).val)
    (tc : T.Tiny (v.mass ((a ⊔ b) ⊓ c)).val) :
    (p.drop (p.strict a b c)).val ≤ₐ[T.v] 0 := by
  apply p.fair lo hi ((p.span_near u w z).mix (p.jam_near u w))
  have e : p.excess (p.strict a b c) ≤ p.excess (p.span a b c) + p.excess (p.jam a b) := by
    simp only [strict,excess]; trop
  change T.Tiny (p.excess (p.strict a b c)).val
  rtrop only [e.trans (p.protocol u w z),ta,tb,tc,p.budget lo hi,p.excess_nn (p.strict a b c)]

def trimBy (a) := (p.h, p.l ⊔ a)

omit lo hi in
theorem charge_len {a} (u : p.Label 2 a) :
    p.drop (p.trimBy a) ≤ G.res (Q 0) * v.mass a + 6 * rent G := by
  have m := (p.narrow_near u).R
  have n := (p.wide_near u).R
  have z := u.diag.R
  have c := (p.price_comp (a := p.l) (b := a) p.zl z.z₂ m.z₂ n.z₂).2
  have nn : 0 ≤ p.Qfee (p.l ⊓ a) := add_nonneg (p.nn m.z₂) (v.mass_nn _)
  have qa : p.Qfee a = v.mass a := by simp [Qfee,low,u.zero]
  have h : p.Near 5 (p.trimBy a) := (p.idle 5).mix n
  apply (p.pay h).trans
  simp only [trimBy, sub_self, mul_zero, zero_add, mul_add]
  apply add_le_add
  · have b : p.coef * p.B ≤ G.res (Q 0) := by
      apply (mul_le_mul p.coef_range.2 p.Br.2 p.Br.1 (by norm_num)).trans
      have := p.cost_pos
      unfold fineRate at *
      linarith only [this]
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right b (v.mass_nn _)).trans' (by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg p.coef_range.1 p.Br.1)
      linarith only [c,nn,qa])
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [p.coef_range.2]) (rent_nn v.coarse)

theorem len_price {a} (u : p.Label 2 a) :
    (p.drop (p.trimBy a)).val ≤ₐ[T.v] Q 0 * (v.mass a).val := by
  have c := v.coarse; unfold ledgerD at c
  have e : (G.res (Q 0)).val * (v.mass a).val =ₐ[T.v] Q 0 * (v.mass a).val := by
    have e : (G.res (Q 0)).val =ₐ[T.v] Q 0 := by rtrop [p.budget lo hi]
    change T.Tiny (_ - _)
    rw [← sub_mul]
    rtrop only [e,v.mass_nn a,v.mass_le a]
  rtrop only [e,lo,c,p.budget lo hi,p.charge_len u]

end Plateau
end OAI.NumberTheory.RankCircuits.XTR.Vertical
