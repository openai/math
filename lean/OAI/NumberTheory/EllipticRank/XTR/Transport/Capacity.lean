module
public import OAI.NumberTheory.EllipticRank.XTR.Transport.Reading
public import OAI.NumberTheory.EllipticRank.XTR.Transport.Descent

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

def loss (x : V.Sector × V.Sector) := p.space.dim - x.1.lo.leak x.2.hi

theorem len_loss (a) : (p.image a).dim ≤ p.loss (p.trimBy a) :=
  le_sub_iff_add_le.mpr (p.payLow _ (p.leaf a))

theorem span_tighten (a b c) : (p.strict a b c).1 ≤ p.h :=
  sup_le (sup_le inf_le_left inf_le_left) inf_le_left

theorem jam_weaken (a b c) : p.l ≤ (p.strict a b c).2 :=
  le_inf le_sup_left le_sup_left

theorem cover_loss (a b c) :
    p.space.dim - (p.image a ⊔ p.image b ⊔ p.image c).dim ≤ p.loss (p.strict a b c) := by
  have k x : (p.h ⊓ x).lo ≤ p.sector.up (p.image x) := by rw [p.read]; exact le_sup_left
  apply sub_le_sub_left
  apply (Sub.leak_anti_right _ (p.jam_weaken a b c).2).trans
  exact p.payHigh _ (sup_le_sup (sup_le_sup (k _) (k _)) (k _))

theorem intersection_loss (a b c) :
    (p.image a ⊓ p.image b).dim ≤ p.loss (p.strict a b c) := by
  apply le_sub_iff_add_le.mpr
  exact (add_le_add le_rfl (Sub.leak_mono_left (p.span_tighten a b c).1 _)).trans
    (p.payLow _ (inf_le_inf (p.leaf _) (p.leaf _)))

theorem rawBase : 0 < G.res (v.raw p.h p.l).val := by
  have h := p.flow_pos
  rw [F, flow, lt_div_iff₀ (dim_pos p.live),zero_mul] at h
  exact h

theorem rawLarge :
    G.Mod (v.raw p.h p.l).val ∧ 0 < v.raw p.h p.l ∧ ¬ G.Tiny (v.raw p.h p.l).val := by
  have m := v.raw_mod (bound_tight p.th) (bound_tight p.tl)
  rtrop only [m,p.rawBase,v.fine]

theorem space_pos : 0 < p.space.dim := by
  have g := p.rawLarge.2.1
  rw [raw,lt_div_iff₀ v.unit_pos,zero_mul,← p.room] at g
  exact g

theorem loss_ratio {x} (m : p.Near 5 x) :
    (p.loss x / p.space.dim).val =ₐ[G.v] (p.drop x).val := by
  have k := v.raw_mod (bound_tight m.t₁) (bound_tight m.t₂)
  have e : p.loss x / p.space.dim = 1 - v.raw x.1 x.2 / v.raw p.h p.l := by
    rw [loss,raw,raw,← p.room,div_div_div_cancel_right₀ v.unit_pos.ne',
      sub_div,div_self p.space_pos.ne']
  rw [e,drop,F,flow,flow,div_div_div_cancel_right₀ (dim_pos p.live).ne']
  obtain ⟨a,_,b⟩ := p.rawLarge
  rw [Scale.R.val_sub,Scale.R.val_one,Scale.R.val_div,
    ← Scale.res_div k a b,← Scale.res_one (G := G),← Scale.res_sub G.mod_one (by trop only [k,a,b])]
  exact Scale.res_approx (by trop only [k,a,b])

variable {T : Scale} (lo : QS 100 ≤ T) (hi : T ≤ QS 509999900)
include lo hi

theorem len_rule {a} (ha : tokens a) :
    ((p.image a).dim / p.space.dim).val ≤ₐ[T.v] Q 0 * (v.mass a).val := by
  have u := p.label 2 ha
  have m : p.Near 5 (p.trimBy a) := (p.idle 5).mix (p.wide_near u).R
  have lt := div_le_div_of_nonneg_right (p.len_loss a) p.space_pos.le
  rtrop only [lt,p.loss_ratio m,p.len_price lo hi u,(p.budget lo hi).1]

theorem direct_rule {a b c}
    (u : p.Label 2 a) (w : p.Label 2 b) (z : p.Label 2 c)
    (ta : T.Tiny (1 - v.mass (a ⊔ b ⊔ c)).val)
    (tb : T.Tiny (v.mass (a ⊓ b)).val)
    (tc : T.Tiny (v.mass ((a ⊔ b) ⊓ c)).val) :
    T.Tiny ((p.space.dim - (p.image a ⊔ p.image b ⊔ p.image c).dim) / p.space.dim).val ∧
    T.Tiny ((p.image a ⊓ p.image b).dim / p.space.dim).val := by
  have m : p.Near 5 (p.strict a b c) := (p.span_near u w z).mix (p.jam_near u w)
  have k {e} (n : 0 ≤ e) (l : e ≤ p.loss (p.strict a b c)) :
      T.Tiny (e / p.space.dim).val := by
    rtrop only [div_nonneg n p.space_pos.le, div_le_div_of_nonneg_right l p.space_pos.le,
      p.loss_ratio m,p.channel lo hi u w z ta tb tc,(p.budget lo hi).1]
  exact ⟨k (sub_nonneg.mpr (Sub.dim_le _)) (p.cover_loss ..),
    k (Sub.dim_nonneg _) (p.intersection_loss ..)⟩

end Plateau
end OAI.NumberTheory.RankCircuits.XTR.Vertical
