module
public import OAI.NumberTheory.RankCircuits.Rectangle.Eval

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096

open OAI.NumberTheory.RankCircuits.HX.Obj
namespace Plates
variable {plain : Bool} (z : Plates plain)

theorem cold_balance {I : NSA.Obj.{0}} [z.G.Small I]
    (dim : ∀ {x}, z.Width x → (z.V x).dim = z.unit * z.G.res x)
    (band : ∀ {s t x}, z.Live s → t ≤ s → z.Width x →
      (z.res s t).comp (z.ev s x) = z.ev t x)
    (inc : ∀ {s x y}, z.Live s → z.Width x → z.Width y → x ≤ y →
      (z.ev s y).comp (z.vx x y 1) = z.ev s x)
    (balanced : ∀ {x} {s : I → Slot}, z.Width x → Legal s → (∀ i, z.Live (s i)) →
      (∀ i j, i ≠ j → (s i).Apart (s j)) →
      z.G.res x = Scale.sum (fun i => z.G.res (s i).mu) →
      (Hom.pi (fun i => z.ev (s i) x)).Surjective)
    {x} {s : I → Slot} (hx : z.Width x) (leg : Legal s) (live : ∀ i, z.Live (s i))
    (apart : ∀ i j, i ≠ j → (s i).Apart (s j)) :
    (Hom.pi (fun i => z.ev (s i) x)).range.dim =
      z.unit * min (z.G.res x) (Scale.sum (fun i => z.G.res (s i).mu)) := by
  have lm {t : I → Slot} (lt : Legal t) (h : ∀ i, z.Live (t i)) :
      Legal (fun i => z.G.res (t i).mu) :=
    Scale.legal_res_of_mod (by legal) (fun i => by trop [h i])
  have volume {t : I → Slot} (lt : Legal t) (h : ∀ i, z.Live (t i)) :
      (Πₕ i, z.X (t i)).dim = z.unit * Scale.sum (fun i => z.G.res (t i).mu) := by
    rw [dim_pi (fun i => z.X (t i)), ← Scale.sum_mul _ (lm lt h)]
    exact congrArg Scale.sum (funext (fun i => dim (h i).mu))
  have n := Scale.sum_nonneg (lm leg live) (fun i => by rtrop [live i])
  rcases le_or_gt (z.G.res x) 0 with w|w
  · have e := w.antisymm (by rtrop)
    rw [min_eq_left (w.trans n), ← dim hx]
    apply le_antisymm (Hom.rank_le_left _)
    rw [dim hx,e,mul_zero]
    exact Sub.dim_nonneg _
  rcases le_total (Scale.sum (fun i => z.G.res (s i).mu)) (z.G.res x) with k|k
  · obtain ⟨c,nc,vc,e⟩ : ∃ c : z.G.R, 0 ≤ c ∧ c ≤ 1 ∧
        c * z.G.res x = Scale.sum (fun i => z.G.res (s i).mu) :=
      ⟨_,div_nonneg n w.le,(div_le_one w).mpr k,div_mul_cancel₀ _ w.ne'⟩
    let y := c.val*x
    have hy : z.Width y := by unfold y; rtrop
    have l : y ≤ x := mul_le_of_le_one_left hx.1 vc
    have j := balanced hy leg live apart (by
      unfold y; rw [Scale.res_mul c.mod (by trop),Scale.res_val,e])
    rw [min_eq_right k,← volume leg live]
    refine le_antisymm (Hom.rank_le_right _) ((Hom.surjective_iff_dim_le_rank).mp ?_)
    have r : (Hom.pi (fun i => z.ev (s i) x)).comp (z.vx y x 1) = Hom.pi (fun i => z.ev (s i) y) := by
      ext a i
      rw [Hom.comp_apply,Hom.eval_pi,Hom.eval_pi,← Hom.comp_apply,inc (live i) hy hx l]
    rw [← r] at j
    intro _ a
    obtain ⟨b,rfl⟩ := j a
    exact ⟨_,(Hom.comp_apply ..).symm⟩
  have u := w.trans_le k
  obtain ⟨c,nc,vc,e⟩ : ∃ c : z.G.R, 0 < c ∧ c ≤ 1 ∧
      c * Scale.sum (fun i => z.G.res (s i).mu) = z.G.res x :=
    ⟨_,div_pos w u,(div_le_one u).mpr k,div_mul_cancel₀ _ u.ne'⟩
  let t (i) := Slot.mk (s i).I (c.val*(s i).t) (by rtrop) (s i).b_le
  have l (i) : t i ≤ s i := by
    simp [t,Slot.le_def,HB.subset]
    exact mul_le_of_le_one_left (by trop) vc
  have lt : Legal t := by unfold t; legal
  have h (i) := (live i).mono (l i)
  have v : z.G.res x = Scale.sum (fun i => z.G.res (t i).mu) := by
    rw [← e,← Scale.sum_mul _ (lm leg live)]
    apply congrArg Scale.sum; funext i
    rw [show (t i).mu = c.val*(s i).mu by simp [t,Slot.mu,Slot.ell,mul_assoc],
      Scale.res_mul c.mod (by trop [live i]),Scale.res_val]
  have j := (balanced hx lt h (by simpa [Slot.Apart,t] using apart) v).bijective
    (by rw [dim hx,volume lt h,v])
  rw [min_eq_left k,← dim hx]
  refine le_antisymm (Hom.rank_le_left _) (Hom.injective_iff_dim_le_rank.mp ?_)
  have r : (Hom.block (fun i => z.res (s i) (t i))).comp (Hom.pi (fun i => z.ev (s i) x)) =
      Hom.pi (fun i => z.ev (t i) x) := by
    ext a i
    rw [Hom.comp_apply,Hom.eval_block,Hom.eval_pi,Hom.eval_pi,← Hom.comp_apply,band (live i) (l i) hx]
  rw [← r] at j
  intro _ _ _ f
  exact j.1 (by rw [Hom.comp_apply,Hom.comp_apply,f])

end Plates

end OAI.NumberTheory.RankCircuits.Square
