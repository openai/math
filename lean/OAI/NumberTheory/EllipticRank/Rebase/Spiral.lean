module
public import OAI.NumberTheory.EllipticRank.Rebase.Contract
public import OAI.NumberTheory.EllipticRank.Rebase.Budget
public import OAI.NumberTheory.RankCircuits.VF.ArcSlot

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

open VF

theorem spiral_res {G : Scale} {p : HPrime} (num : G.Mod p.num)
    {f : ℝˢ → ℝˢ → G.R} (lf : Legal f) {slope : G.R}
    (subadd : ∀ a b c, SliceOK p a c → a ≤ b → b ≤ c → f a c ≤ f a b + f b c)
    (short : ∀ a b, SliceOK p a b → b ≤ 2*a →
      f a b ≤ slope * G.res (share p a b))
    {a b : ℝˢ} (r : SliceOK p a b) :
    f a b ≤ slope * G.res (share p a b) := by
  have e {x y} (s : SliceOK p x y) :
      (f x y).val ≤ₐ[G.v] slope.val * share p x y ↔ f x y ≤ slope * G.res (share p x y) := by
    rw [← Scale.res_le_iff (f x y).mod (slope.mod.mul (s.share_mod G)),
      Scale.res_mul slope.mod (s.share_mod G),Scale.res_val,Scale.res_val]
  exact (e r).mp (spiral num le_rfl lf slope.mod subadd
    (fun x y s h => (e s).mpr (short x y s h)) r)

namespace Params

/-- Width to cover rebased trial, still leaving room above in raw trial. -/
@[trop_unfold] def Slim (z : Params) (x : ℝˢ) := 0 ≤ x ∧ x ≤ z.ledge
end Params

namespace Plates
variable (z : Plates true) [Rooted z]

theorem loft_mod : z.d.Mod z.loft := by
  have d : z.d.v = z.bigger.v := by
    unfold Params.d
    rw [Rooted.roomy (z := z)]
    rfl
  trop

theorem slim_width {x} (hx : z.Slim x) : z.Width x := by trop [z.loft_mod]

theorem small_num {p} (hp : z.Has p) : z.G.Mod p.num := by
  trop [Rooted.prime_small hp]

theorem recenter {p} (hp : z.Has p) {a b} (r : SliceOK p a b)
    (ab : a < b) (short : b ≤ 2*a) {w : ℝˢ} (hw : 0 < w) (w₂ : w ≤ z.ledge^2) :
    ∃ (k : ℤˢ) (s : Slot),
      s.a = a*p.num^k ∧ s.b = b*p.num^k ∧ s.b ≤ (2*z.bar)⁻¹ ∧
      z.Extra s ∧ w = s.t * p.log ∧ s.mu = w * share p a b := by
  obtain ⟨k,pos,lo,hi⟩ := slide p r.pos (show 0 < (2*z.bar)⁻¹ by trop)
  obtain ⟨s,left,right,t⟩ := slot_exists (mul_pos r.1 pos)
    (mul_lt_mul_of_pos_right ab pos)
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right short pos.le)
    (div_pos hw p.log_pos)
  rw [← right] at lo hi
  have scale : share p s.a s.b = share p a b := by
    rw [share,left,right,mul_div_mul_right _ _ pos.ne']; rfl
  have e : w = s.t*p.log := by rw [t,div_mul_cancel₀ _ p.log_pos.ne']
  refine ⟨k,s,left,right,lo,?_,e,by rw [← scale,e,slot_share]⟩
  unfold Params.Extra
  trop [Rooted.prime_small hp]

end Plates

end OAI.NumberTheory.RankCircuits.Square
