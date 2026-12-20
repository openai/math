module
public import OAI.NumberTheory.EllipticRank.Rebase.Heat

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

open VF OAI.NumberTheory.RankCircuits.HX.Obj
theorem share_compl {p : HPrime} {a b} (r : SliceOK p a b) (G : Scale) :
    G.res (share p b (a*p.num)) = 1 - G.res (share p a b) := by
  rw [eq_sub_iff_add_eq',← Scale.res_add (r.share_mod _) (r.compl.share_mod _),
    (SliceOK.shell p r.1).add r.pos,SliceOK.share_shell p r.1,Scale.res_one]

namespace Sync
variable {z : Plates true} [Rooted z] {U} (u : Sync z U)
variable {p : HPrime} (hp : z.Has p) {x a b : ℝˢ}
include u hp

set_option maxHeartbeats 400000 in
theorem small_heat (hx : z.Slim x) (r : SliceOK p a b) (short : b ≤ 2*a)
    {h} (h₀ : 0 < h) (h₁ : h ≤ 1) (hh : 0 < z.G.res h) :
    z.heat p x (z.bind U p x) a b / z.B +
      z.heat p 1 ((z.bind U p 1).roll (z.B-z.G.res h)) a b / z.G.res h ≤
      (z.mass U * z.G.res (x+1+h)) * z.G.res (share p a b) := by
  have hwx := z.slim_width hx
  have hy : z.Width (x+1) := by trop
  have one : z.Width 1 := by trop
  let w := x+1+h
  have hw : z.Width w := by unfold w; trop
  rcases r.2.1.eq_or_lt with rfl|lt
  · rw [z.heat_zero hp hwx _ r.1,z.heat_zero hp one _ r.1,zero_div,zero_div,add_zero]
    exact mul_nonneg (mul_nonneg (z.mass_nonneg U) (by rtrop))
      (by rtrop [r.share_nonneg,r.share_le])
  obtain ⟨k,s,sa,sb,bnd,ex,e,mu⟩ :=
    z.recenter hp r lt short (w := w) (by unfold w; trop only [hx,h₀,h₁]) (by unfold w; trop only [hx,h₀,h₁])
  obtain ⟨m,D,di,df,cap,d⟩ :=
    u.capacity hp ex e hw (by unfold w; trop only [hx,h₀,h₁])
  let f y := (z.arc p y a b).comp (z.cut p w y)
  have xw : x ≤ w := by unfold w; linarith only [h₀]
  have yw : x+1 ≤ w := by unfold w; linarith only [h₀]
  have dx : D ≤ (f x).ker := by
    have gap : z.bar * s.b ≤ 1/2 := by
      have p₂ : 0 < 2*z.bar := by trop only
      rw [← one_div, le_div_iff₀ p₂] at bnd
      linarith only [bnd]
    have j := d x z.bar hwx xw (by trop only) le_rfl (by unfold w; rtrop only [hwx,gap,h₀,h₁])
    rw [sa,sb,z.arc_shift hp hwx r.1,
      show z.G.res z.bar = z.B by rfl,
      (z.free_Vy_dim hp _).kill, Hom.image_le] at j
    exact j
  have dy : (f (x+1)).image D ≤ (z.Vy (x+1) p).rollKer (z.B-z.G.res h) := by
    have bg : s.b ≤ 1/2 := by trop only [bnd]
    have half := mul_le_mul_of_nonneg_left bg h₀.le
    have j := d (x+1) h hy yw h₀.le (by trop only [h₁]) (by unfold w; rtrop only [half,h₀,h₁,hh,hy])
    rwa [sa,sb,z.arc_shift hp hy r.1,(z.free_Vy_dim hp _).im] at j
  have bp := z.B_pos
  have j := twin_bound hh (by unfold Params.B; rtrop only [h₀,h₁]) di df (u.free_bind hp hw).kill dx dy
  rw [(u.free_bind hp hw).dim,mul_div_cancel_left₀ _ bp.ne'] at j
  have l := j.trans cap
  rw [mu,Scale.res_mul (by trop only [hw]) (r.share_mod z.G), ← mul_assoc] at l
  refine le_trans (add_le_add ?_ ?_) l
  · unfold Plates.heat f
    rw [Hom.image_comp,u.cut hp hwx hw (by trop only [xw])]
  exact div_le_div_of_nonneg_right (u.second_reading hp hwx hw yw r.1 b _) hh.le

/-- Two arc readings share one budget: full bar at width `x` and
short bar at width one. -/
theorem twin_heat (hx : z.Slim x) (r : SliceOK p a b)
    {h : z.G.R} (h₀ : 0 < h) (h₁ : h < 1) :
    z.heat p x (z.bind U p x) a b / z.B +
      z.heat p 1 ((z.bind U p 1).roll (z.B-h)) a b / h ≤
      (z.mass U * (z.G.res x+1+h)) * z.G.res (share p a b) := by
  have hwx := z.slim_width hx
  have one : z.Width 1 := by trop
  let f a b := z.heat p x (z.bind U p x) a b / z.B +
    z.heat p 1 ((z.bind U p 1).roll (z.B-h)) a b / h
  refine spiral_res (f := f) (z.small_num hp) ?_ ?_ ?_ r
  · unfold f
    simp only [div_eq_mul_inv]
    legal
  · intro a b c r ab bc
    unfold f
    rw [add_add_add_comm _ _ (_ / _) (_ / _), ← add_div, ← add_div]
    exact add_le_add
      (div_le_div_of_nonneg_right (z.heat_add hp hwx _ r ab bc) z.B_pos.le)
      (div_le_div_of_nonneg_right (z.heat_add hp one _ r ab bc) h₀.le)
  · intro a b r s
    have j := u.small_heat hp hx r s (h := h.val) (by rtrop) (by rtrop) (by rwa [Scale.res_val])
    rw [Scale.res_val,show z.G.res (x+1+h.val) = z.G.res x+1+h by rtrop] at j
    exact j

omit u hp in
private theorem strip {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {a b m : K} (m₀ : 0 ≤ m) (h : ∀ x : K, 0 < x → x < 1 → a ≤ b + x*m) : a ≤ b := by
  by_contra! ba
  obtain ⟨x,x₀,hx⟩ := exists_between (show (0:K) < min 1 ((a-b)/(m+1)) from
    lt_min zero_lt_one (div_pos (sub_pos.mpr ba) (by linarith)))
  rw [lt_min_iff, lt_div_iff₀ (by linarith : 0 < m+1)] at hx
  linarith [h x x₀ hx.1]

theorem heat_bound (hx : z.Slim x) (r : SliceOK p a b) :
    z.heat p x (z.bind U p x) a b ≤
      z.B * (z.mass U * z.G.res x) * z.G.res (share p a b) := by
  rw [mul_assoc,← div_le_iff₀' z.B_pos]
  apply strip (z.mass_nonneg U)
  intro h h₀ h₁
  let c := a*p.num
  let T := (z.bind U p 1).roll (z.B-h)
  have hb : h ≤ z.B := h₁.le.trans (by unfold Params.B; rtrop)
  have one : z.Width 1 := by trop
  have d : T.dim/h = z.mass U := by
    unfold T
    rw [(u.free_bind hp one).dim_roll,max_eq_left (sub_nonneg.mpr hb),
      sub_sub_cancel,max_eq_left h₀.le,Scale.res_one,mul_one,mul_div_cancel_left₀ _ h₀.ne']
  have both : z.mass U ≤ z.heat p 1 T a b / h + z.heat p 1 T b c / h := by
    rw [← d,← add_div]
    exact div_le_div_of_nonneg_right (z.heat_compl hp one T r) h₀.le
  have base := u.twin_heat hp (show z.Slim 0 by trop) r.compl h₀ h₁
  rw [Scale.res_zero,share_compl r] at base
  have nn : 0 ≤ z.heat p 0 (z.bind U p 0) b c / z.B :=
    div_nonneg (Sub.dim_nonneg _) z.B_pos.le
  unfold T c at *
  linarith [u.twin_heat hp hx r h₀ h₁]

/-- Exact horizontal balance on middle-window binding. -/
theorem heat_eq (hx : z.Slim x) (r : SliceOK p a b) :
    z.heat p x (z.bind U p x) a b =
      z.B * (z.mass U * z.G.res x) * z.G.res (share p a b) := by
  apply le_antisymm (u.heat_bound hp hx r)
  have l := u.heat_bound hp hx r.compl
  rw [share_compl r] at l
  have w := z.slim_width hx
  have e := z.heat_compl hp w (z.bind U p x) r
  rw [(u.free_bind hp w).dim] at e
  linarith

theorem arc (hx : z.Slim x) (ha : 0 < a) (b) :
    (z.arc p x a b).image (z.bind U p x) ≤ z.bind U p x := by
  have w := z.slim_width hx
  have f := z.arc_on hp w ha
  rcases le_total b a with ba|ab
  · rw [f.of_le ba,Hom.image_le]
    intro _ _ _
    simp
  rcases le_total (a*p.num) b with cb|bc
  · rw [f.of_ge cb,image_identity]
  have r : SliceOK p a b := ⟨ha,ab,bc⟩
  rw [← Sub.leak_eq_zero,(f.proj b).leak, ← f.right,
    ← RadialView.slice,z.arc_step hp w ha ab bc le_rfl,
    ← Plates.heat, ← Plates.heat,u.heat_eq hp hx r,u.heat_eq hp hx r.compl,
    share_compl r,(u.free_bind hp w).dim]
  ring

end Sync
end OAI.NumberTheory.RankCircuits.Square
