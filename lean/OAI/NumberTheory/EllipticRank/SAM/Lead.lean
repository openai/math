module
public import OAI.NumberTheory.EllipticRank.SAM.Fourier
public import OAI.NumberTheory.RankCircuits.NSA.RSumMore

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}
variable {c : Clock G} {X Z : C.Obj} {I : NSA.Obj.{0}} [G.Small I]
open scoped Clock Classical
open Hom

theorem sum_eq_mul_ravg [Nonempty I] (f : I → G.R) (h : Legal f := by legal) :
    Scale.sum f = G.res (hcard I) * ravg f := by
  have := G.small_hFinite I
  have hpos : 1 ≤ (hcard I : ℝˢ) := by
    have n : Nonempty I := inferInstance
    standardize with n this
    exact_mod_cast Nat.card_pos (α:=I)
  rw [ravg,rexpect_unif h,mul_div_cancel₀]
  rtrop [G.small_mod I]

/-- After the convolution rank comparison between T inputs and N
frequencies, the small deficit (lost lanes) is negligible. -/
theorem Clock.lost {x y : G.R} (h : G.res c.T * x ≤ G.res c.N * y)
    (hx : x ≼ₐ[c.d] 1) : x ≤ₐ[c.d] y := by
  have a : G.res c.T = G.res c.N - (G.res c.M)^2 := by
    rw [c.T_trigger, Scale.res_sub, Scale.res_pow] <;> rtrop
  have e : G.res c.N * (x-y) ≤ (G.res c.M)^2 * x := by
    rw [a] at h; linarith only [h]
  rtrop

namespace Convolution.Good
variable {d : I → ℕˢ} {f : I → (X ⟶ₕ Z)}
variable {u : Beat c X} {v : Beat c Z} (h : Good c d f u v)
include h

theorem early (j : I) (hz : d j = 0) (hl : ∀ i, i ≠ j → d i ≠ 0)
    (s t : c.Lane) (le : hval s ≤ hval t) :
    (Hom.eval _ (c.encode (hval s))).comp (ray c d f t) =
      if s = t then f j else 0 := by
  have ld := h.ld
  have lf := h.lf
  have key (i) (e : c.encode (hval s) = c.encode (hval t + d i)) :
      s = t ∧ d i = 0 := by
    have a : hval s < c.N := by
      have := c.lane_bound s (h.bound i)
      standardize with this; omega
    have b := congrArg hval e
    rw [c.val_encode a,c.val_encode (c.lane_bound _ (h.bound _))] at b
    generalize d i = n at *
    standardize with le b; omega
  rw [ray,comp_sum, Hom.sum_eq_single j]
  · by_cases e : s = t
    · subst t; rw [ite_eq_left rfl,hz,show hval s + 0 = hval s by standardize; simp]
      ext; simp (disch := licit)
    rw [ite_eq_right e]
    ext; simp only [comp_apply,eval_apply,zero_apply]
    exact eval_single_of_ne fun n => e (key j n).1
  intro i hi; ext
  simp only [comp_apply,eval_apply,zero_apply]
  exact eval_single_of_ne fun n => hl i hi (key i n).2

theorem conv_image (U : X.Sub) :
    (conv c d f).image (Sub.pi fun _ => U) = ⋁ₕ t, (ray c d f t).image U := by
  have ld := h.ld
  have lf := h.lf
  rw [conv,image_copi_pi]

/-- Leading-term rank: unique zero delay gives triangular rank lower bound. -/
theorem leading (j : I) (hz : d j = 0) (hl : ∀ i, i ≠ j → d i ≠ 0)
    (U : X.Sub) (hu : u.Stable U) :
    G.res c.T * ((f j).image U).dim ≤ G.res c.N *
      ravg fun z => ((tuned c v d f z).image U).dim := by
  have ld := h.ld
  have lf := h.lf
  have a := h.bound_dim U hu
  rw [h.conv_image, sum_eq_mul_ravg _, hcard_hFin] at a
  apply le_trans _ a
  have k : (Scale.sum fun _ : c.Lane => ((f j).image U).dim) = _ :=
    Scale.sum_const _
  rw [hcard_hFin] at k
  rw [← k]
  refine Sub.peel (fun s => hval s) _ _ ?_
  intro s
  refine ⟨Z, Hom.eval _ (c.encode (hval s)), ?_, ?_⟩
  · intro t ne le
    rw [Hom.image_le, ker, ←preimage_comp, h.early j hz hl s t (hnatCast_le.mp le),
      ite_eq_right ne]
    intro _ _ _; simp
  rw [←image_comp,h.early j hz hl s s le_rfl, ite_eq_left rfl]

end Convolution.Good

end OAI.NumberTheory.EllipticRank.SAM
