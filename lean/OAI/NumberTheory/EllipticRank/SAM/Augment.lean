module
public import OAI.NumberTheory.EllipticRank.SAM.Lead

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

namespace Convolution
open scoped Classical
open Hom

variable {I : NSA.Obj.{0}} [G.Small I]
variable {c : Clock G} {X Z : C.Obj}

private def fold (c : Clock G) (Z : C.Obj) : Stage Z c.N ⟶ₕ Z :=
  Hom.copi fun _ => Hom.id Z

private def cumulative (c : Clock G) (Z : C.Obj) :
    Stage Z c.N ⟶ₕ Stage Z c.N :=
  Hom.copi fun t => Hom.pi fun z => if hval t ≤ hval z then Hom.id Z else 0

private theorem cumulative_single (t p : c.Time) (ht : hval p = hval t + 1) :
    (cumulative c Z).comp (Hom.single (fun _ => Z) t) -
    (cumulative c Z).comp (Hom.single (fun _ => Z) p) = Hom.single (fun _ => Z) t := by
  ext x z
  simp only [cumulative]
  rw [copi_comp_single,copi_comp_single,sub_apply,El.eval_sub,eval_pi,eval_pi,eval_single]
  by_cases e : z = t
  · subst z
    have : ¬ hval p ≤ hval t := by standardize with ht; omega
    simp [this]
  · have h : hval t ≤ hval z ↔ hval p ≤ hval z := by standardize with ht e; omega
    simp [h,e]

namespace Good
variable {d : I → ℕˢ} {f : I → (X ⟶ₕ Z)}
variable {u : Beat c X} {v : Beat c Z} (h : Good c d f u v)
include h

private theorem folded (t : c.Lane) :
    (fold c Z).comp (ray c d f t) = ∑ₕ i, f i := by
  have ld := h.ld
  have lf := h.lf
  rw [ray, comp_sum]
  apply Hom.sum_congr; intro
  rw [← Hom.comp_assoc, fold,copi_comp_single,id_comp]

private theorem recovered (t p : c.Lane) (ht : hval p = hval t + 1) :
    (cumulative c Z).comp (ray c d f t) - (cumulative c Z).comp (ray c d f p) =
      ray c d f t := by
  have ld := h.ld
  have lf := h.lf
  unfold ray
  rw [comp_sum,comp_sum,←Hom.sum_sub]
  apply Hom.sum_congr; intro i
  have e : hval (c.encode (hval p + d i)) = hval (c.encode (hval t + d i)) + 1 := by
    rw [c.val_encode (c.lane_bound _ (h.bound i)),c.val_encode (c.lane_bound _ (h.bound i))]
    standardize with ht; omega
  ext x : 1
  simp only [sub_apply,comp_apply]
  simpa only [sub_apply,comp_apply] using Hom.congr (cumulative_single _ _ e) (f i x)

/-- Rank growth per additional input time: at least rank under
augmentation (sum of taps). That amount is visible summing outputs; on
adjacent-difference inputs output sum vanishes but recover previous rank. -/
theorem augment (U : X.Sub) :
    G.res c.T * (((∑ₕ i, f i).image U).dim) ≤
      ((conv c d f).image (Sub.pi fun _ => U)).dim := by
  have ld := h.ld
  have lf := h.lf
  let R := ray c d f
  let J (m : ℕˢ) := ⋁ₕ t : c.Lane, if hval t < m then (R t).image U else ⊥
  have lR : Legal R := ((legal_ray c).app ld).app lf
  have lJ : Legal J := by unfold J; legal
  let z := ((∑ₕ i, f i).image U).dim

  have pref (m) (t : c.Lane) (ht : hval t < m) : (R t).image U ≤ J m := by
    simpa only [ite_eq_left ht] using Sub.le_join
      (fun t : c.Lane => if hval t < m then (R t).image U else ⊥) t

  have step (m) (hm : m < c.T) : z ≤ (J (m+1)).dim - (J m).dim := by
    have a : z ≤ ((fold c Z).image (J (m+1))).dim := by
      obtain ⟨t,ht⟩ : ∃ t : c.Lane, hval t < m+1 := by
        standardize with hm; exact ⟨⟨m,hm⟩,by simp⟩
      rw [show z = ((((fold c Z).comp (R t)).image U)).dim by rw [h.folded]]
      rw [image_comp]; exact Sub.dim_mono (image_mono _ (pref _ _ ht))
    have b : J m ≤ (cumulative c Z).image (J (m+1) ⊓ (fold c Z).ker) := by
      refine Sub.join_le ?_
      intro t; split
      · next ht =>
        obtain ⟨p,hp⟩ : ∃ p : c.Lane, hval p = hval t + 1 := by
          standardize with ht hm; exact ⟨⟨_,by omega⟩,rfl⟩
        have t' : hval t < m+1 := by standardize with ht; omega
        have p' : hval p < m+1 := by standardize with hp ht; omega
        intro s y hy
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
        refine mem_image.mpr ⟨R t x - R p x, ?_, ?_⟩

        · rw [Sub.mem_inf,mem_ker]
          refine ⟨Sub.sub_mem _ (pref _ _ t' (mem_image_of_mem _ hx))
            (pref _ _ p' (mem_image_of_mem _ hx)), ?_⟩
          rw [apply_sub, ← comp_apply, ← comp_apply, h.folded,h.folded,sub_self]
        · rw [apply_sub, ← comp_apply, ← comp_apply, ← Hom.sub_apply,h.recovered t p hp]
      · exact bot_le
    have c' := (Sub.dim_mono b).trans (dim_image_le ..)
    linarith only [a,c',(fold c Z).dim_inf_ker_add_image (J (m+1))]

  rw [h.conv_image]
  have start := (J 0).dim_nonneg
  calc
    _ = Scale.sum fun _ : HFin c.T => z := by rw [Scale.sum_const,hcard_hFin]
    _ ≤ Scale.sum fun t : HFin c.T => (J (hval t+1)).dim - (J (hval t)).dim :=
      Scale.sum_mono (by legal) (by legal) fun t => step (hval t) (by standardize; exact t.isLt)
    _ = (J c.T).dim - (J 0).dim := Legal.sum_step (f:=fun i => (J i).dim) (by legal) _
    _ ≤ _ := (sub_le_self _ start).trans (Sub.dim_mono (Sub.join_mono (by intro t; split; exact le_rfl; exact bot_le)))

end Good
end Convolution
end OAI.NumberTheory.EllipticRank.SAM
