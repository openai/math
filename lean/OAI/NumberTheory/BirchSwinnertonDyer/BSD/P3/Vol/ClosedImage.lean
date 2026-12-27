module

public import OAI.NumberTheory.BirchSwinnertonDyer.Compact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Sequential


@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter
open scoped ENNReal Topology

namespace BSD.P3.Vol
open Probe Probe.RAb

variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜]


variable {X Y : P.RAb} {A : Gauge X} {B : Gauge Y}

namespace Gauge

/-- Lifting cost: target radius `t`, source radius `s`. -/
def liftCost (A : Gauge X) (B : Gauge Y) (f : X ⟶ Y) (s t : ℝ) : ℝ≥0∞ :=
  h ((imageSubobject f).part ⊓ B.ball t) ((A.ball s).image f)

theorem liftCost_eq (f : X ⟶ Y) (s t : ℝ) :
    A.liftCost B f s t =
      h ((B.ball t).preimage f) ((kernelSubobject f).part + A.ball s) := by
  rw [liftCost, Subobject.part_image, ← Part.image_preimage, h_image,
    Part.preimage_image, Subobject.part_kernel, add_comm]
  rfl

variable {f : X ⟶ Y}

namespace IsLC

variable [P.Saturated]

/-! ### Necessity -/

omit [P.Saturated] in
private theorem liftCost' (f : X ⟶ Y) (s t : ℝ) :
    A.liftCost B f s t =
      h ((B.ball t).preimage (image.ι f)) ((A.ball s).image (factorThruImage f)) := by
  rw [← h_image_of_mono _ _ (image.ι f), Part.image_preimage, ← Part.image_comp,
    image.fac, liftCost, ← Subobject.part_image, imageSubobject_mono (image.ι f)]

theorem liftCost_ne_top (hA : A.IsLC) (hB : B.IsLC) (hc : LCClosed (imageSubobject f))
    {s : ℝ} (hs : 0 < s) (t : ℝ) : A.liftCost B f s t ≠ ⊤ := by
  rw [liftCost']
  exact (hB.induced (image.ι f) ((hB.isClosed_iff _).mpr hc)).h_ball_pos
    (hA.lc.vol_image_ne_bot _ (hA.finiteVol hs).ne_bot) t

theorem liftCost_tendsto (hA : A.IsLC) (hB : B.IsLC) (hc : LCClosed (imageSubobject f))
    {s : ℝ} (hs : 0 < s) :
    Tendsto (A.liftCost B f s) (𝓝[>] 0) (𝓝 0) := by
  show Tendsto (fun t => A.liftCost B f s t) _ _
  simp only [liftCost']
  exact (hB.induced (image.ι f) ((hB.isClosed_iff _).mpr hc)).tendsto_zero
    (hA.lc.vol_image_ne_bot _ (hA.finiteVol hs).ne_bot)

/-! ### Sufficiency: shear estimate for the correction -/

private theorem liftCost_all (hA : A.IsLC) (hB : B.IsLC) {a b : ℝ}
    (hb : 0 < b) (hab : A.liftCost B f a b ≠ ⊤)
    (s : ℝ) (hs : 0 < s) (t : ℝ) :
    A.liftCost B f s t ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (h_triangle_inf _ (B.ball b) _)
  rw [ENNReal.add_ne_top]
  refine ⟨ne_top_of_le_ne_top (hB.h_ball_pos (hB.finiteVol hb).ne_bot t)
    (h_mono_left inf_le_right _), ?_⟩
  apply ne_top_of_le_ne_top _ ((h_triangle _ ((A.ball a).image f) _).trans
    (add_le_add (h_mono_left (inf_le_inf inf_le_left le_rfl) _) (h_image_le ..)))
  exact ENNReal.add_ne_top.mpr ⟨hab, hA.h_ball_pos (hA.finiteVol hs).ne_bot a⟩

section
omit [P.Saturated]

private theorem shear (B : Gauge Y) (M : Subobject Y) (F : Y.Part) {r t u v : ℝ}
    (hu : 0 < u) (ht : 0 ≤ t) (hr : t + u + u ≤ r) (hv : u + u ≤ v) :
    h (B.cl M.part ⊓ B.ball t) (F + B.ball v) + h (M.part ⊓ B.ball u) F ≤
      h (M.part ⊓ B.ball r) F := by
  let M' := M.part ⊓ B.ball (t+u)
  let N := M.part ⊓ B.ball u
  have hcl : B.cl M.part ⊓ B.ball t ≤ M' + B.ball u := by
    rintro U z ⟨hz,hz'⟩
    have h := B.cl_le _ hu hz
    rw [Part.add_apply] at h ⊢
    refine h.mono ?_
    rintro V a ⟨x,y,hx,hy,e⟩
    refine ⟨x,y,⟨hx,?_⟩,hy,e⟩
    simpa only [← e, add_sub_cancel_right] using B.sub_mem ht hu.le ((B.ball t).res a hz') hy
  have hF : F - N + B.ball u ≤ F + B.ball v := by
    have e : -N ≤ B.ball u := (Part.neg_mono inf_le_right).trans (B.neg_ball _).le
    rw [sub_eq_add_neg, add_assoc]
    exact add_le_add le_rfl ((add_le_add e le_rfl).trans
      ((B.add_ball hu.le hu.le).trans (B.ball_mono hv)))
  have hM : M' + N ≤ M.part ⊓ B.ball r :=
    le_inf ((add_le_add inf_le_left inf_le_left).trans M.part_add_self.le)
      ((add_le_add inf_le_right inf_le_right).trans
        ((B.add_ball (add_nonneg ht hu.le) hu.le).trans (B.ball_mono hr)))
  apply le_trans _ ((h_shear M' N F).trans (h_mono_left hM F))
  refine add_le_add ((h_mono hcl hF).trans ?_) le_rfl
  simpa only [h_self, add_zero] using h_add_add_le M' (B.ball u) (F-N) (B.ball u)

private def Step (A : Gauge X) (B : Gauge Y) (f : X ⟶ Y) (s t v : ℝ) (η : ℝ≥0∞) : Prop :=
  h (B.cl (imageSubobject f).part ⊓ B.ball t)
    ((A.ball s).image f + B.ball v) ≤ η

private theorem exists_step {s : ℝ} (hs : 0 < s) (hf : A.liftCost B f s 1 ≠ ⊤)
    {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ t > 0, t ≤ s ∧ ∀ v > 0, Step A B f s t v η := by
  let c := A.liftCost B f s
  let d := ⨅ u > (0:ℝ), c u
  have hd : d ≠ ⊤ := ne_top_of_le_ne_top hf (iInf₂_le _ zero_lt_one)
  obtain ⟨r,hr'⟩ := iInf_lt_iff.mp (show d < η + d by rw [add_comm]; exact ENNReal.lt_add_right hd hη.ne')
  obtain ⟨hr,hc⟩ := iInf_lt_iff.mp hr'
  let t := min s (r/3)
  have ht : 0 < t := lt_min hs (by positivity)
  refine ⟨t,ht,min_le_left ..,fun v hv => ?_⟩
  let u := min t (v/2)
  have hu : 0 < u := lt_min ht (by positivity)
  have hr' : t+u+u ≤ r := by
    linarith [show t ≤ r/3 from min_le_right .., show u ≤ t from min_le_left ..]
  have hv' : u+u ≤ v := by linarith [show u ≤ v/2 from min_le_right ..]
  exact le_of_lt (lt_of_add_lt_add_right
    (((shear B (imageSubobject f) _ hu ht.le hr' hv').trans_lt hc).trans_le
      (add_le_add le_rfl (show d ≤ c u from iInf₂_le u hu))))

end

/-! ### Sufficiency: tower of lifts -/

variable {U : P.C}

omit [P.Saturated] in
private theorem lift_loc {C : X.Part} {D : Y.Part} {z : Y U}
    (h : (C.image f + D).has z) :
    Loc (fun a => ∃ x, C x ∧ D (Y.res a z - f x)) := by
  refine ((Part.add_apply ..).mp h).bind ?_
  rintro V a ⟨p,q,hp,hq,e⟩
  refine ((Part.image_apply ..).mp hp).mono ?_
  rintro W b ⟨x,hx,e'⟩
  exact ⟨x,hx,by simpa [← e, e'] using D.res b hq⟩

private def Good (B : Gauge Y) (f : X ⟶ Y) (t : ℝ) (z : (X.prod Y) U) : Prop :=
  B.cl (imageSubobject f).part z.2 ∧ B.ball t (z.2 - f z.1)

private def Move (A : Gauge X) (s : ℝ) (z z' : (X.prod Y) U) : Prop :=
  z'.2 = z.2 ∧ A.ball s (z'.1 - z.1)

omit [P.Saturated] in
private theorem Step.cost {s t v : ℝ} {η : ℝ≥0∞} (hs : Step A B f s t v η)
    {z : (X.prod Y) U} (hz : Good B f t z) :
    cost (fun a => ∃ z', Good B f v z' ∧ Move A s ((X.prod Y).res a z) z') ≤ η := by
  have hx : (imageSubobject f).part (f z.1) := by
    rw [Subobject.part_image]
    exact Part.mem_image _ trivial
  have hy : (B.cl (imageSubobject f).part ⊓ B.ball t).has (z.2 - f z.1) :=
    ⟨(B.isGroup_cl (imageSubobject f).isGroup_part).sub hz.1 (B.le_cl _ hx), hz.2⟩
  refine le_trans cost_loc ((cost_mono ?_).trans ((cost_le_h _ hy).trans hs))
  intro V a ha
  refine (lift_loc ha).mono ?_
  rintro W b ⟨w,hw,h⟩
  let c := b ≫ a
  refine ⟨(X.res c z.1 + w,Y.res c z.2),
    ⟨(B.cl _).res c hz.1, ?_⟩, rfl, ?_⟩
  · simpa [c, ← sub_sub] using h
  · simpa [prod_res,c]

private theorem lift_seq (hA : A.IsLC) (hB : B.IsLC)
    (s t : ℕ → ℝ) (η : ℕ → ℝ≥0∞) (hs : ∀ n, 0 ≤ s n) (hs' : Summable s)
    (ht : ∀ n, t n ≤ s n)
    (step : ∀ n, Step A B f (s n) (t n) (t (n+1)) (η n))
    (z : (X.prod Y) U) (hz : Good B f (t 0) z) :
    (imageSubobject f).part.cost z.2 ≤ ∑' n, η n := by
  refine (cost_mono ?_).trans (cost_seq (fun _ => (X.prod Y).toPre)
    (fun n _ => Good B f (t n))
    (fun n _ => Move A (s n))
    η z ?_ ?_ (fun n _ _ => (step n).cost) hz)
  · rintro V a ⟨w,hw,hg,hm⟩
    have e (n) : (w n).2 = Y.res a z.2 := by
      induction n with
      | zero => rw [hw]; rfl
      | succ n ih => exact (hm n).1.trans ih
    obtain ⟨x,hx⟩ := A.complete.exists_hasLim (fun n => (w n).1) s hs hs'
      (fun n => (hm n).2)
    have eq : f x = Y.res a z.2 := by
      refine (hA.continuous hB f).hasLim hx ?_
      intro r hr
      filter_upwards [hs'.tendsto_atTop_zero.eventually (ge_mem_nhds hr)] with n hn
      rw [← e n]
      exact B.ball_mono ((ht n).trans hn) (hg n).2
    rw [← eq, Subobject.part_image]
    exact Part.mem_image _ trivial
  · rintro n V W a p ⟨h,h'⟩
    exact ⟨(B.cl _).res a h, by simpa [prod_res] using (B.ball _).res a h'⟩
  · rintro n V W a p q ⟨h,h'⟩
    exact ⟨congrArg (Y.res a) h, by simpa [prod_res] using (A.ball _).res a h'⟩

theorem closed_of_liftCost (hA : A.IsLC) (hB : B.IsLC) {a b : ℝ}
    (hb : 0 < b) (hab : A.liftCost B f a b ≠ ⊤) :
    LCClosed (imageSubobject f) := by
  apply (hB.isClosed_iff _).mp
  apply h_eq_zero.mp
  by_contra hn
  obtain ⟨η,hη,hsum⟩ := ENNReal.exists_pos_sum_of_countable' hn ℕ
  let s (n : ℕ) : ℝ := (1/2)^n
  have hs (n) : 0 < s n := by dsimp [s]; positivity
  choose t ht hts step using (fun n => exists_step (hs n)
    (liftCost_all hA hB hb hab _ (hs n) 1) (hη n))
  refine hsum.not_ge (h_le fun U y hy => Part.cost_le_loc ?_)
  have h := B.cl_le _ (ht 0) hy
  rw [Subobject.part_image] at h
  refine (lift_loc h).mono ?_
  rintro V u ⟨x,-,hx⟩
  exact lift_seq hA hB s t η (fun n => (hs n).le) summable_geometric_two hts
    (fun n => step n _ (ht _)) (x,Y.res u y) ⟨(B.cl _).res u hy, hx⟩

theorem closed_image_iff_liftCost (hA : A.IsLC) (hB : B.IsLC)
    (f : X ⟶ Y) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    LCClosed (imageSubobject f) ↔ A.liftCost B f s t ≠ ⊤ :=
  ⟨fun hc => liftCost_ne_top hA hB hc hs t, closed_of_liftCost hA hB ht⟩

theorem closed_image_iff_preimage (hA : A.IsLC) (hB : B.IsLC) (f : X ⟶ Y) :
    LCClosed (imageSubobject f) ↔
      ∃ s > 0, ∃ t > 0,
        h ((B.ball t).preimage f) ((kernelSubobject f).part + A.ball s) ≠ ⊤ := by
  simp only [← liftCost_eq]
  exact ⟨fun hc => ⟨1,zero_lt_one,1,zero_lt_one,liftCost_ne_top hA hB hc zero_lt_one 1⟩,
    fun ⟨_,_,_,ht,h⟩ => closed_of_liftCost hA hB ht h⟩

theorem closed_image_of_h (hA : A.IsLC) (hB : B.IsLC) {s t : ℝ}
    (ht : 0 < t) (hf : h ((B.ball t).preimage f) (A.ball s) ≠ ⊤) :
    LCClosed (imageSubobject f) := by
  apply closed_of_liftCost (a := s) hA hB ht
  rw [liftCost_eq]
  exact ne_top_of_le_ne_top hf (h_anti_right _ (Part.le_add_r ..))

end IsLC
end Gauge

/-! ### Compact images and sums -/

variable [P.Saturated]

namespace LCCompact

theorem closed_image (hX : LCCompact X) (hY : LC Y) (f : X ⟶ Y) :
    LCClosed (imageSubobject f) :=
  hX.lc.isLC.closed_image_of_h hY.isLC zero_lt_one
    (hX.h_ne_top (hX.lc.isLC.finiteVol zero_lt_one).ne_bot _)

theorem closed_mk (hX : LCCompact X) (hY : LC Y) (f : X ⟶ Y) [Mono f] :
    LCClosed (Subobject.mk f) := by
  rw [← imageSubobject_mono]
  exact hX.closed_image hY f

theorem closed_sub (hX : LC X) {S : Subobject X} (hS : LCCompact (S : P.RAb)) :
    LCClosed S := by
  simpa using hS.closed_mk hX S.arrow

theorem push {S : Subobject X} (hS : LCCompact (S : P.RAb)) (hY : LC Y) (f : X ⟶ Y) :
    LCCompact (S.push f : P.RAb) :=
  hS.imageSub hY (S.arrow ≫ f)

theorem cokernel (hX : LCCompact X) (hY : LCCompact Y) (f : X ⟶ Y) :
    LCCompact (cokernel f) :=
  hY.of_epi ((hY.lc.closed_image_iff f).mp (hX.closed_image hY.lc f)) (cokernel.π f)

instance : (LCCompact (P := P)).IsClosedUnderKernels where
  kernels_le := by
    rintro _ ⟨f,s,hs,hX,hY⟩
    exact (kernel hX hY.lc f).iso ((limit.isLimit _).conePointUniqueUpToIso hs)

instance : (LCCompact (P := P)).IsClosedUnderCokernels where
  cokernels_le := by
    rintro _ ⟨f,s,hs,hX,hY⟩
    exact (cokernel hX hY f).iso ((colimit.isColimit _).coconePointUniqueUpToIso hs)

end LCCompact

example : Abelian (LCCompact (P := P)).FullSubcategory := inferInstance

instance : PreservesFiniteLimits (LCCompact (P := P)).ι :=
  have := (LCCompact (P := P)).preservesKernels_ι
  Functor.preservesFiniteLimits_of_preservesKernels _

instance : PreservesFiniteColimits (LCCompact (P := P)).ι :=
  have := (LCCompact (P := P)).preservesCokernels_ι
  Functor.preservesFiniteColimits_of_preservesCokernels _


omit [P.Saturated] in
private theorem pull_push_eq (S : Subobject X) (f : X ⟶ Y) :
    (S.push f).pull f = S ⊔ kernelSubobject f := by
  apply Subobject.part_injective
  rw [Subobject.part_pull, Subobject.part_push, Part.preimage_image,
      Subobject.part_sup, Subobject.part_kernel]
  rfl

theorem LC.closed_sup (hX : LC X) {S T : Subobject X}
    (hS : LCClosed S) (hT : LCCompact (T : P.RAb)) : LCClosed (S ⊔ T) := by
  have h := hX.closed_pull (cokernel.π _) _ ((hT.push hS (cokernel.π S.arrow)).closed_sub hS)
  rw [pull_push_eq, ker_coker_sub] at h
  rwa [sup_comm]

theorem LC.closed_push_of_kernel (hX : LC X) (hY : LC Y)
    (q : X ⟶ Y) [Epi q] (hk : LCCompact (kernelSubobject q : P.RAb))
    {S : Subobject X} (hS : LCClosed S) : LCClosed (S.push q) := by
  rw [← hX.closed_pull_iff hY q, pull_push_eq]
  exact hX.closed_sup hS hk

end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
