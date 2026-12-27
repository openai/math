module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.MH.Clean
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Step

/-!
# Attaching a weight

A short exact sequence attaches a pure graded quotient of weight
strictly larger than previous weights. If we have stepwise exactness
for all filtrations, the new complex is clean.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Function

namespace BSD.Plate.DG.MH
open Hodge

variable {A B C : DG} {i j k : ℤ}
variable [Module ℂ A] [A.Linear ℂ] [Module ℂ B] [B.Linear ℂ]
  [Module ℂ C] [C.Linear ℂ]
variable {M : A.MH} {N : B.MH} {O : C.MH}

/-- Attaching a quotient supported at a higher weight. -/
structure Attach (M : A.MH) (N : B.MH) (O : C.MH) (f : A.Hom B) (g : B.Hom C) (r : ℤ) : Prop where
  ses : SES f g
  lf : f.Linear ℂ
  lg : g.Linear ℂ
  w (n) : ExactStep f g (M.W n) (N.W n) (O.W n)
  f_step (p) : ExactStep f g (M.F p) (N.F p) (O.F p)
  g_step (q) : ExactStep f g (M.G q) (N.G q) (O.G q)
  weight : O.OneWeight r
  high {i : ℤ} : r-1 ≤ i → M.W i = ⊤

namespace Attach

variable {f : A.Hom B} {g : B.Hom C} {r : ℤ}
variable (a : M.Attach N O f g r)
include a

theorem swap : M.swap.Attach N.swap O.swap f g r :=
  ⟨a.ses,a.lf,a.lg,a.w,a.g_step,a.f_step,a.weight.swap,a.high⟩

theorem left : M.Into N f where
  w i _ := (a.w i).left _
  f i _ := (a.f_step i).left _
  g i _ := (a.g_step i).left _

theorem right : N.Into O g where
  w i _ := (a.w i).right _
  f i _ := (a.f_step i).right _
  g i _ := (a.g_step i).right _

theorem top (e : r ≤ i) : N.W i = ⊤ := by
  refine top_le_iff.mp (fun y _ => ?_)
  obtain ⟨z,hz,gz⟩ := show g y ∈ (N.W i).map g by simp [(a.w i).push,a.weight.top e]
  obtain ⟨x,hx⟩ := (a.ses.exact (y-z)).mp (by rw [map_sub,gz,sub_self])
  rw [← sub_add_cancel y z,← hx]
  exact (N.W i).add_mem ((a.w i).left _ (by rw [a.high (by omega)]; exact Sub.mem_top)) hz

theorem cut (i) : N.W i = ⊤ ∨ O.W i = ⊥ :=
  (le_or_gt r i).imp a.top a.weight.bot

/-- Key filtration shift for the connecting map. -/
theorem connect : O.coh.Into M.coh a.ses.δ where
  w n := by
    refine fun x hx => map_decal (W := O.W) (X := M.W) a.ses.δ ?_ x hx
    intro i y hy _
    by_cases e : n-i < r
    · rw [a.weight.bot e,Sub.hIm_bot,Sub.mem_bot] at hy
      simp [hy]
    · rw [a.high (by omega)]
      simp
  f i _ := (a.f_step i).δ_mem a.ses
  g i _ := (a.g_step i).δ_mem a.ses

theorem strict (ho : O.Clean) :
    M.coh.hodge.Strict N.coh.hodge f.H where
  toInto := a.left.coh
  lifts_w _ := Back.decal (W := M.W) (X := N.W) (fun i =>
    (a.w i).left_back a.ses (by rw [a.weight i]; split <;> simp))
  lifts_f i := (a.f_step i).left_back a.ses (ho.f i)
  lifts_g i := (a.g_step i).left_back a.ses (ho.g i)

theorem strong (hm : M.Clean) :
    N.coh.hodge.Strong O.coh.hodge g.H where
  toInto := a.right.coh
  lifts_w _ := Back.decal_cleaved a.cut
  lifts_f i := (a.f_step i).right_back a.ses (hm.f i)
  lifts_g i := (a.g_step i).right_back a.ses (hm.g i)
  lifts_wf _ i := Back.decal_inf_cleaved a.cut ((a.f_step i).right_back a.ses (hm.f i))
  lifts_wg _ i := Back.decal_inf_cleaved a.cut ((a.g_step i).right_back a.ses (hm.g i))

theorem adapted (hm : M.Clean) (ho : O.Clean) (p) : (N.F p).Adapted :=
  (a.f_step p).adapted a.ses (hm.f p) (ho.f p)
    ((a.connect.strong ho.good hm.good (map_add _)).lifts_f p)

theorem clean (hm : M.Clean) (hn : N.Regular) (ho : O.Clean) : N.Clean where
  good := Hodge.triangle (f := a.lf.H.map) (g := a.lg.H.map)
    (δ := (a.ses.triangle.δ_linear a.lf a.lg).map)
    hm.good hn.coh ho.good (a.strict ho) (a.strong hm) a.connect
    (by symm; rw [← LinearMap.exact_iff]; exact a.ses.les.middle)
    (by symm; rw [← LinearMap.exact_iff]; exact a.ses.les.right)
    (by symm; rw [← LinearMap.exact_iff]; exact a.ses.les.left)
  f := a.adapted hm ho
  g := a.swap.adapted hm.swap ho.swap

end Attach

/-! ## Induction over the weight filtration -/

/-- A step of the weight filtration with induced filtrations. -/
def stage (M : A.MH) (r) : (M.W r).dg.MH :=
  M.sub (M.W r)

/-- The associated graded with induced filtrations. -/
def graded (M : A.MH) (r) : (M.gr r).MH :=
  (M.stage r).map _ ((M.W r).π_linear (M.W (r-1)) ℂ)

theorem Bounded.stage (b : M.Bounded) (r) : (M.stage r).Bounded :=
  b.sub (M.W r)

theorem Bounded.graded (b : M.Bounded) (r) : (M.graded r).Bounded :=
  (b.stage r).map _ ((M.W r).π_linear (M.W (r-1)) ℂ) (Sub.surjective_π _ _)

variable {r : ℤ}

theorem weight_graded (m : Monotone M.W) (r) :
    (M.graded r).OneWeight r := by
  intro n
  change (M.W r).layerSub (M.W (r-1)) (M.W n) = _
  split
  · exact Sub.layerSub_top_of_le (m ‹_›)
  · exact Sub.layerSub_bot_iff.mpr (inf_le_right.trans (m (by omega)))

theorem attach_stage (m : Monotone M.W) (r) :
    (M.stage (r-1)).Attach (M.stage r) (M.graded r)
      (Sub.inclusion (m (by omega))) ((M.W r).π (M.W (r-1))) r where
  ses := Sub.ses_inclusion _
  lf := Sub.inclusion_linear ℂ _
  lg := Sub.π_linear _ _ _
  w _ := ⟨fun _ => .rfl,rfl⟩
  f_step _ := ⟨fun _ => .rfl,rfl⟩
  g_step _ := ⟨fun _ => .rfl,rfl⟩
  weight := weight_graded m r
  high e := top_le_iff.mp fun x _ => m e x.property

theorem clean_graded_iff (b : M.Bounded) :
    (M.graded r).Clean ↔ (M.gr r).Pure r (M.grF r) (M.grG r) :=
  let h := weight_graded (M := M) b.w_mono r
  ⟨h.pure,h.clean (b.graded r)⟩

namespace IsMHC

theorem clean_graded (h : M.IsMHC) (r) : (M.graded r).Clean :=
  (clean_graded_iff h.bounded).mpr (h.pure r)

theorem step (h : M.IsMHC) (c : (M.stage (r-1)).Clean) : (M.stage r).Clean :=
  (attach_stage h.w_mono r).clean c (h.bounded.stage r).toRegular (h.clean_graded r)

theorem clean_stage (h : M.IsMHC) (r) : (M.stage r).Clean := by
  obtain ⟨m,hm⟩ := h.w_bot
  rcases le_total r m with e|e
  · exact M.clean_sub_bot _ (le_bot_iff.mp ((h.w_mono e).trans hm.le))
  · induction r, e using Int.leInduction with
    | base => exact M.clean_sub_bot _ hm
    | succ i _ ih =>
      apply h.step
      rwa [add_sub_cancel_right]

/-- The theorem for mixed Hodge complexes. -/
theorem clean (h : M.IsMHC) : M.Clean := by
  obtain ⟨r,e⟩ := h.w_top
  exact (M.clean_sub_top _ e).mp (h.clean_stage r)

end IsMHC
end BSD.Plate.DG.MH

end OAI.NumberTheory.BirchSwinnertonDyer
