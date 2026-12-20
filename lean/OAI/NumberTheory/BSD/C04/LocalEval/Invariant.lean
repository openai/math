module

public import OAI.NumberTheory.BSD.C04.LocalEval.Midpoint
import OAI.NumberTheory.BSD.C03.LocalTensor
import OAI.NumberTheory.BSD.Cat.LinkCut

/-!
# Consequences of shift invariance at a monoidal place

States have shift-invariant lengths; consequently in a bundle interval,
subobject and quotient have equal midpoint defect. Also zero-defect
lemmas for direct summands of intervals.
-/

public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Function

namespace OAI.NumberTheory.BSD.AC.BarePlace

variable {A : AC} {v : A.BarePlace} {X Y : A.C.Obj} {w : A.C.Obj → ℝ}
  {r s t : ℝ}

section
variable [A.Tensor] [v.IsMonoidal]

theorem StateLaw.invariant (h : v.StateLaw w) : v.Invariant w := by
  intro t X hx
  rw [h.iso (((v.shiftUnit t).app X).trans (Obj.braid ..)), h.bundle hx]
  change w X * A.unit.rank = w X
  simp

theorem StateLaw.midDefect_sub_eq_quot (h : v.StateLaw w) (ht : 0 ≤ t)
    (B : A.Bundle) (U : (v.R t B).Cut) :
    v.midDefect w t U.sub = v.midDefect w t U.quot := by
  rw [h.midDefect_sub h.invariant ht, h.midDefect_quot ht]

namespace Eval
variable [EvalGap] (e : v.Eval)

theorem invariant : v.Invariant e.slice.wt := e.midLaw.invariant

theorem wt_SH (hx : v.IsLocal X) (t : ℝ) :
    e.slice.wt ((v.SH t).obj X) = e.slice.wt X := e.invariant t hx

theorem len_SH_cut (hx : v.IsLocal X) (t : ℝ) (U : X.Cut) :
    e.slice.len ((v.SH t).cut U) = e.slice.len U :=
  e.baseLaw.wt_SH_cut e.invariant hx t U

theorem gap_SH_cut (hx : v.IsLocal X) (t : ℝ) (U V : X.Cut) :
    e.slice.gap ((v.SH t).cut U) ((v.SH t).cut V) = e.slice.gap U V := by
  rw [Slice.gap_eq, ← AddFun.cut_inf, len_SH_cut e hx, len_SH_cut e hx, Slice.gap_eq]

theorem wt_red_sub
    (hs : 0 ≤ s) (hr : 0 ≤ r) (h : t = s + r) (hrt : r ≤ t)
    (hx : TF X) (U : ((v.red t).obj X).Cut) :
    e.slice.wt ((v.red s).obj U.sub) =
      e.slice.len U - e.slice.len ((v.shorter hrt X).map U) :=
  e.baseLaw.wt_red_sub e.invariant hs hr h hrt hx U

theorem midDefect_sub (ht : 0 ≤ t) (B : A.Bundle) (U : (v.R t B).Cut) :
    v.midDefect e.slice.wt t U.sub =
      e.slice.len U - 2 * e.slice.len ((v.shorter (half_le_self ht) B.obj).map U) :=
  e.baseLaw.midDefect_sub e.invariant ht B U

theorem midDefect_sub_eq_quot (ht : 0 ≤ t) (B : A.Bundle) (U : (v.R t B).Cut) :
    v.midDefect e.slice.wt t U.sub = v.midDefect e.slice.wt t U.quot :=
  e.midLaw.midDefect_sub_eq_quot ht B U

end Eval
end

/-! ## Retracts -/

theorem BaseLaw.midDefect_iso (h : v.BaseLaw w) (t : ℝ) (i : X ≅ₒ Y) :
    v.midDefect w t X = v.midDefect w t Y := by
  rw [midDefect, midDefect, h.iso ((v.red _).mapIso i), h.iso i]

theorem BaseLaw.midDefect_short (h : v.BaseLaw w) (t : ℝ)
    {Z : A.C.Obj} {f : X ⟶ₒ Y} {g : Y ⟶ₒ Z}
    (hy : v.IsLocal Y) (hs : f.Short g)
    (hi : Injective ((v.red (t/2)).map f)) :
    v.midDefect w t X + v.midDefect w t Z = v.midDefect w t Y := by
  have hr := (v.red (t/2)).map_rexact hs.rexact
  have hsh : ((v.red (t/2)).map f).Short ((v.red (t/2)).map g) :=
    ⟨hi, hr.1, hr.2⟩
  unfold midDefect
  rw [← h.short hy hs, ← h.short (v.isLocal_red ..) hsh]
  ring

theorem Killed.retract (hy : v.Killed t Y) (i : X ⟶ₒ Y) (p : Y ⟶ₒ X) (h : p ∘ₒ i = X.id) :
    v.Killed t X :=
  hy.of_injective i (show LeftInverse p i from DFunLike.congr_fun h).injective

section
variable [A.Tensor]

theorem MidLaw.midDefect_retract (hw : v.MidLaw w) (ht : 0 < t) (hy : v.Killed t Y)
    (i : X ⟶ₒ Y) (p : Y ⟶ₒ X) (h : p ∘ₒ i = X.id) :
    v.midDefect w t X ≤ v.midDefect w t Y := by
  have hi : Injective i := (show LeftInverse p i from DFunLike.congr_fun h).injective
  have mr : LeftInverse ((v.red (t/2)).map p) ((v.red (t/2)).map i) := by
    have e := (v.red (t/2)).map_comp p i
    rw [h, AddFun.map_id] at e
    exact DFunLike.congr_fun e.symm
  have hs : i.Short i.range.proj := ⟨hi, i.range.ker_proj.symm, i.range.proj_surjective⟩
  rw [← hw.midDefect_short t hy.isLocal hs mr.injective]
  exact le_add_of_nonneg_right (hw.midDefect_nonneg ht (hy.quot _))

namespace Eval
variable [EvalGap] [v.IsMonoidal] (e : v.Eval)

theorem midDefect_retract_R (ht : 0 < t) (B : A.Bundle)
    (i : X ⟶ₒ v.R t B) (p : v.R t B ⟶ₒ X) (h : p ∘ₒ i = X.id) :
    v.midDefect e.slice.wt t X = 0 :=
  le_antisymm
    ((e.midLaw.midDefect_retract ht (v.killed_R ..) i p h).trans_eq (e.baseLaw.midDefect_R ht.le B))
    (e.midDefect_nonneg ht ((v.killed_R ..).retract i p h))

theorem wt_tens_of_retract_R (ht : 0 < t) (B : A.Bundle)
    (i : X ⟶ₒ v.R t B) (p : v.R t B ⟶ₒ X) (h : p ∘ₒ i = X.id)
    (hy : v.Killed t Y) :
    t * e.slice.wt (X ⊗ₒ Y) = e.slice.wt X * e.slice.wt Y :=
  e.wt_tens_of_zero ht ((v.killed_R ..).retract i p h) hy (e.midDefect_retract_R ht B i p h)

end Eval
end
end OAI.NumberTheory.BSD.AC.BarePlace
