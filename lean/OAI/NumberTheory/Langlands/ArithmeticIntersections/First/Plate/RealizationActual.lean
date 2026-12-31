module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Hit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.RealizationScreenBands
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Plate.Run
import OAI.NumberTheory.Langlands.InkBand
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.BandShoot
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Bin

/-! # Generic slots literally give the cuts for the digit-map kernels

No nominal extension beyond image needed: these step slots, whenever the
profile fits, have exactly the congruence specification in predicates as
in `RealizationInterval`. This also relates them to the shots.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Plate

open ArithmeticGeometry.Langlands

open OrdFrame EN

variable [Fire]
  {o : OrdFrame} {B : Base} {T : PlaceTower} {C : GField → ℝ}
  {N : Sky o.kit B.R} [B.Regular] [N.Good]
  (P : Plate N T C)
  {n : ℕ} (m : o.Axes) (w : o.Width) (f : Profile (T.K n).G)

local notation "K" => T.K n

/-- Slot as a cut on the primal tape. -/
abbrev eye :=
  (P.console.ink (P.machine.slot K m w f)).state

section
variable {p : Nat.Primes} (v : AbovePrime (T.K n) p) (H : ℝ) (U : o.Width)
local notation "ι" => views T n p v

abbrev Clear := U.Pure p ∧ Precise U (slotIdeal ι f 0 H)

abbrev pupil :=
  (cameras P.screen n p v).read (vecRep K m U) (slot ι m U f H)

local notation "R" => Band.reduce (bandWorld T N n) (P.eye m w f) v.val H

structure Kernel : Prop where
  model : (o.digit p (vecRep K m U)).valid (slot ι m U f H)
  digit : InSegment (vecLab K m U) H (P.pupil m f v H U)
  size : lon (P.pupil m f v H U) = H * (m.r K * f.mass)
  segment : InSegment (vecLab K m w) H R
  length : lon R = H * (m.r K * f.mass)
  kernel {y} : InSegment (vecLab K m w) H y →
    (Emit _ (readMap K m w U) y (P.pupil m f v H U) ↔ Emits (vecLab K m w) y R)

end

structure Image : Prop where
  cut : IsCut (vecLab K m w) (P.eye m w f)
  codim : lon (P.eye m w f) = m.r K * f.mass
  height : N.height (P.eye m w f) = P.machine.h (P.machine.slot K m w f)
  finite : N.height (P.eye m w f) < ⊤
  clear {p : Nat.Primes} (v : AbovePrime (T.K n) p) (H : ℝ) :
    0 ≤ H → ∃ U : o.Width, Clear f v H U
  kernel {p : Nat.Primes} (v : AbovePrime (T.K n) p) (H : ℝ) : 0 ≤ H →
    ∀ U, Clear f v H U → P.Kernel m w f v H U

structure Actual : Prop where
  image {n : ℕ} (m w) (f : Profile (T.K n).G) :
    f.Step → f.mass ≤ Width.w w → P.Image m w f
  shot {n : ℕ} (m w) (b : Bin (T.K n)) (hw : b.h * Real.log 2 < Width.w w) :
    P.eye m w b.profile = P.screen.shot ⟨⟨_,b,m,w⟩,hw⟩

variable [BoxBranchAPI] [ReadTheory] [N.Grouped] [B.R.Grouping] [B.R.GroupingEval]
  (full : P.machine.Full)
include full

lemma image (hf : f.Step) (hw : f.mass ≤ w.w) : P.Image m w f := by
  have c := P.console.ink_cut (P.machine.slot K m w f)
  have size : lon (P.eye m w f) = m.r K * f.mass :=
    (P.console.ink_rank _).trans ((full.slot_rank hf).trans (by rw [min_eq_right hw]))
  refine ⟨c,size,P.console.ink_height _,(P.console.ink_height _).trans_lt (full.slot_fin hf),
    fun v H h => ((bar_good hf).larger h).exists,?_⟩
  intro p v H ht U hx
  let L := P.console.disk v
  let r := bar (views T n p v) f
  have h : L.Works r := ⟨P.run trivial v, bar_good hf⟩
  have face : P.pupil m f v H U = (L.face (L.entry r m U 0 H)).state :=
    (h.face_read ht hx).symm
  refine ⟨slot_valid _ m U hf ht, face.symm ▸ L.face_segment ht _,?_,
    P.console.reduce_segment v c ht,
    (P.console.reduce_lon v c ht).trans (congrArg (H * ·) size),?_⟩
  · rw [face,Disk.face_lon]
    refine (h.fit m (U := U) (by rwa [sub_zero]) ht).trans ?_
    rw [sub_zero, bar_size]
  · intro y hy
    have e : Band.reduce (bandWorld T N n) (P.eye m w f) v.val H =
        (L.face (L.entry r m w 0 H)).state :=
      (P.console.reduce_ink v _ H).trans
        (congrArg (fun z => (L.face z).state) (P.strip full le_rfl v hf hw ht))
    rw [e]
    exact (h.entry_test ht hx y).trans (and_iff_right hy.low) |>.symm

lemma actual : P.Actual where
  image m w f := P.image m w f full
  shot {n} m w b hw := by
    have fits : b.profile.mass ≤ w.w := by
      calc
        _ ≤ b.μ := b.mass ▸ le_mul_of_one_le_left b.profile.mass_nonneg
          (by exact_mod_cast Module.finrank_pos (R := ℚ) (M := T.K n))
        _ ≤ _ := (mul_le_mul_of_nonneg_left
          (b.narrow.trans (by linarith [Real.log_two_gt_d9])) b.h_pos.le).trans hw.le
    have h := P.image m w _ full b.step fits
    have g := P.candidate b m w hw
    obtain ⟨p,v,u⟩ := g.passes
    refine P.console.unique v h.cut g.cut h.finite g.finite
      (h.codim.trans ((Eq.trans (by rw [Axes.r,mul_assoc,b.mass])) g.codim.symm)) ?_
    intro t
    obtain ⟨s,hs,U,hu,e⟩ := u (max t 0)
    obtain ⟨lt,pos⟩ := max_lt_iff.mp hs
    have k := h.kernel v s pos.le U ⟨hu.1, b.precise _ hu.1 hu.2⟩
    exact ⟨s,lt,(k.kernel (P.console.reduce_segment v g.cut pos.le)).mp e⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Plate
