module
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.TCmp
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Subdivision
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.RedPlus

/-! Shift, reduction and subdivision on links. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Ultra
open Sheet Filter Topology

variable {ι : Type*} [Small.{1} ι] [UPTheory]
variable {U : Ultrafilter ι} {W : ι → Coh} {V : Coh} {L : Ultra U W V}

variable {v : ∀ i, (W i).Place} {w : V.Place} (p : L.Lines v w)
variable {a b : L.BLink} {x y : L.TLink}
variable {f : ∀ i, (W i).C.Arr} {g : V.C.Arr} {h k s t l m u : ℝ}

section
variable [L.FractionLaws]

theorem TLink.Cut.shift [L.CutLaws] (t : ℝ) {A B} (c : x.Cut A B) :
    (p.shiftT t x).Cut (fun i => (v i).shiftCut t (A i)) (w.shiftCut t B) :=
  c.mulLeft _

theorem TLink.Arr.shift [L.ArrowLaws] (t : ℝ) (c : x.Arr y f g) :
    (p.shiftT t x).Arr (p.shiftT t y) (fun i => (v i).shiftArr t (f i)) (w.shiftArr t g) :=
  c.mulLeft (BLink.Arr.id _)

end

variable [∀ i, (W i).Strict] [V.Strict]

theorem BLink.Arr.shift (t : ℝ) (c : a.Arr b f g) :
    (p.shift t a).Arr (p.shift t b) (fun i => (v i).shiftArr t (f i)) (w.shiftArr t g) :=
  (BLink.Arr.id _).mul c

section
variable [L.BundleLaws]

theorem Lines.arr_step (e : s ≤ t) (a : L.BLink) :
    (p.shift s a).Arr (p.shift t a)
      (fun i => (v i).step s t (a.src i)) (w.step s t a.tgt) :=
  (BLink.Arr.incl (p.line s) (p.line t) rfl (.of_forall fun i => (v i).mono e)).mul
    (BLink.Arr.id a)

theorem Lines.arr_incoming (hh : 0 ≤ h) (a : L.BLink) :
    (p.shift (-h) a).Arr a
      (fun i => (v i).incoming h (a.src i)) (w.incoming h a.tgt) := by
  have k := p.arr_step (neg_nonpos.mpr hh) a
  simpa only [Lines.shift_zero, Place.step, Place.zero, Place.incoming] using k

theorem Lines.arr_outgoing (hh : 0 ≤ h) (a : L.BLink) :
    a.Arr (p.shift h a)
      (fun i => (v i).outgoing h (a.src i)) (w.outgoing h a.tgt) := by
  simpa only [Lines.shift_zero, Place.step, Place.zero, Place.outgoing] using p.arr_step hh a

end

variable [L.FractionLaws]

theorem BLink.Arr.red [L.CutLaws] (hh : 0 ≤ h) (c : a.Arr b f g) :
    (p.red hh a).Arr (p.red hh b)
      (fun i => (v i).redArr h (f i)) (w.redArr h g) :=
  TLink.Arr.square c
    (c.host.mono fun i hi => ⟨(v i).redArr_on h hi, (v i).redArr_reduce h hi⟩)
    (w.redArr_on h c.on) (w.redArr_reduce h c.on)

theorem BLink.Arr.win [L.CutLaws] [L.ArrowLaws] (e : l ≤ u) (c : a.Arr b f g) :
    (p.win e a).Arr (p.win e b)
      (fun i => (v i).winArr l u (f i)) (w.winArr l u g) :=
  (c.red p (sub_nonneg.mpr e)).shift p u

namespace Lines
section
variable [L.CutLaws]

theorem arr_down (hh : 0 ≤ h) (e : h ≤ k) (a : L.BLink) :
    (p.red (hh.trans e) a).Arr (p.red hh a)
      (fun i => (v i).down k h (a.src i)) (w.down k h a.tgt) := by
  refine TLink.Arr.square (BLink.Arr.id a) (.of_forall fun i =>
    ⟨(v i).down_on hh e _, ?_⟩) (w.down_on hh e _) ?_
  · rw [p_red,p_red,(v i).down_reduce hh e, Sheet.Arr.comp_id ((v i).src_reduce ..)]
  · rw [q_red,q_red,w.down_reduce hh e, Sheet.Arr.comp_id (w.src_reduce ..)]

theorem arr_up [L.BundleLaws] (hh : 0 ≤ h) (e : h ≤ k) (a : L.BLink) :
    (p.shiftT (h-k) (p.red hh a)).Arr (p.red (hh.trans e) a)
      (fun i => (v i).up h k (a.src i)) (w.up h k a.tgt) := by
  have c := p.arr_incoming (sub_nonneg.mpr e) a
  rw [neg_sub] at c
  exact TLink.Arr.square c
    (.of_forall fun i => ⟨(v i).up_on .., (v i).up_reduce ..⟩)
    (w.up_on ..) (w.up_reduce ..)

theorem arr_winDown [L.ArrowLaws] (e : l ≤ m) (j : m ≤ u) (a : L.BLink) :
    (p.win (e.trans j) a).Arr (p.win j a)
      (fun i => (v i).winDown l m u (a.src i)) (w.winDown l m u a.tgt) :=
  (p.arr_down (sub_nonneg.mpr j) (sub_le_sub_left e u) a).shift p u

theorem arr_winUp [L.ArrowLaws] [L.BundleLaws] (e : l ≤ m) (j : m ≤ u) (a : L.BLink) :
    (p.win e a).Arr (p.win (e.trans j) a)
      (fun i => (v i).winUp l m u (a.src i)) (w.winUp l m u a.tgt) := by
  have c := (p.arr_up (sub_nonneg.mpr e) (sub_le_sub_right j l) a).shift p u
  rw [← p.shiftT_add, show u + (m-l - (u-l)) = m by abel] at c
  exact c

end

theorem red_mul (hh : 0 ≤ h) (a b : L.BLink) :
    p.red hh (a * b) = (p.red hh a).mulRight b :=
  TLink.ext (funext fun i => (v i).red_mul h _ _) (w.red_mul h _ _) rfl
    (funext fun i => (v i).reduce_mul h _ _) (w.reduce_mul h _ _)

theorem mul_red (hh : 0 ≤ h) (a b : L.BLink) :
    p.red hh (a * b) = (p.red hh b).mulLeft a :=
  TLink.ext (funext fun i => (v i).mul_red h _ _) (w.mul_red h _ _) rfl
    (funext fun i => (v i).mul_reduce h _ _) (w.mul_reduce h _ _)

theorem red_mul_red (hh : 0 ≤ h) (a b : L.BLink) :
    p.red hh a * p.red hh b = p.red hh (a * b) :=
  TLink.ext (funext fun i => (v i).red_mul_red h _ _) (w.red_mul_red h _ _) rfl
    (funext fun i => (v i).reduce_mul_reduce h _ _) (w.reduce_mul_reduce h _ _)

theorem red_mul_red_min (hh : 0 ≤ h) (hk : 0 ≤ k) (a b : L.BLink) :
    p.red hh a * p.red hk b = p.red (le_min hh hk) (a * b) :=
  TLink.ext (funext fun i => (v i).red_mul_red_min hh hk _ _) (w.red_mul_red_min hh hk _ _) rfl
    (funext fun i => (v i).reduce_mul_reduce_min hh hk _ _) (w.reduce_mul_reduce_min hh hk _ _)

theorem red_shift (hh : 0 ≤ h) {v' w'} (q : L.Lines v' w') (t : ℝ) (a : L.BLink) :
    p.red hh (q.shift t a) = q.shiftT t (p.red hh a) :=
  p.mul_red hh _ _

theorem red_plus [L.CutLaws] (hh : 0 ≤ h) (a b : L.BLink) :
    (p.red hh (a.plus b)).Same ((p.red hh a).plus (p.red hh b)) :=
  TLink.Same.of_pres (.refl _)
    ((a.bundle_src.and b.bundle_src).mono fun i ⟨ha,hb⟩ =>
      (v i).reduce_plus h (ha.live _) (hb.live _))
    (w.reduce_plus h (a.bundle_tgt.live _) (b.bundle_tgt.live _))

theorem red_plus_eq (hh : 0 ≤ h) (ha : ∀ i, (W i).Bundle (a.src i))
    (hb : ∀ i, (W i).Bundle (b.src i)) :
    p.red hh (a.plus b) = (p.red hh a).plus (p.red hh b) :=
  TLink.ext (funext fun i => (v i).red_plus h ((ha i).live _) ((hb i).live _))
    (w.red_plus h (a.bundle_tgt.live _) (b.bundle_tgt.live _)) rfl
    (funext fun i => (v i).reduce_plus h ((ha i).live _) ((hb i).live _))
    (w.reduce_plus h (a.bundle_tgt.live _) (b.bundle_tgt.live _))

end Lines

theorem Lines.win_surj [L.PlaceLaws] (e : l ≤ u) (a : L.BLink)
    {B} (hB : B ≤ (p.win e a).tgt.full) :
    ∃ A, (p.win e a).Cut A B := by
  rw [win, ← p.red_shift] at hB ⊢
  exact p.red_surj _ _ hB

omit [∀ i, (W i).Strict] [V.Strict]
variable [L.CutLaws]

theorem BLink.Same.red (hh : 0 ≤ h) (s : a.Same b) : (p.red hh a).Same (p.red hh b) :=
  TLink.Same.of_pres s (s.src.mono fun i hi => congrArg ((v i).reduce h) hi)
    (congrArg (w.reduce h) s.tgt)

theorem Lines.winSpec_reg [L.PlaceLaws] (e : l ≤ u) (a : L.BLink) {X Y}
    (c : a.g.Cut X Y) (d : ∀ᶠ i in U, (v i).Dom (a.src i) (X i)) (r : V.Reg a.tgt Y) :
    (p.win e a).Cut
      (fun i => (v i).winSpec l u (a.src i) (X i)) (w.winSpec l u a.tgt Y) :=
  (p.spec_reg (sub_nonneg.mpr e) a c d r).shift p u

theorem Specializes.winSpec (q : L.Specializes v w) (e : l ≤ u)
    (a : L.BLink) {X Y} (c : a.g.Cut X Y) :
    (q.toLines.win e a).Cut
      (fun i => (v i).winSpec l u (a.src i) (X i)) (w.winSpec l u a.tgt Y) :=
  (q.spec (sub_nonneg.mpr e) a c).shift q.toLines u

end OAI.NumberTheory.BSD.RADCOM.Coh.Ultra
