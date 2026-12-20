module
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Beam
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Overlap

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Reef
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current
open Kayak

variable {A : NSA.Obj.{0}} [locTier.Small A] {X : Board A V}
variable {f : Menu A} {m : G.R} {T : Scale}

open Pier

/-- Quiet pairs on a centered cube with parity recoding.
To contradict loudness by reading binary forms. -/
structure Silent (p : Pier A) (f : Menu A) (X : Board A V) (m : G.R) : Prop where
  surf : Surf wave f X m
  smooth : Smooth wave X m
  ground : Ground X
  gate : braid p ∈ f
  q12 : Quiet m (X {fst p}) (X {snd p})
  q21 : Quiet m (X {snd p}) (X {fst p})
  q3 : Quiet m (X {thd p}) (X (pair p))

namespace Silent
variable {p : Pier A} (h : Silent p f X m)
include h

theorem lx : Legal X := h.surf.legal

def traceCut (S : HFinset A) (q : HPerm (Sea A)) (t : ℝˢ) : Pool V (Sea A) m :=
  mark m (fun x => X S (q x)) t (by have l : Legal X := h.lx; legal)

theorem anti (S q) : Antitone (h.traceCut S q) := fun _ _ => mark_antitone

theorem light (x) : (X ∅ x).Within (-strip) strip :=
  (h.ground x).mono (by unfold strip; trop) (by unfold strip; trop)

omit h in
theorem addGap (a b c d : V.Flag) : e (a+c) (b+d) ≤ a.quadGap b c d := by
  have k := a.d_mid_quad b c d
  simp only [Flag.mid,Flag.d_def,Flag.finePt_scale,Arena.Pt.d_smul] at k
  unfold e; rw [Flag.d_def]
  rw [show max (G.res (1/2)) 0 = 1/2 from by rtrop] at k
  linarith only [k]

theorem link (a c) (r : Rect a (pair p) c ∅) (q : HPerm (Sea A)) :
    Small pebble m
      (d2 (fun x => X a (q x)+X c (q x)) (fun x => X (pair p) (q x)+X ∅ (q x))) := by
  have l : Legal X := h.lx
  rw [compose (fun x => X a x + X c x) (fun x => X (pair p) x + X ∅ x) q]
  have k : d2 (fun x => X a x+X c x) (fun x => X (pair p) x+X ∅ x) ≤
      gap (X a) (X (pair p)) (X c) (X ∅) := by
    unfold gap d2; focus_sum; intro; exact addGap ..
  have n := d2_nn (x := fun x => X a x+X c x) (y := fun x => X (pair p) x+X ∅ x)
  rtrop only [k,n,h.smooth _ _ _ _ r]

def upcost : ℝˢ := 3*strip

theorem below (a c) (r : Rect a (pair p) c ∅) (k : Quiet m (X a) (X c)) q t (u : strip ≤ t) :
    h.traceCut a q t ≤ h.traceCut (pair p) q (t-upcost) := by
  have l : Legal X := h.lx
  exact (mark_absorb (s:=t-strip) (by linarith only) u
      ((k.reindex q).faces (ly := by legal))).trans
    ((mark_near (s:=t-strip-strip) (by linarith only) (h.link a c r q)).trans
      (mark_light (by unfold upcost; linarith only) (fun _ => h.light _) (by legal)).2)

omit h [locTier.Small A] in
theorem lanes (p : Pier A) :
    Rect {fst p} (pair p) {snd p} ∅ ∧ Rect {snd p} (pair p) {fst p} ∅ := by
  unfold Rect; standardize; simp; have := p.ab; grind

theorem first (q t) (u : strip ≤ t) :
    h.traceCut {fst p} q t ≤ h.traceCut (pair p) q (t-upcost) :=
  h.below _ _ (lanes p).1 h.q12 q t u

theorem second (q t) (u : strip ≤ t) :
    h.traceCut {snd p} q t ≤ h.traceCut (pair p) q (t-upcost) :=
  h.below _ _ (lanes p).2 h.q21 q t u

theorem over (q t s) (u : 2*s + 2*strip ≤ t) :
    h.traceCut (pair p) q t ≤ h.traceCut {fst p} q s ⊔ h.traceCut {snd p} q s := by
  have l : Legal X := h.lx
  have v := h.link _ _ (lanes p).1 q
  rw [d2_sym] at v
  exact (mark_light (s:=t-strip) (by linarith only)
    (fun _ => h.light _) (by legal)).1.trans
      ((mark_near (s:=2*s) (by linarith only [u]) v).trans (mark_join le_rfl))

theorem braided (q t) :
    h.traceCut (pair p) (hetrans q (align (braid p))) t ≤ h.traceCut (pair p) q (t-strip) := by
  apply mark_near (by linarith only)
  have l : Legal X := h.lx
  rw [d2_sym]
  simp_rw [hetrans_apply]
  rw [compose _ (fun x => X (pair p) (align (braid p) x)) q]
  change Small _ _ (cost _ _)
  trop only [h.surf.gate _ _ h.gate (Pier.pure p)]
