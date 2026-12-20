module
public import OAI.NumberTheory.BSD.RADCOM.C10.Kernel.Chain
public import OAI.NumberTheory.BSD.RADCOM.C10.Kernel.Single
public import OAI.NumberTheory.BSD.RADCOM.C10.PP.JointCuts
import OAI.NumberTheory.BSD.RADCOM.C10.Actual.BoardProducts
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product

@[expose] public noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.C10

open Sheet OAI.NumberTheory.HeckeWeil.AR Function

namespace Kernel

open scoped Classical

variable {I K L : Type} [Fintype I] [Fintype K] [Fintype L]
variable (s : Kit) [s.AtomLaw] {d : Desk} (f : I ↪ d.I)
variable (B : Solo I K) (R : Pins I) (t : R.J ↪ Shade)

lemma pin_typed (hs : Sep (pinTint d.paint) t) (r : R.J → ℝ) :
    d.sectionCut s f (B.mixed R t) ≤ (pinArr s d B R t r).src.full := by
  rw [src_pinArr, mul_assoc]
  apply (Desk.sectionCut_le s f (B := B.mixed R t) hs).trans
  exact Cut.mul_le_full (d.core_le s) le_rfl

lemma tray_cyl :
    d.sectionCut s f B.atom ≤ d.core s * (s.tray B.atom).full := by
  rw [← B.panel]
  exact Desk.sectionCut_le s f (B.clean.sep d)

lemma tray_typed (r : K → ℝ) :
    d.sectionCut s f B.atom ≤ (trayArr s d B r).src.full := by
  rw [src_trayArr]
  exact (tray_cyl s f B).trans (Cut.mul_le_full (d.core_le s) le_rfl)

variable [s.OfSky] [s.Calib]

/-- Pin loss bound from peeling a retained sub-atom. -/
lemma pin_loss_le [DecidableEq R.J] (hd : d.P.base.PosDef) (hs : Sep (pinTint d.paint) t)
    {S : Finset R.J} {j : R.J} {e : L ↪ R.J} {l : L} (h : Keep S j e l)
    (r : R.J → ℝ) (hr : r j ∈ Set.Ioc (0 : ℝ) 1)
    {m c : ℝ} {b : QCol K} {C : HMat K}
    (peel : Sweep.Peel
      (HMat.block ((R.selectPins e).res (d.seen f)) (B.cross (R.selectPins e) (d.seen f))
        (B.res s.a (d.seen f))) l m c b C) :
    let U := d.sectionCut s f (B.mixed R t)
    len ((pinArr s d B R t (stage 1 r S)).map U) -
      len ((pinArr s d B R t (stage 1 r (insert j S))).map U) ≤
      len (d.core s) * m ^ s.a * Sweep.bill s.bareVol s.a (r j) c b C := by
  intro U
  let R' := R.selectPins e
  let t' := e.trans t
  let r' := stage 1 r (insert j S) ∘ e
  let g := pinArr s d B R' t' r'
  let w := pinOff s R t e (stage 1 r S)
  let A := B.mixed R' t'
  let V := d.sectionCut s f A
  have hs' : Sep (pinTint d.paint) t' := fun _ _ => hs _ _
  have hu : U ≤ V * w.src.full := by
    unfold w
    rw [pinOff_src s B]
    exact d.sectionCut_emb s f (b := B.mixedEmb R t e) ⟨fun _ => rfl, fun _ => rfl⟩ hs
  have hv : V ≤ g.src.full := pin_typed s f B R' t' hs' _
  have h₁ : pinArr s d B R t (stage 1 r S) = g.src.id * w := by
    unfold g
    rw [pin_split s d B R t e, h.old, show (1 : R.J → ℝ) ∘ e = 1 from rfl,
      pinArr_one, src_pinArr]
  have h₂ : pinOff s R t e (stage 1 r (insert j S)) = w := by
    refine Finset.ten_congr' fun i hi => ?_
    rw [h.off 1 r i (mem_offRange.mp hi)]
  rw [h₁, pin_split s d B R t e, h₂]
  refine (loss_cylinder s g w hv hu).trans ?_
  apply (mul_le_of_le_one_right (Cut.len_nonneg _) (pinOff_tgt ..)).trans
  have hr' : r' l = r j := by simpa [r'] using h.new 1 r l
  have ho (k : L) (hne : k ≠ l) : r' k = 1 := by simpa [r', hne] using h.new 1 r k
  unfold g
  rw [pinArr_single s d f B R' t' hs' r' l ho, hr']
  exact s.len_ker_combine_exitSpr_le hd f A rfl hr
    (by unfold A; rw [B.mixed_res]; exact peel)

/-- Tray loss bound by shortening retained residual, with omitted-slot factors. -/
lemma tray_loss_le [DecidableEq K] (hd : d.P.base.PosDef)
    {S : Finset K} {j : K} {e : L ↪ K} {l : L} (h : Keep S j e l)
    (r : K → ℝ) (hr : 0 ≤ r j) (hw : r j ≤ (B.ind j).h) :
    let U := d.sectionCut s f B.atom
    let r₀ k := (B.ind k).h
    len ((trayArr s d B (stage r₀ r S)).map U) -
      len ((trayArr s d B (stage r₀ r (insert j S))).map U) ≤
      len (d.core s) * s.bareVol ((B.res s.a (d.seen f)).select e -
          (r j / s.a) • HMat.diagId {l}) *
        ∏ k ∈ offRange e, max (stage r₀ r S k) 0 := by
  intro U r₀
  let B' := B.restrict e
  let r' := stage r₀ r (insert j S) ∘ e
  let g := trayArr s d B' r'
  let w := trayOff s B e (stage r₀ r S)
  let V := d.sectionCut s f B'.atom
  have hu : U ≤ V * w.src.full := by
    unfold w
    rw [trayOff_src]
    exact d.sectionCut_emb s f (b := B.restrictEmb e) ⟨fun _ => rfl, fun _ => rfl⟩
      (B.clean.sep d)
  have hv : V ≤ g.src.full := tray_typed s f B' _
  have h₁ : trayArr s d B (stage r₀ r S) = g.src.id * w := by
    unfold g
    rw [tray_split s d B e, h.old, show r₀ ∘ e = (fun k => ((B.restrict e).ind k).h) from rfl,
      trayArr_self, src_trayArr]
  have h₂ : trayOff s B e (stage r₀ r (insert j S)) = w := by
    refine Finset.ten_congr' fun i hi => ?_
    rw [h.off r₀ r i (mem_offRange.mp hi)]
  rw [h₁, tray_split s d B e, h₂]
  refine (loss_cylinder s g w hv hu).trans ?_
  apply (mul_le_mul_of_nonneg_left (trayOff_tgt ..) (Cut.len_nonneg _)).trans
  have hr' : r' l = r j := by simpa [r'] using h.new r₀ r l
  have ho (k : L) (hne : k ≠ l) : r' k = r₀ (e k) := by simpa [r', hne] using h.new r₀ r k
  have hw' : r j ≤ (B'.ind l).h := show r j ≤ (B.ind (e l)).h by rwa [h.here]
  unfold g V Desk.sectionCut
  rw [trayArr_single s d f B' r' l ho, hr',
    s.len_ker_combine_exitInd_solo hd f B' l le_rfl hr hw',
    sub_zero, ← B.restrict_res]

end Kernel

end OAI.NumberTheory.BSD.RADCOM.C10
