module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.ChargingIntegralsThroughAllLayers
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Slice
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.Stack
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.Sample
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Connect sampled strips across virtual seams

Paper II A4+A6. Seam-matching sampled fields give joins in the sense
of the Chronicle. In particular if they have zero through derivative,
they are constant across the entire stack. We also use this to
recognize totals from through derivatives after phase substitution.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.LayerCharging

open Analysis.AsymptoticField Pack Set
open scoped FastPack

variable [Scale] [Params] [FarApart]

/-!
## Face values and seams

Paper II A4+A6. On a collar of a strip end, we will be away
from the oscillatory region, so we can match fields along
extended seams without dealing with phase.
-/

section

namespace Face

def fiber (F : Face) (hy : F.y ∈ yBand.dom) {e : 𝓡} (he : ‖e‖ ≤ qBand.margin) : Fiber :=
  ⟨_, _, hy, F.atQ_mem he⟩

variable [Choir]

open Classical in
def cut (F : Face) (e : 𝓡) : Echo →L[𝓒] Skin :=
  if h : F.y ∈ yBand.dom ∧ ‖e‖ ≤ qBand.margin then
    (F.fiber h.1 h.2).crop.comp F.dial.avg
  else 0

variable (F : Face) (hy : F.y ∈ yBand.dom) {e : 𝓡} (he : ‖e‖ ≤ qBand.margin)
include hy he

theorem cut_def (f) :
    F.cut e f = (F.fiber hy he).crop (F.dial.avg f) := by
  rw [cut, dite_eq_left ⟨hy, he⟩, ContinuousLinearMap.comp_apply]

theorem cut_apply (f) {p} (hp : p ∈ skin.dom) :
    F.cut e f p = F.dial.avg f (F.pt p e) := by
  rw [F.cut_def hy he]
  exact Fiber.crop_apply _ _ hp

theorem cut_sing (f) : F.cut e (sing f) = f := by
  rw [F.cut_def hy he, sing_def, Dial.avg_call, Fiber.crop_castSkin]

theorem cut_one : F.cut e 1 = 1 := by rw [← sing_one, F.cut_sing hy he]

end Face

namespace Seam

variable [Choir] {F F' : Face} {f f' g g' : Echo}

theorem neg (hf : Seam F F' f f') : Seam F F' (-f) (-f') :=
  fun _ hp _ he => by simp only [map_neg, TrigonometricField.neg_apply, hf _ hp _ he]

theorem add (hf : Seam F F' f f') (hg : Seam F F' g g') :
    Seam F F' (f + g) (f' + g') :=
  fun _ hp _ he => by simp only [map_add, TrigonometricField.add_apply, hf _ hp _ he, hg _ hp _ he]

theorem smul (hf : Seam F F' f f') (a : 𝓡) : Seam F F' (a • f) (a • f') :=
  fun _ hp _ he => by simp only [ContinuousLinearMap.map_smul_of_tower,
    TrigonometricField.smul_apply, hf _ hp _ he]

theorem call {u u'} (h : SeamP F F' u u') : Seam F F' (call u) (call u') := by
  simpa only [Seam, Dial.avg_call] using h

theorem cut_iff (hk : Kiss F F') :
    Seam F F' f f' ↔ ∀ e, ‖e‖ ≤ qBand.margin → F.cut e f = F'.cut e f' := by
  constructor
  · intro h e he
    refine TrigonometricField.ext fun p hp => ?_
    rw [F.cut_apply hk.y_left he _ hp, F'.cut_apply hk.y_right he _ hp]
    exact h p hp e he
  · intro h p hp e he
    rw [← F.cut_apply hk.y_left he _ hp, ← F'.cut_apply hk.y_right he _ hp, h e he]

theorem sing (hk : Kiss F F') (p : Skin) : Seam F F' (sing p) (sing p) :=
  (cut_iff hk).mpr fun _ he => by rw [F.cut_sing hk.y_left he, F'.cut_sing hk.y_right he]

end Seam

variable [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room]
variable {slow : Bool} {d : Dial} {x : PlainPt} {f g : Echo}

theorem ClearEcho.sector_off (hf : ClearEcho slow d f)
    (χ) (hx : x ∈ plain.dom) (hn : x.2 ∉ d.ang) (α) :
    sector χ f (x, α) = d.avg f x := by
  rw [Packet.sector_apply, hf.off hx hn, sector_embed]

theorem ClearEcho.avg_mul_off (hf : ClearEcho slow d f) (hg : ClearEcho slow d g)
    (hx : x ∈ plain.dom) (hn : x.2 ∉ d.ang) :
    d.avg (f * g) x = d.avg f x * d.avg g x := by
  rw [← (hf.mul hg).sector_off 0 hx hn 0, map_mul, TrigonometricField.mul_apply,
    hf.sector_off _ hx hn, hg.sector_off _ hx hn]

theorem StageSpot.avg_meter_off [Meter] [MeterLaw]
    {y z s} (h : StageSpot slow d y z) (hs : MovingLoop.Symbol s)
    (hx : x ∈ plain.dom) (hn : x.2 ∉ d.ang) :
    d.avg (meter s y z) x = cOfReal (s (aim (point x) (cre (d.avg y x)) (cre (d.avg z x)))) := by
  rw [← (h.voice hs).sector_off 0 hx hn 0, h.sector_meter hs _ _ ⟨hx, trivial⟩]
  simp only [aimSector, h.y_ok.sector_off _ hx hn, h.z_ok.sector_off _ hx hn]

variable [Choir] {F F' : Face} {f' g' : Echo}

theorem ClearEcho.clean_cut (hf : ClearEcho slow F.dial f)
    (hy : F.y ∈ yBand.dom) {e : 𝓡} (he : ‖e‖ ≤ qBand.margin) :
    Clean slow (F.cut e f) := by
  rw [F.cut_def hy he]
  exact hf.avg.toClean.crop _

theorem ClearEcho.cut_spine (hf : ClearEcho slow F.dial f)
    (hy : F.y ∈ yBand.dom) {e : 𝓡} (he : ‖e‖ ≤ qBand.margin) (k) :
    F.cut e (spine F.dial k f) = stride (F.cut e f) := by
  rw [F.cut_def hy he, hf.avg_spine, Fiber.crop_stride, F.cut_def hy he]

theorem Seam.spine (hk : Kiss F F') (hf : ClearEcho slow F.dial f)
    (hf' : ClearEcho slow F'.dial f') (h : Seam F F' f f') (k k') :
    Seam F F' (spine F.dial k f) (spine F'.dial k' f') :=
  (cut_iff hk).mpr fun _ he => by
    rw [hf.cut_spine hk.y_left he, hf'.cut_spine hk.y_right he, (cut_iff hk).mp h _ he]

variable [Play] [Riff] [Protocol] [PlayPrice]

theorem ClearEcho.cut_mul (hf : ClearEcho slow F.dial f) (hg : ClearEcho slow F.dial g)
    (hy : F.y ∈ yBand.dom) {e : 𝓡} (he : ‖e‖ ≤ qBand.margin) :
    F.cut e (f * g) = F.cut e f * F.cut e g :=
  TrigonometricField.ext fun p hp => by
    simp only [TrigonometricField.mul_apply, F.cut_apply hy he _ hp]
    exact hf.avg_mul_off hg (Face.pad hy hp he) (PlayPrice.face_off F he)

theorem Seam.mul (hk : Kiss F F') (hf : ClearEcho slow F.dial f) (hg : ClearEcho slow F.dial g)
    (hf' : ClearEcho slow F'.dial f') (hg' : ClearEcho slow F'.dial g')
    (h : Seam F F' f f') (l : Seam F F' g g') :
    Seam F F' (f * g) (f' * g') :=
  (cut_iff hk).mpr fun _ he => by
    rw [hf.cut_mul hg hk.y_left he, hf'.cut_mul hg' hk.y_right he,
      (cut_iff hk).mp h _ he, (cut_iff hk).mp l _ he]

theorem Seam.meter [Meter] [MeterLaw]
    (hk : Kiss F F') {y z y' z' s} (h : StageSpot slow F.dial y z)
    (h' : StageSpot slow F'.dial y' z') (hs : MovingLoop.Symbol s)
    (hy : Seam F F' y y') (hz : Seam F F' z z') :
    Seam F F' (meter s y z) (meter s y' z') := by
  intro p hp e he
  rw [h.avg_meter_off hs (Face.pad hk.y_left hp he) (PlayPrice.face_off F he),
    h'.avg_meter_off hs (Face.pad hk.y_right hp he) (PlayPrice.face_off F' he),
    hy p hp e he, hz p hp e he]
  rfl

end

/-! ## Constant across stack -/

omit [Params] [FarApart] in
/-- Seam matching for a whole stack (at one skin point) gives joins. -/
theorem join_of_kiss {A : Type} (p : SkinPt) (f : Stack (PlainPt → A))
    (hk : ∀ F G, Kiss F G → F.pick f (F.pt p 0) = G.pick f (G.pt p 0)) :
    FiberEquations.Join (Face.first.pick f (Face.first.pt p 0))
      (fun b s y q => f b s ((p, y), q)) (Face.last.pick f (Face.last.pt p 0)) := by
  simp only [Face.pt, Face.atQ_zero] at hk ⊢
  exact {
    inner := rfl
    outer := rfl
    kiss := hk _ _
  }

theorem const_of_dq_zero (f : Stack Sound) {p} (hp : p ∈ ear.dom)
    (hk : ∀ F G, Kiss F G → Packet.ev (F.pt p 0) (F.pick f) = Packet.ev (G.pt p 0) (G.pick f))
    (hd : ∀ b s, ∀ y ∈ yBand.dom, ∀ q ∈ qBand.dom,
      Packet.ev ((p, y), q) (dqS (f b s)) = 0) :
    Packet.ev (Face.last.pt p 0) (Face.last.pick f) =
      Packet.ev (Face.first.pt p 0) (Face.first.pick f) ∧
    ∀ b s, ∀ y ∈ yBand.dom, ∀ q ∈ qBand.dom,
      Packet.ev ((p, y), q) (f b s) = Packet.ev (Face.first.pt p 0) (Face.first.pick f) :=
  FiberEquations.Join.of_dq_pkt (y := earBandY) (q := earBandQ) f rfl rfl
    (by change ‖eta‖ < scalePowerNorm (-100); trop []) hp
    (join_of_kiss p (fun b s x => Packet.ev x (f b s)) hk) hd

/-! ## Sampling and seam values -/

variable [Choir]

/-- The skin value at a face. -/
def Face.tip (F : Face) (f : Chorus) : Skin := F.cut 0 (F.pick f)

variable [MovingLoop] [Riff] [RiffLaw]

section

variable [MovingLoop.Wind] [MovingLoop.Room]

omit [Choir] [Riff] [RiffLaw] in
theorem dqS_strideS (f) : dqS (strideS f) = strideS (dqS f) := by
  rw [strideS_eq, strideS_eq, dqS, Packet.pd_mul, ← dqS, dqS_audible, dqP_invG, map_zero,
    zero_mul, zero_add]
  exact congrArg _ (Packet.pd_comm ..)

omit [RiffLaw] in
theorem Price.strideS_hear {slow red b s n} (h : Price slow red b s n) {f}
    (hf : ClearEcho slow (dial b s) f) :
    strideS (n.hear b s f) = n.hear b s (spine (dial b s) n.k f) := by
  rw [Note.hear, Dial.strideS_sample _ h.phase_le h.phase.real, spine]
  refine congrArg _ (congrArg (strideE f + ·) (Packet.ext_ev fun x hx => ?_))
  rw [RingHom.map_mul, RingHom.map_mul, call_apply _ hx, call_apply _ hx]
  by_cases ha : x.1.2 ∈ (dial b s).ang
  · rw [h.k_eq _ hx.1 ha, TrigonometricField.add_apply, TrigonometricField.smul_apply, add_comm]
  · have : Packet.ev x ((dial b s).rot f) = 0 := Pack.ext fun i => hf.rot_off hx.1 ha i _
    rw [this, mul_zero, mul_zero]

end

/-! ## Totals -/

variable {slow : Bool} {h : Stack Plain} {f g : Chorus}

namespace Rollable

variable (hf : Rollable slow h f)
include hf

private theorem tip_roll {F : Face} (hy : F.y ∈ yBand.dom) {p} (hp : p ∈ skin.dom) :
    F.tip (roll h f) p = mountF (quell h f) F.block F.strip ((p, F.y), F.q) := by
  rw [Face.tip, F.cut_apply hy Face.center_mem _ hp, Face.dial, Face.pick, hf.avg_roll,
    Face.pt, Face.atQ_zero]

theorem tip_first : Face.first.tip (roll h f) = 0 :=
  TrigonometricField.ext fun _ hp => by
    rw [hf.tip_roll zero_mem_yBand hp, TrigonometricField.zero_apply]
    exact first_mountF _ hp

theorem tip_last : Face.last.tip (roll h f) = pay h f :=
  TrigonometricField.ext fun _ hp => (hf.tip_roll zero_mem_yBand hp).trans (last_mountF _ hp)

theorem tip_kiss {F G} (hk : Kiss F G) : F.tip (roll h f) = G.tip (roll h f) :=
  TrigonometricField.ext fun _ hp => by
    rw [hf.tip_roll hk.y_left hp, hf.tip_roll hk.y_right hp, hk.q_mountF _ hp]

variable [Protocol] [Play] [PlayPrice]

variable [MovingLoop.Wind] [MovingLoop.Room]

theorem ev_sample {F : Face} (hy : F.y ∈ yBand.dom) {p} (hp : p ∈ ear.dom) :
    Packet.ev (F.pt p 0) (F.dial.sample (F.pick h) (F.pick f)) =
      Pack.embed (F.tip f p) := by
  have hx := Face.pad hy hp Face.center_mem
  rw [F.dial.sample_apply (tuned_norm (hf.tuned _ _)) _ hx,
    Face.tip, F.cut_apply hy Face.center_mem _ hp]
  exact (hf.voice _ _).off hx (PlayPrice.face_off F Face.center_mem) _

/-- Recognize a total integral from stitching and through derivatives
at sampled phase. This works because there is no angular variation at
seams. -/
theorem payout (hg : Rollable slow h g)
    (hs : ∀ F G, Kiss F G → F.tip g = G.tip g)
    (hd : ∀ b s, dqS ((dial b s).sample (h b s) (g b s)) =
      (eta * s.sgn) • (dial b s).sample (h b s) (f b s)) :
    Face.last.tip g = Face.first.tip g + pay h f := by
  let u : Stack Sound := fun b s =>
    (dial b s).sample (h b s) (g b s) - (dial b s).sample (h b s) (roll h f b s)
  have hr : Rollable slow h (roll h f) := ⟨hf.tuned, hf.voice_roll⟩
  refine TrigonometricField.ext fun p hp => ?_
  have e {F : Face} (hy : F.y ∈ yBand.dom) :
      Packet.ev (F.pt p 0) (F.pick u) = Pack.embed (F.tip g p) -
        Pack.embed (F.tip (roll h f) p) :=
    (RingHom.map_sub _ _ _).trans (congrArg₂ (· - ·) (hg.ev_sample hy hp) (hr.ev_sample hy hp))
  have r := (const_of_dq_zero u hp
    (fun F G hk => by rw [e hk.y_left, e hk.y_right, hs F G hk, hf.tip_kiss hk])
    (fun b s _ _ _ _ => by
      rw [show dqS (u b s) = 0 by
        dsimp only [u]
        rw [map_sub, hd, hf.dq_roll, sub_self], RingHom.map_zero])).1
  rw [e (F := .first) zero_mem_yBand, e (F := .last) zero_mem_yBand,
    hf.tip_first, hf.tip_last, TrigonometricField.zero_apply, map_zero, sub_zero, ← map_sub] at r
  rw [TrigonometricField.add_apply, ← sub_eq_iff_eq_add]
  have : Nontrivial (Pack Label 𝓒) := NormOneClass.nontrivial
  exact Pack.embed.injective r

end Rollable

end HarmonicTransfer.LayerCharging

end

end OAI.MathematicalPhysics.NavierStokes
