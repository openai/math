module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Volume
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.OpVert
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.EstimatesAndLaws
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.RiffLaw
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.Stride
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Over
import OAI.Analysis.AsymptoticField.Integral
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.Sample
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Rate
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Charging integrals through all layers

Paper II A4, A6. Use local angular primitive (`riff`) plus the
plain cell primitive along the full stack (`mountF`).

* Rate transmission for plain primitives
* Preservation of seam collars
* Integration and the two-size estimates.
-/

open OAI.Analysis AsymptoticField.AnalyticDisc
open AsymptoticField.SeparatedParameters
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.LayerCharging

open AsymptoticField Set Filter Topology
open scoped FastPack

variable [Scale]

section

variable [Params] [FarApart]

@[reducible] instance : CellCap skin where
  radius := yBand.radius
  radius_pos := qBand.radius_pos
  radius_le := qBand.radius_le

variable [Riff]

def quell (h : Stack Plain) (f : Chorus) : skin.FVol :=
  fun b s => (riff b s (h b s) (f b s)).2

def roll (h : Stack Plain) (f : Chorus) : Chorus :=
  fun b s =>
    (eta * s.sgn) • (riff b s (h b s) (f b s)).1 + call (mountF (quell h f) b s)

def pay (h : Stack Plain) (f : Chorus) : Skin :=
  totalF (quell h f)

variable [Choir]

/-- Oscillation allowance over the angular average budget for sources. -/
def tariff (b : Block) : ℝ :=
  if b < .reserve then scalePowerNorm 23000 else 1

/-- Charge a source on one strip at fixed time and material coordinate. -/
def Tab (b : Block) (s : Strip) (p : SkinPt) (f : Echo) (M : ℝ) : Prop :=
  ∀ x ∈ plain.dom, point x = p → Token (dial b s) x f (tariff b) M

variable [MovingLoop]

structure Rollable (slow : Bool) (h : Stack Plain) (f : Chorus) : Prop where
  tuned (b s) : Tuned b s (h b s)
  voice (b s) : Voice slow (dial b s) (f b s)

end

/-!
## Plain charging primitives

Rates through full-stack primitives; prefix dependence; seam collars.
-/

section

open TrigonometricField (Rate)

section
variable {X : Type} {X₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {a : Tile X} [CellCap a]

theorem rate_q_mountF {f : a.FVol} {b s r} (hr : 1 ≤ r)
    (hf : Rate (0, 1) (fun _ => r) (f b s)) :
    Rate (0, 1) (fun _ => r) (mountF f b s) := by
  apply Rate.of_pd one_pos (fun _ _ => hr)
  rw [dq_mountF, ← algebraMap_smul 𝓒]
  exact hf.smul _

end

section

variable [Params] [FarApart] [MovingLoop] {slow : Bool} {f : skin.FVol}
  (hf : ∀ b s, Clean slow (f b s))
include hf

private theorem period_eq (p : SkinPt) : OverCell.EqF (p + Frame.ez) p f f := by
  intro b s y _ q _
  have e : ((p, y), q) + Frame.ez = ((p + Frame.ez, y), q) := by
    exact Prod.ext (Prod.ext rfl (add_zero _)) (add_zero _)
  rw [← e]
  exact (hf b s).period _

private theorem stars : star f = f := by funext b s; exact (hf b s).real

omit hf [MovingLoop] in
private theorem tempo_nonneg (slow : Bool) (p : SkinPt) (_ : p ∈ skin.dom) :
    0 ≤ tempo slow (Frame.t p) := by unfold tempo; split <;> positivity

theorem clean_totalF : Clean slow (totalF f) where
  period := periodic_of_mem ez_mem_iff fun p hp =>
    (period_eq hf p).totalF ((ez_mem_iff p).mpr hp) hp
  time := rate_totalF (tempo_nonneg slow) (fun b s => (hf b s).time)
  space := rate_totalF (fun _ _ => norm_nonneg _) (fun b s => (hf b s).space)
  real := by rw [← totalF_star, stars hf]

theorem clean_mountF (b s) : Clean slow (mountF f b s) where
  period := by
    refine periodic_of_mem ez_mem_iff fun ((p, y), q) hx => ?_
    have e : ((p, y), q) + Frame.ez = ((p + Frame.ez, y), q) :=
      Prod.ext (Prod.ext rfl (add_zero _)) (add_zero _)
    rw [e]
    exact (period_eq hf p).mountF ((ez_mem_iff p).mpr hx.1.1) hx.1.1 b s y hx.1.2 q hx.2
  time := rate_mountF (tempo_nonneg slow) (fun b s => (hf b s).time) b s
  space := rate_mountF (r := fun p => ‖MovingLoop.g p‖) (fun _ _ => norm_nonneg _)
    (fun b s => (hf b s).space) b s
  real := by
    change star (mountF f) b s = _
    rw [← mountF_star, stars hf]

theorem clear_mountF {r b s} (hr : 1 ≤ r) (h : Clear slow r (f b s)) :
    Clear slow r (mountF f b s) :=
  ⟨clean_mountF hf b s, rate_q_mountF hr h.q⟩

end

section

variable {X : Type} {X₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {a : Tile X} [CellCap a]

theorem SameFront.mount {f g : a.Vol} (h : SameFront f g) : SameFront (mount f) (mount g) := by
  intro b hb s
  have eq (c) (hc : c < .reserve) : effV f c = effV g c := by
    rw [effV_apply, effV_apply, funext (h c hc)]
  have est : startY b (effV f) = startY b (effV g) := by
    rw [startY_apply, startY_apply, eq b hb]
    refine congrArg (fun z => liftY z + _) (Finset.sum_congr rfl fun c hc => ?_)
    rw [eq c ((Finset.mem_filter.mp hc).2.trans hb)]
  rw [mount_apply, mount_apply, est, funext (h b hb)]

theorem SameFront.mountF {f g : a.FVol} (h : SameFront f g) :
    SameFront (mountF f) (mountF g) := by
  have he : SameFront (singleV 0 f) (singleV 0 g) := by
    intro b hb s
    rw [singleV_apply, singleV_apply, h b hb]
  intro b hb s
  rw [mountF_eq, mountF_eq, coeffV_apply, coeffV_apply, he.mount b hb]

end

/-! ### Seam collars (off-angle) -/

private theorem step {e t : 𝓡} (he : ‖e‖ ≤ qBand.margin) (ht : t ∈ uIcc (0 : 𝓡) 1) :
    ‖t * e‖ ≤ qBand.margin := by
  rw [uIcc_of_le zero_le_one] at ht
  have h : ‖t‖ ≤ 1 := (norm_mono ht.1 ht.2).trans (norm_one.le)
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) h).trans he

variable [Params] [FarApart]

private theorem pad_intervalIntegral (f : skin.FVol) {F : Face} (hy : F.y ∈ yBand.dom)
    {p} (hp : p ∈ skin.dom) {e : 𝓡} (he : ‖e‖ ≤ qBand.margin) :
    mountF f F.block F.strip (F.pt p e) =
      intervalIntegral 0 1 (fun t => (e * eta) • f F.block F.strip (F.pt p (t * e))) +
      mountF f F.block F.strip ((p, F.y), F.q) := by
  let v : PlainPt := (F.strip.sgn * e) • (0, 1)
  let x := ((p, F.y), F.q)
  have ept (t : 𝓡) : x + t • v = F.pt p (t * e) := by
    simp [x, v, Face.pt, Face.atQ, mul_left_comm]
  have e1 : x + v = F.pt p e := by simpa using ept 1
  have maps : MapsTo (fun t => x + t • v) (uIcc (0 : 𝓡) 1) skin.qSlab.dom :=
    fun t ht => by show x + t • v ∈ _; rw [ept]; exact Face.pad hy hp (step he ht)
  rw [← e1, ← sub_eq_iff_eq_add, ← intervalIntegral_dirDerivWithin_segment
    (mountF f F.block F.strip).reg.ni
    (mountF f F.block F.strip).reg.diff maps]
  apply intervalIntegral_congr
  intro t ht
  have es : F.strip.sgn * e * (eta * F.strip.sgn) = e * eta := by
    unfold Strip.sgn; split <;> ring
  dsimp only
  rw [AsymptoticField.dirDerivWithin,
    fderivWithin_of_isOpen skin.qSlab.isOpen (maps ht), ← dirDerivWithin_univ,
    ← TrigonometricField.pd_apply _ _ (maps ht),
      TrigonometricField.pd_smul_dir, dq_mountF, smul_smul, es,
    TrigonometricField.smul_apply, ← ept]

theorem SeamP.mountF {F F' : Face} {f : skin.FVol}
    (h : SeamP F F' (f F.block F.strip) (f F'.block F'.strip)) (hk : Kiss F F') :
    SeamP F F' (mountF f F.block F.strip) (mountF f F'.block F'.strip) := by
  intro p hp e he
  rw [pad_intervalIntegral f hk.y_left hp he,
    pad_intervalIntegral f hk.y_right hp he, hk.q_mountF f hp]
  exact congrArg (· + _) (intervalIntegral_congr (fun _ ht => by rw [h p hp _ (step he ht)]))

end

/-!
## Through integration and estimates

Paper II A4+A6. In the averaged primitive we never pay for the amplified
oscillations: in the blocks where such amplification occurs, the plain
source is just the mean. And in the oscillatory part of the primitive
we can easily pay for this amplification, thanks to the cell pitch.
-/

abbrev Face.pick {α : Type} (F : Face) (f : Stack α) := f F.block F.strip

variable [Params] [FarApart] [Riff]

variable {slow : Bool} {h h' : Stack Plain} {f g : Chorus}

theorem SameFront.quell (hf : SameFront f g) (hh : SameFront h h') :
    SameFront (quell h f) (quell h' g) := by
  intro b hb s
  rw [LayerCharging.quell, LayerCharging.quell, hh b hb, hf b hb]

theorem SameFront.roll (hf : SameFront f g) (hh : SameFront h h') :
    SameFront (roll h f) (roll h' g) := by
  intro b hb s
  rw [LayerCharging.roll, LayerCharging.roll, hh b hb, hf b hb, (hf.quell hh).mountF b hb]

variable [Choir] [MovingLoop] [RiffLaw]

namespace Rollable

variable (hf : Rollable slow h f)
include hf

theorem law (b s) : Refrain slow b s (h b s) (f b s) (riff b s (h b s) (f b s)) :=
  refrain (hf.tuned b s) (hf.voice b s).toClearEcho (hf.voice b s).simple

theorem clear_quell (b s) : Clear slow (dial b s).qRate (quell h f b s) :=
  (hf.law b s).plain

theorem clean_pay : Clean slow (pay h f) :=
  clean_totalF (fun b s => (hf.clear_quell b s).toClean)

theorem avg_roll (b s) :
    (dial b s).avg (roll h f b s) = mountF (quell h f) b s := by
  rw [roll, map_add, ContinuousLinearMap.map_smul_of_tower, Dial.avg_call,
    (hf.law b s).mean, smul_zero, zero_add]

theorem dq_roll (b s) :
    dqS ((dial b s).sample (h b s) (roll h f b s)) =
      (eta * s.sgn) • (dial b s).sample (h b s) (f b s) := by
  simp only [roll, map_add, ContinuousLinearMap.map_smul_of_tower,
    Dial.sample_call _ (tuned_norm (hf.tuned b s)),
    (hf.law b s).deriv (hf.tuned b s), dqS_audible, dqP, smul_sub]
  rw [dq_mountF (quell h f) b s, ContinuousLinearMap.map_smul_of_tower, quell,
    sub_add_cancel]

section
variable [MovingLoop.Wind] [MovingLoop.Room]

theorem voice_roll (b s) : Voice slow (dial b s) (roll h f b s) := by
  have e : Voice slow (dial b s) (riff b s (h b s) (f b s)).1 := by
    refine ⟨(hf.law b s).clear, fun hs => ?_⟩
    rw [(hf.law b s).mute ((hf.voice b s).simple hs)]
    exact map_zero _
  exact (e.smul _).add (Voice.call (clear_mountF (fun c t => (hf.clear_quell c t).toClean)
    (dial b s).one_le_qRate (hf.clear_quell b s)))

omit hf [Riff] [Choir] [RiffLaw] in
private theorem pass_zero {d : Dial} {p : Echo} (hp : ClearEcho slow d p)
    (hz : d.avg p = 0) {x} (hx : x ∈ plain.dom) (hn : x.2 ∉ d.ang) (h : Plain) (α) :
    Packet.ev (x, α) (d.pass h p) = 0 := by
  simp only [Dial.pass, RingHom.map_add, RingHom.map_mul, hp.turn.off hx hn, hp.rot.off hx hn,
    hp.avg_rot, hp.avg_turn, hz, map_zero, TrigonometricField.zero_apply, mul_zero, add_zero]

theorem quell_off {b s x} (hx : x ∈ plain.dom) (hn : x.2 ∉ (dial b s).ang) :
    quell h f b s x = (dial b s).avg (f b s) x := by
  let d := dial b s
  let α := d.alpha x.2 (d.phase (h b s) x)
  have hx' : (x, α) ∈ drum.dom := ⟨hx, trivial⟩
  have H := hf.law b s
  have e := H.pass hx
  dsimp only at e
  rw [pass_zero H.clear H.mean hx hn, RingHom.map_sub, (hf.voice b s).off hx hn,
    call_apply _ hx'] at e
  have : Nontrivial (Pack Label 𝓒) := NormOneClass.nontrivial
  exact Pack.embed.injective (sub_eq_zero.mp e.symm).symm

variable {F F' : Face}

theorem seam_roll [Protocol] [Play] [PlayPrice] (hk : Kiss F F')
    (hs : Seam F F' (F.pick f) (F'.pick f)) :
    Seam F F' (F.pick (roll h f)) (F'.pick (roll h f)) := by
  unfold Seam Face.dial Face.pick
  rw [hf.avg_roll, hf.avg_roll]
  apply SeamP.mountF _ hk
  intro p hp e he
  rw [hf.quell_off (Face.pad hk.y_left hp he) (PlayPrice.face_off F he),
    hf.quell_off (Face.pad hk.y_right hp he) (PlayPrice.face_off F' he)]
  exact hs p hp e he

end

variable {p : SkinPt} {M : ℝ}

theorem quell_le {b s} (ht : Tab b s p (f b s) M) {x} (hx : x ∈ plain.dom)
    (hp : point x = p) : ‖quell h f b s x‖ ≤ M := by
  unfold quell
  by_cases hb : b < .reserve
  · rw [(hf.law b s).front hb]
    exact (ht x hx hp).avg
  · exact ((hf.law b s).bound hx (fun q hq =>
      (ht (x.1, q) ⟨hx.1, hq⟩ hp).at_small (by simp [tariff, hb]))).2

theorem pay_le (ht : ∀ b s, Tab b s p (f b s) M) (hp : p ∈ skin.dom) :
    ‖pay h f p‖ ≤ M :=
  point_totalF _ hp fun b s _ hy _ hq => hf.quell_le (ht b s) ⟨⟨hp, hy⟩, hq⟩ rfl

/-- Comparison: when inputs share a front prefix, change of totals
only incurs integral costs from the tail. -/
theorem pay_sub_le (hg : Rollable slow h' g) (he : SameFront h h')
    (hs : SameFront f g) (hm : 0 ≤ M)
    (ht : ∀ b s, ¬ b < .reserve → Tab b s p (f b s) M)
    (ht' : ∀ b s, ¬ b < .reserve → Tab b s p (g b s) M)
    (hp : p ∈ skin.dom) : ‖pay h f p - pay h' g p‖ ≤ M := by
  rw [pay, pay, ← TrigonometricField.sub_apply, ← map_sub]
  apply point_totalF _ hp
  intro b s y hy q hq
  rw [Pi.sub_apply, Pi.sub_apply, TrigonometricField.sub_apply]
  by_cases hb : b < .reserve
  · rw [hs.quell he b hb s, sub_self, norm_zero]
    exact hm
  exact um_sub (hf.quell_le (ht b s hb) ⟨⟨hp, hy⟩, hq⟩ rfl)
    (hg.quell_le (ht' b s hb) ⟨⟨hp, hy⟩, hq⟩ rfl)

theorem token_roll (ht : ∀ b s, Tab b s p (f b s) M) (b s) {x} (hx : x ∈ plain.dom)
    (hp : point x = p) :
    Token (dial b s) x (roll h f b s) (scalePowerNorm (-1000000)) M := by
  subst p
  have hm := (ht b s x hx rfl).nonneg'
  have ha := (hf.law b s).bound_osc hx (fun q hq =>
    (ht b s (x.1, q) ⟨hx.1, hq⟩ rfl).osc)
  have he : ‖(eta : 𝓡) * s.sgn‖ * tariff b ≤ scalePowerNorm (-1000000) := by
    unfold Strip.sgn tariff
    split <;> split <;> trop []
  rw [roll]
  apply Token.add
  · refine Token.of_at (ha.smul _) (Real.exp_pos _).le ?_ ?_
    · rw [← mul_assoc]
      exact mul_le_of_le_one_left hm (he.trans (by trop []))
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right he hm
  · exact Token.call hx (Real.exp_pos _).le (point_mountF _ hx.1.1
      (fun c t _ hy _ hq => hf.quell_le (ht c t) ⟨⟨hx.1.1, hy⟩, hq⟩ rfl)
      b s hx.1.2 hx.2)

end Rollable

/-! ## Analytic dependence -/

variable [MovingLoop.Wind] [MovingLoop.Room]

variable {hs : 𝓡 → Stack Plain} {fs : 𝓡 → Chorus}
  (dh : Disc hs) (df : Disc fs)
  (hr : ∀ z, ‖z‖ < 1 → Rollable slow (hs z) (fs z))
include dh df hr

section

omit [MovingLoop.Wind] [MovingLoop.Room]

private theorem disc_riff (b s) :
    Disc (fun z => riff b s (hs z b s) (fs z b s)) :=
  riff_disc ((dh.apply b).apply s) ((df.apply b).apply s)
    (fun z hz => (hr z hz).tuned b s)
    (fun z hz => ((hr z hz).voice b s).relax.toClearEcho)

theorem disc_quell : Disc (fun z => quell (hs z) (fs z)) :=
  Disc.pi fun b => Disc.pi fun s => (disc_riff dh df hr b s).snd

theorem disc_pay : Disc (fun z => pay (hs z) (fs z)) :=
  (disc_quell dh df hr).cmap totalF

theorem disc_roll : Disc (fun z => roll (hs z) (fs z)) := by
  have dm := (disc_quell dh df hr).cmap mountF
  refine Disc.pi fun b => Disc.pi fun s => ?_
  exact ((Disc.const (eta * s.sgn)).smul (disc_riff dh df hr b s).fst).add
    (((dm.apply b).apply s).cmap call)

end

end HarmonicTransfer.LayerCharging

end

end OAI.MathematicalPhysics.NavierStokes
