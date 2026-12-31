module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.AxisymmetricTransportTypes
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Macro
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Compact.Radial
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ConstantHarmonicPackets
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Packets
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FldBasic
import OAI.Analysis.AsymptoticField.DirectionalJets

/-!
# Speed-only packets

Real background fields depending only on the cross-strip coordinate q, with
a modest q rate. Used for prescribed travel velocities and populations (also
the velocity of the ideal pressureless lanes). `Profile` is their packet spec.
`SpeedFits` is the corresponding jet condition giving one way of constructing
them. Also record the packet properties of q and 1/q themselves; these follow
directly from coordinate estimates.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer
open Analysis.AsymptoticField Packet Compact
open scoped FastCol FastPack

variable [Scale]

namespace ElasticDrive.Pad

/-- Speed-only packet f representing the real function g on the q band. -/
structure Profile (f : Qpkt) (g : 𝓡 → 𝓡) : Prop
    extends OfReal f (fun x => g x.2) where
  rate : TrigonometricField.Rate eQ (fun _ => ‖B‖) (f 0)

namespace Profile

private lemma mkSingle {u : TrigonometricField qSlab} {g : 𝓡 → 𝓡}
    (hu : ∀ {x}, x ∈ qSlab.dom → u x = g x.2)
    (hr : TrigonometricField.Rate eQ (fun _ => ‖B‖) u) :
    Profile (Pack.single 0 u) g where
  sole := .single_zero _
  val hx := by simpa using hu hx
  rate := by simpa using hr

lemma of_snd {g : TrigonometricField qBand.tile} (hr : star g = g)
    (hq : TrigonometricField.Rate 1 (fun _ => ‖B‖) g) :
    Profile (Pack.single 0 (TrigonometricField.snd g)) (fun q => cre (g q)) :=
  mkSingle (fun hx => by rw [TrigonometricField.snd_apply _ hx,
    TrigonometricField.ofReal_cre_apply hr])
    (hq.map_const TrigonometricField.snd _ (fun _ => TrigonometricField.pd_snd ..))

variable {f : Qpkt} {g : 𝓡 → 𝓡}

lemma value (hf : Profile f g) {x} (hx : x ∈ qSlab.dom) : f 0 x = g x.2 :=
  hf.val hx

lemma mul_apply (hf : Profile f g) (a : Qpkt) (l) {x} (hx : x ∈ qSlab.dom) :
    (f * a) l x = g x.2 * a l x := by
  rw [hf.sole.mul_apply, TrigonometricField.mul_apply, hf.value hx]

lemma norm_le (hf : Profile f g) {r : ℝ} (hr : ∀ q ∈ qBand.dom, ‖g q‖ ≤ r) :
    ‖f‖ ≤ r :=
  hf.toOfReal.norm_le fun _ hx => hr _ hx.2

lemma pd_zero (hf : Profile f g) {v : Coord} (hv : v.2 = 0)
    (i) : TrigonometricField.pd v (f i) = 0 := by
  have h : pd v f = 0 := hf.toOfReal.pd_zero (by simp [hv])
  rw [← pd_apply, h]; rfl

lemma dt (hf : Profile f g) : dt f = 0 := Pack.ext (hf.pd_zero rfl)

lemma dz (hf : Profile f g) : dz f = 0 := Pack.ext (hf.pd_zero rfl)

lemma base (hf : Profile f g) : BaseQ f where
  real := hf.real
  only := hf.sole
  t i := .of_pd_eq_zero (fun _ _ => norm_nonneg _) (hf.pd_zero rfl i)
  z i := .of_pd_eq_zero (fun _ _ => inv_nonneg.mpr (norm_nonneg _)) (hf.pd_zero rfl i)
  q i := by
    by_cases hi : i = 0
    · exact hi.symm ▸ hf.rate
    · rw [hf.sole i hi]; exact .zero

lemma «macro» (hf : Profile f g) {w} : Macro w f :=
  hf.base.macro _

end Profile
end ElasticDrive.Pad

open ElasticDrive.Pad

/-! ## From jets -/

/-- q-band regularity with value/jet bound M at scale ‖B‖⁻¹. -/
structure SpeedFits (f : 𝓡 → 𝓡) (M : ℝ) : Prop where
  reg : RegularOn f qBand.dom
  jet (q : 𝓡) (hq : q ∈ qBand.dom) : JetBound {v | ‖v‖ ≤ ‖B‖⁻¹} f q M

def speedProf (f : 𝓡 → 𝓡) : TrigonometricField qSlab :=
  TrigonometricField.snd (TrigonometricField.build qBand.tile (fun q => f q))

def speedPkt (f : 𝓡 → 𝓡) : Qpkt :=
  Pack.single 0 (speedProf f)

section
variable (f : 𝓡 → 𝓡)

lemma speedPkt_zero : speedPkt f 0 = speedProf f := by simp [speedPkt]

lemma speedPkt_sole : Sole (speedPkt f) := .single_zero _

lemma speedPkt_pd {v : Coord} (hv : v.2 = 0) : pd v (speedPkt f) = 0 := by
  rw [speedPkt, pd_single, speedProf, TrigonometricField.pd_snd_eq_zero _ hv, Pack.single_zero]

namespace SpeedFits

variable {f} {M : ℝ}

private lemma fits (hf : SpeedFits f M) : qBand.tile.Fits fun q => f q := by
  refine ⟨hf.reg.ofReal, M, fun q hq => (hf.jet q hq).ofReal.mono_set (fun v hv => ?_)⟩
  refine le_trans (show ‖v‖ ≤ Real.exp (-1e26) from hv) ?_
  tfast

lemma val (hf : SpeedFits f M) {x} (hx : x ∈ qSlab.dom) :
    speedProf f x = cOfReal (f x.2) := by
  rw [speedProf, TrigonometricField.snd_apply _ hx, TrigonometricField.build_apply hf.fits hx.2]

lemma realJet (hf : SpeedFits f M) :
    RealJet (speedPkt f) (fun x => f x.2) {v | ‖v.2‖ ≤ ‖B‖⁻¹} M where
  sole := speedPkt_sole _
  val hx := by rw [speedPkt_zero, hf.val hx]
  jet x hx := (hf.jet _ hx.2).comp_linear (x := x) (.snd ..) fun _ h => h

lemma profile (hf : SpeedFits f M) : Profile (speedPkt f) f :=
  ⟨hf.realJet.toOfReal, hf.realJet.rate (cpowN_pos _).ne' (by simp) 0⟩

lemma norm_le (hf : SpeedFits f M) : ‖speedPkt f‖ ≤ M :=
  hf.realJet.norm_le

end SpeedFits
end

/-! ## q and its inverse -/

namespace ElasticDrive.Pad

/-- Incident normalized ideal axial speed. -/
def Q : Qpkt := speed

lemma profile_Q : Profile Q (fun q => q) :=
  Profile.mkSingle speedFld_apply speed_rate

lemma Q_norm : ‖Q‖ ≤ 1 :=
  profile_Q.norm_le fun _ h => (norm_of_mem_qBand h).le

end ElasticDrive.Pad

namespace Compact

def invSpeed : Qpkt := Pack.single 0 invFld

lemma speed_mul_inv : speed * invSpeed = 1 := by
  rw [speed, invSpeed, Pack.single_mul_single, add_zero, speed_inv]
  rfl

lemma profile_invSpeed : Profile invSpeed (fun q => q⁻¹) :=
  Profile.mkSingle inv_at inv_rate

lemma inv_bound : ‖invSpeed‖ ≤ 1 :=
  profile_invSpeed.norm_le fun _ h => by rw [norm_inv, norm_of_mem_qBand h, inv_one]

lemma nearer {u} (h : ‖u - speed‖ < 1) : ‖u * invSpeed - 1‖ < 1 := by
  rw [← speed_mul_inv, ← sub_mul]
  exact ((norm_mul_le ..).trans (mul_le_of_le_one_right (norm_nonneg _) inv_bound)).trans_lt h

end Compact
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
