module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.DampingInCompactSpeedTransport
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Frozen.LowDegreeModelOfPressureMismatch
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SpeedOnly
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.IncomingGratingOperators
public import OAI.Analysis.AsymptoticField.DirectionalDerivative
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Relations
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.Representatives
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.HorizontalRegularityOfLowPackets
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.VerticalPacketOperators
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.OpVert


open OAI.Analysis
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer
open AsymptoticField Packet Frozen Compact
open scoped FastCol FastPack

variable [Scale]

/-! ## Recipes -/

namespace Frozen

def lap : Qpkt →L[𝓒] Qpkt := dz ∘L dz + da ∘L da

lemma lap_eq (f : Qpkt) : lap f = dz (dz f) + da (da f) := rfl

/-- Linear axial velocity response. -/
def vel : Qpkt →L[𝓒] Qpkt := -(fret ∘L dz)

/-- Linear angular velocity (also angular momentum at unit radius). -/
def turn : Qpkt →L[𝓒] Qpkt := -(fret ∘L da)

lemma vel_eq (f : Qpkt) : vel f = -fret (dz f) := rfl
lemma turn_eq (f : Qpkt) : turn f = -fret (da f) := rfl

/-- Quadratic axial energy. -/
def kick (f f' : Qpkt) : Qpkt :=
  (2 : 𝓒)⁻¹ • (vel f * vel f')

/-- Modeled spin through degree two. -/
def torque [Data] (p : Skt) : Qpkt :=
  turn (liftQ (level p)) + spinKick p p

variable [KPop]

def popFld (s : Bank) : TrigonometricField qSlab := speedProf (popK s)

/-- Density population (K speeds). -/
def pop (s : Bank) : Qpkt := speedPkt (popK s)

lemma popFits [KPopBounds] (s) : SpeedFits (popK s) (‖K‖⁻¹ ^ 2) where
  reg := (KPopBounds.properties s).reg.mono (Set.subset_univ _)
  jet q _ := by
    have h := KPopBounds.properties s
    refine ((h.cjet q).mono (h.norm_le q)).mono_set ?_
    intro v hv
    refine (mul_le_mul_of_nonneg_right (show ‖v‖ ≤ ‖B‖⁻¹ from hv) (norm_nonneg _)).trans ?_
    tfast

lemma popFld_apply [KPopBounds] (s) {x} (hx : x ∈ qSlab.dom) : popFld s x = popK s x.2 :=
  (popFits s).val hx

lemma pop_mul (s) (f : Qpkt) (i : Label) : (pop s * f) i = popFld s * f i := by
  rw [pop, speedPkt, Pack.single_mul_apply, sub_zero]
  rfl

/-- Linear density response. -/
def den (s : Bank) : Qpkt →L[𝓒] Qpkt :=
  ContinuousLinearMap.mul 𝓒 _ (pop s) ∘L fret ∘L fret ∘L lap

lemma den_eq (s) (f : Qpkt) : den s f = pop s * fret (fret (lap f)) := rfl

lemma den_coeff (s) (f : Qpkt) (i : Label) :
    den s f i = popFld s * fret (fret (lap f)) i :=
  pop_mul _ _ _

variable [GratingSpectrum]

/-- Total first-order density (including grating). -/
def waves (s : Bank) (p : Ypk) (b : Skt) : Qpkt :=
  den s (liftQ p) + frost b

/-- Second-order density response, in unsymmetrized form:
axial velocity-squared pressure and conservative density flux. -/
def beats (s : Bank) (p : Ypk) (b : Skt) (p' : Ypk) : Qpkt :=
  den s (kick (liftQ p) (liftQ p')) + vel (waves s p b * vel (liftQ p'))

variable [Data]

/-- Formulas for the response terms in `Model`, the energy on
the spin levels, and the quadratic angular momentum there. -/
class Formula : Prop where
  moment_eq (s p) : moment s p = (K : 𝓒) • intQ (den s (liftQ p))
  cross_eq (s p b p') : cross s (p, b) p' = (K : 𝓒) • intQ (beats s p b p')
  energy_eq (p p') : energy p p' = kick (liftQ (level p)) (liftQ (level p'))
  spinKick_eq (p p') :
    spinKick p p' = turn (liftQ (Elastic.pad (outBil p p')) + energy p p')

end Frozen

/-! ## Preservation properties -/

section
variable {w : Width} {f g : Qpkt}

lemma SpeedFits.compact {μ : 𝓡 → 𝓡} {M : ℝ} (hf : SpeedFits μ M) :
    CompactSym w (speedPkt μ) :=
  hf.profile.macro.compact hf.profile.base.q

namespace CompactSym

lemma lap (hf : CompactSym w f) : CompactSym w (lap f) := by
  rw [lap_eq]
  exact hf.dz.dz.add hf.da.da

lemma pop [KPop] [KPopBounds] (s) : CompactSym w (pop s) := (popFits s).compact

lemma vel (hf : CompactSym w f) : CompactSym w (vel f) := by
  simp only [vel_eq]
  exact hf.dz.fret.neg

lemma turn (hf : CompactSym w f) : CompactSym w (turn f) := by
  simp only [turn_eq]
  exact hf.da.fret.neg

lemma kick (hf : CompactSym w f) (hg : CompactSym w g) : CompactSym w (kick f g) :=
  (hf.vel.mul hg.vel).smul _

lemma den [KPop] [KPopBounds] (hf : CompactSym w f) (s) : CompactSym w (den s f) := by
  rw [den_eq]
  exact (pop s).mul hf.lap.fret.fret

end CompactSym

namespace Frozen
variable (f)

lemma lap_part (p) : lap (f.part p) = (lap f).part p := by
  simp only [lap_eq, pd_part, da_part, Pack.part_add]

lemma lap_star : lap (star f) = star (lap f) := by
  simp only [lap_eq, pd_star, da_star, star_add]

lemma pop_mul_part [KPop] (s) (p) : pop s * f.part p = (pop s * f).part p := by
  refine Pack.ext fun i => ?_
  by_cases h : p i <;> simp [pop_mul, h]

lemma pop_star [KPop] [KPopBounds] (s) : star (pop s) = pop s := (popFits s).profile.real

private lemma part_negate (p) : (-f).part p = -(f.part p) := by
  refine Pack.ext fun i => ?_
  by_cases h : p i <;> simp [h]

lemma vel_part (p) : vel (f.part p) = (vel f).part p := by
  simp only [vel_eq, pd_part, fret_part, part_negate]

lemma turn_part (p) : turn (f.part p) = (turn f).part p := by
  simp only [turn_eq, da_part, fret_part, part_negate]

lemma den_part [KPop] (s) (p) : den s (f.part p) = (den s f).part p := by
  simp only [den_eq, lap_part, fret_part, pop_mul_part]

lemma den_star [KPop] [KPopBounds] (s) : den s (star f) = star (den s f) := by
  simp only [den_eq, lap_star, ← star_fret, star_mul', pop_star]

end Frozen

/-!
## Left support

Frozen waves traveling into the core have an incoming part and
a pressure-response part. We track the left support of the latter,
to solve frozen transport with zero data to the left.
-/

namespace Compact

namespace Left

lemma zero : Left 0 := fun _ _ _ _ _ => rfl

lemma add (hf : Left f) (hg : Left g) : Left (f + g) := by
  intro i x hx ha hb
  rw [Pack.add_apply, TrigonometricField.add_apply, hf i x hx ha hb, hg i x hx ha hb, add_zero]

lemma neg (hf : Left f) : Left (-f) := by
  intro i x hx ha hb
  rw [Pack.neg_apply, TrigonometricField.neg_apply, hf i x hx ha hb, neg_zero]

lemma smul (hf : Left f) (c : 𝓒) : Left (c • f) := by
  intro i x hx ha hb
  rw [Pack.smul_apply, TrigonometricField.smul_apply, hf i x hx ha hb, smul_zero]

lemma mul (hf : Left f) (g : Qpkt) : Left (f * g) := by
  intro i x hx ha hb
  exact mul_at_zero (fun j _ _ => by rw [hf j x hx ha hb, zero_mul])

lemma mul_left (hf : Left f) (g : Qpkt) : Left (g * f) := mul_comm g f ▸ hf.mul g

lemma da (hf : Left f) : Left (da f) := by
  intro i x hx ha hb
  rw [da_apply, TrigonometricField.smul_apply, hf i x hx ha hb, smul_zero]

lemma dz (hf : Left f) : Left (dz f) := by
  let s : Set Coord := {x | Frame.z x < 0} ∩ {x | Real.exp Ex.b < ‖Frame.z x‖}
  have hs : IsOpen s := (isOpen_Iio.preimage Frame.z.continuous).inter
    (isOpen_Ioi.preimage Frame.z.continuous.norm)
  have h : Agree s f 0 := fun i x hx h => hf i x hx h.1 h.2
  have e := (h.dz hs).trans (.of_eq (ContinuousLinearMap.map_zero _))
  exact fun i x hx ha hb => e i x hx ⟨ha, hb⟩

lemma of_core {w} (hf : Core w f) (hk : kp f = f) : Left f := by
  intro i x hx _ hb
  by_cases hi : Label.isK i
  · by_contra h
    have hs := hf i x hx h
    rw [w.norm_κ_eq hi.not_low, hi.norm_k] at hs
    exact hs.not_gt ((show ‖B‖ < Real.exp Ex.b * ‖K‖ by tfast).trans
      (mul_lt_mul_of_pos_right hb (by tfast)))
  rw [← hk]
  change (Pack.part Label.isK f) i x = _
  simp [hi]

lemma lap (hf : Left f) : Left (lap f) := by
  rw [lap_eq]
  exact hf.dz.dz.add hf.da.da

end Left

lemma fret_label {i : Label} (h : f i = 0) : fret f i = 0 := by
  refine TrigonometricField.ext fun x hx => ?_
  have : ‖fret f i x‖ ≤ Real.exp (3 * Ex.b) * 0 :=
    fret_bound hx (fun _ _ => by simp [h])
  simpa using this

lemma fret_congr {i : Label} (h : f i = g i) : fret f i = fret g i := by
  have := fret_label (show (f - g) i = 0 from sub_eq_zero.mpr h)
  rwa [map_sub, Pack.sub_apply, sub_eq_zero] at this

lemma da_fret (f : Qpkt) : da (fret f) = fret (da f) := by
  refine Pack.ext fun i => ?_
  rw [da_apply, ← Pack.smul_apply, ← map_smul]
  exact fret_congr (da_apply f i).symm

lemma Left.dz_fret (hf : Left f) (i) {x} (hx : x ∈ qSlab.dom)
    (hz : Frame.z x < 0 ∨ ‖Frame.z x‖ ≤ Real.exp Ex.b) :
    Packet.dz (Compact.fret f) i x = Compact.fret (Packet.dz f) i x := by
  by_cases hb : ‖Frame.z x‖ ≤ Real.exp Ex.b
  · exact Compact.dz_fret f i hx hb
  have ha := hz.resolve_right hb
  rw [hf.fret.dz i x hx ha (not_le.mp hb), hf.dz.fret i x hx ha (not_le.mp hb)]

namespace Left

lemma vel (hf : Left f) : Left (vel f) := by
  simp only [vel_eq]
  exact hf.dz.fret.neg

lemma turn (hf : Left f) : Left (turn f) := by
  simp only [turn_eq]
  exact hf.da.fret.neg

lemma kick (hf : Left f) (g : Qpkt) : Left (kick f g) :=
  (hf.vel.mul _).smul _

lemma den [KPop] (hf : Left f) (s) : Left (den s f) := by
  rw [den_eq]
  exact hf.lap.fret.fret.mul_left _

end Left
end Compact
end

/-!
## Fixed-time estimates for frozen waves

Elementary tools for estimates by slices. Norms at fixed time and
label, also with speed or level fixed, are useful for linear responses
and also give bounds for interactions. For the latter, given a bound
jointly for the two inputs, `pair_mul` allows passing it through
separate operations on the two factors.
-/

namespace Frozen

section Pair
omit [Scale]
variable {X Y : Type*} {M a b E E' : ℝ}

/-- A bound in terms of a family can be rescaled by an arbitrary weight. -/
lemma scale_right {f : X → ℝ} (hb : 0 ≤ b) (hM : 0 ≤ M)
    (hE : 0 ≤ E) (h : ∀ N, (∀ x, f x ≤ N) → a ≤ E * N)
    (hf : ∀ x, f x * b ≤ M) : a * b ≤ E * M := by
  rcases hb.eq_or_lt with he | ht
  · rw [← he, mul_zero]; exact mul_nonneg hE hM
  rw [← le_div_iff₀ ht, mul_div_assoc]
  exact h _ fun x => (le_div_iff₀ ht).mpr (hf x)

lemma pair_mul {f : X → ℝ} {g : Y → ℝ}
    (h : ∀ x y, f x * g y ≤ M)
    (ha : 0 ≤ a) (hg : ∀ y, 0 ≤ g y) (hM : 0 ≤ M) (hE : 0 ≤ E) (hE' : 0 ≤ E')
    (hf : ∀ N, (∀ x, f x ≤ N) → a ≤ E * N)
    (hb : ∀ N, (∀ y, g y ≤ N) → b ≤ E' * N) :
    a * b ≤ E * E' * M := by
  rw [mul_comm a, mul_comm E E', mul_assoc]
  refine scale_right ha (mul_nonneg hE hM) hE' hb fun y => ?_
  rw [mul_comm]
  exact scale_right (hg y) hM hE hf fun x => h x y

end Pair

section

variable {M M' : ℝ} {t : 𝓡} {i : Label}

namespace SAt
variable {p p' : Skt}

lemma nonneg (hp : SAt p t i M) : 0 ≤ M := (norm_nonneg _).trans (hp 0)
lemma mono (hp : SAt p t i M) (h : M ≤ M') : SAt p t i M' := fun z => (hp z).trans h

lemma add (hp : SAt p t i M) (hp' : SAt p' t i M) : SAt (p + p') t i M :=
  fun z => um_add (hp z) (hp' z)

lemma lift (hp : SAt p t i M) (ht : t ∈ timeTile.dom) : YAt (liftY p) t i M := by
  intro z y hy
  rw [liftY_apply _ _ (show ((t, z), y) ∈ ySlab.dom from ⟨⟨ht, trivial⟩, hy⟩)]
  exact hp z

end SAt

namespace YAt
variable {p p' : Ypk}

lemma nonneg (hp : YAt p t i M) : 0 ≤ M :=
  (norm_nonneg _).trans (hp 0 _ zero_mem_yBand)

lemma mono (hp : YAt p t i M) (h : M ≤ M') : YAt p t i M' :=
  fun z y hy => (hp z y hy).trans h

lemma add (hp : YAt p t i M) (hp' : YAt p' t i M) : YAt (p + p') t i M :=
  fun z y hy => um_add (hp z y hy) (hp' z y hy)

lemma zero (h : 0 ≤ M) : YAt 0 t i M :=
  fun _ _ _ => norm_zero.trans_le h

lemma proj (hp : YAt p t i M) : YAt (kp p) t i M := by
  intro z y hy
  change ‖p.part Label.isK i _‖ ≤ _
  by_cases hi : Label.isK i
  · simpa [hi] using hp z y hy
  · simpa [hi] using hp.nonneg

lemma int (hp : YAt p t i M) (ht : t ∈ timeTile.dom) (b : Block) :
    SAt (intY b p) t i M := fun z => by
  apply (vert_intY b).point p ⟨ht, trivial⟩
  rintro ⟨⟨t', z'⟩, y⟩ hx (rfl : t' = t) (rfl : z' = z)
  exact hp _ y hx.2

lemma lift (hp : YAt p t i M) (ht : t ∈ timeTile.dom) : QAt (liftQ p) t i M := by
  intro z y hy q hq
  rw [liftQ_apply _ _ (show (((t, z), y), q) ∈ qSlab.dom from ⟨⟨⟨ht, trivial⟩, hy⟩, hq⟩)]
  exact hp z y hy

lemma closed : IsClosed {p | YAt p t i M} := by
  simp only [YAt, Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le ((TrigonometricField.continuous_apply _).comp
      (Pack.continuous_apply i)).norm continuous_const

lemma of_norm (h : ‖p‖ ≤ M) : YAt p t i M :=
  fun _ _ _ => (Packet.norm_at_le p _ _).trans h

lemma norm_le (h : ∀ i t, t ∈ timeTile.dom → YAt p t i M) : ‖p‖ ≤ M :=
  Packet.norm_le fun i _ hx => h i _ hx.1.1 _ _ hx.2

end YAt

/-- Transverse coordinates, i.e. an axial line. -/
structure Fiber where
  t : 𝓡
  y : 𝓡
  q : 𝓡
  ht : t ∈ timeTile.dom
  hy : y ∈ yBand.dom
  hq : q ∈ qBand.dom

def Fiber.pt (r : Fiber) (z : 𝓡) := (((r.t, z), r.y), r.q)

lemma Fiber.dom (r : Fiber) (z) : r.pt z ∈ qSlab.dom :=
  ⟨⟨⟨r.ht, trivial⟩, r.hy⟩, r.hq⟩

lemma Fiber.setZ (r : Fiber) (z z') : Frame.setZ (r.pt z) z' = r.pt z' := by
  rw [pt, Frame.setZ_prod, Frame.setZ_prod, Frame.setZ_base]
  rfl

/-- A bound on varying the axial coordinate only. -/
def Along (f : Qpkt) (r : Fiber) (i : Label) (M : ℝ) : Prop :=
  ∀ z, ‖f i (r.pt z)‖ ≤ M

namespace Along

variable {f g : Qpkt} {r : Fiber}

lemma nonneg (hf : Along f r i M) : 0 ≤ M := (norm_nonneg _).trans (hf 0)
lemma mono (hf : Along f r i M) (h : M ≤ M') : Along f r i M' := fun z => (hf z).trans h

lemma add (hf : Along f r i M) (hg : Along g r i M) : Along (f + g) r i M :=
  fun z => um_add (hf z) (hg z)

lemma neg (hf : Along f r i M) : Along (-f) r i M := fun z => (norm_neg _).trans_le (hf z)

lemma dz (hf : Along f r i M) : Along (dz f) r i (‖K‖ * M) := by
  intro z
  exact TrigonometricField.dz_point (f := f i) (r.dom z) (fun z' _ _ => r.setZ z z' ▸ hf z')

lemma da (hf : Along f r i M) : Along (da f) r i M := by
  intro z
  rw [da_apply, TrigonometricField.smul_apply]
  exact um_smul_left (Label.norm_im_le i) (hf z)

lemma lift {p : Ypk} (hp : ∀ z, ‖p i ((r.t, z), r.y)‖ ≤ M) : Along (liftQ p) r i M := by
  intro z
  rw [liftQ_apply _ _ (r.dom z)]
  exact hp z

lemma smul (hf : Along f r i M) {c : 𝓒} (hc : ‖c‖ ≤ 1) :
    Along (c • f) r i M := by
  intro z
  rw [Pack.smul_apply, TrigonometricField.smul_apply]
  exact um_smul_left hc (hf z)

lemma null (hf : Along f r i 0) (z) : f i (r.pt z) = 0 := norm_le_zero_iff.mp (hf z)

end Along

end

variable {f g : Qpkt}

namespace Along

variable {M : ℝ} {r : Fiber} {i : Label}

lemma lap (hf : Along f r i M) : Along (lap f) r i (‖K‖ ^ 2 * M) := by
  rw [lap_eq, sq, mul_assoc]
  refine hf.dz.dz.add (hf.da.da.mono ?_)
  rw [← mul_assoc]
  exact le_mul_of_one_le_left hf.nonneg (by tfast)

lemma fret (hf : Along f r i M) :
    Along (fret f) r i (Real.exp (3 * Ex.b) * M) :=
  fun z => fret_bound (r.dom z) fun u _ => r.setZ z u ▸ hf u

lemma vel (hf : Along f r i M) :
    Along (vel f) r i (Real.exp (3 * Ex.b) * ‖K‖ * M) := by
  simp only [vel_eq, mul_assoc]
  exact hf.dz.fret.neg

lemma turn (hf : Along f r i M) :
    Along (turn f) r i (Real.exp (3 * Ex.b) * M) := by
  simp only [turn_eq]
  exact hf.da.fret.neg

variable [KPop] [KPopBounds]

lemma den_fine (hf : Along f r i M) (s) :
    Along (den s f) r i (‖popK s r.q‖ * (Real.exp (6 * Ex.b) * ‖K‖ ^ 2 * M)) := by
  intro z
  rw [den_coeff, TrigonometricField.mul_apply, popFld_apply _ (r.dom z), norm_mul, norm_algebraMap']
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (hf.lap.fret.fret z).trans_eq
  simp only [← mul_assoc]
  exact congrArg (· * M) (by tfast)

lemma den (hf : Along f r i M) (s) :
    Along (den s f) r i (Real.exp (6 * Ex.b) * M) := by
  refine (hf.den_fine s).mono ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hf.nonneg
  exact (mul_le_mul_of_nonneg_right ((KPopBounds.properties s).norm_le r.q)
    (show 0 ≤ Real.exp (6 * Ex.b) * ‖K‖ ^ 2 by tfast)).trans (by tfast)

end Along

/-! ## Frozen transport -/

section

open ContinuousLinearMap renaming map_neg → lneg, map_add → ladd

def iFreq : Label →+ 𝓒 where
  toFun i := cI * Label.ω i
  map_zero' := by simp
  map_add' := by simp [mul_add]

lemma iFreq_bdd (i) : ‖iFreq i‖ ≤ ‖K‖ := by
  change ‖cI * (Label.ω i : 𝓒)‖ ≤ ‖K‖
  rw [norm_mul, norm_algebraMap', norm_cI, one_mul]
  exact Label.norm_ω_le i

/-- Frozen version of travel: `∂t` replaced by `-iω`. -/
def stream : Qpkt →L[𝓒] Qpkt :=
  ContinuousLinearMap.mul 𝓒 _ speed ∘L dz - Pack.scale iFreq iFreq_bdd

lemma stream_def (f : Qpkt) :
    stream f = speed * dz f - Pack.scale iFreq iFreq_bdd f := rfl

lemma stream_mul (f g : Qpkt) : stream (f * g) = stream f * g + f * stream g := by
  simp only [stream_def, pd_mul, Pack.scale_mul]
  exact aux ..
where
  aux {R : Type} [CommRing R] (s f g a b c d : R) :
      s * (a * g + f * b) - (c * g + f * d) = (s * a - c) * g + f * (s * b - d) := by ring

/-- The region on which we use the frozen transport equation
(the core, extended to the left). -/
def zone : Set Coord := {x | Frame.z x < 0 ∨ ‖Frame.z x‖ ≤ Real.exp Ex.b}

lemma zone_open : IsOpen zone := by
  change IsOpen (_ ∪ {x : Coord | ‖Frame.z x‖ ≤ Real.exp Ex.b})
  apply IsOpen.union (isOpen_Iio.preimage Frame.z.continuous)
  exact (um_box_isOpen (Real.exp_pos _)).preimage Frame.z.continuous

lemma zone_left {x} (hx : x ∈ zone) {u} (hu : u ≤ Frame.z x) :
    Frame.setZ x u ∈ zone := by
  unfold zone
  rw [Set.mem_ofPred_eq, Frame.z_setZ]
  rcases hx with h | h
  · exact .inl (hu.trans_lt h)
  · exact (lt_or_ge u 0).imp_right fun h0 => (AsymptoticField.norm_mono h0 hu).trans h

lemma stream_at (f : Qpkt) (i) {x} (hx : x ∈ qSlab.dom) :
    stream f i x = x.2 * dz f i x - cI * Label.ω i * f i x := by
  simp only [stream_def, Pack.sub_apply, TrigonometricField.sub_apply, speed_mul_at _ _ hx]
  rfl

lemma agree_fret (h : Agree zone f g) : Agree zone (fret f) (fret g) := by
  intro i x hx hz
  have hb : ‖fret (f - g) i x‖ ≤ Real.exp (3 * Ex.b) * 0 := by
    apply fret_bound hx
    intro u hu
    rw [Pack.sub_apply, TrigonometricField.sub_apply, h i _ (Panel.setZ_dom hx) (zone_left hz hu)]
    simp
  rwa [map_sub, Pack.sub_apply, TrigonometricField.sub_apply,
    mul_zero, norm_le_zero_iff, sub_eq_zero] at hb

lemma stream_fret (hf : Left f) : Agree zone (stream (fret f)) f := by
  intro i _ hx hz
  rw [stream_at _ _ hx, fret_eq hf i hx hz]

lemma stream_vel (hf : Left f) : Agree zone (stream (vel f)) (-dz f) := by
  simp only [vel_eq, lneg]
  exact (stream_fret hf.dz).neg

lemma stream_turn (hf : Left f) : Agree zone (stream (turn f)) (-da f) := by
  simp only [turn_eq, lneg]
  exact (stream_fret hf.da).neg

lemma dz_fret_zone (hf : Left f) : Agree zone (dz (fret f)) (fret (dz f)) :=
  fun i _ hx hz => hf.dz_fret i hx hz

lemma dz_vel (hf : Left f) : Agree zone (dz (vel f)) (vel (dz f)) := by
  simp only [vel_eq, lneg]
  exact (dz_fret_zone hf.dz).neg

lemma dz_turn (hf : Left f) : Agree zone (dz (turn f)) (turn (dz f)) := by
  simp only [turn_eq, lneg, ← pd_da]
  exact (dz_fret_zone hf.da).neg

lemma agree_vel (h : Agree zone f g) : Agree zone (vel f) (vel g) := by
  simp only [vel_eq]
  exact (agree_fret (h.dz zone_open)).neg

lemma agree_turn (h : Agree zone f g) : Agree zone (turn f) (turn g) := by
  simp only [turn_eq]
  exact (agree_fret h.da).neg

lemma da_vel (hf : Left f) : Agree zone (da (vel f)) (dz (turn f)) := by
  refine Agree.trans ?_ (dz_turn hf).symm
  simp only [vel_eq, lneg, da_fret, turn_eq]
  rfl

lemma divergence (hf : Left f) :
    Agree zone (dz (vel f) + da (turn f)) (-fret (lap f)) := by
  simp only [turn_eq, lneg, da_fret, lap_eq, ladd, neg_add]
  rw [← vel_eq]
  exact (dz_vel hf).add (.refl _ _)

variable [KPop]

lemma dz_pop (s) : dz (pop s) = 0 := speedPkt_pd _ rfl

lemma stream_pop (s) : stream (pop s) = 0 := by
  rw [stream_def, dz_pop]
  simp only [pop, speedPkt, Pack.scale_single, map_zero, zero_smul,
    mul_zero, Pack.single_zero, sub_zero]

lemma stream_den (hf : Left f) (s) :
    Agree zone (stream (den s f)) (pop s * -(dz (vel f) + da (turn f))) := by
  simp only [den_eq, stream_mul, stream_pop, zero_mul, zero_add]
  apply Agree.mul_left
  refine (stream_fret hf.lap.fret).trans ?_
  simpa only [neg_neg] using (divergence hf).symm.neg

lemma dz_den (hf : Left f) (s) : Agree zone (dz (den s f)) (den s (dz f)) := by
  simp only [den_eq, pd_mul, dz_pop, zero_mul, zero_add]
  apply Agree.mul_left
  refine (dz_fret_zone hf.lap.fret).trans (agree_fret ((dz_fret_zone hf.lap).trans ?_))
  simp only [lap_eq, ladd, pd_da]
  rfl

lemma agree_den (h : Agree zone f g) (s) : Agree zone (den s f) (den s g) := by
  simp only [den_eq, lap_eq]
  apply Agree.mul_left
  exact agree_fret (agree_fret (((h.dz zone_open).dz zone_open).add h.da.da))

end

/-!
## Characteristics on particle slabs

Two elementary ODE calculations used in the frozen approximation,
Paper II A8.6:

* The linear frozen response is a retarded integral on an axial
  characteristic at fixed time.
* For estimates of errors use frozen travel too. Same integrating
  factor here and also useful in the spin response.
-/

open Set

variable {t y q : 𝓡}

/-- Unchirped envelope, with any constant phase `θ`. Vary axial coordinate
at fixed time, y and speed. -/
def dechirp (θ : 𝓡) (f : Qpkt) (l : Label) (t y q z : 𝓡) : 𝓒 :=
  wave (θ + -(Label.ω l / q) * z) * f l (((t, z), y), q)

lemma norm_dechirp (θ : 𝓡) (f : Qpkt) (l : Label) (t y q z : 𝓡) :
    ‖dechirp θ f l t y q z‖ = ‖f l (((t, z), y), q)‖ := by
  simp [dechirp]

variable (ht : t ∈ timeTile.dom) (hy : y ∈ yBand.dom) (hq : q ∈ qBand.dom)
include ht hy hq

lemma regular_ray (f : Qpkt) (l : Label) :
    Regular fun z => f l (((t, z), y), q) :=
  (f l).reg.comp (by fun_prop) (fun _ _ => ⟨⟨⟨ht, trivial⟩, hy⟩, hq⟩)

lemma cdat_ray (f : Qpkt) (l : Label) (x : 𝓡) :
    HasRegularDerivAlongAt x 1 (fun z => f l (((t, z), y), q)) (dz f l (((t, x), y), q)) := by
  have hx : (((t, x), y), q) ∈ qSlab.dom := ⟨⟨⟨ht, trivial⟩, hy⟩, hq⟩
  have dr : HasRegularDerivAlongAt x 1 (fun z => (((t, z), y), q)) Frame.ez := by
    jets
    rw [Frame.ez_prod, Frame.ez_prod, Frame.ez_base]
  rw [dz, pd_apply, TrigonometricField.pd_apply _ _ hx]
  exact dr.after _ ((f l).reg.regAt (qSlab.isOpen.mem_nhds hx))

lemma regular_dechirp (θ : 𝓡) (f : Qpkt) (l : Label) :
    Regular (dechirp θ f l t y q) := by
  unfold dechirp
  exact RegularOn.mul (by fun_prop) (regular_ray ht hy hq f l)

private lemma cd_dechirp (θ : 𝓡) (f : Qpkt) (l : Label) (z : 𝓡) :
    HasRegularDerivAlongAt z 1 (fun x => (q : 𝓒) * dechirp θ f l t y q x)
      (wave (θ + -(Label.ω l / q) * z) *
        (q * dz f l (((t, z), y), q) - cI * Label.ω l * f l (((t, z), y), q))) := by
  unfold dechirp
  generalize Label.ω l = w
  jets [cdat_ray ht hy hq f l z]
  have hqw : (q : 𝓒) * ((w / q : 𝓡) : 𝓒) = w := by
    rw [← map_mul, mul_div_cancel₀ _ (qBand.ne hq)]
  simp only [zero_mul, zero_add, mul_one, map_neg]
  linear_combination
    -cI * wave (θ + -(w / q) * z) * f l (((t, z), y), q) * hqw

lemma hasDerivAt_dechirp (θ : 𝓡) (f : Qpkt) (l : Label) (z : 𝓡) :
    HasDerivAt (dechirp θ f l t y q)
      (wave (θ + -(Label.ω l / q) * z) *
        (q * dz f l (((t, z), y), q) - cI * Label.ω l * f l (((t, z), y), q)) / q) z := by
  have q0 : (q : 𝓒) ≠ 0 := (map_ne_zero_iff _ (algebraMap 𝓡 𝓒).injective).mpr (qBand.ne hq)
  simpa only [mul_div_cancel_left₀ _ q0] using
    (cd_dechirp ht hy hq θ f l z).hasDerivAt.div_const (q : 𝓒)

/-- Frozen propagation estimate on a short axial interval. -/
lemma propagation (θ : 𝓡) {a b : 𝓡} {f : Qpkt} {i : Label} {M : ℝ}
    (h : ∀ x ∈ uIcc a b, ‖q * dz f i (((t, x), y), q) -
        cI * Label.ω i * f i (((t, x), y), q)‖ ≤ M) :
    ‖dechirp θ f i t y q b - dechirp θ f i t y q a‖ ≤ ‖b - a‖ * M := by
  apply ((regular_dechirp ht hy hq θ f i).ni.mono (subset_univ _)).norm_sub_le'
    (fun z _ => (hasDerivAt_dechirp ht hy hq θ f i z).hasDerivWithinAt)
  intro x hx
  rw [norm_div, norm_mul, norm_wave, one_mul, norm_algebraMap', norm_of_mem_qBand hq, div_one]
  exact h x hx

/-- Frozen Green formula on the core. Applying the left primitive
twice just inserts the lever arm. We exhibit a single primitive for
the RHS; use the equation for the two primitives along the ray,
and their vanishing on the left. -/
theorem fret_fret
    {f : Qpkt} (hf : Left f) (l : Label)
    (z : 𝓡) (hz : ‖z‖ ≤ Real.exp Ex.b) :
    q ^ 2 • fret (fret f) l (((t, z), y), q) =
      intervalIntegral (-cpowN (1.5 * Ex.b)) z (fun x =>
        (z - x) • (wave (Label.ω l / q * (z - x)) * f l (((t, x), y), q))) := by
  have hdom (x : 𝓡) : (((t, x), y), q) ∈ qSlab.dom := ⟨⟨⟨ht, trivial⟩, hy⟩, hq⟩
  let a : 𝓡 := -cpowN (1.5 * Ex.b)
  have han : a < 0 := neg_neg_of_pos (cpowN_pos _)
  have hal : Real.exp Ex.b < ‖a‖ := by unfold a; rw [norm_neg]; tfast
  have hs {x} (hx : x ∈ uIcc a z) : x < 0 ∨ ‖x‖ ≤ Real.exp Ex.b := by
    rcases mem_uIcc.mp hx with h | h
    · exact (lt_or_ge x 0).imp_right (fun h0 => (AsymptoticField.norm_mono h0 h.2).trans hz)
    · exact Or.inl (lt_of_le_of_lt h.2 han)
  let θ := Label.ω l / q * z
  let u (f : Qpkt) (x : 𝓡) := (q : 𝓒) * dechirp θ f l t y q x
  let F (x : 𝓡) := q • u (fret (fret f)) x + (z - x) • u (fret f) x
  have ur (f : Qpkt) : Regular (u f) :=
    (RegularOn.const _).mul (regular_dechirp ht hy hq θ f _)
  have hF : Regular F := by unfold F; fun_prop
  rw [intervalIntegral_eq_sub (hF.ni.mono (subset_univ (uIcc a z)))]
  · simp only [F, u, dechirp, θ, neg_mul,
      hf.fret l _ (hdom a) han hal, hf.fret.fret l _ (hdom a) han hal]
    simp [pow_two, Algebra.smul_def, mul_assoc]
  intro x hx
  have step (f : Qpkt) (left : Left f) :
      HasRegularDerivAlongAt x 1 (u (fret f))
        (wave (θ + -(Label.ω l / q) * x) * f l (((t, x), y), q)) := by
    rw [← fret_eq left l (hdom x) (hs hx)]
    exact cd_dechirp ht hy hq ..
  apply HasDerivAt.hasDerivWithinAt
  apply HasRegularDerivAlongAt.hasDerivAt
  rw [mul_sub, sub_eq_add_neg (Label.ω l / q * z), ← neg_mul]
  unfold F
  jets [step _ hf, step _ hf.fret]
  rw [zero_smul, zero_add, zero_sub, neg_smul, one_smul, Algebra.smul_def]
  exact add_neg_cancel_left ..

end Frozen
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
