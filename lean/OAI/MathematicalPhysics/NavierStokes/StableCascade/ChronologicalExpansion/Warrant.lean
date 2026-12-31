module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ChronologicalExpansion.Mild
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CascadeTransport.Gimbal
public import OAI.Analysis.AsymptoticField.Entropy.Definition

/-!
# Warrants: one-leg entropy theorem

Paper IV §CA.2 and §CA.3. Shared silk-form weather permits
low-entropy transmission. The roster label (`p`, in the unit
box) is assigned independently of the experiment; it may be
replicated arbitrarily, e.g. to include a whole table of settings.
No entropy bound on the weather **histories** is assumed. Only
spatial jets are priced.

`Haul` records a single passenger's departure and arrival, in
dual numbers, including an end gain (common to an array).
`Freight.low` propagates LowBits for whole arrays,
with a common warrant witnessing the simultaneous transmissions in
each experiment. Warrant can vary per experiment; e.g. stability fee
only needs to be uniform within each experiment.

Also here: rules charging transmissions for the actual game-facing
methods of Trip, given weather qualifications.
-/

open OAI.Analysis.AsymptoticField.Entropy OAI.Analysis.AsymptoticField.Hyperfinite
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.ChronologicalExpansion
open Analysis.AsymptoticField Set Function CascadeTransport CapsuleExposure RegularStages
open scoped FastCol Matrix Matrix.Norms.Elementwise

section
variable [Scale] [P : Params]

/-- Label (unit norm bound) and spatial point in the buffer. -/
abbrev silkDom : Set (AsymptoticVector3 × AsymptoticVector3) :=
  Metric.closedBall 0 1 ×ˢ buffer

abbrev LoomField := AsymptoticVector3 × AsymptoticVector3 → MCad Face

abbrev Press.fee := P.B 998.6
abbrev Press.gauge : Set (AsymptoticVector3 × AsymptoticVector3) :=
    Metric.closedBall 0 (Real.exp (-Press.fee))

/-- All-order jet bound, jointly in label and spatial point, with values in
histories. This is key: at the end of the Picard iteration we will be able
to cache *spatial* data. -/
abbrev Silk (F : LoomField) : Prop := JReg silkDom Press.gauge F

/-- Common to a whole array. -/
structure Warrant where
  leg : Leg
  fabric : LoomField
  silk : Silk fabric
  d : ℝ
  e : ℝ
  multiplier : Dot 𝓡

def Silk.warrant {F} (h : Silk F) (l : Leg) (d e : ℝ) (c : Dot 𝓡) : Warrant :=
  ⟨l, F, h, d, e, c⟩

/-- Agreement on passenger's label and spatial buffer. -/
def Warrant.Admits (J : Warrant) (p : AsymptoticVector3) (w : Dot Motor) : Prop :=
  Mild J.leg w J.d J.e ∧ ∀ t u, u ∈ buffer → face w t u = J.fabric (p, u) t

/-- Dual scaling of flames. -/
def kindle (c : Dot 𝓡) (X : Flame) : Flame :=
  c.1 • X + c.2 • flick X

/-- One passenger's transmission, with label `p` and warrant `J`. -/
structure Haul {i j : Dock} (J : Warrant) (p : AsymptoticVector3)
    (x : Dot (Parcel i)) (y : Dot (Parcel j)) : Prop where
  box : p ∈ Icc 0 1
  dep : Journal x
  arr : Journal y
  sent : ∃ w, J.Admits p w ∧
    publish y = kindle J.multiplier
      ((flue w).run (fixed J.leg.start) (fixed J.leg.stop) (publish x))

abbrev Papers (ι : RepresentativeSequence Type) [∀ i, Fintype (ι i)] (d : Dock) :=
  ColArray ι (capsule d)

/-- One whole array's transmission, given the roster of labels. -/
def Hauls {ι : RepresentativeSequence Type} [∀ i, Fintype (ι i)] {i j}
    (p : Ultra ι → AsymptoticVector3) (x : Dot (Papers ι i)) (y : Dot (Papers ι j)) :=
  ∃ J, ∀ k, Haul J (p k) (dget x k) (dget y k)

end

/-- Entropy propagation for one leg with warranted weather. -/
class Freight : Prop where
  low : ∀ [Scale] [P : Params] {ι : RepresentativeSequence Type}
    [∀ i, Fintype (ι i)] [∀ i, Nonempty (ι i)]
    {p : Ultra ι → AsymptoticVector3} {b : ℝ} {i j : Dock} {S : Set (Dot (Papers ι i))},
    NearlyInternal p → 100 * P.B 998.6 ≤ b → LowBits b S →
    LowBits b {y : Dot (Papers ι j) | ∃ x ∈ S, Hauls p x y}

variable [Scale] [Params]

/-! ## Multiplier and ride rules -/

omit [Params] in
lemma kindle_apply (c : Dot 𝓡) (X : Flame) (u) : kindle c X u = dscale c (X u) :=
  Prod.ext (by simp [kindle, dscale, flick, light, Dot.val]) rfl

lemma Torch.kindle (c : Dot 𝓡) : Torch (kindle c) := by
  have hf : Torch flick :=
    ⟨fun hx => hx.flick, fun _ _ => flick_add .., fun _ _ => flick_smul .., fun _ => rfl⟩
  exact (Torch.id.scale c.1).plus (hf.scale c.2)

lemma Watt.kindle {d : ℝ} (hd : 0 ≤ d) (c : Dot 𝓡) : Watt d (kindle c) (dm d c) := by
  have hf : Watt d flick d := by
    intro X B hx hb
    exact hb.flick hd
  exact (((Watt.id d).smul c.1).mono (by simpa using norm_fst_le_dm d c)).add
    ((hf.smul c.2).mono (by rw [mul_comm]; exact mul_norm_snd_le_dm d c))

lemma Journal.dscale {i} {x : Dot (Parcel i)} (hx : Journal x) (c : Dot 𝓡) :
    Journal (dscale c x) :=
  ⟨hx.1.smul _, (hx.2.smul _).add (hx.1.smul _)⟩

lemma publish_dscale {i} (x : Dot (Parcel i)) (c : Dot 𝓡) :
    publish (dscale c x) = kindle c (publish x) := by
  funext u
  rw [kindle_apply]
  simp [publish, dscale, light, Dot.val, Dot.vel, printField_smul, printField_add]

section
variable [Adapter] {l : Leg} {w : Dot Motor} {d e : ℝ}

lemma Mild.haul_stamp {F} (h : Mild l w d e) (hs : Silk F) {p : AsymptoticVector3} (hp : p ∈ Icc 0 1)
    (he : ∀ t u, u ∈ buffer → face w t u = F (p, u) t)
    {x z} (hz : Stamp l w x z) (hx : Journal x) (c : Dot 𝓡) :
    Haul (hs.warrant l d e c) p x (dscale c (finish z)) := by
  have H := h.delivery hz hx watch_stop
  rw [Hyper.col_std] at H
  exact ⟨hp, hx, H.1.dscale _, w, ⟨h, he⟩,
    (publish_dscale (finish z) c).trans (congrArg _ H.2)⟩

end

variable [Adapter] [Width] [Express] [Fleet] [Gimbal] [Wet] [GimbalLaw]
  {l : Leg} {k : Crew} (r : rides l k) (x : Dot (Load l k).X)
  (ha : (method l).gate x.l.val) (j : Ultra (Idx k)) {d e : ℝ}
include ha

/-- Actual Trip endpoint transmission has the requisite sharp field identity. -/
lemma Mild.haul_ride {F} (h : Mild l ((drive l (uport r j)).run x.l) d e)
    (hs : Silk F) {p : AsymptoticVector3} (hp : p ∈ Icc 0 1)
    (he : ∀ t u, u ∈ buffer → face ((drive l (uport r j)).run x.l) t u = F (p, u) t)
    (hx : Journal (dget x.r j)) :
    Haul (hs.warrant l d e (gain x.l)) p (dget x.r j) (dget ((ride l k).run x) j) := by
  rw [(GimbalLaw.law l).lands x j]
  exact h.haul_stamp hs hp he ((GimbalLaw.law l).stamp r x ha j) hx _

end StableCascade.ChronologicalExpansion

end

end OAI.MathematicalPhysics.NavierStokes
