module

public import OAI.NumberTheory.Beal.Calibration.SweepSetup
public import OAI.NumberTheory.Beal.ProbeCalculus.Residue

@[expose] public section
noncomputable section
set_option autoImplicit false

open NumberField Real Module Matrix
open scoped BigOperators

namespace OAI.NumberTheory.Beal.Calibration
open Cone ProbeCalculus

variable {K : Type} [Field K] [NumberField K] {q : ℕ} {A J : Type}

namespace SweepData

/-- Alphabet of noise symbols. -/
structure Noise (K : Type) [Field K] where
  α : Type
  [fin : Finite α]
  [ne : Nonempty α]
  play : α → 𝓞 K

attribute [instance] Noise.fin Noise.ne

variable [Fintype A] (s : SweepData K q A J) (n : Noise K)

/-- Independent noise on every coordinate. -/
abbrev noise : Env (Fin q × A → n.α) :=
  .pi fun _ => .atom s.P.angle.mid n.α

abbrev Assign := s.P.Assign × (Fin q × A → n.α)

abbrev context : Env (s.Assign n) :=
  s.P.env.prod (s.noise n)

/-- Vector of pure outputs. -/
def output (i : Fin q) (x : s.P.Assign) (a : A) : 𝓞 K :=
  s.P.out a i x

def Noise.vec (i : Fin q) (z : Fin q × A → n.α) (a : A) : 𝓞 K :=
  n.play (z (i, a))

/-- Vector of noisy outputs. -/
def mix (i : Fin q) (y : s.Assign n) : A → 𝓞 K :=
  s.output i y.1 + n.vec i y.2

theorem noise_typed {Y : Type} (f : (Fin q × A → n.α) → Y) :
    (s.noise n).Typed s.P.angle.mid f :=
  fun _ _ h => congrArg f (funext fun ia => h ia le_rfl)

theorem context_typed {Y : Type} (f : s.Assign n → Y) :
    (s.context n).Typed s.P.angle.all f :=
  fun _ _ h => congrArg f (Prod.ext (s.P.typed id h.1)
    ((s.noise_typed n id).mono s.P.angle.mid_le h.2))

variable {ι : Type} {u : Ultrafilter ι} (L : Series u)

abbrev OnPacket := Read L (fun _ => s.P.env)

abbrev OnNoise := Read L (fun _ => s.noise n)

abbrev OnBoth := Read L (fun _ => s.context n)

/-- Taps on combinations of pure outputs, at the originally requested depths. -/
def raw : s.OnPacket L :=
  Finset.univ.sup fun a => Finset.univ.sup fun i =>
    Read.tapMod s.P.angle.cut (s.h a) 0 (fun x => (s.B *ᵥ s.output i x) a)

/-- Full tap on packet letters, at base depth. -/
def basal : s.OnPacket L :=
  Read.tap (up s.base) (fun _ => id)

/-- Full tap on noise letters. -/
def noiseTap (d : ℝ) : s.OnNoise n L :=
  Read.tap (up d) (fun _ => id)

/-- Full tap on all letters, at base depth. -/
def jointBasal : s.OnBoth n L :=
  Read.tap (up s.base) (fun _ => id)

/-- Taps on combinations of noisy outputs, at clipped depths. -/
def noisy : s.OnBoth n L :=
  Finset.univ.sup fun i => Finset.univ.sup fun a =>
    Read.tapMod s.P.angle.cut (s.depth a) 0 (fun y => (s.B *ᵥ s.mix n i y) a)

/-- Specification and cost of `noisy`. -/
structure NoiseBound (c e : ℝ) : Prop where
  taps {W : World L} {y : W.Val (fun _ => s.Assign n)} (h : W.Sees (s.noisy n L) y)
      (i : Fin q) (a : A) :
    W.HasTapMod s.P.angle.cut (s.depth a) 0
      (fun k w => (s.B *ᵥ s.mix n i (y k w)) a)
  bound : (s.noisy n L).Bound (s.jointBasal n L) (Asymptotic.const u (s.entropy c e))

/-- Tagging scheme. -/
structure Tags where
  markers : s.OnPacket L
  N : ℕ
  [ne : NeZero N]
  probe : J → ℝ → Probe L s.P.angle.mid (fun _ => ModO K N)

attribute [instance] Tags.ne

variable {s L} (t : s.Tags L)
variable [DecidableEq A] [Fintype J]

abbrev OnAtom (s : SweepData K q A J) (n : Noise K) (L : Series u) :=
  Read L (fun _ => Env.atom s.P.angle.mid n.α)

/-- Single letter of noise observed at base depth. -/
def atomTap (s : SweepData K q A J) (n : Noise K) (L : Series u) : s.OnAtom n L :=
  Read.tap (up s.base) (fun _ => id)

/-- All tags through depth `H` on a single letter. -/
def Tags.single (H : ℝ) (a : A) : s.OnAtom n L :=
  (s.labels a).sup fun j =>
    (t.probe j H).read fun _ z => modO t.N (n.play z)

/-- Requirements on tags.

* Markers cost little over basal.
* Markers supply tags on outputs, for labels active there.
* Tags at full depth are jointly saturated on a fresh noise letter,
  known already at base depth.
* Raising a tag's depth to full costs at most the nominal capacity increment.
* Scalar stability allows working with linear combinations.
-/
structure Tags.Valid (H : ℝ) : Prop where
  markers : t.markers.Bound (s.basal L) (Asymptotic.const u s.markerCost)
  supply {W : World L} {x : W.Val (fun _ => s.P.Assign)} (hx : W.Sees t.markers x)
      {a : A} {j : J} (ha : j ∈ s.labels a)
      {d : ℝ} (hd : d ∈ Set.Icc s.base H) (i : Fin q) :
    W.HasResidue ((t.probe j d).focus s.P.angle.all 0)
      (fun k w => s.output i (x k w) a)
  joint (a : A) :
    (s.atomTap n L ⊔ t.single n H a).cost =
      (s.atomTap n L).cost + Asymptotic.const u
        (s.P.angle.ω * ∑ j ∈ s.labels a, 2 * (s.band j).len * (H - s.base))
  defect (j : J) {d : ℝ} (hd : d ∈ Set.Icc s.base H) :
    (t.probe j H).defect (t.probe j d) ≤
      Asymptotic.const u (s.P.angle.ω * (2 * (s.band j).len * (H - d)))
  ceil (j : J) {d : ℝ} (hd : d ∈ Set.Icc s.base H) :
    t.probe j d ≤ Probe.tap (up d)
  stable (j : J) {d : ℝ} (hd : d ∈ Set.Icc s.base H) :
    (t.probe j d).ScalarStable

end SweepData
end OAI.NumberTheory.Beal.Calibration
