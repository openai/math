module

public import OAI.NumberTheory.Langlands.BlochKato.World.Atmos
public import OAI.NumberTheory.Langlands.Reel.Encoder
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Passive.Family
public import OAI.Analysis.Langlands.Age.Profile
public import OAI.NumberTheory.Langlands.Profile.Pull
public import OAI.NumberTheory.Langlands.EN.CapDefs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Window

/-!
# Sensor families that pay for arbitrary panel-masks at bounded thickness
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.World

open Analysis.Langlands GaloisReciprocity

open ArithmeticIntersections Packet Mark EN Lab MarkerBridge

open scoped NNReal ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
variable {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
variable {s : Stock E.R} (W : World C k B E r s)

section
variable (C k)

/-- Budget inflation: allows also paying the *sum* of prime longitudes
against one word. Only applied when the bad set is finite. -/
def airFactor : ℝ := 1 + ∑ᶠ p ∈ C.goodᶜ, logPrime p

/-- Test bundle for vertical thermal masks. A profile per label. The
arithmetic comparison only tests single-orientation, narrow, single-hue
masks. -/
structure Kindling (T : ℝ) (f : C.A k → Profile (C.A k)) : Prop where
  label (g z) : f g z ≠ 0 → z.2 = g
  pitch : ∃ a b : ℝ, b - a < 1 / 10 ∧ ∀ g z, f g z ≠ 0 → z.1.toAdd ∈ Set.Icc a b
  hue (g z g' z') : f g z ≠ 0 → f g' z' ≠ 0 → C.pigment k g = C.pigment k g'
  regular (g) : ∃ a : Age (C.A k), ∀ z, f g z = a z
  thickness (g z) : Age.u z * f g z ≤ T

end

structure FlameLaw (B : ℝ) (b : ℝ → ℝ) : Prop where
  mem (t) : b t ∈ Set.Icc 0 B
  mono : Monotone b
  lip (s t : ℝ) : s ≤ t → b t - b s ≤ t - s

/-- Approximate a shape *from above* by a finite-valued one. -/
structure Flare (B δ : ℝ) (b c : ℝ → ℝ) : Prop where
  finite : (Set.range c).Finite
  mono : Monotone c
  le (t) : c t ≤ B
  ge (t) : b t ≤ c t
  near (t) : c t ≤ b t + δ

def flareSlot (P : Pack) (f : C.A k → Profile (C.A k))
    (b : ℝ → ℝ) (m : C.A k → Centered W.Ext) : W.mega.space.pred Mat.one :=
  ⨆ g, ⨆ t : ℝ, W.stage.slot P (.single 0 (((b t).toNNReal • f g).pull (C.label k))) ⊓
    W.fresh.emb (OrderDual.ofDual ((m g).val.gt (-t)))

attribute [local instance] World.good
variable [HaveMarker] [LMS.CompletionTheory.{0}]
variable (H : Heat W.Ext)

def maskLine {Y Z : ALab finiteKit} (y : Mark.Place Y.lab) (z : Mark.Place Z.lab)
    (d : Disjoint y.wires z.wires) (a : Y →+ Z) : Centered W.Ext :=
  (y.prod z d).gate (shear (A := Y.lab) Z ⟨a,trivial⟩).toEquiv.symm • H.line z.wires 1

abbrev Fleet := ∀ p : Nat.Primes, Passive.Family (W.outer H p)

/-- Definitional shim for `W.mega.margin (W.spec p)`. -/
def rebate (p : Nat.Primes) (z : W.Air p) (X : Cut W.mega.space) : ℝ :=
  let v := W.mega.m.place (E.prime p)
  have d : IsDenseInducing (Arith.Place.Lat.pt (v := v) (A := W.mega.hubRow)) :=
    ⟨Arith.Place.Lat.isUniformEmbedding_pt.isEmbedding.isInducing, v.denseRange_pt _⟩
  d.extend (fun l => W.mega.J (W.spec p) l X) z.ref.pt - Ranked.rk z.ref.pt * X.rk

def windCharge (q : W.Fleet H) (Y : ALab finiteKit) (y : Mark.Place Y.lab)
    (key : Key) (X : W.mega.space.pred Mat.one) : ℝ :=
  ∑ᶠ p ∈ C.goodᶜ, W.rebate p ((W.atmosphere H p).eval y (q p Y)) (Cut.place (.single key) X)

structure WindPayment (q : W.Fleet H) (Y : ALab finiteKit) (y : Mark.Place Y.lab)
    (P : Pack) (ε : ℝ) (X U : W.mega.space.pred Mat.one) : Prop where
  finite : W.stage.gauge 0 X ≠ ⊤
  bare : W.stage.gauge 0 U ≠ ⊤
  le (key) :
    (W.stage.gauge 0 X).toReal - W.windCharge H q Y y key X ≤
      (W.stage.gauge 0 U).toReal + ε / P.size

variable {ℓ : Nat.Primes} (D : ℕ → C.Encoder ℓ) (radii : ℕ → ℝ)

structure FiresAux (L : ℝ) (q : W.Fleet H) : Prop where
  family (p : Nat.Primes) :
    Passive.FamilyOK p ℓ k (L / airFactor C) (q p)
  pays (N) {Y Z : ALab finiteKit}
      (y : Mark.Place Y.lab) (z : Mark.Place Z.lab) (d : Disjoint y.wires z.wires)
      (hy : Passive.Killed (ℓ.val ^ k) Y)
      (hz : Passive.Killed (ℓ.val ^ k) Z) (hne : 1 < Nat.card Z)
      (a : C.A k → (Y →+ Z)) (ha : (D N).Realizes k (fun g => a (g⁻¹)))
      {f} (hf : Kindling C k (radii N * L) f)
      {M b} (hM : 0 < M) (hb : FlameLaw M b) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ (P : Pack), M * (∑ g, (f g).mass) < P.size →
      ∀ c, Flare M δ b c →
      W.WindPayment H q Y y P ε
        (W.flareSlot P f c (fun g => W.maskLine H y z d (a g)))
        (W.flareSlot P f c (fun _ => H.line z.wires 1))

structure Fires : Prop where
  radii_pos (N) : 0 < radii N
  ok (p : Nat.Primes) : W.AtmosphereOK H p
  fires (hk : 0 < k) (L : ℝ) (hL : 0 < L) : ∃ q, W.FiresAux H D radii L q

end OAI.NumberTheory.Langlands.BlochKato.World
