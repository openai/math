module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Lens.Fine

/-! # Abstract lens bifurcation API -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Lens

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

open SmoothBranching

def Singular (L : Lens) (z : sph 2) := ¬ L.Regular (L.hit z) z

structure PathOn (F : ℝ → Lens) (a c : ℝ) : Prop where
  sound : ∀ w ∈ Icc a c, (F w).Sound
  near : ∀ w ∈ Icc a c, Near (𝓝 w) F (F w)

structure Crossing (F : ℝ → Lens) (a b c : ℝ) : Prop where
  left : a < b
  right : b < c
  clear (w) : w ∈ Ico a b → (F w).Clear
  single : (F b).Single
  singular : ∃! z, (F b).Singular z
  gap (w) : w ∈ Ioc b c → (F w).Gap

abbrev Jac := V 2 →L[ℝ] V 2
abbrev Jet := Jac × (V 2 →L[ℝ] Jac)

def jet (f : V 2 → V 2) (x : V 2) : Jet :=
  (fderiv ℝ f x, fderiv ℝ (fderiv ℝ f) x)

def J (L : Lens) (s t : Bool) := jet (L.X s t)

/-- Smooth local detector of a birth using angle derivatives. -/
structure Score where
  s : Bool
  t : Bool
  d : (ℝ × V 2) × Jet → ℝ × V 2

namespace Score

def arg (D : Score) (b : ℝ) (L : Lens) (x : V 2) :=
  ((b, x), L.J D.s D.t x)

def val (D : Score) (b : ℝ) (L : Lens) (x : V 2) := D.d (D.arg b L x)

def eval (D : Score) (F : ℝ → Lens) (z : ℝ × V 2) := D.val z.1 (F z.1) z.2

structure Mark (D : Score) (F : ℝ → Lens) (b : ℝ) (x : V 2) : Prop where
  singular : (F b).Singular ((sph.stereo D.s).symm x)
  winner : (F b).Winner D.s D.t x
  zero : D.eval F (b, x) = 0
  smooth : ContDiffAt ℝ 1 D.d (D.arg b (F b) x)
  transverse : (fderiv ℝ (D.eval F) (b, x)).IsInvertible

end Score

/-- Stable crossing: conclusion also for any sufficiently good approximants.
Since Clear and Gap each persist, the threshold is continuous (see
`API.threshold`). -/
structure StableCrossing (F : ℝ → Lens) (a b c : ℝ) : Prop extends Crossing F a b c where
  stable {ι : Type} (l : Filter ι) (G : ι → ℝ → Lens) :
    (∀ᶠ i in l, PathOn (G i) a c) →
    (∀ w ∈ Icc a c, Near (l ×ˢ 𝓝 w) (fun z => G z.1 z.2) (F w)) →
    (∀ s t x, (F b).Winner s t x →
      TendsCAt 1 l (fun i z => (G i z.1).J s t z.2) (fun z => (F z.1).J s t z.2) (b, x)) →
    ∃ D : Score, ∀ᶠ i in l, ∃ b', Crossing (G i) a b' c ∧ ∃ x, D.Mark (G i) b' x

/-- Template conclusion on a single path: any segment within the
region, Clear at left and Gap at right, contains a stable crossing;
we're allowed to shorten at left. -/
def GoodPath (F : ℝ → Lens) (region : Set ℝ) : Prop :=
  ∀ u v : ℝ, u < v → Icc u v ⊆ region → (F u).Clear → (F v).Gap →
    ∃ a ∈ Ioo u v, ∃ b : ℝ, StableCrossing F a b v

class API : Prop where
  clear {ι : Type} {l : Filter ι} {F : ι → Lens} {L : Lens} :
    Near l F L → (∀ᶠ i in l, (F i).Sound) → L.Sound →
    L.Clear → ∀ᶠ i in l, (F i).Clear

  gap {ι : Type} {l : Filter ι} {F : ι → Lens} {L : Lens} :
    Near l F L → (∀ᶠ i in l, (F i).Sound) → L.Sound →
    L.Gap → ∀ᶠ i in l, (F i).Gap

  disjoint {L : Lens} : L.Gap → ¬ L.Single

  all_winners {L : Lens} : L.Sound → L.Single → ∀ z, L.wins (L.hit z) z

  regular {ι : Type} {l : Filter ι} {F : ι → Lens} {L : Lens} :
    Near l F L → (∀ᶠ i in l, (F i).Sound) → L.Sound → L.Single →
    ∀ z, L.Regular (L.hit z) z →
    ∀ᶠ w in l ×ˢ 𝓝 z,
      let K := F w.1
      let v := w.2
      K.wins (K.hit v) v ∧ K.Regular (K.hit v) v

  singular {ι : Type} {l : Filter ι} {F : ι → Lens} {L : Lens} :
    Near l F L → (∀ᶠ i in l, (F i).Sound) → L.Sound → L.Single →
    ∀ z, (∀ v, v ≠ z → L.Regular (L.hit v) v) →
    ∀ u : ι → sph 2, (∀ᶠ i in l, ¬ (F i).Regular ((F i).hit (u i)) (u i)) →
    Tendsto u l (𝓝 z)

  /-- Moving target slightly along direction v, nearby slopes have
  projection at most any currently-winning projection plus o(1). -/
  forward {L : Lens} : L.Sound →
    ∀ t (x v : V 2) z r, L.wins ((sph.stereo t).symm x) z →
    L.slope t z ⬝ᵥ v < r →
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ z', L.wins ((sph.stereo t).symm (x + h • v)) z' →
      L.slope t z' ⬝ᵥ v < r

  threshold {ι : Type} {l : Filter ι} {G : ι → ℝ → Lens} {B : ι → ℝ}
      {F : ℝ → Lens} {a b c : ℝ} :
    (∀ w ∈ Ioo a c, (F w).Sound) →
    (∀ w ∈ Ioo a c, ∀ᶠ i in l, (G i w).Sound) →
    (∀ w ∈ Ioo a c, Near l (fun i => G i w) (F w)) →
    Crossing F a b c → (∀ᶠ i in l, Crossing (G i) a (B i) c) →
    Tendsto B l (𝓝 b)

  generic {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] {F : ℝ × E → Lens} {region} :
    Fine F region → Dense
      {q : E | GoodPath (fun b => F (b,q)) {b | (b,q) ∈ region}}

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Lens
