module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Echo

/-!
# Playing the flare rules from lens identities

The hypotheses here are designed to match Seated cap laws.
All on sections.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ENNReal Classical
open TP
open Studio Scale
open scoped DC
open Twist
open Local Fabric

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc

open ENV

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {p : ℕ} [Fact p.Prime]

open Gazette Function
variable {s : Theater K p} {k x z : ℕ}

open Band

variable {g : s.Light}

def Down.Pitch (b : Down s k) (g : s.Light) : Prop :=
  ∀ x {r}, 0 < r → ∀ m L d u,
    b.lens1 x 0 0 m L d (b.step x 0 r 0 0 m x L d u)
      = actor g x (here s x m L d) (leg p 0 r ^ k) (b.lens1 x 0 r m L d u)

def Up.Pitch (b : Up s k) (g : s.Light) : Prop :=
  ∀ y {r}, 0 < r → ∀ m x L (hy : Guard s y m x L) d (h : Reachable s y m x L d) u,
    b.lens y r 0 m hy d (b.step y 0 0 r 0 m x L d u)
      = actor g y h (leg p 0 r ^ k) (b.lens y 0 0 m hy d u)

/-- For a funded movement into the z-patch: on sections, movement in
lens coordinates carries x-Light actions across. -/
def Up.Pluck (b : Up s k) (g : s.Light) : Prop :=
  ∀ {x z H v r l h c f}, b.coat.Price s.D z x H v 0 r 0 l h c f →
    ∀ m L (i : {seam z x H} ⊆ L) (hz : Guard s z m x L)
      d e (pay : d+f ≤ e) t u w,
    let M := ((((b.staff.move z x H v 0 r 0 f).op m).cut i).capMap (caps K p x) pay).cycles 0
    let X := b.lens1 x r 0 m L d
    let Z := b.lens z v 0 m hz e
    X u = actor g x (here s x m L d) t (X w) →
    Z (M u) = actor g x (here s x m L e) t (Z (M w))

variable {ρ : AbsGal ℚ →* Matrix Unit Unit ℤ_[p]}

theorem Down.Pitch.restore {b : Down s k} (pitch : b.Pitch g)
    (hb : b.Plays ρ) (hs : b.Steep g) (x L) : b.Restore g x L := by
  intro r hr d₀ e m u
  let d := s.g.line x d₀ e
  rw [← hb.wax hs]
  constructor
  · rintro ⟨w,rfl⟩
    rw [Down.restores, white, LinearMap.comp_apply, hb.light_bare]
    exact ⟨_,(pitch x hr m L d w).symm⟩
  · rintro ⟨w,hw⟩
    obtain ⟨a,rfl⟩ := (hb.lens1_bij x 0 r m L d).2 w
    have h : b.step x 0 r 0 0 m x L d a = b.light x m x L d u :=
      (hb.lens1_bij x 0 0 m L d).1 ((pitch x hr m L d a).trans hw)
    exact ⟨a, by rw [Down.restores,h,hb.bare_light]⟩


namespace Drum
variable {b : Up s k} {t : s.g.Medium MonoT} (h : Drum b ρ t)
    (pt : b.Pitch g) (pl : b.Pluck g)
include h pt pl

theorem arm_test (ne : x ≠ z) {r v} (hr : 0 < r)
    (P : Outpost K) (ok : P.Ready r v)
    (m L) (hz : Guard s z m x (plus x z P.e L)) (d e u) :
    Striated g k x m _ _ r (b.lens z v 0 m hz _
      (((b.lever x z r v P).arm L d e m).sec u)) := by
  let J := plus x z P.e L
  let B := b.lever x z r v P
  let i := (off x z P.e).trans (into x z P.e L)
  let w := b.light x m x J _ u
  -- Decode first, lift through the positive lens, to witness
  -- divisibility in the domain.
  let q := s.g.line x (d+B.bump) (e+B.bump)
  obtain ⟨w',hw⟩ := (h.toPlays.lens1_bij x r 0 m J q).2
    (b.lens1 x 0 0 m J q w)
  have test : b.lens1 x r 0 m J q (b.step x 0 0 r 0 m x J q w) =
      actor g x (here s x m J q) (leg p 0 r ^ k) (b.lens1 x r 0 m J q w') := by
    rw [hw]
    exact pt x hr m x J _ q (here s x m J q) w
  have sound := pl (h.price ne ok) m J i hz q _ (B.cost d e) _ _ _ test
  rw [Up.arms]
  exact ⟨_,sound.symm⟩

theorem strike (chord : ∀ m, (s.g.W.F m).Chord) (hs : b.Steep g)
    (ne : x ≠ z) (L) : b.Strike g x z L := by
  intro r v hr hv P ok d e m B u hu
  obtain ⟨u',hu'⟩ := hu
  let J := plus x z P.e L
  let q := s.g.line x d e
  have mem : seam x z P.e ∈ J := mem_insert ..
  have co := (chord m).coTimer' (tuner p) P.card.nonneg P.card.compact mem
  have hz := cap_guard co
  have vis : Reachable s z m x J q := co.cap_seen q
  have hf := cap_guard ((h.chord z 0 0 m).coTimer' (tuner p) P.card.nonneg P.card.compact mem)
  let w := Up.reach (s := s) x z P m L q u
  have dec :
      b.lens z v 0 m hz q ((B.hook L d e m).sec u) =
        actor g z vis (leg p 0 v ^ k) (b.white z m hz q w) := by
    unfold B
    rw [Up.hooks]
    exact pt z hv m x J hz q vis _
  refine ⟨vis, ?_⟩
  change Striated g k x m J q r
    (actor g z vis (leg p 0 v ^ k)
      ((((s.g.W.F m).capRes (caps K p x) (addIn x z P.e L) q).cycles 0)
        (col s x m L q u)))
  rw [← Up.col_reach, ← h.toPlays.whiten hs z m x J hz hf q vis, ← dec, ← hu']
  exact h.arm_test pt pl ne hr P ok m L hz d e u'

end Drum

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc
