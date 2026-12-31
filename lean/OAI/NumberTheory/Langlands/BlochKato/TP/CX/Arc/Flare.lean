module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Encore
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Gazette.Clip
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Drum
public import OAI.NumberTheory.Langlands.BlochKato.TP.SpokesCap

/-!
# Leg test assembly

We work with the following flare rules.

* **Restore:** Lifting a section through a negative modification
  means divisibility by a power of a leg.
* **Strike:** Each lever is meant to enforce a test by two legs.
  It says that if after restriction to the lever seam we project into
  the range of the arm (on cap), then the z-leg times the restriction
  is divisible by the x-leg.

In this file we assume these as rules. We show they give
the required finite ratchet: a finite set of levers giving
the implications of the Near Projection theorem. This gives
subduing by the metering squeeze.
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

abbrev Down (s : Theater K p) (k : ℕ) := Band s (Shader.minus p k)
abbrev Theater.Light (s : Theater K p) := Gleam p s.g.W (tack K)

open Gazette
abbrev CapSec (p : ℕ) [Fact p.Prime] {R : Type} [Ring R]
    (X : Fabric R (Paint K)) (x K' d) :=
  (X.cap (caps K p x) K' d).cycles 0

variable {s : Theater K p}

abbrev col (s : Theater K p) (x m K' d) :=
  (((s.g.W.F m).powSpokes Unit).capPr (caps K p x) K' d ()).cycles 0

/-- Divisibility test. -/
def Striated (L : s.Light) (k : ℕ) (x m K' d) (r : ℝ) (u : CapSec p (s.g.W.F m) x K' d) : Prop :=
  u ∈ (((L.lit m x).capOne K' d (leg p 0 r ^ k)).cycles 0).range

variable {k : ℕ}

abbrev Down.clip (b : Down s k) (x : ℕ) (r : ℝ) : s.g.Clip x :=
  ⟨b.hall x 0 r, b.fall x 0 r⟩

def Down.Restore (b : Down s k) (L : s.Light) (x : ℕ) (K' : Set (Paint K)) : Prop :=
  ∀ {r}, 0 < r → ∀ d e m (u : (s.g.level x K' d e m).Sec),
    u ∈ ((b.clip x r).restore K' d e m).sec.range ↔
      Striated L k x m _ _ r (col s x m _ _ u)


def TestStripe (L : s.Light) (k x z m : ℕ) (K' d) (r v : ℝ) (P : Outpost K)
    (u : CapSec p (s.g.W.F m) x K' d) : Prop :=
  let R := ((s.g.W.F m).capRes (caps K p x) (addIn x z P.e K') d).cycles 0
  ∃ hz : (s.g.W.F m).CapSeen (timer p (tack K z)) (caps K p x)
      (plus x z P.e K') d,
    Striated L k x m _ _ r ((((L.lit m z).capAct hz (leg p 0 v ^ k)).cycles 0) (R u))

def Up.Strike (a : Up s k) (L : s.Light) (x z : ℕ) (K' : Set (Paint K)) : Prop :=
  ∀ {r v}, 0 < r → 0 < v → ∀ (P : Outpost K), P.Ready r v → ∀ d e m,
  let B := a.lever x z r v P
  ∀ u, (B.hook K' d e m).sec u ∈ (B.arm K' d e m).sec.range →
    TestStripe L k x z m _ _ r v P (col s x m _ _ u)

theorem ratio_prime : spanRatio ≤ (p:ℝ) := by
  refine le_trans (b := (2 : ℝ)) (by norm_num [spanRatio]) ?_
  exact_mod_cast (Fact.out : p.Prime).two_le

variable {t : s.g.Medium MonoT} {x z : ℕ} {j : Set (Paint K)}

theorem Balcony.ground (s : Theater K p) (pos : ∀ i, 0 < s.A.b i) (hp : Balcony x z j) :
    ∃ y, x ≠ y ∧ y ≠ z ∧ ∀ d e, Aglow.Ground s.A x y (s.g.line x d e) j := by
  have seam (d e) : (s.g.line x d e).2 = 0 := by
    change -(0 : _root_.Finsupp _ _) = 0
    simp
  have away (d e i) (hi : i ≠ x) : s.A.bed.w (s.g.line x d e) i = s.A.b i := by
    rw [Bed.w, line, slipway, tack_eq, ← map_neg, Bed.shift_mark,
      Finsupp.single_eq_of_ne hi, add_zero]
    rfl
  rcases hp.2 with rfl | ⟨y, H, xy,yz,h,rfl⟩
  · refine ⟨x+z+1,by omega,by omega,fun d e =>
      ⟨seam d e,fun i hi _ => away d e i hi,.inl ⟨rfl,?_⟩⟩⟩
    rw [away _ _ _ (by omega)]
    exact (pos _).le
  · exact ⟨_,xy,yz,fun d e => ⟨seam d e,fun i hi _ => away d e i hi,
      .inr ⟨_,h.nonneg,h.compact,rfl⟩⟩⟩

theorem ratchet {a : Up s k} {b : Down s k} {L : s.Light}
    {ρ : AbsGal ℚ →* Matrix Unit Unit ℤ_[p]}
    (ha : Drum a ρ t) (hk : 0 < k) (gl : Aglow s.A L)
    (hp : Balcony x z j)
    (rst : b.Restore L x j)
    (str : a.Strike L x z j)
    {δ r} (hδ : 0 < δ) (le : δ ≤ r) :
    Ratchet t z j (b.clip x δ) (b.clip x r) := by
  have xz := hp.1
  obtain ⟨y,xy,yz,ground⟩ := hp.ground s ha.pos
  obtain ⟨c,hc,pr⟩ := gl.projection xz xy yz.symm
    (by norm_num [spanRatio]) ratio_prime
  have hr := hδ.trans_le le
  obtain ⟨V⟩ := viewpoints K hδ le hc (show (0:ℝ) < 2*k by positivity)
  have ht := lt_of_lt_of_le (mul_pos (by norm_num [spanRatio]) hc) V.high
  refine ⟨Fin V.levels,inferInstance,fun i => a.lever x z r V.t (V.eye i),
    fun i => ha.sounds xz hr.le ht.le (V.ready i),?_⟩
  intro d e
  have chain (i : ℕ) (hi : i < V.levels) :
      V.rail i ≤ V.rail (i+1) ∧ V.rail (i+1) ≤ p * V.rail i :=
    ⟨(V.step i hi).le,(V.ratio i).trans
      (mul_le_mul_of_nonneg_right ratio_prime (V.pos i).le)⟩
  obtain ⟨n,proj⟩ := pr (ground d e) hk (V.pos 0) chain le_rfl V.stop.le V.high
  rw [V.start,V.stop] at proj
  refine ⟨n,?_⟩
  intro m u hu lever
  apply (rst hr d e m _).mpr
  rw [map_nsmul]
  apply proj m _ ((rst hδ d e m u).mp hu)
  intro i hi
  let idx : Fin V.levels := ⟨i,hi⟩
  refine ⟨_,(V.eye idx).card.nonneg,(V.eye idx).card.compact,V.thick idx,?_⟩
  exact str hr ht (V.eye idx) (V.ready idx) d e m u (lever idx)

theorem erased [ForestTheorem] {a : Up s k} {b : Down s k} {L : s.Light}
    {ρ τ : AbsGal ℚ →* Matrix Unit Unit ℤ_[p]}
    (ha : Drum a ρ t) (hb : b.Plays τ) (hk : 0 < k) (gl : Aglow s.A L)
    (hp : Balcony x z j)
    (rst : b.Restore L x j)
    (str : a.Strike L x z j)
    (pull : ∀ r, 0 < r → ∀ d e m, ((b.clip x r).restore j d e m).Pull)
    {r} (hr : 0 < r) :
    s.g.Seating s.T t z (b.hall x 0 r) j := by
  have sound (δ : ℝ) (hδ : 0 < δ) : (b.clip x δ).Sound j :=
    ⟨hb.lit .., hb.fall_view x ⟨fun _ => le_rfl,fun _ => hδ.le⟩, pull δ hδ⟩
  obtain ⟨J,tr,hx,hz⟩ := hp.tree
  exact ⟨hb.lit ..,subdued ha.pin (ha.climate Unit J) tr hx hz (ha.loaf.pow Unit)
    (b.clip x) sound ⟨_,fun _ h => hb.rent x h.le h.le le_rfl⟩ hr
    (fun _ h => ratchet ha hk gl hp rst str h.1 h.2.le)⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc
