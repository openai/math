module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RX.Align
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RX.Overcast
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RX.Cartridge
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording.SoloDist

/-!
# Priming the receiver

Tuner cartridge → Hatch. In particular the passive inlet FG
specialization (from the recorded solo film):
* overcast across all cabins;
* isometric along any escaping trajectory;
* quiet legs read identically at all permitted arms;
* the loud leg also reads identically at the end arms, assuming
  rotation invariance (separate hypothesis).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RX

open scoped Ac
open FundamentalCurve LatticeModifications Filter _root_.Topology Display Showroom WireSys Low Diagonal

variable [Wires.ExtensionKit.{0,0}] [GenericKit.{0}]
variable [Serre.Available.{0}] [Brew] [Blend]
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws]
variable {L : T.Lock} {p : Nat.Primes}

structure Fieldkit (B : Base) [B.R.NeutralTensor] where
  K : LabelKit
  rates : RateAtlas K
  gears : Gears
  rep : KitRep K B.R.N

abbrev Fieldkit.bg (a : Fieldkit B) : Backdrop := { a with N := B.R.N }

variable {k : Fieldkit B} {d : Place.Actual k.bg p}
variable {t : Timbral d} {F : WireSys B.R.N}
variable {J : Type} [Finite J] [L.CanFold]
variable (c : Tuner L p F d.R d.emb)

def Mounted (c : Tuner L p F d.R d.emb) (h : t.Valid) : Prop :=
  ∀ a C, c.Ready (t.scene a C) ((h.valid a).holds _)

variable {h : t.Valid} {c} (m : Mounted c h)
variable (y : J) (ℓ : J → ℤ) {X : B.R.N}

local notation "P" => L.prod (Option J)

namespace Mounted

def hatch (a : Band (chart p)) : Hatch t P a :=
  fun C => (m a C).cart y ℓ

theorem overcast (a) : Overcast (m.hatch y ℓ a) :=
  fun x => ⟨fun z => c.adapt (c.track.demo y ℓ x z), fun _ => rfl⟩

theorem hatch_eq (a) (C) (x : (P).pred X) :
    unveil _ _ ((m.hatch y ℓ a C).sp x) =
      box (t.scene a C) d.emb (fun j => c.adapt (c.track.demo y ℓ x j.2)) := rfl

variable [RankQuotients.{0}] [T.SecantLaws] in
theorem dist_hatch {I : Type} {U : UFrame I} {ls : I → J → ℤ}
    (he : Pulse.PartialEscape U ls y)
    (a : I → Band (chart p)) (C : I → Cabin) (x z : (P).pred X) :
    Tendsto (fun i => dist ((m.hatch y (ls i) (a i) (C i)).sp x)
      ((m.hatch y (ls i) (a i) (C i)).sp z)) U.f (𝓝 (dist x z)) :=
  (c.track.dist_solo he x z).congr fun i => ((m _ _).dist_cart y (ls i) x z).symm

variable (n : Mark p)

theorem chime_eq (b : Look t.slots n) (x : (P).pred X) :
    (chime h n (m.hatch y ℓ _) b).sp x =
      (b.arm.tap ((h.valid n.a).holds _) n.w.property d.emb).sp
        (((m n.a b.cabin).call y ℓ n.w.property).sp x) := rfl

theorem chime_quiet (b : Look t.slots n)
    (j) (hj : j ≠ some y) (x : L.unary.pred X) :
    (chime h n (m.hatch y ℓ _) b).sp (L.axis j x) =
      buzz h n b ((c.ring n.w.property).sp
        (c.track.still (L.shift (c.track.turn 1 ℓ j) x))) := by
  rw [m.chime_eq, Tuner.Ready.call_quiet _ _ _ _ _ hj]
  rfl

theorem chime_loud (b : Look t.slots n) (hb : b.End) (x : L.unary.pred X)
    (he : ∀ z, n.Orbit z → c.track.swing z.1 x = c.track.swing n.z.1 x) :
    (chime h n (m.hatch y ℓ _) b).sp (L.axis (some y) x) =
      buzz h n b ((c.ring n.w.property).sp (c.track.swing n.z.1 x)) := by
  rcases b with ⟨C,b,ok⟩
  obtain ⟨z,rfl⟩ : Endpoint b := hb
  rw [m.chime_eq]
  refine ((m _ _).aim_loud y ℓ n.w.property x z).trans ?_
  refine Eq.trans ?_ (aim_plug d.emb ((h.valid n.a).holds _) n.w.property z _).symm
  exact (samples _ _ _).cls_congr (ok.orbit.mono fun i hz =>
    congrArg (c.ring _).sp (he (z i) hz))

end Mounted

omit [Serre.Available] [Brew] [Blend] in
-- Cartridge rotation invariance on reads at generic points
def Rotates (c : Tuner L p F d.R d.emb) : Prop :=
  ∀ (n : Mark p) z, n.Orbit z → ∀ {X} (x : L.unary.pred X),
    c.track.swing z.1 x = c.track.swing n.z.1 x

variable (c)
variable {I : Type} (U : UFrame I) (n : I → Mark p) (ls : I → J → ℤ)
variable (pick : I → Pickup d.toPodium (L.prod (Option J)))

structure Hits : Prop where
  quiet (j) (hj : j ≠ some y) {X : B.R.N} (x : L.unary.pred X) :
    ∀ᶠ i in U.f, pick i (L.axis j x) =
      c.adapt (c.track.still (L.shift (c.track.turn 1 (ls i) j) x))
  loud {X : B.R.N} (x : L.unary.pred X) :
    ∀ᶠ i in U.f, pick i (L.axis (some y) x) = c.adapt (c.track.swing (n i).z.1 x)

variable {c y U n ls pick}

namespace Hits

theorem aligned (hit : Hits c y U n ls pick) (rot : Rotates c) :
    Aligned U n (fun i => m.hatch y (ls i) _) pick h (.id _) L.axis := by
  constructor
  intro j _ x
  by_cases hj : j = some y
  · subst j
    filter_upwards [hit.loud x] with i hi b hb
    erw [Emb.id_app, m.chime_loud _ _ _ b hb x (fun _ hy => rot _ _ hy x), strikeAt, hi]
    rfl
  · filter_upwards [hit.quiet j hj x] with i hi b hb
    erw [Emb.id_app, m.chime_quiet _ _ _ b _ hj x, strikeAt, hi]
    rfl

theorem aligned_reindex {J' : Type} [Finite J'] (e : J' ↪ Option J)
    (hit : Hits c y U n ls pick) (rot : Rotates c) :
    Aligned U n (fun i => m.hatch y (ls i) _) pick h (L.reindex e) L.axis := by
  constructor
  intro j _ x
  filter_upwards [(hit.aligned m rot).reads (e j) x] with i hi b hb
  rw [L.reindex_axis]
  exact hi b hb

end Hits

/-- The loud leg aligns even at the short slot times. -/
def Mounted.Muffled (m : Mounted c h) (y : J) (U : UFrame I)
    (n : I → Mark p) (ls : I → J → ℤ) : Prop :=
  ∀ (b : ∀ i, Look t.slots (n i)) {X} (x : L.unary.pred X),
    Tendsto (fun i => dist
      ((chime h (n i) (m.hatch y (ls i) _) (b i)).sp (L.axis (some y) x))
      (buzz h _ (b i) ((c.ring (n i).w.property).sp (c.track.swing (n i).z.1 x))))
      U.f (𝓝 0)

theorem Hits.dim (hit : Hits c y U n ls pick)
    (muf : m.Muffled y U n ls)
    (q : (P).Spec P)
    {j} (hj : j ≠ some y)
    (map : ∀ {X} (x : L.unary.pred X), q.sp (L.axis (some y) x) = L.axis j x)
    (tie : ∀ {X} (x : (P).pred X),
      Tendsto (fun i => separation (d := d) (G := P) (n i) (pick i) x (q.sp x)) U.f (𝓝 0)) :
    Dim U n (fun i => m.hatch y (ls i) _) pick h q (L.axis (some y)) := by
  refine ⟨?_,?_,fun x => tie _⟩
  · intro b _ x
    apply (muf b x).congr'
    filter_upwards [hit.loud x] with i hi
    erw [miss, strikeAt, hi]
    rfl
  · intro b _ x
    apply tendsto_const_nhds.congr'
    filter_upwards [hit.quiet j hj x] with i hi
    erw [map, miss, m.chime_quiet _ _ _ _ _ hj, strikeAt, hi]
    exact (dist_self _).symm

/-- Small raw cap (in general only a bound from above). -/
def Mark.Hushed (U : UFrame I) (n : I → Mark p) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U.f,
    (n i).h < ε ∧ (n i).a.c * (n i).h < ε * (n i).w

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RX
