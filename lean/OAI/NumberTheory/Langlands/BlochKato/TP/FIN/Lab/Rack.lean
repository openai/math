module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Mixer
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Damping

/-!
# Depth assumptions on the underlying cap systems

At channels of interest, `Charged` gives depth-Z separation and gauge
properties (including with the faster operator), and `Volt` says a wire is
isometric with cokernel killed by some Z power. Assume `Racks`:
Vertically moving the fee at either axis gives a charged system with volt
wires. Damping then says at the paid channel high enough root depth
lands in the image from a deep leaf channel, using an Atlas to trade
powers of the two operators. No uniform cofinality required. We conclude
`Backstage.Base`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab

open Studio CMP Local BKF
open scoped LiftChain

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {R : Type} [Ring R] {U : Warp R (Paint K)}
  {p : ℕ} [Fact p.Prime]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Channel

namespace Channel

variable (g : Gleam p U (tack K)) (P : Panel p)

abbrev CurrentDepth (c : Channel U p) (n : ℕ) :=
  c.mono g (Panel.depth p ^ n)

structure Charged (c : Channel U p) : Prop where
  sep : c.ball.Sep
  complete : c.ball.Complete
  inj (n) : Function.Injective (c.CurrentDepth g n)
  clear (v) : (∀ n, v ∈ ran (c.CurrentDepth g n)) → v = 0
  fast : c.ball.IsoBall c.ball (knob g c.sees P.beatZ)

structure Volt {c q : Channel U p} (i : c.To q) : Prop where
  pays : Pay (Panel.depth p) (c.mono g) (q.mono g) (wire i).toAddMonoidHom
  iso : c.ball.IsoBall q.ball (wire i)

structure Rack (x : ℕ) (k : Set (Paint K)) : Prop where
  lift (d) : Charged g P ⟨x, k, -drip K x d⟩
  rise (d₁ d₂) (_ : d₂ ≤ d₁)
    (i : (⟨x, k, -drip K x d₁⟩ : Channel U p).To ⟨x, k, -drip K x d₂⟩) :
    Volt g i

variable {g P} {x : ℕ} {k : Set (Paint K)} (h : Rack g P x k)
include h

lemma Rack.to_zero {d} (hd : 0 ≤ d) :
    ∀ i : (⟨x, k, -drip K x d⟩ : Channel U p).To ⟨x, k, 0⟩, Volt g i := by
  simpa only [map_zero, neg_zero] using h.rise d 0 hd

lemma Rack.from_zero {d} (hd : d ≤ 0) :
    ∀ i : (⟨x, k, 0⟩ : Channel U p).To ⟨x, k, -drip K x d⟩, Volt g i := by
  simpa only [map_zero, neg_zero] using h.rise 0 d hd

omit h

lemma deep_side {V : Venue p U} (pair : V.PairGood)
    (rack : Rack g P V.y {V.cut})
    {d} (hd : 0 ≤ d)
    (i : (row V (-drip K V.y d)).To (row V 0)) :
    ∃ k : ℕ, ran (hz g (listen _ pair 0) (Panel.depth p ^ k)) ≤
      ran (wire i).toAddMonoidHom := by
  have j : (aisle V (-drip K V.y d)).To (aisle V 0) :=
    connect _ _ rfl le_rfl (neg_nonpos.mpr (drip_nonneg _ _ hd))
  have pay : Volt g j := rack.to_zero hd j
  obtain ⟨n, h⟩ := pay.pays.deep
  refine ⟨n, ?_⟩
  rintro _ ⟨v, rfl⟩
  obtain ⟨v, rfl⟩ := (iso (turnIn _ pair 0) (turnOut _ pair 0)).2 v
  obtain ⟨u, e⟩ := h (mem_ran _ v)

  refine ⟨wire (turnIn V pair _) u,
    (route _ i u).trans ((route j (turnIn V pair 0) u).symm.trans ?_)⟩
  exact (congrArg (wire (turnIn V pair 0)) e).trans
    (sync g (aisle V 0).sees (listen V pair 0) (turnIn V pair 0) _ _)

end Channel

structure BandSet.Racks (B : BandSet U p ι) (b : Board) : Prop where
  vertex (x : ↥B.J) : Rack B.g (panel p b) x ∅
  x (e : Edge B.J) : Rack B.g (panel p b) e.x (b.rim K e)
  y (e : Edge B.J) : Rack B.g (panel p b) e.y (b.rim K e)

namespace Trio
variable {B : BandSet U p ι} {b : Board} {d : Holes} (T : Trio B b d)

variable (h : B.Racks b)
include h

lemma elevator (x) : Volt B.g (T.lift x) :=
  (h.vertex x).to_zero T.nonneg _

lemma voltage (d : Holes) (x) : Charged B.g (panel p b) (B.vertex x (-drip K x d)) :=
  (h.vertex x).lift _

lemma stage_paid (e) : Charged B.g (panel p b) (T.paid e) :=
  (h.x e).lift _

lemma paidRoot (e) : Volt B.g (T.pay e) :=
  (h.x e).rise _ _ ((T.small e).trans T.nonneg) _

lemma paidCoin (e) : Volt B.g (T.coin e) :=
  (h.x e).from_zero (T.small e) _

omit h
abbrev bar (e) := stereo B.g (T.hears e 0)
include h

lemma damp (e) (A : Atlas (T.bar e)) :
    ∃ k : ℕ, ran ((T.mix.paid e).x (Panel.depth p ^ k)) ≤ ran (T.mix.spend e) := by
  obtain ⟨n, z⟩ := A.damp_through (T.paidCoin h e).pays
    (deep_side (T.pair e) (h.y e) T.nonneg (T.pass e))
  refine ⟨n, z.trans ?_⟩
  rintro _ ⟨v, rfl⟩
  exact ⟨v, (route (T.pass e) (T.coin e) v).symm⟩

end Trio

namespace Trio
variable {B : BandSet U p ι} {b : Board} {d : Holes} (T : Trio B b d)

private lemma p_pow_bij (S : Tower R) (p n : ℕ) :
    Function.Bijective (fun t : S.L p => (p ^ n : ℕ) • t) := by
  induction n with
  | zero => simp only [pow_zero, one_smul]; exact Function.bijective_id
  | succ n ih => simp only [pow_succ, mul_smul]; exact ih.comp (S.gauge p).inv

lemma second (e g v) :
    T.pilot.pay e (T.pilot.second e g v) =
      (T.mix.paid e).y (ignite p g) (T.pilot.pay e v) :=
  ((congrArg (wire (T.pay e)) (fire B.g (T.nextEar e) g v)).symm.trans
    (sync B.g (T.nextEar e) (T.paidEar e) (T.pay e) _ v))

lemma squareX (e v) :
    T.pilot.pay e (T.pilot.vx e v) = T.mix.sendX e (T.mix.lift _ v) :=
  (route (T.lanes e _).1 (T.pay e) v).trans (route (T.lift _) (T.paidL e) v).symm

lemma squareY (e v) :
    T.mix.spend e (T.pilot.vy e v) = T.mix.sendY e (T.mix.lift _ v) :=
  (route (T.lanes e _).2 (T.paidLeaf e) v).trans (route (T.lift _) (T.paidR e) v).symm

variable (h : B.Racks b)

include h in
lemma fast (x) : (T.pilot.gauge x).IsoBall (T.pilot.gauge x)
    (T.pilot.vertex x (panel p b).beatZ) :=
  (voltage h d x).fast

include h in
theorem base (A : ∀ e, Atlas (T.bar e)) : T.mix.Base where
  fire x := fire B.g (B.vertex x (-drip K x d)).sees
  fireX e := fire B.g (B.root b d e).sees
  fireY e := fire B.g (T.leafEar e)
  second := T.second
  normal x := current_lines (amp B.g (B.vertex x 0).sees)
  lineX e := current_lines (amp B.g (T.paid e).sees)
  lineY e := current_lines (amp B.g (T.paidEar e))
  sendX e := sync B.g (B.vertex e.x 0).sees (T.paid e).sees (T.paidL e)
  sendY e := sync B.g (B.vertex e.y 0).sees (T.paidEar e) (T.paidR e)
  lift x := (T.elevator h x).pays
  pay e := (T.paidRoot h e).pays
  spend e := sync B.g (T.leafEar e) (T.paidEar e) (T.paidLeaf e)
  spend_deep e := T.damp h e (A e)
  squareX := T.squareX
  squareY := T.squareY
  nom e := micIn_agree (T.paidL e) (T.paidR e)
  invert := p_pow_bij (U.W 0) p
  stable x := current_stable (amp B.g (B.vertex x (-drip K x d)).sees)
  stableU x := current_stable (amp B.g (B.vertex x 0).sees)
  reflect x v := ((T.elevator h x).iso v).mp
  complete x := (voltage h d x).complete
  sep x := (voltage h d x).sep
  paid_inj e := (T.stage_paid h e).inj
  paid_sep e := (T.stage_paid h e).clear

end Trio

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab
