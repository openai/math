module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Dye
import OAI.NumberTheory.Langlands.BlochKato.Cal.Patchwork
import OAI.NumberTheory.Langlands.BlochKato.Eye.Readings
import OAI.NumberTheory.Langlands.EN.ReadLine
import OAI.NumberTheory.Langlands.BlochKato.Tone.ToneBasic

/-!
# Decks

Reduction of acquisition on primed engines to the following items:

* a played dyed score per finite pitch radius
* spotlit axioms at all eyes
* notes released: at each rel or ray spot, display on requested pitch.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal
open EN Lab _root_.Filter _root_.MeasureTheory TimeGroup

private lemma lip {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Geo finiteKit} [IsCone X] {e : Eye X Ω}
    (w : Type) [CommRing w] [Finite w] {r}
    (h : e.Law μ) (p : ∃ a, HasRate X a) (hr : X.rate (ofFinite w) = r) :
    GraphLip w e r := by
  intro m n _ _ _ A a ha x y v
  obtain ⟨z,_,_,f,k⟩ := (on_graph A).equiv
  let P : Piece (Strip w (m ⊕ n)) (Strip w n) := ⟨ofFinite z,regate f⟩
  have c : (graph A).mulVec = P := funext fun t => (k t).symm
  rw [c, Real.dist_eq]
  apply (h.J_lip ..).trans_eq
  rw [Tone.state_single _ _ ha.le, ← readLine_zero X P, dist_readLine,
    sub_zero, abs_of_pos ha]
  obtain ⟨b,t⟩ := p
  have g : X.rate (Strip w n) = r * Fintype.card n := by
    rw [← hr, t, t]
    change b * Real.log (Nat.card (n → w)) = (b * Real.log (Nat.card w)) * _
    rw [Nat.card_fun, Nat.card_eq_fintype_card (α := n), Nat.cast_pow, Real.log_pow]
    ring
  rw [g]

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    {C : Reel K} {D : Hub} {P : Pattern C D}

structure Deck (C : Reel K) where
  B k : Surface (C.G k)
  E k : Engine (B k)
  primed k : Primed (E k)
  good k : (B k).good = C.good

namespace Deck

variable (d : Deck C)

def ground : Ground where
  G k := (d.E k).X
  cone k := (d.primed k).cone
  split k := (d.primed k).split
  D k := (d.E k).free.mix 1 1
  stock k := (d.primed k).stock

abbrev rel : Look d.ground (fun k => TimeGroup (C.G k)) := fun k => (d.E k).rel
abbrev axis (b : Bool) (p) : Look d.ground (fun k => Phase (C.G k) p) := fun k => (d.E k).axis b p
abbrev ray (p) (t : ℝ) : Look d.ground (fun k => PhasePair (C.G k) p) :=
  fun k => (d.E k).ray p t

lemma rel_looks : Looks d.rel :=
  .of_forall fun k => let ⟨_,a,b,_⟩ := (d.primed k).eyes; ⟨_,_,a,b⟩

lemma axis_looks (b) {p} (hp : p ∈ C.good) : Looks (d.axis b p) :=
  .of_forall fun k => let ⟨_,a,_,f,_⟩ := (d.primed k).eyes
                      ⟨_,_,a,f b p (by rwa [d.good])⟩

lemma ray_looks {p} (hp : p ∈ C.good) {t} (ht : 0 < t) : Looks (d.ray p t) :=
  .of_forall fun k => let ⟨_,a,_,_,f⟩ := (d.primed k).eyes
                      ⟨_,_,a,f p (by rwa [d.good]) t ht⟩

variable {Ω : Type}

def RelSpot (C : Reel K) (p : Run Ω) (w : ∀ i, TimeGroup (C.G (p.k i))) :=
  Hits home.U (fun k => kappa (C.G k)) p.U p.k w ∧
  ∃ L : ℝ, ∀ᶠ i in p.f, |(w i).1.toAdd| ≤ L

def LegSpot (C : Reel K) (p : Run Ω) (q) :=
  Hits home.U (fun k => legMeasure (C.G k) q) p.U p.k

def PoleSpot (C : Reel K) (p : Run Ω) (q) :=
  Hits home.U (fun k => phaseMeasure (C.G k) q) p.U p.k

structure Lighted : Prop where
  spot_rel {Ω : Type} (p : Run Ω) (w) : RelSpot C p w → Spotlit p d.rel w
  spot_axis {Ω : Type} (p : Run Ω) (b) {q} (hq : q ∈ C.good) (w) :
    PoleSpot C p q w → Spotlit p (d.axis b q) w
  spot_ray {Ω : Type} (p : Run Ω) {q} (hq : q ∈ C.good) {t} (ht : 0 < t) (w) :
    LegSpot C p q w → Spotlit p (d.ray q t) w

abbrev Scores (P : Pattern C D) := Score d.ground D (Tag.shape (J := P.J) P.n)

structure Releases (P : Pattern C D) (s : d.Scores P) (pitch : Set ℝ) : Prop where
  relative {Ω : Type} (p : Run Ω) (w) : RelSpot C p w →
    s.Displays P (noon p d.rel w) pitch w
  leg {Ω : Type} (p : Run Ω) {q} (hq : q ∈ C.good) {t} (ht : 0 < t) (w) : LegSpot C p q w →
    ∀ l, s.Displays P (noon p (d.ray q t) w) pitch (fun i => C.leg (p.k i) l (w i))

def Plays (P : Pattern C D) (r : ℝ) (pitch : Set ℝ) :=
  ∃ (s : d.Scores P) (m : Dye D), s.Played r ∧ s.Dyed P m ∧ d.Releases P s pitch

variable {d} {r : ℝ}

lemma tests [LongPlane] (l : d.Lighted) {pitch}
    (a : d.Plays P r pitch) :
    ∃ pick c, TestsOn P home.U id r d.E pick pitch c := by
  obtain ⟨s,m,H,h,re⟩ := a
  refine ⟨pick m,H.tape,{
    wide := home.wide
    size := H.size
    slope := H.slope
    weighs := H.weighs
    round_unit := h.unit
    round_meas := h.measurable
    base := fun V i hi => H.base ⟨V,i,hi⟩ h
    rel := ?_
    axis := ?_
    ray := ?_
  }⟩
  · intro Ω V i w hit g
    let p : Run Ω := ⟨V,i,hit.tendsto⟩
    have x := l.spot_rel p w ⟨hit,g⟩
    exact ⟨H.weighsAt x,H.shows h x (re.relative p w ⟨hit,g⟩)⟩
  · intro b q hq Ω V i w hit
    exact H.weighsAt (l.spot_axis ⟨V,i,hit.tendsto⟩ b hq w hit)
  · intro q hq t ht Ω V i w hit
    let p : Run Ω := ⟨V,i,hit.tendsto⟩
    have x := l.spot_ray p hq ht w hit
    exact ⟨H.weighsAt x,fun j => H.shows h x (re.leg p hq ht w hit j)⟩

private lemma lipDeck {X : ℕ → Type} [∀ k, MeasurableSpace (X k)]
    (T : Tune d.ground D r) {e : Look d.ground X} (l : Looks e) :
    ∀ᶠ k in home.f, GraphLip (D.W k) (e k) r := by
  filter_upwards [T.rate,l] with k hk lk
  obtain ⟨_,_,_,s⟩ := lk
  exact lip _ s.toLaw (T.physical k).hasRate hk

abbrev window (n : ℕ) := Set.Icc (-(n:ℝ)) (n:ℝ)

lemma acquire_deck [LongPlane] {t} (h : P.Valid t) (l : d.Lighted)
    (a : ∀ n : ℕ, d.Plays P r (window n)) : Acquired P r d.E := by
  obtain ⟨_,_,H,_⟩ := a 0
  exact acquire h (lipDeck H.tune d.rel_looks)
    (fun _ hp _ ht => lipDeck H.tune (d.ray_looks hp ht))
    (fun n => tests l (a n))

end Deck

end OAI.NumberTheory.Langlands.BlochKato.Cal
