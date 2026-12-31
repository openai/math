module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Luft.Drift
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Luft.Drum.Pulse
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Luft.Spill

/-!
# Synchronised movement

Given the year drums we can draw kites on D (`craft`).
On D it has all the ordinary properties of kites (`coherent`).
In each expanded setting, each leg has a companion tape:
* after whiskering with spilled draftable freight, is neutral;
* for any pulse (entry-matching criterion), the tape pairs with
  the original leg on a large set.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Luft

open LatticeModifications PIT Supply Kite Kite.Draw
open scoped Ac

variable {I : Type} {J : I → Type}

structure Line (M : Machine I) (A : Bench) (J : I → Type) where
  drum (i) : Drum (M.bench i) A (J i)
  ambient (i) : Grade → M.N i
  trim (i) : Trim (ambient i) (M.R i)

namespace Line

variable {M : Machine I} {A : Bench}
    (L : Line M A J)
    (s : Station I) (a b : Stamp M) (r : Region M)

abbrev Full (V : ∀ i, UFrame (J i)) := ∀ i, (L.drum i).Full (V i)

def parcel (i) :=
  (L.drum i).pack (L.ambient i) (reserve s a b i)
    (a.mark i) (b.mark i) (s.s i) (a.aux i) (b.aux i) (s.K i) (r i)

def reel : Reel s a b :=
  fun i => (L.parcel s a b r i).layer (L.trim i)

def craft := kite (L.reel s a b r)

structure Ports where
  gear (j : Sigma J) : Graded A.N Grade
  cuts (i) : (L.drum i).Cuts (fun k => gear ⟨i,k⟩) (L.ambient i)

variable {s a b r} {t : ℝ} {V : ∀ i, UFrame (J i)}

variable (s a b r t) in
structure Wind : Prop where
  bank : ∀ᶠ i in s.U.f, (M.bench i).S.Bank (r i)
  stock : WellStocked s.U s.K s.F
  a : a.Scaled s t
  b : b.Scaled s t

theorem ready (h : L.Full V) (w : Wind s a b r t) :
    ∀ᶠ i in s.U.f, (L.parcel s a b r i).Ready (s.K i) (r i) := by
  filter_upwards [w.bank, charts w.stock w.a w.b] with i hi pq
  exact Drum.prepare (h i) hi pq.1 pq.2

theorem coherent (h : L.Full V) (w : Wind s a b r t) :
    Coherent (L.reel s a b r) r :=
  (L.ready h w).mono (fun i u => u.home (L.trim i))

variable {L}

namespace Ports
variable (p : L.Ports)

@[instance_reducible]
def engine : Machine (Sigma J) where
  bench _ := A
  R := p.gear

@[instance_reducible]
def spill : Spill M p.engine where
  split j X := (L.drum j.1).part X j.2

theorem pours (h : L.Full V) {s'} (k : Align V s s') :
    p.spill.Pours V s s' where
  toAlign := k
  rank i := (h i).rank

variable (s a b r) in
@[instance_reducible]
def wheel :
    Roller (p.spill.stamp a) (p.spill.stamp b) :=
  fun j => (L.parcel s a b r j.1).model j.2 (p.cuts j.1 j.2)

theorem worthy (h : L.Full V) (w : Wind s a b r t) {s'} (k : Align V s s') :
    Worthy s' (p.wheel s a b r) (fun _ => ⊤) := by
  filter_upwards [k.kit,k.unit,(p.pours h k).base.eventually (L.ready h w)]
    with j kit sync ready
  unfold reserve
  rw [kit]
  exact ready.away _ _ _ sync

variable (s a b) in
/-- Properties of an expanded companion to the leg. -/
structure Companion (s' : Station (Sigma J)) (m : Lamps p.engine)
    {u v} (f : Tape M u v) (g : Tape p.engine (p.spill.batch u) (p.spill.batch v)) : Prop where
  follows : ∀ᶠ i in s.U.f, ∀ e : (L.drum i).Pair (M.R i) (fun k => p.gear ⟨i,k⟩),
    Drum.Pulse e (L.trim i) (p.cuts i) (s.K i) →
    e.mat (f.val i) (fun k => g.val ⟨i,k⟩)
  stable {x z} : Draftable s x z → a.Fits s z → b.Fits s z →
    (g.wr (p.spill.batch z)).Neutral s' m

attribute [local irreducible] reserve tip face Marker.word

theorem ride [Trace] [Crosswind]
    (h : L.Full V) (w : Wind s a b r t) {s' m} (k : Align V s s') (g : Aboard s' m) :
    (L.craft s a b r).Rig (fun f => ∃ f', p.Companion s a b s' m f f') := by
  have q := p.pours h k
  let y := roll (p.wheel s a b r)
  have n {x z} (e : Draftable s x z) (l : a.Fits s z) (r : b.Fits s z) :=
    neutral g (q.scaled w.a) (q.scaled w.b) (p.worthy h w k) (q.draft e) (q.fits l) (q.fits r)
  have c := charts w.stock w.a w.b
  exact ⟨⟨y.la,
      c.mono (fun i z _ P => (P.bundle (L.parcel s a b r i) z.1 z.2).1),
      fun e l r => (n e l r).1⟩,
    ⟨y.lm,
      c.mono (fun i z _ P => (P.bundle (L.parcel s a b r i) z.1 z.2).2.1),
      fun e l r => (n e l r).2.1⟩,
    ⟨y.rb,
      c.mono (fun i z _ P => (P.bundle (L.parcel s a b r i) z.1 z.2).2.2.1),
      fun e l r => (n e l r).2.2.1⟩,
    ⟨y.rm,
      c.mono (fun i z _ P => (P.bundle (L.parcel s a b r i) z.1 z.2).2.2.2),
      fun e l r => (n e l r).2.2.2⟩⟩

end Ports
end Line
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Luft
