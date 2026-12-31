module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Duo.Peers
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Score

/-!
# Rack criterion across paired complexes

Run a Rack-shaped diagram at cycle level at all levels of a prime.
Two such systems pairing after doubled transfer give an iso of
doubled transferred racks. Hence the triviality test for either
at these specific transfers gives the same answer.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1.Duo

open Studio Scale FIN Filter
open scoped LiftChain ENNReal Topology

variable (E : Point)

structure Frame {V L : Type} (x y : L → V) where
  v : V → LiftChain E.R
  h : V → LiftChain E.R
  s : V → LiftChain E.R
  e : L → LiftChain E.R
  l : L → LiftChain E.R
  r : L → LiftChain E.R
  k : L → LiftChain E.R
  vh : ∀ i, h i ⟶l v i
  vs : ∀ i, s i ⟶l v i
  el : ∀ i, l i ⟶l e i
  er : ∀ i, r i ⟶l e i
  ek : ∀ i, k i ⟶l e i
  evx : ∀ i, v (x i) ⟶l e i
  evy : ∀ i, v (y i) ⟶l e i

variable {E} {V L : Type} {x y : L → V} (Z : Zoom E) (p p' : ℕ) (F G : Frame E x y)

@[instance_reducible]
def Frame.rack (n : ℕ) : Rack E.R x y where
  v i := ((F.v i).cycles 0).X n
  h i := ((F.h i).cycles 0).X n
  s i := ((F.s i).cycles 0).X n
  e i := ((F.e i).cycles 0).X n
  l i := ((F.l i).cycles 0).X n
  r i := ((F.r i).cycles 0).X n
  k i := ((F.k i).cycles 0).X n
  vh i := ((F.vh i).cycles 0).f n
  vs i := ((F.vs i).cycles 0).f n
  el i := ((F.el i).cycles 0).f n
  er i := ((F.er i).cycles 0).f n
  ek i := ((F.ek i).cycles 0).f n
  evx i := ((F.evx i).cycles 0).f n
  evy i := ((F.evy i).cycles 0).f n

abbrev Frame.scaled :=
  Z.rack (fun i => F.rack (height p i))

structure Pairing where
  v : ∀ i, Peer Z p p' (F.v i) (G.v i)
  h : ∀ i, Peer Z p p' (F.h i) (G.h i)
  s : ∀ i, Peer Z p p' (F.s i) (G.s i)
  e : ∀ i, Peer Z p p' (F.e i) (G.e i)
  l : ∀ i, Peer Z p p' (F.l i) (G.l i)
  r : ∀ i, Peer Z p p' (F.r i) (G.r i)
  k : ∀ i, Peer Z p p' (F.k i) (G.k i)
  vh (i) : (h i).Knows (v i) (F.vh i) (G.vh i)
  vs (i) : (s i).Knows (v i) (F.vs i) (G.vs i)
  el (i) : (l i).Knows (e i) (F.el i) (G.el i)
  er (i) : (r i).Knows (e i) (F.er i) (G.er i)
  ek (i) : (k i).Knows (e i) (F.ek i) (G.ek i)
  evx (i) : (v (x i)).Knows (e i) (F.evx i) (G.evx i)
  evy (i) : (v (y i)).Knows (e i) (F.evy i) (G.evy i)

variable {Z p p' F G}

def Pairing.iso (b : Pairing Z p p' F G) :
    ((F.scaled Z p).power Bool).Iso ((G.scaled Z p').power Bool) where
  v i := (b.v i).iso.toAddEquiv
  h i := (b.h i).iso.toAddEquiv
  s i := (b.s i).iso.toAddEquiv
  e i := (b.e i).iso.toAddEquiv
  l i := (b.l i).iso.toAddEquiv
  r i := (b.r i).iso.toAddEquiv
  k i := (b.k i).iso.toAddEquiv
  vh i z := b.vh i z
  vs i z := b.vs i z
  el i z := b.el i z
  er i z := b.er i z
  ek i z := b.ek i z
  evx i z := b.evx i z
  evy i z := b.evy i z

variable [Fact p.Prime] [Fact p'.Prime]

lemma height_normalized :
    Tendsto (fun i => Scale.weight i * ENNReal.ofReal (height p i * Real.log p)) uf.f (𝓝 1) := by
  have h := weight_tendsto_of_approx (a := 1) (approx_log_level (Fact.out : p.Prime).one_lt)
  simpa only [level, Nat.cast_pow, Real.log_pow, ENNReal.ofReal_one] using h

lemma Frame.detect {r : ℝ} (h : Rack.Detect F.rack p r) :
    (F.scaled Z p).Trivial ↔ r = 0 :=
  h Z (height p) (height_tendsto (Fact.out : p.Prime).one_lt) height_normalized

lemma Pairing.rate_iff (b : Pairing Z p p' F G) {r r' : ℝ}
    (h : Rack.Detect F.rack p r) (h' : Rack.Detect G.rack p' r') :
    r = 0 ↔ r' = 0 :=
  (Frame.detect h).symm.trans (b.iso.trivial_iff.trans (Frame.detect h'))

end OAI.NumberTheory.Langlands.BlochKato.TP.D1.Duo
