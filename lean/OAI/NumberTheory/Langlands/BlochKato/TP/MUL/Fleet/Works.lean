module

public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Fleet
public import OAI.NumberTheory.Langlands.BlochKato.TP.MULBraid
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Snip
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Gambit
public import OAI.NumberTheory.Langlands.BlochKato.TP.Hit

/-!
# Upper movement interface

A fleet works at a quotient `l`, red set `S`, coefficient system and batch spin if
it gives suitable rolls at any sound representation visible at `l`.
Wind traversals are required if the wind identities hold outside `S`.
In particular, one obtains coherent triples of representations for Gambit.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.MUL

namespace Fleet

open Scale Studio CX

variable {I : Batch} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K] {Λ : Type} [Ring Λ] {F : Fabric Λ (HD I K)}
    (f : Fleet F) (S : Finset (Place ℚ)) (l : LieQuotient K)

def Calm {d} (op : F.Op F ∅ d) : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] [DecidableEq J] {R : Rotor K p J},
    R.Sound → R.Lesser l → (f.roll R).Calm S op

def game {p : ℕ} [Fact p.Prime] {J : Type} (R : Rotor K p J) (n : ℕ) : Gambit F J :=
  ⟨f.roll (R.twist n), f.roll (Rotor.tate K p MonoT n), f.roll R⟩

variable [Stabilizers K]

structure Works (coef : Aqp I →+* F.Op F ∅ 0) (spin : F.Spin) : Prop where
  one {x y E r} (e : Envoy S x y E r) :
    f.move (fun _ => 1) x y E r = (1 : F.Op F _ 0).pay e.fee_nonneg
  snip : F.Snip S
  league {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] [DecidableEq J] {R : Rotor K p J} :
    R.Sound → R.Lesser l → (f.roll R).League S spin
  turns {p : ℕ} [Fact p.Prime] {D J : Type}
      [Fintype D] [Fintype J] [DecidableEq D] [DecidableEq J]
      {R : Rotor K p (D × J)} {w : Wind J} :
    R.Sound → R.Lesser l →
    (∀ q, (Wind.place q).toPlace ∉ S → w.XAt R q (Wind.Hit l q)) →
    (f.roll R).Turns S spin w
  pass {p q : ℕ} [Fact p.Prime] [Fact q.Prime] {J L : Type}
      [Fintype J] [Fintype L] [DecidableEq J] [DecidableEq L]
      {R : Rotor K p J} {T : Rotor K q L} :
    R.Sound → R.Lesser l → T.Sound → T.Lesser l →
    (f.roll R).Pass (f.roll T) (Envoy S)
  factors {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] [DecidableEq J] {R : Rotor K p J}
      (n : ℕ) :
    R.Sound → R.Lesser l →
    (f.game R n).r.Factors (f.game R n).t (f.game R n).v (Envoy S)
  intertwine {p q : ℕ} [Fact p.Prime] [Fact q.Prime] {J L : Type}
      [Fintype J] [Fintype L] [DecidableEq J] [DecidableEq L]
      {R : Rotor K p J} {T : Rotor K q L} {C : Matrix J L ℝ} :
    R.Sound → R.Lesser l → T.Sound → T.Lesser l →
    (∀ z, R.X z * C = C * T.X z) →
    (f.roll R).Braid (f.roll T) (Envoy S) (C.map (coefSteady coef))
  calm (z : Aqp I) : f.Calm S l (coef z)

variable {f S l} {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] [DecidableEq J]

omit [Stabilizers K] in
lemma Calm.game {d} {op : F.Op F ∅ d} (h : f.Calm S l op) {R : Rotor K p J}
    (s : R.Sound) (b : R.Lesser l) (n : ℕ) :
    (f.game R n).Calm S op :=
  ⟨h (s.twist n) ((Rotor.lesser_twist_iff ..).2 b),
    h (Rotor.sound_tate ..) (Rotor.lesser_tate n l), h s b⟩

lemma Works.right {coef spin} (h : f.Works S l coef spin)
    {D : Type} [Fintype D] [DecidableEq D] {R : Rotor K p (D × J)}
    (s : R.Sound) (b : R.Lesser l) {n : ℕ} {w : Wind J} {wt : Wind Unit}
    (x : ∀ q, (Wind.place q).toPlace ∉ S → w.XAt (R.twist n) q (Wind.Hit l q))
    (y : ∀ q, (Wind.place q).toPlace ∉ S →
      wt.XAt (Rotor.tate K p MonoT n) q (Wind.Hit l q)) :
    (f.game R n).Right S spin w wt := by
  have rs := s.twist n
  have rb : (R.twist n).Lesser l := (Rotor.lesser_twist_iff ..).2 b
  have ts : (Rotor.tate K p MonoT n).Sound := Rotor.sound_tate ..
  have tb : (Rotor.tate K p MonoT n).Lesser l := Rotor.lesser_tate n l
  exact ⟨h.league rs rb, h.league ts tb, (h.league s b).glides, (h.league s b).stirs,
    h.turns rs rb x, (h.turns ts tb y).toTraverses, h.pass rs rb ts tb,
    h.pass ts tb ts tb, h.factors n s b⟩

end Fleet
end OAI.NumberTheory.Langlands.BlochKato.TP.MUL
