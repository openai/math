module

public import OAI.NumberTheory.BSD.C02.Compare.Bench
public import OAI.NumberTheory.BSD.C02.Compare.Kit
public import OAI.NumberTheory.BSD.C02.Spray.Basic

/-!
# Pairs of raw rays for comparison

Syntax, and statement of closure and generators (other than the label rays
which are requested separately with their realization properties).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02
open Filter NumberField
open scoped RankCircuits

/-- The data of the two scripts at time one. For time L > 0 we literally
dilate sites and scores by L. -/
structure Duo (B : Bench) (A : Row Time) where
  left : (v : B.V) → Gear → (t : Time) → Spit (B.K v) (A t)
  right : (v : B.V) → Gear → (t : Time) → Spit (B.K v) (A t)

namespace Duo

variable {B : Bench} {A D : Row Time}

@[implicit_reducible]
def getLeft (x : Duo B A) (v : B.V) (l : Gear) (t : Time) (L : ℝ) :
    Spit (B.K v) (A t) := (x.left v l t).dilate L

@[implicit_reducible]
def getRight (x : Duo B A) (v : B.V) (l : Gear) (t : Time) (L : ℝ) :
    Spit (B.K v) (A t) := (x.right v l t).dilate L

@[implicit_reducible]
def reix (x : Duo B A) (e : Row.Iso A D) : Duo B D where
  left v l t := (x.left v l t).reindex (e t)
  right v l t := (x.right v l t).reindex (e t)

@[implicit_reducible]
def dilate (x : Duo B A) (r : ℝ) : Duo B A where
  left v l t := x.getLeft v l t r
  right v l t := x.getRight v l t r

@[implicit_reducible]
def prod (x : Duo B A) (y : Duo B D) : Duo B (A * D) where
  left v l t := (x.left v l t).prod (y.left v l t)
  right v l t := (x.right v l t).prod (y.right v l t)

end Duo

section column

variable {K : Type} [CommSemiring K]

@[implicit_reducible]
def Comb.spit {A : Slot} (b : Comb K A) : Spit K A :=
  .core b.col b.score fun i _ a => b.mat a i

@[implicit_reducible]
def Comb.spray {A D : Slot} (b : Comb K (A * D)) : Spray K D A :=
  .core b.col b.score fun i d a => b.mat (a, d) i

end column

variable {A D : Row Time}

abbrev Bench.intEmb (B : Bench) (v : B.V) : 𝓞 B.F →+* B.K v :=
  (B.emb v).comp (algebraMap (𝓞 B.F) B.F)

@[implicit_reducible]
def Duo.columns (B : Bench) (b : (t : Time) → Comb (𝓞 B.F) (A t)) : Duo B A where
  left v _ t := ((b t).dual.map (B.intEmb v)).spit
  right v _ t := ((b t).map (B.intEmb v)).spit

@[implicit_reducible]
def Reed.duo (m : Reed A) (B : Bench) : Duo B A :=
  .columns B fun t => (m t).map (Int.castRingHom _)

@[implicit_reducible]
def Duo.graph (B : Bench) (A D : Row Time)
    (C : (t : Time) → Matrix (D t) (A t) (𝓞 B.F)) : Duo B (A + D) :=
  .columns B fun t => Comb.graph (A t) (D t) (C t)

/-- Reed test on rows A and extra letters S, for pattern contractions. -/
@[implicit_reducible]
def Reed.spray {S : Slot} (m : Reed (A * fun _ => S)) (K : Type) [CommRing K]
    (t : Time) : Spray K S (A t) :=
  ((m t).map (Int.castRingHom _)).spray

namespace Trial

variable {B : Bench} {R : Run B} {v : B.V} {l : Gear} {I : Type 1}
  (T : Trial R v l I)

@[implicit_reducible]
def left (x : Duo B A) (L : ℝ) : Stream (B.K v) 1 (A ∘ T.time) :=
  fun i => x.getLeft v l (T.time i) L

@[implicit_reducible]
def right (x : Duo B A) (L : ℝ) : Stream (B.K v) 1 (A ∘ T.time) :=
  fun i => x.getRight v l (T.time i) L

@[implicit_reducible]
def reed {S : Slot} (m : Reed (A * fun _ => S)) :
    Stream (B.K v) S (A ∘ T.time) :=
  fun i => m.spray (B.K v) (T.time i)

end Trial

structure Album (B : Bench) where
  plays : {A : Row Time} → Duo B A → ℝ → Prop

variable {B : Bench}

/-- Closure, free generation, graph generation. -/
structure Album.Close (P : Album B) : Prop where
  slim {A : Row Time} {x : Duo B A} {c} : P.plays x c → Slim A
  nonneg {A : Row Time} {x : Duo B A} {c} : P.plays x c → 0 ≤ c
  reix {A D : Row Time} {x : Duo B A} {c} (e : Row.Iso A D) :
    P.plays x c → P.plays (x.reix e) c
  dilate {A : Row Time} {x : Duo B A} {c r} (hr : 0 < r) :
    P.plays x c → P.plays (x.dilate r) (r * c)
  prod {A D : Row Time} {x : Duo B A} {y : Duo B D} {c d} :
    P.plays x c → P.plays y d → P.plays (x.prod y) (c + d)
  free {A : Row Time} {m : Reed A} : m.Neat → P.plays (m.duo B) 0
  graph {A D : Row Time} {b α : ℝ} (hA : Slim A) (hD : Slim D)
      (C : (t : Time) → Matrix (D t) (A t) (𝓞 B.F))
      (hb : 0 ≤ b) (ha : 0 ≤ α)
      (ratio : ∀ᶠ t in timeF,
        (Fintype.card (A t) : ℝ) / ((Fintype.card (A t) : ℝ) + Fintype.card (D t)) ≤ α)
      (bound : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in timeF, ∀ σ : B.F →+* ℂ, ∀ i j,
        ‖σ (C t i j)‖ ≤ Real.exp ((b + ε) * B.rate t)) :
    P.plays (Duo.graph B A D C) (b * α)

end OAI.NumberTheory.BSD.C02
