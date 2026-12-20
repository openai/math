module
public import OAI.NumberTheory.RankCircuits.HX.Roll
public import OAI.NumberTheory.EllipticRank.Oracle.Defs
public import OAI.NumberTheory.EllipticRank.Oracle.Context

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

variable {G : Scale} {K : Sig G}

/-- Score window at the high scale. Alternate eyes on a neighborhood
must obey these bounds; this will allow clipping even after
normalizing by very small units. -/
def Readout {I : Obj} (f : I → G.R) (W : I → G.R → Prop) :=
  ∃ r : I ⟶ᵢ Oracle.Read, (∀ i, Oracle.master.eval (r i) =ₐ[G.v] (f i).val) ∧
    Oracle.master.around.Eventually (fun t => ∀ i,
      G.Mod (t.eval (r i)) ∧ W i (G.res (t.eval (r i))))

structure Compiler (C : HX G K) where
  Fast : ∀ {I : Obj.{3}}, (I → ℝˢ) → ∀ {a : I → K.Wire}, (∀ i, C.Zone (a i)) → Prop

  mono {I : Obj.{3}} {d e} {a : I → K.Wire} {Z : ∀ i, C.Zone (a i)} :
    Fast d Z → (∀ i, d i ≤ e i) → Fast e Z
  pull {I J : Obj.{3}} {d} {a : I → K.Wire} {Z : ∀ i, C.Zone (a i)} (g : J → I) :
    IsInternal g → Fast d Z → Fast (fun j => d (g j)) (fun j => Z (g j))
  piece {I : Obj.{3}} {d dU dV : I → ℝˢ} {a : I → K.Wire} {Z U V : ∀ i, C.Zone (a i)}
      (p : I → Prop) :
    IsPredicate p →
    (∀ i, p i → Z i = U i ∧ dU i ≤ d i) →
    (∀ i, ¬ p i → Z i = V i ∧ dV i ≤ d i) →
    Fast dU U → Fast dV V → Fast d Z

  split {I : Obj.{3}} {d : I → ℝˢ} {a : I → K.Wire} {Z : ∀ i, C.Zone (a i)} (p q : IPred I) :
    (∀ i, i ∈ q ↔ i ∉ p) →
    Fast (fun j : ISub p => d (ival j)) (fun j => Z (ival j)) →
    Fast (fun j : ISub q => d (ival j)) (fun j => Z (ival j)) →
    Fast d Z

  sparse {P : Probe} {d} {a : P → K.Wire} {Z : ∀ i, C.Zone (a i)} :
    Legal a → Fast d Z → Legal Z

  bot {P : Probe} {a : P → K.Wire} :
    Legal a → Fast (fun _ => 0) (fun p => (⊥ : C.Zone (a p)))

  prod {I : Obj.{3}} {P : Probe} {d} {a b : P → K.Wire} (g : I → P)
      {U : ∀ i, C.Zone (a (g i))} {V : ∀ i, C.Zone (b (g i))} :
    IsInternal g → Legal a → Legal b → Fast d U → Fast d V →
    Fast (fun i => d i + 4) (fun i => (U i).prod (V i))

  imageKer {I : Obj.{3}} {P : Probe} {d} {a b : P → K.Wire} (g : I → P)
      (f : ∀ p, K.Arr (a p) (b p)) {U : ∀ i, C.Zone (a (g i))} :
    IsInternal g → Legal a → Legal b → Legal f → Fast d U →
    Fast (fun i => d i + 4) (fun i => (U i).image (f (g i))) ∧
    Fast (fun i => d i + 4) (fun i => (U i).ker (f (g i)))

  pi {I : Obj.{3}} {P : Probe} {d : I → ℝˢ}
      {D : P → Obj.{0}} [∀ p, G.Small (D p)] {a : ∀ p, D p → K.Wire}
      (g : I → P) (U : ∀ i k, C.Zone (a (g i) k)) :
    IsInternal g → Legal D → Legal a → (∀ i, 0 ≤ d i) →
    (∀ {J : Obj.{3}} (u : J → I) (_ : IsInternal u)
       (k : ∀ j, D (g (u j))), Boxed k →
       Fast (fun j => d (u j)) (fun j => U (u j) (k j))) →
    Fast (fun i => d i + 4) (fun i => C.piZone (U i))

  window {I : Obj.{3}} {P : Probe} {d} {a : P → K.Wire} (g : I → P)
      {U : ∀ i, C.Zone (a (g i))}
      (V W : ∀ p, C.Zone (a p)) :
    IsInternal g → Legal a → Fast d U → Legal V → Legal W →
    (∀ p, V p ≤ W p) → (∀ i, V (g i) ≤ U i ∧ U i ≤ W (g i)) →
    Readout (fun i => (U i).dim) (fun i x => (V (g i)).dim ≤ x ∧ x ≤ (W (g i)).dim)

variable {C H : HX G K}

structure Catalog (q : Compiler C) {P : Probe} (d : P → ℝˢ) (a : P → K.Wire) where
  code : P → Obj.{0}
  intern : IsInternal code
  zone : ∀ p, code p → C.Zone (a p)
  fast {I : Obj.{3}} (g : I → P) (k : ∀ i, code (g i)) :
    IsInternal g → Boxed k → q.Fast (fun i => d (g i)) (fun i => zone (g i) (k i))
  cover {I : Obj.{3}} (g : I → P) (Z : ∀ i, C.Zone (a (g i))) :
    IsInternal g → q.Fast (fun i => d (g i)) Z →
    ∃ k : ∀ i, code (g i), Boxed k ∧ ∀ i, zone (g i) (k i) = Z i

structure Cold (C : HX G K) extends Compiler C where
  A : ℝˢ
  pos : 0 < A
  supply {P : Probe} {a : P → K.Wire} {Z : ∀ p, C.Zone (a p)} :
    Legal a → Legal Z → ∃ n : ℕ, Fast (fun _ => A * (n : ℝˢ)) Z
  catalog {P : Probe} {d : P → ℝˢ} {a : P → K.Wire} :
    IsInternal d → Legal a → (∀ p, 0 ≤ d p ∧ d p ≼ A) →
    Nonempty (Catalog toCompiler d a)

structure Hot (H : HX G K) [H.Rolls] extends Compiler H where
  supply {P : Probe} {a : P → K.Wire} {Z : ∀ p, H.Zone (a p)} :
    Legal a → Legal Z → Fast (fun _ => 0) Z
  reset {I : Obj.{3}} {d} {a : I → K.Wire} {Z : ∀ i, H.Zone (a i)} :
    Fast d Z → Fast (fun _ => 0) Z
  roll {I : Obj.{3}} {P : Probe} {a : P → K.Wire} (g : I → P) (t : P → G.R)
      {U V : ∀ i, H.Zone (a (g i))} :
    IsInternal g → Legal a → Legal t → Fast (fun _ => 0) U → Fast (fun _ => 0) V →
    Fast (fun _ => 0) (fun i => (U i).roll (t (g i))) ∧
    Fast (fun _ => 0) (fun i => (U i).rollPre (t (g i)) (V i))

/-- Compiler for FQ at one fixed rebate depth. -/
structure Pairing (C H : HX G K) [H.Rolls] {L : Obj.{0}}
    (red : L → ∀ {w}, C.Zone w → H.Zone w)
    (ht : ∀ {w}, C.Zone w → G.R)
    where
  cold : Cold C
  hot : Hot H
  reduce {I : Obj.{3}} {P : Probe} {d} {a : P → K.Wire} (g : I → P) (l : P → L)
      {U : ∀ i, C.Zone (a (g i))} :
    IsInternal g → Legal a → Legal l → cold.Fast d U →
    hot.Fast (fun _ => 0) (fun i => red (l (g i)) (U i))
  price {I : Obj.{3}} {P : Probe} {d} {a : P → K.Wire} (g : I → P)
      {U : ∀ i, C.Zone (a (g i))} :
    IsInternal g → Legal a → cold.Fast d U →
    Readout (fun i => ht (U i)) (fun _ x => 0 ≤ x)

end OAI.NumberTheory.EllipticRank.Low
