module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Structure
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Compact

/-!
Descendant horizontal systems (including fields); spectrum and available translations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith Tower Level WireClass

variable {B : Base} [B.R.NeutralTensor] (T : Tower B)
    (W : WireClass B.R) (U : B.R.wires.Sub)

/-- Descendant of a tower. -/
structure Carriage where
  /-- Horizontal cuts among the full-level ones. -/
  sub : U ≤ T.D.sub
  /-- Restriction from full-level spectrum. -/
  q : T.D.Spec → W.spec U
  commute (x : Point B.R) :
    q (T.D.restrictSpec x) = x.restrict (W.horiz U false).realize.toMap
  cont : Continuous q
  surj : Function.Surjective q
  H : Subgroup T.K
  fiber (x y) : q x = q y ↔ ∃ g ∈ H, T.D.actPoint (1,g) x = y
  fixed {g} (hg : g ∈ H) {X} (p : B.R.wires.pred X) :
    U.mem p → T.D.eval (1,g) p = p

abbrev WireClass.journal := (W.horiz U false)

namespace WireClass

local notation "J" => W.journal U

/-- Translation available at this descendant cut system. -/
def Available (z : T.Z) : Prop :=
  ∀ ⦃X : W.N⦄ (p : B.R.wires.pred (W.toN X)), U.mem p → U.mem (T.D.eval z p)

/-- Lift of translation to horizontal coherent category. -/
def Rolls (z : T.Z) (i : BasedTMap (J).F (J).F) : Prop :=
  ∀ ⦃X⦄ (p : ((J).F.bundle X).Cut),
    (J).realize.cut (i.cut p) =
      T.D.eval z (X := W.toN X) ((J).realize.cut p)

/-- Initial rank of evaluated window. -/
def entry (v) (e : (B.compact v).Eval) : W.spec U :=
  e.point.restrict (J).realize.toMap

/-- Evaluated window locus. -/
def locus (v : Option Nat.Primes) : Set (W.spec U) := Set.range (W.entry U v)

def view (v) (x : W.spec U) : (B.compact v).Eval :=
  Classical.epsilon (fun e => W.entry U v e = x)

theorem view_spec {v} {x : W.spec U} (hx : x ∈ W.locus U v) :
    W.entry U v (W.view U v x) = x := Classical.epsilon_spec hx

def length (v : Option Nat.Primes) (x : W.spec U) (X : (J).R.C) (s : ℝ) : ℝ :=
  (W.view U v x).trace ((J).realize.c X) s

end WireClass

namespace Carriage

variable {T W U} (D : Carriage T W U)

local notation "J" => W.journal U

/-- Translation on spectrum via restriction (well-defined at available z). -/
def act (z : T.Z) (x : W.spec U) : W.spec U :=
  D.q (T.D.actPoint z (D.surj x).choose)

/-- Main window assertions on a descendant, including existence and properties of
translations. -/
structure Laws : Prop where
  roll {z} : W.Available T U z → ∃ i, W.Rolls T U z i
  act_q {z} (hz : W.Available T U z) (x) :
    D.act z (D.q x) = D.q (T.D.actPoint z x)
  cont_act {z} (hz : W.Available T U z) : Continuous (D.act z)
  coords {z i} (h : W.Rolls T U z i) (x X) :
    D.act z x X = x (i.c X)
  generic_q (x) : (D.q x).IsGeneric ↔ x.IsGeneric
  locus_q (x) (v) :
    D.q x ∈ W.locus U v ↔ x ∈ WireClass.all.locus T.D.sub v
  locus_ng {x v} : x ∈ W.locus U v → ¬x.IsGeneric
  act_locus {z} (hz : W.Available T U z) {v x} (hx : x ∈ W.locus U v) :
    D.act z x ∈ W.locus U v
  cont_entry (v) : Continuous (W.entry U v)
  evaluate (v e X s) :
    W.length U v (W.entry U v e) X s = e.trace ((J).realize.c X) s
  cont_length (v X) :
    Continuous fun p : (W.locus U v) × ℝ => W.length U v p.1 X p.2
  scale {v x} (hx : x ∈ W.locus U v) {z i} (h : W.Rolls T U z i) (X s) :
    W.length U v x (i.c X) (z.scale*s) = z.scale * W.length U v (D.act z x) X s

theorem q_entry (v e) :
    D.q (WireClass.all.entry T.D.sub v e) = W.entry U v e :=
  D.commute e.point

end Carriage
end OAI.NumberTheory.Langlands.FundamentalCurve
