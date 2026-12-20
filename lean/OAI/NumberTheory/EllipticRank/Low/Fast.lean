module
public import OAI.NumberTheory.RankCircuits.HX.Pi
public import OAI.NumberTheory.EllipticRank.Low.Compiler

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

variable {G : Scale} {K : Sig G} {C : HX G K}

namespace Compiler

variable {q : Compiler C} {I : Obj.{3}} {d : I → ℝˢ}

theorem Fast.pull {a : I → K.Wire} {U : ∀ i, C.Zone (a i)} (hU : q.Fast d U)
    {J : Obj.{3}} (g : J → I) (hg : IsInternal g := by first | assumption | is_internal) :
    q.Fast (fun j => d (g j)) (fun j => U (g j)) :=
  q.pull g hg hU

theorem Fast.relax {a : I → K.Wire} {U : ∀ i, C.Zone (a i)} (hU : q.Fast d U)
    {e : I → ℝˢ} (le : ∀ i, d i ≤ e i) : q.Fast e U :=
  q.mono hU le

theorem Fast.legal {a : I → K.Wire} {U : ∀ i, C.Zone (a i)} (hU : q.Fast d U)
    (ha : Legal a := by legal) : Legal U := by
  legal_intro P g hg
  apply plot_iff_legal.mpr
  exact q.sparse (by legal) (hU.pull g hg.internal)

variable {P : Probe} (g : I → P)
  (a b : P → K.Wire) {U : ∀ i, C.Zone (a (g i))}

theorem Fast.product {V : ∀ i, C.Zone (b (g i))}
    (hU : q.Fast d U) (hV : q.Fast d V)
    (hg : IsInternal g := by first | assumption | is_internal)
    (ha : Legal a := by legal) (hb : Legal b := by legal) :
    q.Fast (fun i => d i + 4) (fun i => (U i).prod (V i)) :=
  q.prod g hg ha hb hU hV

theorem Fast.image (f : ∀ p, K.Arr (a p) (b p)) (hU : q.Fast d U)
    (hg : IsInternal g := by first | assumption | is_internal)
    (ha : Legal a := by legal) (hb : Legal b := by legal)
    (hf : Legal f := by legal) :
    q.Fast (fun i => d i + 4) (fun i => (U i).image (f (g i))) :=
  (q.imageKer g f hg ha hb hf hU).1

theorem Fast.ker (f : ∀ p, K.Arr (a p) (b p)) (hU : q.Fast d U)
    (hg : IsInternal g := by first | assumption | is_internal)
    (ha : Legal a := by legal) (hb : Legal b := by legal)
    (hf : Legal f := by legal) :
    q.Fast (fun i => d i + 4) (fun i => (U i).ker (f (g i))) :=
  (q.imageKer g f hg ha hb hf hU).2

theorem Fast.sup {V : ∀ i, C.Zone (a (g i))}
    (hU : q.Fast d U) (hV : q.Fast d V)
    (hg : IsInternal g := by first | assumption | is_internal) (ha : Legal a := by legal) :
    q.Fast (fun i => d i + 8) (fun i => U i ⊔ V i) :=
  ((hU.product g a a hV).image g _ a (fun _ => Knobs.add _)).relax (by intro; linarith)

theorem Fast.inf {V : ∀ i, C.Zone (a (g i))}
    (hU : q.Fast d U) (hV : q.Fast d V)
    (hg : IsInternal g := by first | assumption | is_internal) (ha : Legal a := by legal) :
    q.Fast (fun i => d i + 12) (fun i => U i ⊓ V i) :=
  (((hU.product g a a hV).ker g _ a (fun _ => Knobs.sub _)).image
    g (fun p => Knobs.prod (a p) (a p)) a (fun _ => Knobs.fst _ _)).relax (by intro; linarith)

theorem Fast.whereIn (f : ∀ p, K.Arr (a p) (b p)) {V : ∀ i, C.Zone (b (g i))}
    (hU : q.Fast d U) (hV : q.Fast d V)
    (hg : IsInternal g := by first | assumption | is_internal)
    (ha : Legal a := by legal) (hb : Legal b := by legal)
    (hf : Legal f := by legal) :
    q.Fast (fun i => d i + 12) (fun i => (U i).whereIn (f (g i)) (V i)) :=
  (((hU.product g a b hV).ker g _ b
    (fun p => (f p).comp (Knobs.fst ..) - Knobs.snd _ _)).image
    g (fun p => Knobs.prod (a p) (b p)) a (fun _ => Knobs.fst _ _)).relax (by intro; linarith)

theorem fast_pi (q : Compiler C) {D : P → Obj.{0}} [∀ p, G.Small (D p)]
    (A : ∀ p, D p → K.Wire) (U : ∀ i k, C.Zone (A (g i) k))
    (hd : ∀ i, 0 ≤ d i)
    (h : ∀ {J : Obj.{3}} (u : J → I) (_ : IsInternal u)
       (k : ∀ j, D (g (u j))), Boxed k →
       q.Fast (fun j => d (u j)) (fun j => U (u j) (k j)))
    (hg : IsInternal g := by first | assumption | is_internal)
    (hD : Legal D := by legal) (hA : Legal A := by legal) :
    q.Fast (fun i => d i + 4) (fun i => Zone.pi (U i)) := by
  have leg (i) : Legal (U i) := by
    legal_intro Q k hk
    exact plot_iff_legal.mpr
      ((h (fun _ => i) (by is_internal) k hk.asLegal.isBoxed).legal (by legal))
  simp only [Zone.pi, ite_eq_left (And.intro
    (show Legal (A (g _)) from by legal) (leg _))]
  exact q.pi g U hg hD hA hd h

end Compiler
