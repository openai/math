module
public import OAI.NumberTheory.EllipticRank.Low.Turn

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

attribute [local instance] topSmall

variable {r : Reel} {h : Hall r} {a b c : r.sig.Wire}
open Obj Cable

variable {t : Tune r.G r.L}

variable [h.B.Rolls] {q : Hot h.B}

variable [Sized h t]

theorem Hot.spins {I : NSA.Obj.{3}} {P : Probe} (g : I → P) (A : P → r.sig.Wire)
    {X : P → r.G.R}
    {U V : ∀ i, Film h (A (g i))}
    (hU : q.spool.Stock U) (hV : q.spool.Stock V)
    (hg : IsInternal g) (hA : Legal A) (hX : Legal X) :
    q.spool.Stock (fun i => (U i).roll (X (g i))) ∧
    q.spool.Stock (fun i => U i ⊓ (V i).back (X (g i))) := by
  let B p := core (A p)
  constructor <;> refine ⟨fun _ => trivial,?_⟩
  · intro K u hu j hj
    simp only [Film.frame_roll]
    exact q.reset <| (q.roll (a := B) _ X (hg.comp hu) (by legal) hX
      (hU.rush u hu j hj) (hV.rush u hu j hj)).1.sup _ B
      ((q.spool.wall hA).1 _ (hg.comp hu) j hj) (hg.comp hu)
  · intro K u hu j hj
    simp only [Film.frame_inf_back]
    exact (q.roll (a := B) _ X (hg.comp hu) (by legal) hX
      (hU.rush u hu j hj) (hV.rush u hu j hj)).2

variable [Steady h t]

theorem Screens.roll {U : Film h a} {u : (q.fire t).Zone a} (e : Screens U u)
    {X x} (k : t.Fix X x) :
    Screens (U.roll X) (u.roll x) :=
  turns e k

theorem Screens.rollPre {U V : Film h a} {u v : (q.fire t).Zone a}
    (e : Screens U u) (k : Screens V v) {X x} (d : t.Fix X x) :
    Screens (U ⊓ V.back X) (u.rollPre x v) :=
  e.inf (returns k d)

theorem Hot.rplot_turn {I : NSA.Obj.{3}} {P : Probe} (g : I → P)
    {A : P → r.sig.Wire} (x : P → r.L.R)
    {u v : ∀ i, (q.fire t).Zone (A (g i))}
    (hg : IsInternal g) (hA : Legal A) (hx : Legal x)
    (hu : (q.fire t).rplot u) (hv : (q.fire t).rplot v) :
    (q.fire t).rplot (fun i => (u i).roll (x (g i))) ∧
    (q.fire t).rplot (fun i => (u i).rollPre (x (g i)) (v i)) :=
  let ⟨_,hX,k⟩ := t.legal_lift_fix hx
  let ⟨_,hU,e⟩ := Screens.rplot.mp hu
  let ⟨_,hV,w⟩ := Screens.rplot.mp hv
  let ⟨s,t⟩ := Hot.spins g A hU hV hg hA hX
  ⟨Screens.rplot.mpr ⟨_,s, fun i => (e i).roll (k _)⟩,
   Screens.rplot.mpr ⟨_,t, fun i => (e i).rollPre (w i) (k _)⟩⟩
