module
public import OAI.NumberTheory.EllipticRank.Low.Rush
public import OAI.NumberTheory.EllipticRank.Low.FilmSize
public import OAI.NumberTheory.RankCircuits.NSA.Solo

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

structure Spool (h : Hall r) where
  compiler : Compiler h.B
  budget : h.J → ℝˢ
  cap : ℝˢ
  pos (j) : 0 ≤ budget j
  capped (j) : budget j ≤ cap
  cap_nonneg : 0 ≤ cap

  wall {P : Probe} {A : P → r.sig.Wire} :
    Legal A →
      Rush compiler budget (fun p => (⊥ : Film h (A p))) ∧
      Rush compiler budget (fun p => (⊤ : Film h (A p)))

  Script : ∀ {x}, Film h x → Prop
  bot {x} : Script (⊥ : Film h x)
  top {x} : Script (⊤ : Film h x)
  image {x y} {U : Film h x} (f : r.sig.Arr x y) : Script U → Script (U.image f)
  ker {x y} {U : Film h x} (f : r.sig.Arr x y) : Script U → Script (U.ker f)
  prod {x y} {U : Film h x} {V : Film h y} : Script U → Script V → Script (U.prod V)
  pi {I : NSA.Obj.{0}} [r.L.Small I] {A : I → r.sig.Wire} {U : ∀ i, Film h (A i)} :
    Legal A → Legal U → (∀ i, Script (U i)) → Script (Film.pi U)

  lag : ∀ {x}, Film h x → Film h x

  lag_script {x} {U : Film h x} : Script U → Script (lag U)
  lag_rush {I : NSA.Obj.{3}} {A : I → r.sig.Wire} {U : ∀ i, Film h (A i)} :
    Rush compiler budget (fun i => (⊥ : Film h (A i))) →
    Rush compiler (fun j => budget j + 64) U →
      Rush compiler budget (fun i => lag (U i))

namespace Spool

structure Stock (s : Spool h) {I : NSA.Obj.{3}} {A : I → r.sig.Wire}
    (U : ∀ i, Film h (A i)) : Prop where
  script (i) : s.Script (U i)
  rush : Rush s.compiler s.budget U

/-- Point-stock. -/
def Cheap (s : Spool h) (U : Film h a) : Prop :=
  s.Stock (fun _ : Probe.solo => U)

def Dubs (s : Spool h) (t : Tune r.G r.L) (U : Film h a) : Prop :=
  ∃ V, s.Cheap V ∧ V.Same t U

/-- Final properties: lag doesn't change sufficiently nice films,
and sparsely indexed families admit cheap lifts jointly. -/
class Ready (s : Spool h) (t : Tune r.G r.L) : Prop where
  lag {x} {U : Film h x} : s.Script U → (s.lag U).Same t U
  joint {P : Probe} {A : P → r.sig.Wire} {U : ∀ p, Film h (A p)} :
    Legal A → Legal U → (∀ p, s.Dubs t (U p)) →
    ∃ V, s.Stock V ∧ ∀ p, (V p).Same t (U p)

variable {s : Spool h} {I J : NSA.Obj.{3}}

section
variable {A : I → r.sig.Wire} {U : ∀ i, Film h (A i)}

theorem Stock.pull (hU : s.Stock U) (g : J → I) (hg : IsInternal g) :
    s.Stock (fun j => U (g j)) :=
  ⟨fun _ => hU.script _, hU.rush.pull g hg⟩

theorem Stock.split (p p' : IPred I) (cp : ∀ i, i ∈ p' ↔ i ∉ p)
    (l : s.Stock (fun x : ISub p => U (ival x)))
    (rgt : s.Stock (fun x : ISub p' => U (ival x))) :
    s.Stock U :=
  ⟨fun i => by
    by_cases hi : i ∈ p
    · rw [← ival_isub i hi]; exact l.script _
    · rw [← ival_isub i ((cp i).mpr hi)]; exact rgt.script _,
    Rush.split p p' cp l.rush rgt.rush⟩

theorem Stock.legal (hU : s.Stock U) (hA : Legal A) : Legal U := hU.rush.legal hA

theorem Stock.cheap (hU : s.Stock U) (i : I) : s.Cheap (U i) :=
  hU.pull _ (isInternal_const ..)

end

theorem Cheap.script {U : Film h a} (hU : s.Cheap U) : s.Script U :=
  Stock.script hU (std PUnit.unit)

theorem Cheap.stock {U : Film h a} (hU : s.Cheap U) : s.Stock (fun _ : I => U) :=
  Stock.pull hU (fun _ => std PUnit.unit) (by is_internal)

theorem Cheap.dubs {U : Film h a} (hU : s.Cheap U) : s.Dubs t U :=
  ⟨_,hU,.refl⟩

theorem Dubs.of_same {U V : Film h a} (hU : s.Dubs t U) (e : U.Same t V) : s.Dubs t V :=
  let ⟨_,hu,f⟩ := hU
  ⟨_,hu,f.trans e⟩

variable {P : Probe}

theorem stock_bot (s : Spool h) {A : P → r.sig.Wire} (hA : Legal A) :
    s.Stock (fun p => (⊥ : Film h (A p))) :=
  ⟨fun _ => s.bot,(s.wall hA).1⟩

theorem cheap_bot (s : Spool h) : s.Cheap (⊥ : Film h a) :=
  s.stock_bot (by legal)

theorem cheap_top (s : Spool h) : s.Cheap (⊤ : Film h a) :=
  ⟨fun _ => s.top,(s.wall (A := fun _ : Probe.solo => a) (by legal)).2⟩

variable (g : I → P) (A B : P → r.sig.Wire)

theorem lag_stock {U : ∀ i, Film h (A (g i))}
    {d : h.J → ℝˢ} (run : Rush s.compiler d U)
    (bd : ∀ j, d j ≤ s.budget j + 64)
    (ok : ∀ i, s.Script (U i))
    (hg : IsInternal g) (hA : Legal A := by legal) :
    s.Stock (fun i => s.lag (U i)) :=
  ⟨fun i => s.lag_script (ok i),
    s.lag_rush ((s.wall hA).1.pull g hg) (run.relax bd)⟩

theorem lag_prod {U : ∀ i, Film h (A (g i))} {V : ∀ i, Film h (B (g i))}
    (hU : s.Stock U) (hV : s.Stock V)
    (hg : IsInternal g) (hA : Legal A := by legal) (hB : Legal B := by legal) :
    s.Stock (fun i => s.lag ((U i).prod (V i))) :=
  lag_stock g (fun p => Knobs.prod (A p) (B p)) (hU.rush.product g A B hV.rush hg)
    (by intro; linarith) (fun i => s.prod (hU.script i) (hV.script i)) hg

theorem lag_io (f : ∀ p, r.sig.Arr (A p) (B p)) {U : ∀ i, Film h (A (g i))}
    (hU : s.Stock U)
    (hg : IsInternal g) (hA : Legal A := by legal) (hB : Legal B := by legal)
    (hf : Legal f := by legal) :
    s.Stock (fun i => s.lag ((U i).image (f (g i)))) ∧
    s.Stock (fun i => s.lag ((U i).ker (f (g i)))) :=
  let ⟨r₁,r₂⟩ := hU.rush.io g A B f (s.wall hB).1 hg
  ⟨lag_stock g B r₁ (by intro; linarith) (fun i => s.image _ (hU.script i)) hg,
   lag_stock g A r₂ (by intro; linarith) (fun i => s.ker _ (hU.script i)) hg⟩

end Spool
