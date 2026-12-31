module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Costume

/-!
# Fit of entrance word
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG


open LatticeModifications Supply Galley Hall

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type} {U : UFrame I} {V : UFrame J}
  [Serre.Available.{0}] {x : Brine K S U} {y : Brine K S V} {z : Galley.Bow x} {w : Galley.Bow y}
  {F : Face} {L : Layout S}
variable {r : Derby z w F L}
variable {g : SSP.Gate x.W y.W} {base : J → I} {core : S.Region} {Λ : Type}
  (p : SSP.Prize Λ g base core)
variable [Db.Law] {σ : Type} [Fintype σ] {d : σ → ℕ}

open Camera Replay DG.Brand ArithmeticGeometry.Langlands.Slot
open scoped Ac

variable {G : Sweep.Grid} {L' : Layout S} {b : Dock z F L'} {ap : Aperture z F d}
variable {p}

variable {c : Crown p r d}

namespace Costume

variable {t : Take c b} {s : Snapshot G b ap} (q : Costume t s)
variable (m : S.Move) (k : Stroke S)

local notation "reel" => c.reel k
local notation "tint" => c.tint k
local notation "wear" => Stock.wearing (rainbow p)
local notation:max "eye" u:max => c.see m (s.pixel u)

variable {q m k} (h : q.Tailored m k)

include h in
lemma Tailored.ripple (X) :
    Fits (t.ripple X) (t.actor.obj (wear X)) (t.drape.obj (s.source X)) :=
  t.rippleFits s h.fits h.cued X

include h in
lemma Tailored.entrance (i X) :
    Fits (q.entrance k i X)
      ((tint i).obj (t.actor.obj (wear X))) (reel (q.pack X) t.center) :=
  (((h.ripple X).map _).trans (h.spin _ _)).trans (h.tie _).symm

end Costume

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
