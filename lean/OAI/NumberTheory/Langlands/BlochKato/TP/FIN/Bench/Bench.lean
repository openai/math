module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Mill
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Quad
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.FINBench

/-!
## The two tests of a bench, and their ambient mill

* V: cold (unshaven target). Caps at p on x-axis.
* Tate: Γ on wide slots and subslots.
* Mill: links the tests via Mayer–Vietoris.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Studio Local CMP Filter
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {A : Stage K} {p : ℕ} [Fact p.Prime]
  {I : Type} [Fintype I] [DecidableEq I]

namespace Bench

variable (Q : Bench A p I)

@[instance_reducible]
def rawTest : RawTest A.E.R (fun e : Edge Q.J => e.x) (fun e => e.y) where
  v i := (Q.vm i).slot Q.cold
  t i := (Q.vx i).slot Q.cold
  a e := (Q.mx e).slot Q.cold
  b e := (Q.my e).slot Q.cold
  w e := (Q.y e).slot Q.cold
  capA e := (Q.mx e).cap Q.cold (tuner p) e.x
  capB e := (Q.my e).cap Q.cold (tuner p) e.x
  capY e := (Q.y e).cap Q.cold (tuner p) e.x
  out i := (Q.restore i Q.cold).slot
  xa e := (Q.left e Q.cold).slot
  yb e := (Q.right e Q.cold).slot
  aw e := (Q.east e Q.cold).slot
  bw e := (Q.west e Q.cold Q.cold).slot
  ca e := (Q.mx e).eval Q.cold (tuner p) e.x
  cb e := (Q.my e).eval Q.cold (tuner p) e.x
  fa e := (Q.east e Q.cold).cap (tuner p) e.x
  fb e := (Q.west e Q.cold Q.cold).cap (tuner p) e.x

/-- Output space at depth n of unshaven test. -/
abbrev Warm (n : ℕ) :=
  ∀ i, (((Q.vx i).slot Q.cold).X n).H 1

/-- Transfer unshaven vertex classes to day by shaving at infinity. -/
def shave (n : ℕ) : Q.Warm n →ₗ[A.E.R] (∀ i, (((Q.vx i).slot Q.day).X n).H 1) :=
  LinearMap.pi fun i =>
    ((((Q.vx i).up Q.day_le_cold).slot.f n).H 1).comp (LinearMap.proj i)

@[instance_reducible]
def rack (w : VPlace) (t t' : ℝ≥0) (le : t ≤ t') (n : ℕ) :
    Rack A.E.R (fun e : Edge Q.J => e.x) (fun e => e.y) where
  v i := ((Q.vm i).Γ (Q.wide w t)).X n
  h i := ((Q.vm i).Γ (Q.hot t)).X n
  s i := ((Q.vm i).Γ (Q.stake w t)).X n
  e e := ((Q.y e).Γ (Q.wide w t')).X n
  l e := ((Q.mx e).Γ (Q.hot t')).X n
  r e := ((Q.my e).Γ (Q.hot t)).X n
  k e := ((Q.y e).Γ (Q.stake w t')).X n
  vh i := ((Q.vm i).up Q.wide_le_hot).Γ.f n
  vs i := ((Q.vm i).up Q.wide_le_stake).Γ.f n
  el e := (((Q.y e).up Q.wide_le_hot).Γ.comp (Q.east e (Q.hot t')).Γ).f n
  er e := (((Q.y e).up Q.wide_le_hot).Γ.comp (Q.west e (Q.hot t) (Q.hot t')).Γ).f n
  ek e := ((Q.y e).up Q.wide_le_stake).Γ.f n
  evx e := ((Q.east e (Q.wide w t')).Γ.comp
    (((Q.mx e).up (Q.wide_anti le)).comp (Q.left e (Q.wide w t))).Γ).f n
  evy e := ((Q.west e (Q.wide w t) (Q.wide w t')).Γ.comp (Q.right e (Q.wide w t)).Γ).f n


open Quad
variable (w : VPlace) (t t' : ℝ≥0) (le : t ≤ t')

def quadWest (e : Edge Q.J) :
    Map (Q.frozen w t) (Q.frozen w t') (Q.my e) (Q.y e) where
  d := Q.west e _ _
  h := Q.west e _ _
  s := Q.west e _ _
  w := Q.west e _ _

@[instance_reducible]
def mill (w : VPlace) (t t' : ℝ≥0) (le : t ≤ t') :
    Mill A.E.R (fun e : Edge Q.J => e.x) (fun e => e.y) where
  v i := (Q.frozen w t).slot (Q.vm i)
  t i := (Q.frozen w t).slot (Q.vx i)
  a e := (Q.frozen w t').slot (Q.mx e)
  b e := (Q.frozen w t).slot (Q.my e)
  w e := (Q.frozen w t').slot (Q.y e)
  capA e := (Q.frozen w t').cap (Q.mx e) (tuner p) e.x
  capB e := (Q.frozen w t).cap (Q.my e) (tuner p) e.x
  capY e := (Q.frozen w t').cap (Q.y e) (tuner p) e.x
  out i := (diag _ (Q.restore i)).slot
  xa e := (widen Q.toRoute w le (Q.left e)).slot
  yb e := (diag _ (Q.right e)).slot
  aw e := (diag _ (Q.east e)).slot
  bw e := (Q.quadWest w t t' e).slot
  ca e := (Q.frozen w t').eval (Q.mx e) (tuner p) e.x
  cb e := (Q.frozen w t).eval (Q.my e) (tuner p) e.x
  fa e := (diag _ (Q.east e)).cap (tuner p) e.x
  fb e := (Q.quadWest w t t' e).cap (tuner p) e.x
  cy e := (Q.frozen w t').eval (Q.y e) (tuner p) e.x

lemma mill_raw : (Q.mill w t t' le).raw = Q.rawTest := rfl

lemma mill_rack : (Q.mill w t t' le).rack = Q.rack w t t' le := rfl

end Bench

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
