module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Intercom
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.API
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Tags
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Bench.Bench
public import OAI.NumberTheory.Langlands.BlochKato.TP.Mikado.Count

/-!
# Physical bridge characterization

A screen records some choices (movement laboratory data and a principal
parts office). In the output theorem the description applies with any
such choices; no independence across screens claimed.

`Prints`: characterization of the map to cold vertex slots, by local
principal parts taken in actual wide sections. Given an Exam paper
(its nominal coefficient and principal parts at the vertices),
first do the period correction using `Iris`; take any wide sections
whose tags recover the resulting principal parts modulo the **sum of
cold tail images**. Submit these sections to Mayer–Vietoris boundary
after restoration. A `Bright` match (using even *pre*-restoration tails
for the agreement) also gives the class in an incidence kernel (`counts`),
cf. K in manuscript.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Mikado

open scoped NNReal
open FIN Studio CMP Local Festival.Hyp Lab Tower

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Stabilizers K] [SecondCountableTopology K] [HasContact K]
  {A : Stage K} {p : ℕ} [Fact p.Prime]
  {I : Type} [Fintype I] [DecidableEq I] {F : Festival A p I}
  (h : F.Hyp) (b : Board) (D : ℝ≥0)

local notation "Q" => F.bench b D
local notation "Ω" => L (h.signal.exams F.J) p

structure Curtain where
  g : (Q).Cool (F.pass b)
  j : Office F
  o : F.Opus b
  valid : (h.trio g o).Valid
  i : (h.trio g o).pilot.Iris
  reads : (h.trio g o).pilot.Reads (panel p b) i

structure Screen (w : VPlace) (t t' : ℝ≥0) (le : t ≤ t') extends Curtain h b D where
  ready : ((Q).mill w t t' le).Ready p

abbrev ice (Q₀ : Bench A p I) : Tower A.E.R :=
  pi fun x => ((Q₀.vx x).slot Q₀.cold).H 1

abbrev Projection : Type := Ω →ₗ[A.E.R] (ice (Q)).L p

namespace Screen

variable {h b D} {w : VPlace} {t t' : ℝ≥0} {le : t ≤ t'}
  (s : Screen h b D w t t' le)

local notation "P" => Bench.Net.wire (h.net s.j b D)
local notation "M" => Bench.mill Q w t t' le

def correct (e : Ω) : h.signal.VP F.J :=
  h.signal.paper e +
    (fun x => h.capella s.j x b.C (s.i.s x (h.renameNom (h.signal.nom e))))

def Tags (e : Ω) (a : (pi (M).A).L p) : Prop :=
  ∀ x, ((P).vm x ((Q).wide w t)).tag s.g.night (piL _ p a x) - s.correct e x ∈
    pile ((P).vx x (Q).cold).room

def Bright (e : Ω) (a : (pi (M).A).L p) : Prop :=
  ∀ x, ((P).vm x ((Q).wide w t)).tag s.g.night (piL _ p a x) - s.correct e x ∈
    pile ((P).vm x (Q).cold).room

structure Prints (f : Projection h b D) : Prop where
  can (e) : ∃ a, s.Tags e a
  formula (e a) : s.Tags e a ↔ s.ready.hilT.o a = f e
  counts : Counts s.ready f s.Bright

theorem Prints.unique {f g} (h : s.Prints f) (k : s.Prints g) : f = g := by
  refine LinearMap.ext fun e => ?_
  obtain ⟨a,ha⟩ := h.can e
  exact ((h.formula _ _).mp ha).symm.trans ((k.formula _ _).mp ha)

end Screen

end OAI.NumberTheory.Langlands.BlochKato.TP.Mikado
