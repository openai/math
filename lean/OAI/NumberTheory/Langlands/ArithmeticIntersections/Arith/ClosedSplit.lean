module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleCat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.NumberTheory.Langlands.AcProjectors
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormProto
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GenForm
import OAI.NumberTheory.Langlands.RankedLimit
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Closedness of integral splittings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac RankMetric

/-- Integral projector at a bundle with prescribed generic image and kernel. -/
def Projects (R : Arith) (A : R.B) (X Y : Sb (R.gen A)) : Prop :=
  ∃ f : Mor A A, f.Idem ∧ (R.gen.map f).range = X ∧ (R.gen.map f).ker = Y

variable {R : Arith} {A : R.B} {X Y : Sb (R.gen A)}

lemma gen_idem {f : Mor A A} :
    (R.gen.map f).Idem ↔ f.Idem := by
  rw [Mor.Idem, Mor.Idem, ← AF.map_seq]
  exact ⟨fun h => R.faithful_gen h, fun h => congrArg _ h⟩

lemma Projects.isCompl : R.Projects A X Y → IsCompl X Y := by
  rintro ⟨_, h, rfl, rfl⟩
  exact (gen_idem.mpr h).isCompl

private def graph {C : Ac} [Abel C] {B : C} (X Y : Sb B) : Sb (bip B B) :=
  bip.snd.pull X ⊓ (bip.fst - bip.snd).pull Y

private lemma eq_graph {C : Ac} [Abel C] {B : C} {f : Mor B B} (h : f.Idem) :
    graph f.range f.ker = f.graph := by
  ext z
  rw [graph, Sb.mem_inf, Mor.mem_pull, Mor.mem_pull, h.mem_range, Mor.mem_ker,
    Mor.sub_apply, Mor.map_sub, sub_eq_zero, Mor.mem_graph]
  constructor
  · rintro ⟨a,b⟩
    exact b.trans a
  intro e
  rw [← e, h.apply]
  exact ⟨rfl,rfl⟩

lemma closed_projects [Coherent R] (A : R.B) :
    IsClosed {p : Sb (R.gen A) × Sb (R.gen A) | R.Projects A p.1 p.2} := by
  let B := R.asBundle A
  have crit (X Y : Sb (R.gen A)) :
      R.Projects A X Y ↔ IsCompl X Y ∧ (B.deg : EReal) ≤ (B.bip B).d (graph X Y) := by
    constructor
    · rintro ⟨f, hf, rfl, rfl⟩
      rw [eq_graph (gen_idem.mpr hf)]
      exact ⟨(gen_idem.mpr hf).isCompl, (B.integral_iff_le_d_graph B _).mp ⟨f, rfl⟩⟩
    · rintro ⟨compl, ge⟩
      obtain ⟨f, hf, rfl, rfl⟩ := Sb.exists_projector compl
      rw [eq_graph hf] at ge
      obtain ⟨g, hg⟩ := (B.integral_iff_le_d_graph B _).mpr ge
      change R.gen.map g = f at hg
      subst f
      exact ⟨g, gen_idem.mp hf, rfl, rfl⟩
  simp only [crit, isCompl_iff, disjoint_iff, codisjoint_iff]
  refine ((isClosed_eq (continuous_fst.inf continuous_snd) continuous_const).inter
    (isClosed_eq (continuous_fst.sup continuous_snd) continuous_const)).inter ?_
  have c : Continuous (fun z : Sb (R.gen A) × Sb (R.gen A) => graph z.1 z.2) :=
    (bip.snd.continuous_pull.comp continuous_fst).inf
      ((bip.fst - bip.snd).continuous_pull.comp continuous_snd)
  exact ((Coherent.usc (B.bip B)).isClosed_preimage (B.deg : EReal)).preimage c

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
