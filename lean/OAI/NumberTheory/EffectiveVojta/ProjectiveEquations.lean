module

public import OAI.NumberTheory.EffectiveVojta.ProjectivePatches
public import OAI.NumberTheory.EffectiveVojta.HomogeneousEquations
public import OAI.NumberTheory.EffectiveVojta.HomogeneousPresentation
public import OAI.NumberTheory.EffectiveVojta.Recipe.Composition
public import OAI.NumberTheory.EffectiveVojta.AffinePatchCover
public import OAI.NumberTheory.Vojta.FixedRank.Statements
public import Mathlib.Data.List.Forall2
import OAI.NumberTheory.Vojta.Comparison.GeneralType

/-!
# Input from projective equations

Set-theoretic homogeneous equations for the embedded variety suffice.
Adding `X i - 1` gives equations for the standard affine patch at `i`.
The transition equations are computable from the patch indices. If the
contact test uses the same embedding, `chartRecipe` gives the coordinates
directly.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta

variable {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ Sp K}

variable {e : ProjectiveEmbedding π}

/-- Number of homogeneous coordinates; list of defining equations. -/
abbrev EqProjective := ℕ × List Poly

namespace EqProjective

open Primrec

@[expose] def chart (q : EqProjective) (i : ℕ) : EqPatch :=
  (q.1, Poly.X_minus_one i :: q.2)

theorem primrec_chart : Primrec₂ chart :=
  .mk (pair (fst.comp fst) (list_cons.comp (Poly.primrec_X_minus_one.comp snd) (snd.comp fst)))

@[expose] def charts (q : EqProjective) : List EqPatch :=
  (List.range q.1).map (chart q)

theorem primrec_charts : Primrec charts :=
  (list_range.comp fst).list_map primrec_chart

@[expose] def Encodes (q : EqProjective) (α : K) (e : ProjectiveEmbedding π) : Prop :=
  q.1 = e.n ∧ e.Defines (q.2.map fun p => p.val α e.n)

variable {q : EqProjective} {α : K}

theorem exists_encodes [NumberField K] (e : ProjectiveEmbedding π)
    {c : Coeff} (hα : c.Represents α) : ∃ q : EqProjective, q.Encodes α e := by
  obtain ⟨B, hB⟩ := e.exists_defines
  obtain ⟨ps, rfl⟩ := (Poly.val_surjective hα e.n).list_map B
  exact ⟨(e.n, ps), rfl, hB⟩

private lemma holds {F : Type} [Field F] [Algebra K F] (h : q.Encodes α e)
    (i : Fin e.n) (u : Fin e.n → F) :
    (q.chart i).Holds (algebraMap K F α) (List.ofFn u) ↔
    ∃ x : X.pt F, π.pt x = Sp.pt (algebraMap K F) ∧
      x.support ∈ (e.patch i).U ∧ (e.patch i).ev x = u := by
  simp only [e.patch_iff, chart, EqPatch.Holds, h.1, List.length_ofFn, true_and,
    List.forall_mem_cons, Poly.eval_X_minus_one, sub_eq_zero]
  simp only [Poly.eval_ofFn', List.getElem?_ofFn, Fin.is_lt, ↓reduceDIte, Fin.eta, Option.getD_some]
  by_cases hi : u i = 1
  · simpa [hi] using h.2.sol_iff (Sp.pt (algebraMap K F)) u ⟨i, by rw [hi]; exact one_ne_zero⟩
  · simp [hi]

theorem Encodes.chart (h : q.Encodes α e) (i : Fin e.n) :
    (q.chart i).Encodes α (e.patch i) := by
  refine ⟨h.1, ?_⟩
  intro F _ _ xs
  constructor
  · intro hx
    have hlen : xs.length = e.n := hx.1.trans h.1
    obtain ⟨u, rfl⟩ : ∃ u : Fin e.n → F, List.ofFn u = xs := by
      rw [← hlen]
      exact ⟨_, List.ofFn_get xs⟩
    obtain ⟨x, hb, hx', rfl⟩ := (holds h i u).mp hx
    exact ⟨x, hb, hx', rfl⟩
  · rintro ⟨x, hb, hx, rfl⟩
    exact (holds h i _).mpr ⟨x, hb, hx, rfl⟩

theorem Encodes.charts (h : q.Encodes α e) :
    List.Forall₂ (fun p c => c.Encodes α p) e.patches q.charts := by
  rw [List.forall₂_iff_get]
  constructor
  · simp [ProjectiveEmbedding.patches, EqProjective.charts, h.1]
  · intro i hi hi'
    have hi'' : i < e.n := by simpa [ProjectiveEmbedding.patches] using hi
    simpa [ProjectiveEmbedding.patches, EqProjective.charts] using h.chart ⟨i, hi''⟩

end EqProjective

namespace ProjectiveEmbedding

/-- Identity law on patch coordinates. -/
@[expose] def chartRecipe (n : ℕ) : Recipe :=
  Recipe.literal [] (Poly.projs n)

theorem primrec_chartRecipe : Primrec chartRecipe :=
  Recipe.primrec_literal.comp (Primrec.const _) Poly.primrec_projs

theorem presented_patch (e : ProjectiveEmbedding π) (α : K) (i : Fin e.n) :
    e.Presented α (e.patch i) (chartRecipe e.n) := by
  intro F _ x hx
  have hmem (β : F) (ys : List F) :
      ys ∈ (chartRecipe e.n).eval β ((e.patch i).coord x) ↔ ys = (e.patch i).coord x := by
    have hlen : ((e.patch i).coord x).length = e.n := List.length_ofFn
    have he := Poly.eval_projs ((e.patch i).coord x) β
    rw [hlen] at he
    rw [chartRecipe, Recipe.mem_eval_literal, he]
    simp
  exact ⟨⟨_, (hmem ..).mpr rfl⟩, fun _ hy => ⟨_, rep_patch hx, ((hmem ..).mp hy).symm⟩⟩

theorem projective (e : ProjectiveEmbedding π) : OAI.NumberTheory.Vojta.Projective π :=
  (OAI.NumberTheory.Vojta.Comparison.projective_iff π).mpr ⟨_, e.finite_index, e.j, e.closed⟩

theorem projective_iff :
    OAI.NumberTheory.Vojta.Projective π ↔ Nonempty (ProjectiveEmbedding π) := by
  constructor
  · intro hp
    obtain ⟨⟨ι, _, g, h⟩⟩ := (OAI.NumberTheory.Vojta.Comparison.projective_iff π).mp hp
    let := Fintype.ofFinite ι
    exact ⟨⟨ι, _, (Fintype.equivFin ι).symm, g, h⟩⟩
  · rintro ⟨e⟩
    exact e.projective

/-- Equations (assuming valid starting coordinates) for transition to patch j: `x j * y k = x k`. -/
@[expose] def transition (n j : ℕ) : List Poly :=
  (List.range n).map fun k => ((Poly.X j).mulX (n + k)).add (Poly.Xneg k)

open Primrec in
theorem primrec_transition : Primrec₂ transition :=
  .mk ((list_range.comp fst).list_map (.mk
    (Poly.primrec_add.comp (Poly.primrec_mulX.comp (Poly.primrec_X.comp (snd.comp fst))
      (nat_add.comp (fst.comp fst) snd)) (Poly.primrec_Xneg.comp snd))))

private lemma eval_transition {F : Type} [Field F] {n : ℕ} (j : Fin n)
    (β : F) (u v : Fin n → F) :
    (∀ p ∈ transition n j, p.eval β (List.ofFn u ++ List.ofFn v) = 0) ↔
    ∀ k, u j * v k = u k := by
  simp only [transition, List.forall_mem_map, List.mem_range, Poly.eval_add, Poly.eval_mulX,
    Poly.eval_X, Poly.eval_Xneg, ← sub_eq_add_neg, sub_eq_zero]
  rw [Fin.forall_iff]
  exact forall_congr' fun k => forall_congr' fun hk => by simp [List.getElem?_append, hk]

theorem graphEqs_transition (e : ProjectiveEmbedding π) (i j : Fin e.n) (α : K) :
    GraphEqs (e.patch i) (e.patch j) (𝟙 X) α (transition e.n j) := by
  intro F _ _ x _ hx ys hlen
  change ys.length = e.n at hlen
  obtain ⟨v, rfl⟩ : ∃ v : Fin e.n → F, List.ofFn v = ys := by
    rw [← hlen]
    exact ⟨_, List.ofFn_get ys⟩
  let u : Fin e.n → F := (e.patch i).ev x
  have hu : e.Rep x u := rep_patch hx
  refine (eval_transition j _ u v).trans ?_
  simp only [Scheme.pt.pt_id]
  constructor
  · intro h
    have hn : u j ≠ 0 := left_ne_zero_of_mul ((h i).trans (patch_ev_self hx) ▸ one_ne_zero)
    have hj := (hu.mem_patch_iff j).mpr (isUnit_iff_ne_zero.mpr hn)
    exact ⟨x, hj, rfl, congrArg List.ofFn (funext fun k => mul_left_cancel₀ hn
      ((hu.mul_patch_ev hj k).trans (h k).symm))⟩
  · rintro ⟨y, hj, rfl, he⟩
    obtain rfl := List.ofFn_injective he
    exact hu.mul_patch_ev hj

end ProjectiveEmbedding

end OAI.NumberTheory.EffectiveVojta
