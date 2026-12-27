module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Graph
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary.Forecast
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.RankCompare
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Jet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Raw.Realize
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Over
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.FiniteRank

/-!
# Reading the Hodge equations on beads

On a simple bead we use graph i to evaluate complex columns and rows.
See Graph for its properness, joint tameness and origin without invoking
alpha. The assertions will later be translated using the alpha-compatible
complex action (cCol, cRow), then packed.

Here: rank comparison identifies synthetic F with the canonical
filtration. We also get uniqueness of the candidate.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Bead

open _root_.CategoryTheory CategoryTheory Log
open scoped _root_.Matrix

variable {C : Context} (B : Bead C) (V : Primary)

/-- Complex column using graph i. -/
@[expose] def graphCol (x : V.obj.ι → ℂ) :
    B.S.real ⟶ (B.D V).real :=
  ∑ i, B.graph (x i) ≫ B.psiInv V i

/-- Complex row using graph i. -/
@[expose] def graphRow (r : V.obj.ι → ℂ) :
    (B.D V).real ⟶ B.S.real :=
  ∑ i, B.psi V i ≫ B.graph (r i)

@[reassoc] lemma graphCol_psi (x : V.obj.ι → ℂ) (i) :
    B.graphCol V x ≫ B.psi V i = B.graph (x i) :=
  B.through_psi V (fun i => B.graph (x i)) i

private def graphAdd : ℂ →+ (B.S.real ⟶ B.S.real) := AddMonoidHom.mk' _ B.graph_add

lemma graph_zero : B.graph 0 = 0 := map_zero B.graphAdd

lemma graph_sum {ι : Type*} (s : Finset ι) (v : ι → ℂ) :
    B.graph (∑ i ∈ s, v i) = ∑ i ∈ s, B.graph (v i) :=
  map_sum B.graphAdd _ _

lemma graphCol_graphRow (x r : V.obj.ι → ℂ) :
    B.graphCol V x ≫ B.graphRow V r = B.graph (r ⬝ᵥ x) := by
  rw [dotProduct_comm]
  simp only [graphRow, Preadditive.comp_sum, graphCol_psi_assoc, graph_mul, dotProduct, graph_sum]

/-- Row bound: after evaluating in the supported real operators, all
equations of this subspace hold on F of our synthetic flag. -/
@[expose] def GraphBound (F : Submodule ℂ (V.obj.ι → ℂ)) : Prop :=
  ∀ (r : V.obj.ι → ℂ), (∀ y ∈ F, r ⬝ᵥ y = 0) →
    (B.incF V).real ≫ B.graphRow V r = 0

/-- x lands in F of the synthetic flag. -/
@[expose] def GraphBlue (x : V.obj.ι → ℂ) : Prop :=
  B.graphCol V x ≫ (B.projJ V).real = 0

variable {B V} {F : Submodule ℂ (V.obj.ι → ℂ)}

lemma GraphBound.through (h : B.GraphBound V F)
    {r : V.obj.ι → ℂ} (hr : ∀ y ∈ F, r ⬝ᵥ y = 0) :
    (B.projJ V).real ≫ (B.incJ V).real ≫ B.graphRow V r = B.graphRow V r := by
  have e : (B.projF V).real ≫ (B.incF V).real + (B.projJ V).real ≫ (B.incJ V).real = 𝟙 _ :=
    ((B.bipro V).map (Raw.baseChange C.R.W.aAQ ⋙ Raw.baseChange C.R.W.archAQ)).sum
  have t := congrArg (· ≫ B.graphRow V r) e
  rwa [Preadditive.add_comp, Category.assoc, Category.assoc, h r hr, Limits.comp_zero,
    zero_add, Category.id_comp] at t

lemma GraphBound.read (h : B.GraphBound V F)
    {r : V.obj.ι → ℂ} (hr : ∀ y ∈ F, r ⬝ᵥ y = 0) (x : V.obj.ι → ℂ) :
    (B.graphCol V x ≫ (B.projJ V).real) ≫ ((B.incJ V).real ≫ B.graphRow V r) =
      B.graph (r ⬝ᵥ x) := by
  rw [Category.assoc, h.through hr, graphCol_graphRow]

section Chart

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {q : Matrix ι V.obj.ι ℂ} {u : Matrix V.obj.ι ι ℂ}

omit [Fintype ι] in
lemma GraphBound.diagonal (h : B.GraphBound V F)
    (c : V.ArchChart F q u) (i j : ι) :
    (B.graphCol V (u.col i) ≫ (B.projJ V).real) ≫ ((B.incJ V).real ≫ B.graphRow V (q j))
      = if i = j then 𝟙 _ else 0 := by
  rw [h.read (fun _ => c.annihilates j), c.dot]
  by_cases e : i = j
  · rw [ite_eq_left e.symm, ite_eq_left e, graph_one]
  rw [ite_eq_right (Ne.symm e), ite_eq_right e, graph_zero]

/-- Lie coordinates in either direction are inverse (diagonal and total).
Here we use rank comparison with a finite tower. -/
lemma GraphBound.total (h : B.GraphBound V F) (d : V.RankMatch F)
    (c : V.ArchChart F q u) :
    ∑ i, ((B.incJ V).real ≫ B.graphRow V (q i)) ≫ (B.graphCol V (u.col i) ≫ (B.projJ V).real)
      = 𝟙 _ := by
  let p : Nat.Primes := default
  obtain ⟨b⟩ := c.finite_basis d p
  exact C.R.real_complete B.S (B.J V)
    (fun i => B.graphCol V (u.col i) ≫ (B.projJ V).real)
    (fun i => (B.incJ V).real ≫ B.graphRow V (q i))
    (h.diagonal c) p (fun i => (B.jetJ V p).col (b i)) _ ((B.jetJ V p).total b)

end Chart

lemma GraphBound.blue (h : B.GraphBound V F) (d : V.RankMatch F) {x} (hx : x ∈ F) :
    B.GraphBlue V x := by
  obtain ⟨_, _, _, c⟩ := V.exists_archChart F
  unfold GraphBlue
  rw [← Category.comp_id (B.graphCol V x ≫ _), ← h.total d c, Preadditive.comp_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [← Category.assoc, h.read (fun _ => c.annihilates i), c.annihilates i hx, graph_zero, Limits.zero_comp]

lemma GraphBound.mem_of_blue (h : B.GraphBound V F)
    (hne : 𝟙 B.S.real ≠ 0) {x} (hx : B.GraphBlue V x) : x ∈ F := by
  obtain ⟨_, q, _, c⟩ := V.exists_archChart F
  refine (c.mem x).mpr (funext fun i => ?_)
  have e : B.graph ((q *ᵥ x) i) = 0 := by
    change B.graph (q i ⬝ᵥ x) = _
    rw [← h.read (fun _ => c.annihilates i), hx, Limits.zero_comp]
  change _ = 0
  by_contra hz
  exact hne (by rw [← graph_one, ← mul_inv_cancel₀ hz, ← graph_mul, e, Limits.zero_comp])

lemma real_unit_active (C : Context) :
    𝟙 (Raw.unit C.R.A).real ≠ 0 := by
  intro h
  have hu := congrArg (fun f : (Raw.unit C.R.A).real ⟶ _ => f.matrix () ()) h
  change C.R.W.archAQ (C.R.W.aAQ 1) = 0 at hu
  rw [map_one, map_one] at hu
  have hz := (Limits.IsZero.iff_id_eq_zero C.R.W.arch).mpr hu
  exact one_ne_zero (C.R.W_dim.symm.trans (P3.Vol.Ban.dim_of_isZero hz))

/-- The lower bound for the scalar capacity has already fed into
packing; we can just use the unit decomposition. -/
lemma exists_active (C : Context) :
    ∃ B : Bead C, 𝟙 B.S.real ≠ 0 := by
  obtain ⟨P⟩ := (inferInstance : Nonempty (Pool C))
  by_contra! h
  exact real_unit_active C ((Pack.Patch.Has.id P.patchS.real).eq_of_eq
    ((Pool.armedReal C).sep P) .zero fun n => h (P.trial n))

variable {W : Primary} {f : Matrix W.obj.ι V.obj.ι ℤ}
  (hf : V.obj.IsKEquivariant W.obj f)

lemma graphCol_dmap (x : V.obj.ι → ℂ) :
    B.graphCol V x ≫ (B.dmap V W hf.geo).real =
      B.graphCol W (f.castInt ℂ *ᵥ x) := by
  refine B.psi_ext W fun i => ?_
  rw [graphCol_psi, Category.assoc, dmap_psi_gauss]
  · simp only [Preadditive.comp_sum, Preadditive.comp_zsmul, graphCol_psi]
    rw [Matrix.mulVec, dotProduct, graph_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change f i j • B.graph (x j) = B.graph ((f i j : ℂ) * x j)
    rw [← zsmul_eq_mul]
    exact (map_zsmul B.graphAdd _ _).symm
  · exact fun γ => hf.geo_conj_mem γ.property

include hf in
lemma GraphBlue.map {x} (h : B.GraphBlue V x) : B.GraphBlue W (f.castInt ℂ *ᵥ x) := by
  let T := Raw.baseChange C.R.W.aAQ ⋙ Raw.baseChange C.R.W.archAQ
  have e : (B.projJ V).real ≫ (B.jmap V W hf.geo).real =
      (B.dmap V W hf.geo).real ≫ (B.projJ W).real := by
    have := congrArg T.map (B.proj_jmap V W hf.geo)
    rwa [T.map_comp, T.map_comp] at this
  unfold GraphBlue
  rw [← graphCol_dmap hf, Category.assoc, ← e, ← Category.assoc, h, Limits.zero_comp]

end BSD.P4.Bead

namespace BSD.P4

open _root_.CategoryTheory CategoryTheory

variable (C : Context)

lemma Bead.bound_of_customs (B : Bead C) (V : Primary)
    {F : Submodule ℂ (V.obj.ι → ℂ)} (h : V.obj.Customs F) : B.GraphBound V F :=
  fun _ hr => (B.rowY_iff ..).mp (B.rowY_zero _ h hr)

/-! ## The canonical filtration

The bead identities already force uniqueness. If F is a candidate,
any other U with customs must contain F! Read columns from F against
rows from U at any bead where the scalar is not zero.

Here we work in any given context, not needing an existence theorem
for one. -/

namespace Primary

variable (V : Primary)

include C

lemma Candidate.eq_in {F} (h : V.Candidate F) : F = V.obj.archFil := by
  refine le_antisymm (le_sInf ?_) h.customs.archFil_le
  obtain ⟨B,hB⟩ := Bead.exists_active C
  intro U hu x hx
  have t := (B.bound_of_customs C V h.customs).blue h.rank hx
  exact (B.bound_of_customs C V hu).mem_of_blue hB t

theorem forecast_in : V.Candidate V.obj.archFil := by
  obtain ⟨F,h⟩ := V.exists_candidate
  rw [← h.eq_in C V]
  exact h

end Primary

namespace Bead

variable {C} (B : Bead C) (V : Primary)

lemma graphBound : B.GraphBound V V.obj.archFil :=
  B.bound_of_customs C V (V.forecast_in C).customs

lemma graphBlue {x} (h : x ∈ V.obj.archFil) : B.GraphBlue V x :=
  (B.graphBound V).blue (V.forecast_in C).rank h

end Bead

open scoped _root_.Matrix

include C in
lemma Primary.map_archFil_in (V W : Primary)
    {f} (hf : V.obj.IsKEquivariant W.obj f)
    {x} (hx : x ∈ V.obj.archFil) : f.castInt ℂ *ᵥ x ∈ W.obj.archFil := by
  obtain ⟨B,hB⟩ := Bead.exists_active C
  exact (B.graphBound W).mem_of_blue hB ((B.graphBlue V hx).map hf)

include C in
lemma Primary.motive_in {G : Common.GS ℚ} [G.IsSplitSemiAV] {a} (M : Common.OneMotive G a) :
    M.primary.obj.archFil = LinearMap.ker M.per :=
  ((motive_candidate M).eq_in C _).symm

end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
