module

public import OAI.NumberTheory.Langlands.BZ.ParabolicRule

/-!
# Induction for any number of factors

Side check for `induce` (defined as an iterated product).
It models the single-stage normalized induction from the full parabolic,
by the evaluation universal property. As convenient convention,
encode the multi-block parabolic recursively: upper (first, rest),
with (rest) diagonal block in its own parabolic; multiply the
respective half-modulus weights. Keep a terminal 0-sized block.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

open Topology.Langlands

open Filter _root_.Topology

variable (K : Type) [NontriviallyNormedField K]

/-- Input for the evaluation model, bundling the inducing representation
and the parabolic transformation rule with the common Levi group. -/
structure InducingData (n : ℕ) where
  Levi : Type
  [group : Group Levi]
  [topology : TopologicalSpace Levi]
  rep : SmRep Levi
  rule : IndRule (MGL n K) Levi

attribute [local instance] InducingData.group InducingData.topology

/-- Trivial data in rank 0. -/
def InducingData.nil : InducingData K 0 where
  Levi := MGL 0 K
  rep := .trivial _ ℂ
  rule := .id _

variable {K} [LocalFld K]

/-- Add a block. -/
def InducingData.cons (x : Irr K) {n : ℕ} (d : InducingData K n) :
    InducingData K (x.rank + n) where
  Levi := MGL x.rank K × d.Levi
  rep := x.rep.outer d.rep
  rule := (upperRule rfl).chain ((IndRule.id _).prod d.rule)

/-- External tensor product of the list, with normalized upper induction rule. -/
def inducingData : (l : List (Irr K)) → InducingData K (totalRank l) :=
  List.rec (.nil _) (fun x _ d => .cons x d)

namespace IndRule

variable {G H M N : Type} [Group G] [Group H] [Group M] [Group N]
  [TopologicalSpace G]

theorem Cocompact.prod [TopologicalSpace H]
    {r : IndRule G M} {s : IndRule H N}
    (hr : r.Cocompact) (hs : s.Cocompact) : (r.prod s).Cocompact := by
  obtain ⟨X, hX, h⟩ := hr
  obtain ⟨Y, hY, k⟩ := hs
  refine ⟨X ×ˢ Y, hX.prod hY, ?_⟩
  rintro ⟨x, y⟩
  obtain ⟨x', hx', g, m, a, hg, rfl⟩ := h x
  obtain ⟨y', hy', q, n, b, hq, rfl⟩ := k y
  exact ⟨(x', y'), ⟨hx', hy'⟩, (g, q), (m, n), a * b, ⟨a, b, hg, hq, rfl⟩, rfl⟩

theorem Cocompact.chain_of_section [ContinuousMul G] [TopologicalSpace M]
    {r : IndRule G M} {s : IndRule M N}
    (hr : r.Cocompact) (hs : s.Cocompact) (f : M → G) (hf : Continuous f)
    (hsec : ∀ m, ∃ a, r.rel (f m) m a) :
    (r.chain s).Cocompact := by
  obtain ⟨X, hX, h⟩ := hr
  obtain ⟨Y, hY, k⟩ := hs
  refine ⟨(fun p : M × G => f p.1 * p.2) '' (Y ×ˢ X), (hY.prod hX).image (by fun_prop), ?_⟩
  intro x
  obtain ⟨x', hx', g, m, a, hg, rfl⟩ := h x
  obtain ⟨y, hy, m', n, b, hm', rfl⟩ := k m
  obtain ⟨c, hc⟩ := hsec y
  have e : r.rel (g * (f y)⁻¹) m' (a * c⁻¹) := by simpa using r.mul hg (r.inv hc)
  exact ⟨_, ⟨(y, x'), ⟨hy, hx'⟩, rfl⟩, _, n, _, ⟨_, _, _, e, hm', rfl⟩, by simp [mul_assoc]⟩

end IndRule

open MGL

theorem inducingData_cocompact (l : List (Irr K)) :
    (inducingData l).rule.Cocompact := by
  induction l with
  | nil => exact IndRule.cocompact_id _
  | cons x l ih =>
    have h : x.rank + totalRank l = totalRank (x :: l) := rfl
    exact (cocompact_upperRule h).chain_of_section ((IndRule.cocompact_id _).prod ih)
      _ (continuous_block₂ h) (fun m => ⟨_, upperRule_block h m⟩)

variable [IsUltrametricDist K]

theorem lifts_upperRule {a b n : ℕ} (h : a + b = n) : (upperRule (K := K) h).Lifts where
  -- Same as lifts_lowerRule
  lift m := ⟨_, _, upperRule_block h m⟩
  near hp := by
    have ht : Tendsto (block₂ (R := K) a b h) (𝓝 1) (𝓝 1) := by
      simpa using (continuous_block₂ (R := K) h).tendsto 1
    filter_upwards [ht.eventually hp,
      eventually_eq_one_char (deltaHalf : (MGL a K × MGL b K) →ₜ* ℂˣ)]
      with m hm hm'
    exact ⟨_, by simpa only [hm'] using upperRule_block h m, hm⟩

/-- Multi-block induction model. -/
theorem induces_induce (l : List (Irr K)) :
    ∃ eval, (inducingData l).rule.Induces (induce l) (inducingData l).rep eval := by
  induction l with
  | nil => exact ⟨_, IndRule.induces_id _⟩
  | cons x l ih =>
    have h : x.rank + totalRank l = totalRank (x :: l) := rfl
    obtain ⟨_, hE⟩ := ih
    exact ⟨_, (induces_prodAt h x.rep (induce l)).chain
      ((IndRule.induces_id _).prod hE (IndRule.cocompact_id _) (inducingData_cocompact l))
      (lifts_upperRule h)⟩

end OAI.NumberTheory.Langlands.BZ
