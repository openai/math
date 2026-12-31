module

public import OAI.ArithmeticGeometry.Langlands.Sen.CC.Eigen

/-!
# A de Rham eigenframe
-/

@[expose] public noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Sen.CC

open NumberTheory.Langlands

open FF Matrix Module Filter Topology

variable [PeriodRings] [PeriodRingModel] {p : ℕ} [Fact p.Prime] {d : Type}
  [Fintype d] [DecidableEq d]

local notation "χ" => cycloQ ℚ_[p] p

/-- A period frame over BdR⁺ with integral weights. -/
structure Eigenframe (ρ : Gp p →* Matrix d d ℚ_[p]) where
  A : Matrix d d (BdRPlus p)
  unit : IsUnit A
  k : d → ℤ
  transforms : ∀ᶠ g : Gp p in 𝓝 1, ∀ i,
    (ρ g).map (algebraMap _ (BdRPlus p)) *ᵥ (g • A.col i) = χ g ^ k i • A.col i

namespace Trunc

def residue : Trunc p 1 →ₐ[ℚ_[p]] Cp p :=
  lift (BdRPlus.theta p) (by simp)

lemma residue_proj (x : BdRPlus p) : residue (proj p 1 x) = BdRPlus.theta p x :=
  lift_proj ..

end Trunc

namespace Dynamics

omit [PeriodRings] [PeriodRingModel] [DecidableEq d] in
private lemma select {F : Type} [Field F] {s : Set (d → F)} (hs : Submodule.span F s = ⊤) :
    ∃ b : Basis d F (d → F), ∀ i, b i ∈ s := by
  classical
  obtain ⟨t, ht, he, hi⟩ := exists_linearIndependent F s
  let b := Basis.mk hi (by rw [Subtype.range_val, he, hs])
  refine ⟨b.reindex (b.indexEquiv (Pi.basisFun F d)), fun i ↦ ?_⟩
  rw [Basis.reindex_apply]
  suffices ∀ j, b j ∈ s from this _
  intro j
  simpa [b] using ht j.property

variable (D : Dynamics p d)

lemma eig_basis (hD : D.Semisimple) :
    ∃ b : Basis d (Cp p) (d → Cp p), ∀ i,
      ∃ k x, x ∈ D.eig 1 k ∧ Trunc.residue ∘ (Jet.val _ 1 ∘ x) = b i := by
  let f : Jet D.K 1 →+* Cp p :=
    Trunc.residue.toRingHom.comp (Jet.val _ 1).toRingHom
  let s : Set (d → Cp p) := {x | ∃ k y, y ∈ D.eig 1 k ∧ f ∘ y = x}
  apply select (s := s)
  let S := Submodule.span (Cp p) s
  let U : Submodule D.K (d → Jet D.K 1) := {
    carrier := {x | f ∘ x ∈ S}
    zero_mem' := by
      change f ∘ (0 : d → Jet D.K 1) ∈ S
      simp only [Function.comp_def, Pi.zero_apply, map_zero]
      exact S.zero_mem
    add_mem' := by
      intro x y hx hy
      change f ∘ (x+y) ∈ S
      rw [show f ∘ (x+y) = f ∘ x + f ∘ y from funext fun _ ↦ map_add f ..]
      exact S.add_mem hx hy
    smul_mem' := by
      intro c x hx
      have e : f ∘ (c • x) = f (algebraMap _ _ c) • (f ∘ x) := by
        funext i
        change f (c • x i) = _
        rw [Algebra.smul_def, map_mul]; rfl
      change f ∘ (c • x) ∈ S
      exact e.symm ▸ S.smul_mem (f (algebraMap _ _ c)) hx }
  have hu : ⊤ ≤ U := by
    rw [← hD 1]
    exact iSup_le fun k x hx ↦ Submodule.subset_span (s := s) ⟨k, x, hx, rfl⟩
  apply top_unique
  rw [← (Pi.basisFun (Cp p) d).span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  have e : Pi.basisFun (Cp p) d i = f ∘ (Pi.single i 1 : d → Jet D.K 1) := by
    funext j
    by_cases h : j = i <;> simp [h]
  rw [e]
  exact hu (Submodule.mem_top (x := Pi.single i 1))

end Dynamics

namespace Model

variable [Theory] [Theta] [TLaws] [Estimates] [PeriodRealization]
  {b : Band p} {v : Rep p d} (m : Model b v)

omit [TLaws] [Estimates] in
lemma period_gauge (g : Gp p) (y : d → BdRPlus p) :
    (v.ρ g).map (algebraMap _ (BdRPlus p)) *ᵥ (g • (b.period.mapMatrix m.x *ᵥ y)) =
    b.period.mapMatrix m.x *ᵥ (b.period.mapMatrix (m.c.mat g) *ᵥ (g • y)) := by
  rw [smul_mulVec', mulVec_mulVec, mulVec_mulVec, ← map_mul, c, Cocy.mul_gauge,
    Cocy.act_apply, map_mul]
  have e : g • (b.period.mapMatrix m.x) = b.period.mapMatrix (g • m.x.val) :=
    Matrix.ext fun _ _ ↦ b.smul_period _ _
  have e' : b.period.mapMatrix ((v.cyc b.I).mat g) =
      (v.ρ g).map (algebraMap _ (BdRPlus p)) :=
    Matrix.ext fun _ _ ↦ b.period.commutes _
  rw [e, e']

lemma eigenframe (hD : m.dynamics.Semisimple) :
    ∃ F : Eigenframe v.ρ, m.dynamics.Nonneg → ∀ i, 0 ≤ F.k i := by
  obtain ⟨B, hB⟩ := m.dynamics.eig_basis hD
  choose k x hx hx' using hB
  choose y hy hy' using fun i ↦ m.lift_eig hD (hx i)
  let Y := Matrix.of fun j i ↦ y i j
  have unit : IsUnit Y := by
    let f := BdRPlus.theta p
    have e : (f.mapMatrix Y).col = B := by
      funext i
      rw [← hx' i, ← hy']
      exact funext fun _ ↦ (Trunc.residue_proj ..).symm
    have hu : IsUnit (f.mapMatrix Y) := by
      rw [← linearIndependent_cols_iff_isUnit, e]
      exact B.linearIndependent
    rw [isUnit_iff_isUnit_det, (BdRPlus.dvr p).isUnit_iff, f.map_det]
    exact ((isUnit_iff_isUnit_det _).mp hu).ne_zero
  have tr : ∀ᶠ g : Gp p in 𝓝 1, ∀ i,
      (v.ρ g).map (algebraMap _ (BdRPlus p)) *ᵥ
        (g • ((b.period.mapMatrix m.x * Y).col i)) =
      χ g ^ k i • ((b.period.mapMatrix m.x * Y).col i) := by
    refine eventually_all.mpr fun i ↦ ?_
    filter_upwards [hy i] with g hg
    change _ *ᵥ (g • (b.period.mapMatrix m.x *ᵥ y i)) = _
    rw [period_gauge, hg, mulVec_smul]
    rfl
  refine ⟨⟨_, (m.x.isUnit.map _).mul unit, k, tr⟩, fun h i ↦ ?_⟩
  change 0 ≤ k i
  by_contra! neg
  have hxi : x i = 0 :=
    Submodule.mem_bot _ |>.mp ((h (k i) neg).le (hx i))
  apply B.ne_zero i
  rw [← hx' i, hxi]
  funext j; simp

end Model
end OAI.ArithmeticGeometry.Langlands.Sen.CC
