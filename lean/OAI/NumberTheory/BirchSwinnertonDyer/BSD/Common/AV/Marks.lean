module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Facts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RealizationBasic


public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Function Module

namespace BSD.Common.AV

variable (A : AV ℚ) [s : A.BlochSetup]

instance : A.G.IsSplitSemiAV := A.archFacts.split

theorem smoothExact_G : GS.SmoothExact A.inclG A.projG := A.archFacts.smooth_exact

theorem realComponents_G :
    A.G.realComponents = 2 ^ A.rank * A.realComponents :=
  A.archFacts.components

theorem isMWBasis_blochP : IsMWBasis A.blochP := s.mwP
theorem isMWBasis_blochQ : IsMWBasis A.blochQ := s.mwQ

theorem blochMult_pos : 0 < A.blochMult := s.good.pos
theorem even_blochMult : Even A.blochMult := s.good.even

theorem exists_bounded_lift (x : A.pts ℚ) :
    ∃ y ∈ A.G.allBounded, A.projG.onPts ℚ y = x :=
  s.good.global_lift x

theorem exists_mem_boundedOver_projG (p : Nat.Primes) (x : A.pts ℚ_[p]) :
    ∃ y ∈ A.G.boundedOver ℚ_[p], A.projG.onPts ℚ_[p] y = x :=
  s.good.local_lift p x

theorem surjective_bounded_projG (p : Nat.Primes) :
    Surjective (A.projG.boundedOver ℚ_[p]) := by
  intro x
  obtain ⟨y, hy, he⟩ := A.exists_mem_boundedOver_projG p x.val
  exact ⟨⟨y, hy⟩, Subtype.ext he⟩

theorem liftP_mem_allBounded (i : Fin A.rank) :
    A.liftP i ∈ A.G.allBounded :=
  s.lift_mem i

theorem projG_liftP (i : Fin A.rank) : A.projG.onPts ℚ (A.liftP i) = A.blochP i :=
  s.proj_lift i

/-- Chosen Néron basis. -/
@[expose] def basisAb : Basis (Fin A.dim) ℚ A.Lie :=
  s.frame.neron

theorem isNeronBasis_basisAb : A.IsNeronBasis A.basisAb :=
  s.frame.isNeron

/-- Chosen basis of Lie(G). -/
@[expose] def basisG : Basis A.MarkIdx ℚ A.G.Lie :=
  s.frame.lie

theorem projG_basisG_inl (i : Fin A.dim) :
    A.projG.lie (A.basisG (.inl i)) = A.basisAb i :=
  s.frame.proj_lie_inl i

theorem basisG_inr (i : Fin A.rank) :
    A.basisG (.inr i) = (A.torG i).lie ((GS.Gm.dlog ℚ).symm 1) :=
  s.frame.lie_inr i

theorem torG_projG (i : Fin A.rank) : A.torG i ≫ A.projG = 0 := by
  rw [torG, Category.assoc, A.smoothExact_G.comp]
  simp

theorem projG_basisG_inr (i : Fin A.rank) :
    A.projG.lie (A.basisG (.inr i)) = 0 := by
  rw [basisG_inr, ← LinearMap.comp_apply, ← GS.comp_lie, torG_projG, GS.zero_lie]; rfl

section
variable (R : Type) [CommRing R] [Algebra ℚ R]

abbrev basisGOver : Basis A.MarkIdx R (A.G.LieOver R) :=
  A.G.lieBasisOver R A.basisG

abbrev basisAbOver : Basis (Fin A.dim) R (A.LieOver R) :=
  A.lieBasisOver R A.basisAb

theorem projG_basisGOver_inl (i : Fin A.dim) :
    A.projG.lieOver R (A.basisGOver R (.inl i)) = A.basisAbOver R i := by
  rw [GS.lieBasisOver_apply, A.projG.lieOver_lieExtend, A.projG_basisG_inl, GS.lieBasisOver_apply]

theorem projG_basisGOver_inr (i : Fin A.rank) :
    A.projG.lieOver R (A.basisGOver R (.inr i)) = 0 := by
  rw [GS.lieBasisOver_apply, A.projG.lieOver_lieExtend, A.projG_basisG_inr, map_zero]

theorem basisGOver_inr (i : Fin A.rank) :
    A.basisGOver R (.inr i) = (A.torG i).lieOver R ((GS.Gm.dlog R).symm 1) := by
  rw [GS.lieBasisOver_apply, basisG_inr, ← (A.torG i).lieOver_lieExtend]
  congr 1
  apply (GS.Gm.dlog R).injective
  rw [GS.Gm.dlog_lieExtend, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply, map_one]

theorem repr_projG_lieOver (x : A.G.LieOver R) (i : Fin A.dim) :
    (A.basisAbOver R).repr (A.projG.lieOver R x) i = (A.basisGOver R).repr x (.inl i) := by
  have : ((A.basisAbOver R).coord i).comp (A.projG.lieOver R) =
      (A.basisGOver R).coord (.inl i) := by
    apply (A.basisGOver R).ext
    rintro (j | j) <;>
      simp [projG_basisGOver_inl, projG_basisGOver_inr, Finsupp.single_apply]
  exact LinearMap.congr_fun this x

end

/-- `Λ⁺_G ≃ Λ⁺_A`. -/
def projRealG : A.G.realLattice ≃ₗ[ℤ] A.realLattice :=
  LinearEquiv.ofBijective
    (((A.projG.lieOver ℝ).restrictScalars ℤ).restrict
      (p := A.G.realLattice) (q := A.realLattice)
      (fun _ h => A.archFacts.periods.mapsTo h))
    A.archFacts.periods.bijective

theorem projRealG_val (x : A.G.realLattice) :
    (A.projRealG x : A.LieOver ℝ) = A.projG.lieOver ℝ x := by rfl

/-- Basis of the real lattice. -/
@[expose] def realBasisG : Basis (Fin A.dim) ℤ A.G.realLattice :=
  s.frame.real

/-- Its projection. -/
def realBasisAb : Basis (Fin A.dim) ℤ A.realLattice :=
  A.realBasisG.map A.projRealG

theorem projG_realBasisG (i : Fin A.dim) :
    A.projG.lieOver ℝ (A.realBasisG i) = A.realBasisAb i := by
  rw [← A.projRealG_val]
  simp only [realBasisAb, Basis.map_apply]

/-- Chosen real logarithms. -/
@[expose] def logP : Fin A.rank → A.G.LieOver ℝ :=
  s.frame.logP

theorem exp_logP (i : Fin A.rank) :
    A.G.expOver ℝ (A.logP i) = A.G.extend ℚ ℝ (2 • A.liftP i) :=
  s.frame.exp_logP i

/-- The real periods / log columns. -/
@[expose] def markLog : A.MarkIdx → A.G.LieOver ℝ :=
  Sum.elim (fun i => A.realBasisG i) A.logP

theorem markLog_inl (i : Fin A.dim) : A.markLog (.inl i) = A.realBasisG i := rfl

theorem markLog_inr (i : Fin A.rank) : A.markLog (.inr i) = A.logP i := rfl

@[expose]
def mark (i : A.MarkIdx) : OneMotive A.G .one where
  point _ := Sum.elim (fun _ => 0) (fun j => 2 • A.liftP j) i
  log _ := A.G.lieExtendOver ℝ ℂ (A.markLog i)
  exp_log _ := by
    rw [A.archFacts.comp_exp]
    cases i with
    | inl i =>
      rw [markLog_inl, (A.G.mem_realLattice _).mp (A.realBasisG i).property, map_zero]
      exact (map_zero _).symm
    | inr i => rw [markLog_inr, exp_logP, GS.extend_extend]; rfl

theorem mark_log (i : A.MarkIdx) (j : Shape.one) :
    (A.mark i).log j = A.G.lieExtendOver ℝ ℂ (A.markLog i) := rfl

theorem mark_point_inl (i : Fin A.dim) (j : Shape.one) :
    (A.mark (.inl i)).point j = 0 := rfl

theorem mark_point_inr (i : Fin A.rank) (j : Shape.one) :
    (A.mark (.inr i)).point j = 2 • A.liftP i := rfl

theorem mark_point_mem (i : A.MarkIdx) (j : Shape.one) :
    (A.mark i).point j ∈ A.G.allBounded := by
  cases i with
  | inl i => exact zero_mem _
  | inr i => exact nsmul_mem (A.liftP_mem_allBounded i) 2

theorem mark_bounded (p : Nat.Primes) (i : A.MarkIdx) (j : Shape.one) :
    (A.mark i).point j ∈ A.G.boundedAt p :=
  A.G.allBounded_le p (A.mark_point_mem i j)

/-- The real period matrix. -/
@[expose] def perG : Matrix A.MarkIdx A.MarkIdx ℝ :=
  Matrix.of fun i j => (A.basisGOver ℝ).repr (A.markLog j) i

theorem perG_apply (i j : A.MarkIdx) :
    A.perG i j = (A.basisGOver ℝ).repr (A.markLog j) i := rfl

theorem repr_mark_log (i j : A.MarkIdx) (k : Shape.one) :
    (A.basisGOver ℂ).repr ((A.mark j).log k) i = A.perG i j := by
  rw [mark_log, GS.lieBasisOver_repr_lieExtendOver]
  rfl

theorem perG_inl (i j : Fin A.dim) :
    A.perG (.inl i) (.inl j) = (A.basisAbOver ℝ).repr (A.realBasisAb j) i := by
  rw [perG_apply, markLog_inl, ← repr_projG_lieOver, projG_realBasisG]

end BSD.Common.AV

end OAI.NumberTheory.BirchSwinnertonDyer
