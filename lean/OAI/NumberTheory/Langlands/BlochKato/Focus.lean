module

public import OAI.NumberTheory.Langlands.BlochKato.Channel
public import OAI.NumberTheory.Langlands.ReelLive
import OAI.NumberTheory.Langlands.UDual.Schur
import OAI.NumberTheory.Langlands.LieInstance
import OAI.NumberTheory.Langlands.UOpsOps
public import OAI.Analysis.Langlands.Age.Score.Atom
import OAI.Analysis.Langlands.Age.Score.Atoms.Center
import OAI.NumberTheory.Langlands.LocalEulerFactors
import OAI.NumberTheory.Langlands.URep.Class.UnitaryBridge
import OAI.NumberTheory.Langlands.ParamRestriction

/-!
# Atom law at central cost
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Analysis.Langlands
open GlobalLanglandsGroup

section
variable {G : Type} [Group G] [TopologicalSpace G]

private lemma transfer [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    {M : Age.Score G} {X Y : URep G} (e : X.cl = Y.cl)
    {b} (h : M.AtomLaw X.ρ b) : M.AtomLaw Y.ρ b := by
  obtain ⟨i⟩ := URep.cl_eq_iff.mp e
  let L : Matrix (Fin X.dim) (Fin X.dim) ℂ →ₗ[ℝ] Matrix (Fin Y.dim) (Fin Y.dim) ℂ :=
    ((Matrix.toEuclideanLin.trans (i.toLinearEquiv.conj.trans Matrix.toEuclideanLin.symm)).toLinearMap).restrictScalars ℝ
  have u g : L (X.ρ g) = Y.ρ g :=
    Matrix.toEuclideanLin.symm_apply_eq.mpr (i.conj_apply_self g)
  intro l f hf
  simpa [u] using h (l.comp L) f (by simpa [u])

end

variable [PeriodRings] [LocalWDData]
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
    [CentralLaw K] {S : Roll K}
    {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ} {X : FRep (QpBar ℓ) (AbsGal ℚ)}

theorem focus_channel (s : S.Live) (h : X.Geometric) (w : X.HasWeight ι (-1))
    (hs : (centralParam K (.id ℚ) ι X).dual.Simple)
    {q : LieQuotient K} (V : URep q.G)
    (m : ∀ z : ZF K (.id ℚ), V.char (q.proj z.2) =
        (centralParam K (.id ℚ) ι X).dual.char z) :
    Channel ι X q.proj V.ρ (S.score q) ∧
    0 ≤ (X.ordL ι ∅ : ℝ) / V.dim ∧
    (S.score q).AtomLaw V.ρ ((X.ordL ι ∅ : ℝ) / V.dim) := by
  let L (W : URep.Class q.G) := (W.toParam.comp q.proj).asRat
  have e : L V.cl = (centralParam K (.id ℚ) ι X).dual := by
    refine Param.ext (funext fun z => Eq.trans ?_ (m z))
    change V.cl.toParam.char _ = _
    rw [URep.Class.char_toParam,URep.char_cl]
    rfl
  have i : V.cl.toParam.Simple := by
    rw [← e] at hs
    exact Param.simple_of_comp _ _ (Param.simple_of_comp _ _ (Param.simple_of_comp _ _ hs))
  let Y : UDual q.G := ⟨V.cl,V.cl.simple_toParam.mp i⟩
  have d : Y.dim = V.dim := V.dim_cl
  obtain ⟨Z,a,f⟩ := s q
  have mass T (u : T = Y ∨ T = Y.dual) :
      (Z T).real {0} = X.ordL ι ∅ := by
    rw [← (f T).center, (f T).tempered.ord_completed (by norm_num)]
    congr 1
    change (L T.dual.val).locFamily.euler.L.ord (1/2) = _
    apply CentralLaw.ord (.id ℚ) h w
    rcases u with rfl|rfl
    · left
      rw [← (centralParam K _ _ X).dual_dual,← e]
      apply Param.ext
      ext z
      rw [Param.char_dual]
      change V.cl.dual.toParam.char (q.proj (z.2 : K)) =
        V.cl.toParam.char (q.proj (z.2 : K)⁻¹)
      rw [URep.Class.toParam_dual, Param.char_dual,map_inv]
    · right; rw [Y.dual_dual]; exact e
  have link : Channel ι X q.proj V.ρ (S.score q) :=
    ⟨Y, q.proj_surjective, V.continuous_ρ, fun g => (V.unitary g).1, map_mul V.ρ,
      congrFun (URep.char_cl V), e, Z, a, mass _ (.inl rfl), mass _ (.inr rfl), f⟩
  refine ⟨link,?_⟩
  have n : 0 < (V.dim : ℝ) := by rw [← d]; exact_mod_cast Y.dim_pos
  refine ⟨div_nonneg (by rw [← mass Y (.inl rfl)]; exact MeasureTheory.measureReal_nonneg) n.le,
    transfer (X := Y.urep) Y.val.urep_cl
      (a.atomLaw Y _ ?_ ?_)⟩
  · rw [d,mass Y (.inl rfl),div_mul_cancel₀ _ n.ne']
  · rw [d,mass Y.dual (.inr rfl),div_mul_cancel₀ _ n.ne']

theorem focus (s : S.Live) (h : X.Geometric) (w : X.HasWeight ι (-1))
    (hs : (centralParam K (.id ℚ) ι X).dual.Simple)
    {q : LieQuotient K} (V : URep q.G)
    (m : ∀ z : ZF K (.id ℚ), V.char (q.proj z.2) =
        (centralParam K (.id ℚ) ι X).dual.char z) :
    0 ≤ (X.ordL ι ∅ : ℝ) / V.dim ∧
    (S.score q).AtomLaw V.ρ ((X.ordL ι ∅ : ℝ) / V.dim) := by
  exact (focus_channel s h w hs V m).2

end OAI.NumberTheory.Langlands.BlochKato
