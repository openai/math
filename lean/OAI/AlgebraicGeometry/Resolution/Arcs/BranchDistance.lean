module

public import OAI.Analysis.Nonarchimedean.BerkovichSpectrum.Idempotents
public import OAI.Analysis.Nonarchimedean.MvTate.Map
public import OAI.Analysis.Nonarchimedean.Tensor.Pushout
public import OAI.LinearAlgebra.Unitriangular.Norm
public import OAI.RingTheory.CompletedClosure
import OAI.Analysis.Nonarchimedean.Amalgamation
import OAI.Analysis.Nonarchimedean.Tensor.Idempotent

/-!
# Distance between branches of a finite separable extension

Let `D / C` be a finite separable extension of a complete nonarchimedean
field. A contractive embedding of `C` into an algebraically closed valued
field has finitely many extensions to `D`. These lifts are the branches.
We measure the distance between unitriangular frames by the norm of
their ratio, which is always at least one.

* `SeparatedBranches.exists_lift` descends a minimizing branch to a complete
  field when its distance from a given frame is less than the separation
  between distinct branches.
* `exists_continuous_minRatioNorm` shows that the minimum at Gauss points
  varies continuously over the Berkovich spectrum of the coefficient ring.
* `exists_separable_tests` treats the spectrum of a completed tensor product
  in positive characteristic. Agreement on finitely many separable elements
  puts a pair of embeddings in a given clopen neighborhood of the diagonal.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.Resolution.Arcs.BranchDistance

open OAI.RingTheory OAI.LinearAlgebra OAI.Analysis.Nonarchimedean
open scoped NNReal Topology

universe u

variable {n : ℕ}

@[expose] public section

/-! ## Lifts and separation -/

section Lifts

variable {C D M N : Type u} [NormedField C] [NormedField D] [NormedAlgebra C D]
  [NormedField M] [NormedField N]

/-- Frame functoriality for contractive ring homomorphisms. -/
abbrev mapFrame {R S : Type u} [NormedCommRing R] [NormedCommRing S]
    (f : R →+*₁ S) : Unitriangular n R →* Unitriangular n S :=
  Unitriangular.map f.toRingHom

theorem mapFrame_comp {R S T : Type u} [NormedCommRing R] [NormedCommRing S] [NormedCommRing T]
    (f : S →+*₁ T) (j : R →+*₁ S) (z : Unitriangular n R) :
    mapFrame (f.comp j) z = mapFrame f (mapFrame j z) := rfl

theorem norm_mapFrame_div (f : M →+*₁ N) (x y : Unitriangular n M) :
    ‖mapFrame f x / mapFrame f y‖ = ‖x / y‖ := by
  rw [← map_div]
  exact Unitriangular.norm_map f f.isometry _

/-- Amalgamation into an algebraically closed complete field. -/
theorem amalgamate [IsUltrametricDist M] [IsUltrametricDist N] (i : C →+*₁ M) (j : C →+*₁ N) :
    ∃ (P : Type u) (_ : NormedField P) (_ : IsUltrametricDist P) (_ : CompleteSpace P)
      (_ : IsAlgClosed P) (s : M →+*₁ P) (t : N →+*₁ P), s.comp i = t.comp j := by
  let := i.toNormedAlgebra
  let := j.toNormedAlgebra
  obtain ⟨F, _, _, _, _, _, _, _, _⟩ := exists_common_extension C M N
  obtain ⟨P, _, _, _, _, _, -⟩ := CompletedClosure.exists_dense_isAlgClosed F
  let f := ContractiveHom.algebraMap F P
  refine ⟨P, inferInstance, inferInstance, inferInstance, inferInstance,
    f.comp (.algebraMap M F), f.comp (.algebraMap N F),
    ContractiveHom.ext fun x => congrArg f ?_⟩
  exact (IsScalarTower.algebraMap_apply C M F x).symm.trans
    (IsScalarTower.algebraMap_apply C N F x)

open IntermediateField in
/-- A separable element whose value in an algebraically closed field is independent
of choice of embedding is in the base field. -/
private theorem mem_range [Algebra.IsAlgebraic C D] [Algebra C M] [IsAlgClosed M]
    {x : D} (hx : IsSeparable C x) (h : ∀ σ τ : D →ₐ[C] M, σ x = τ x) :
    x ∈ Set.range (algebraMap C D) := by
  have : Subsingleton (C⟮x⟯ →ₐ[C] M) := by
    refine ⟨fun σ τ => ?_⟩
    obtain ⟨σ, rfl⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (E := D) σ
    obtain ⟨τ, rfl⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (E := D) τ
    apply adjoin_algHom_ext
    rintro _ (rfl : _ = x)
    exact h σ τ
  have : Nonempty (C⟮x⟯ →ₐ[C] M) := ⟨IsAlgClosed.lift⟩
  apply mem_bot.mp
  rw [← adjoin_simple_eq_bot_iff, ← IntermediateField.finrank_eq_one_iff,
    adjoin.finrank hx.isIntegral,
    ← card_algHom_adjoin_integral C (K := M) hx.isIntegral hx (IsAlgClosed.splits _)]
  exact Nat.card_unique

variable (D) in
/-- A contractive field embedding `D → M` restricting to the given embedding
`β : C → M`. These lifts are the branches of `D / C` over `β`. -/
@[ext]
structure Lift (β : C →+*₁ M) where
  hom : D →+*₁ M
  commutes : ∀ c, hom (algebraMap C D c) = β c

namespace Lift

variable {β : C →+*₁ M}

instance [FiniteDimensional C D] : Finite (Lift D β) := by
  let := β.toNormedAlgebra
  let f (l : Lift D β) : D →ₐ[C] M := ⟨l.hom.toRingHom, l.commutes⟩
  refine Finite.of_injective f (fun _ _ h => Lift.ext (ContractiveHom.ext ?_))
  exact DFunLike.congr_fun (F := D →ₐ[C] M) h

instance [IsUltrametricDist C] [CompleteSpace C] [Algebra.IsAlgebraic C D]
    [IsAlgClosed M] : Nonempty (Lift D β) := by
  let := β.toNormedAlgebra
  let f : D →ₐ[C] M := IsAlgClosed.lift
  exact ⟨.mk (.ofIsometry f.toRingHom (CompletedClosure.isometry f)) f.commutes⟩

/-- If all lifts agree at x, x is in the base field. -/
theorem mem_range_of_agree [IsUltrametricDist C] [CompleteSpace C]
    [Algebra.IsSeparable C D] [IsAlgClosed M] {x : D}
    (h : ∀ l l' : Lift D β, l.hom x = l'.hom x) :
    x ∈ Set.range (algebraMap C D) := by
  let := β.toNormedAlgebra
  let l (f : D →ₐ[C] M) : Lift D β :=
    .mk (.ofIsometry f.toRingHom (CompletedClosure.isometry f)) f.commutes
  exact mem_range (Algebra.IsSeparable.isSeparable C x) (fun f f' => h (l f) (l f'))

/-- Postcompose a lift with a contractive embedding of the target. -/
def postcomp (f : M →+*₁ N) (l : Lift D β) : Lift D (f.comp β) :=
  ⟨f.comp l.hom, fun c => congrArg f (l.commutes c)⟩

private theorem mem_range_postcomp {f : M →+*₁ N} (l : Lift D (f.comp β))
    (h : ∀ x, l.hom x ∈ Set.range f) : l ∈ Set.range (postcomp f) := by
  choose g hg using h
  let H : D →+*₁ M := {
    toFun := g
    map_one' := f.injective (by rw [hg, map_one, map_one])
    map_zero' := f.injective (by rw [hg, map_zero, map_zero])
    map_mul' _ _ := f.injective (by rw [map_mul, hg, hg, hg, map_mul])
    map_add' _ _ := f.injective (by rw [map_add, hg, hg, hg, map_add])
    norm_le' x := by
      change ‖g x‖ ≤ _
      rw [← f.norm_map, hg, l.hom.norm_map] }
  exact ⟨⟨H, fun c => f.injective ((hg _).trans (l.commutes c))⟩, Lift.ext (ContractiveHom.ext hg)⟩

private theorem sep [Algebra.IsSeparable C D] [NormedAlgebra M N]
    (l : Lift D ((ContractiveHom.algebraMap M N).comp β)) (x : D) : IsSeparable M (l.hom x) := by
  let := β.toNormedAlgebra
  let := ((ContractiveHom.algebraMap M N).comp β).toNormedAlgebra
  have : IsScalarTower C M N := IsScalarTower.of_algebraMap_eq' rfl
  let f : D →ₐ[C] N := ⟨l.hom.toRingHom, l.commutes⟩
  exact ((Algebra.IsSeparable.isSeparable C x).map f f.injective).tower_top M

open IntermediateField in
/-- A lift out of a separable extension into a larger field already takes
values in the original target if the latter is algebraically closed. -/
theorem postcomp_surjective [Algebra.IsSeparable C D] [IsAlgClosed M] (f : M →+*₁ N) :
    Function.Surjective (postcomp (D := D) (β := β) f) := by
  let := f.toNormedAlgebra
  intro l
  apply mem_range_postcomp
  intro x
  have := adjoin.finiteDimensional (sep (M := M) (β := β) l x).isIntegral
  change l.hom x ∈ Set.range (algebraMap M N)
  exact mem_bot.mp (adjoin_simple_eq_bot_iff.mp (eq_bot_of_isAlgClosed_of_isAlgebraic _))

end Lift

/-- The infimum of the norms of the ratios of images of `g` to `z` over
lifts of `β`. It is a minimum for a nonempty finite set of lifts. -/
def minRatioNorm (g : Unitriangular n D) (β : C →+*₁ M) (z : Unitriangular n M) : ℝ :=
  ⨅ l : Lift D β, ‖mapFrame l.hom g / z‖

theorem minRatioNorm_le (g : Unitriangular n D) {β : C →+*₁ M}
    (z : Unitriangular n M) (l : Lift D β) :
    minRatioNorm g β z ≤ ‖mapFrame l.hom g / z‖ := by
  unfold minRatioNorm
  refine ciInf_le ⟨1, ?_⟩ l
  rintro _ ⟨_, rfl⟩
  exact Unitriangular.one_le_norm _

variable (C) in
/-- For distinct contractive embeddings of `D` agreeing over `C`, the ratio
of their images of `g` has norm at least `Δ`. -/
def SeparatedBranches (g : Unitriangular n D) (Δ : ℝ) : Prop :=
  ∀ {T : Type u} [NormedField T] [IsUltrametricDist T] {σ τ : D →+*₁ T},
    (∀ c : C, σ (algebraMap C D c) = τ (algebraMap C D c)) → ‖mapFrame σ g / mapFrame τ g‖ < Δ → σ = τ

variable [Algebra.IsSeparable C D]

theorem minRatioNorm_postcomp [IsAlgClosed M] (g : Unitriangular n D) (β : C →+*₁ M)
    (z : Unitriangular n M)
    (f : M →+*₁ N) :
    minRatioNorm g (f.comp β) (mapFrame f z) = minRatioNorm g β z := by
  unfold minRatioNorm
  rw [← (Lift.postcomp_surjective f).iInf_comp]
  refine iInf_congr fun l => ?_
  exact norm_mapFrame_div f (mapFrame l.hom g) z

variable [IsUltrametricDist M] {g : Unitriangular n D} {Δ : ℝ}

variable [CompleteSpace M] [NormedAlgebra M N] [Algebra.IsAlgebraic M N] [IsAlgClosed N]

/-- A branch at distance less than the separation threshold descends. -/
private theorem SeparatedBranches.descend (h : SeparatedBranches C g Δ) (β : C →+*₁ M)
    (z : Unitriangular n M)
    (l : Lift D ((ContractiveHom.algebraMap M N).comp β))
    (hd : ‖mapFrame l.hom g / mapFrame (ContractiveHom.algebraMap M N) z‖ < Δ) :
    l ∈ Set.range (Lift.postcomp (ContractiveHom.algebraMap M N)) := by
  have := CompletedClosure.isUltrametricDist M N
  have fixed (σ : N →ₐ[M] N) (x : D) : σ (l.hom x) = l.hom x := by
    let f := ContractiveHom.ofIsometry σ.toRingHom (CompletedClosure.isometry σ)
    change (f.comp l.hom) x = _
    refine DFunLike.congr_fun (h (σ := f.comp l.hom) (τ := l.hom) ?_ ?_) x
    · intro c
      rw [ContractiveHom.comp_apply, l.commutes]
      exact σ.commutes _
    · apply (Unitriangular.norm_div_trans _ (mapFrame (ContractiveHom.algebraMap M N) z) _).trans_lt
      rw [max_lt_iff, Unitriangular.norm_div_symm _ (mapFrame l.hom g)]
      refine ⟨?_, hd⟩
      have e : mapFrame f (mapFrame (ContractiveHom.algebraMap M N) z) =
          mapFrame (ContractiveHom.algebraMap M N) z := by
        ext i j
        exact σ.commutes _
      rwa [mapFrame_comp, ← e, norm_mapFrame_div]
  apply Lift.mem_range_postcomp
  intro x
  exact mem_range (l.sep x) (fun σ τ => (fixed σ x).trans (fixed τ x).symm)

variable [FiniteDimensional C D] [IsUltrametricDist C] [CompleteSpace C]

/-- If the minimum distance taken in an algebraic closure is below the gap,
a minimizing lift exists in the field itself. -/
theorem SeparatedBranches.exists_lift (h : SeparatedBranches C g Δ)
    (β : C →+*₁ M) (z : Unitriangular n M) {d : ℝ}
    (e : minRatioNorm g ((ContractiveHom.algebraMap M N).comp β)
      (mapFrame (ContractiveHom.algebraMap M N) z) = d)
    (hd : d < Δ) :
    ∃ l : Lift D β, ‖mapFrame l.hom g / z‖ = d := by
  let i := ContractiveHom.algebraMap M N
  obtain ⟨l, hl⟩ : ∃ l : Lift D (i.comp β), ‖mapFrame l.hom g / mapFrame i z‖ =
      minRatioNorm g (i.comp β) (mapFrame i z) := exists_eq_ciInf_of_finite
  obtain ⟨l, rfl⟩ := h.descend β z l ((hl.trans e).trans_lt hd)
  exact ⟨l, (norm_mapFrame_div i _ _).symm.trans (hl.trans e)⟩

end Lifts

/-! ## The frame norm on the Berkovich spectrum -/

/-- Function calculating frame norm from a matrix of absolute values. -/
def height (w : Fin n → Fin n → ℝ) : ℝ :=
  ⨆ ij : Option { ij : Fin n × Fin n // ij.1 < ij.2 }, ij.elim 1 (fun ⟨(i, j), _⟩ =>
    w i j ^ ((↑(j.val - i.val) : ℝ)⁻¹))

theorem continuous_height : Continuous (height (n := n)) := by
  classical
  unfold height
  simp only [← Finset.sup'_univ_eq_ciSup]
  apply Continuous.finset_sup'_apply
  rintro (_|⟨⟨i, j⟩, h⟩) -
  · exact continuous_const
  · exact ((continuous_apply j).comp (continuous_apply i)).rpow_const
      (fun _ => .inr (inv_nonneg.mpr (Nat.cast_nonneg _)))

theorem norm_eq_height {R : Type u} [NormedCommRing R] (g : Unitriangular n R) :
    ‖g‖ = height (fun i j => ‖g i j‖) := by
  refine eq_of_forall_ge_iff (fun r => ?_)
  rw [Unitriangular.norm_le_iff_upper, height, ciSup_le_iff (Set.finite_range _).bddAbove]
  have aux (hr : 1 ≤ r) (i j : Fin n) (hij : i < j) :
      ‖g i j‖ ^ ((↑(j.val - i.val) : ℝ)⁻¹) ≤ r ↔ ‖g i j‖ ≤ r ^ (j.val - i.val) := by
    rw [Real.rpow_inv_le_iff_of_pos (norm_nonneg _) (zero_le_one.trans hr)
      (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hij)), Real.rpow_natCast]
  constructor
  · rintro ⟨hr, h⟩ (_|⟨⟨i, j⟩, hij⟩)
    · exact hr
    · exact (aux hr i j hij).mpr (h i j hij)
  · intro h
    exact ⟨h none, fun i j hij => (aux (h none) i j hij).mp (h (some ⟨(i, j), hij⟩))⟩

/-- Unit-radius Tate algebra. -/
abbrev UnitPolydisc (σ : Type) (R : Type u) [NormedCommRing R] [IsUltrametricDist R] :=
  MvTate R (1 : σ → Radius)

end

variable {R S : Type u} [NormedCommRing R] [NormedCommRing S]

/-- Spectral point associated to a contractive homomorphism to a ring
with multiplicative norm (typically a field). -/
@[expose] public def spectrumPoint [IsUltrametricDist S] [NormOneClass S] [NormMulClass S]
    (f : R →+*₁ S) : BerkovichSpectrum R where
  val :=
    { toFun := fun x => ‖f x‖₊
      map_zero' := by simp
      map_one' := by simp
      map_mul' := by simp
      map_add_le_max' := fun x y => by rw [map_add]; exact IsUltrametricDist.nnnorm_add_le_max .. }
  apply_le_nnnorm := f.norm_le

variable {M N : Type u} [NormedField M] [IsUltrametricDist M]
  [NormedField N] [IsUltrametricDist N]

private theorem spectrumPoint_comp (f : R →+*₁ M) (i : M →+*₁ N) :
    spectrumPoint (i.comp f) = spectrumPoint f :=
  BerkovichSpectrum.isEmbedding_eval.injective (funext fun _ => NNReal.eq (i.norm_map _))

private def comap (f : R →+*₁ S) (x : BerkovichSpectrum S) : BerkovichSpectrum R :=
  ⟨x.val.comap f.toRingHom, fun a => (x.apply_le_nnnorm _).trans (NNReal.coe_le_coe.mp (f.norm_le a))⟩

private theorem comap_spectrumPoint (f : R →+*₁ S) (i : S →+*₁ M) :
    comap f (spectrumPoint i) = spectrumPoint (i.comp f) := rfl

/-- Realize a spectral point over a complete algebraically closed valued field. -/
public theorem exists_hom_of_spectrumPoint (x : BerkovichSpectrum R) :
    ∃ (M : Type u) (_ : NormedField M) (_ : IsUltrametricDist M)
      (_ : CompleteSpace M) (_ : IsAlgClosed M) (f : R →+*₁ M), spectrumPoint f = x := by
  obtain ⟨K, _, _, f, hf, -⟩ := x.exists_residueField
  obtain ⟨M, _, _, _, _, _, -⟩ := CompletedClosure.exists_dense_isAlgClosed K
  exact ⟨M, inferInstance, inferInstance, inferInstance, inferInstance,
    (ContractiveHom.algebraMap K M).comp f,
    (spectrumPoint_comp ..).trans (BerkovichSpectrum.isEmbedding_eval.injective (funext hf))⟩

private theorem match_spectrumPoint
    (f : R →+*₁ M) (g : R →+*₁ N) (e : spectrumPoint f = spectrumPoint g) :
    ∃ (L : Type u) (_ : NormedField L) (i : M →+*₁ L) (j : N →+*₁ L), i.comp f = j.comp g := by
  obtain ⟨K, _, _, k, -, lift⟩ := (spectrumPoint f).exists_residueField
  obtain ⟨s, es⟩ := lift M f (fun _ => rfl)
  obtain ⟨t, et⟩ := lift N g (by rw [e]; intros; rfl)
  obtain ⟨L, _, _, _, _, i, j, h⟩ := amalgamate s t
  exact ⟨L, inferInstance, i, j, by rw [← es, ← et]; exact congrArg (·.comp k) h⟩

variable {C D : Type u} [NormedField C] [NormedField D]

private theorem quotient_comap [NormOneLeOne R] [IsUltrametricDist S] [CompleteSpace S]
    {a : C →+*₁ R} {b : C →+*₁ N} {s : R →+*₁ S} {t : N →+*₁ S}
    (po : Tensor.IsPushout a b s t) : Topology.IsQuotientMap (comap s) := by
  have cont : Continuous (comap s) :=
    (BerkovichSpectrum.continuous_iff _).mpr (fun r => BerkovichSpectrum.continuous_eval (s r))
  apply cont.isClosedMap.isQuotientMap cont
  intro x
  obtain ⟨M, _, _, _, _, f, rfl⟩ := exists_hom_of_spectrumPoint x
  obtain ⟨L, _, _, _, _, i, j, e⟩ := amalgamate (f.comp a) b
  obtain ⟨k, ek, -⟩ := po.exists_lift (i.comp f) j e
  exact ⟨spectrumPoint k, by rw [comap_spectrumPoint, ek, spectrumPoint_comp]⟩

variable [NormedAlgebra C D]

/-!
## Continuity of the minimum

After extending scalars to an algebraically closed field, the minimum is
taken over a fixed finite set of lifts. Continuity descends along the
quotient map of spectra.
-/

section Distance

private def evalHeight (g : Unitriangular n S) (x : BerkovichSpectrum S) : ℝ :=
  height (fun i j => x.val (g i j))

private theorem evalHeight_spectrumPoint (g : Unitriangular n S) (f : S →+*₁ M) :
    evalHeight g (spectrumPoint f) = ‖mapFrame f g‖ :=
  (norm_eq_height (mapFrame f g)).symm

private theorem continuous_evalHeight (g : Unitriangular n S) :
    Continuous (evalHeight g) :=
  continuous_height.comp (continuous_pi (fun i => continuous_pi (fun j =>
    NNReal.continuous_coe.comp (BerkovichSpectrum.continuous_eval (g i j)))))

private def ComputesDistance (g : Unitriangular n D) (a : C →+*₁ R) (z : Unitriangular n R)
    (d : BerkovichSpectrum R → ℝ) : Prop :=
  ∀ {M : Type u} [NormedField M] [IsUltrametricDist M] [IsAlgClosed M] (f : R →+*₁ M),
    d (spectrumPoint f) = minRatioNorm g (f.comp a) (mapFrame f z)

variable [Algebra.IsSeparable C D]
  (g : Unitriangular n D) (a : C →+*₁ R) (z : Unitriangular n R)

private theorem exists_computesDistance : ∃ d, ComputesDistance g a z d := by
  -- The distance does not depend on the realization: compare in a common overfield.
  choose K _ _ _ _ k hk using fun x : BerkovichSpectrum R => exists_hom_of_spectrumPoint x
  refine ⟨fun x => minRatioNorm g ((k x).comp a) (mapFrame (k x) z), ?_⟩
  intro M _ _ _ f
  obtain ⟨L, _, i, j, e⟩ := match_spectrumPoint f (k _) (hk (spectrumPoint f)).symm
  dsimp only
  rw [← minRatioNorm_postcomp _ _ _ j, ← minRatioNorm_postcomp _ (f.comp a) _ i,
    ← mapFrame_comp, ← mapFrame_comp, ← ContractiveHom.comp_assoc j, ← e, ContractiveHom.comp_assoc]

variable [FiniteDimensional C D] [IsUltrametricDist C] [CompleteSpace C]

private theorem computesDistance_continuous [NormOneLeOne R]
    {d : BerkovichSpectrum R → ℝ} (hd : ComputesDistance g a z d) : Continuous d := by
  obtain ⟨K, _, _, _, _, _, -⟩ := CompletedClosure.exists_dense_isAlgClosed C
  let b := ContractiveHom.algebraMap C K
  obtain ⟨P, s, t, po⟩ := Tensor.IsPushout.exists_pushout a b
  apply (quotient_comap po).continuous_iff.mpr
  -- After base change all branches are defined over K.
  have eqn : d ∘ comap s = fun x =>
      ⨅ l : Lift D b, evalHeight (mapFrame t (mapFrame l.hom g) / mapFrame s z) x := by
    funext x
    obtain ⟨M, _, _, _, _, f, rfl⟩ := exists_hom_of_spectrumPoint x
    have e : (f.comp s).comp a = (f.comp t).comp b :=
      congrArg (f.comp ·) po.comm
    rw [Function.comp_apply, comap_spectrumPoint, hd, e, minRatioNorm,
      ← (Lift.postcomp_surjective (f.comp t)).iInf_comp]
    refine iInf_congr fun l => ?_
    rw [evalHeight_spectrumPoint, map_div]
    rfl
  let := Fintype.ofFinite (Lift D b)
  rw [eqn]
  simp only [← Finset.inf'_univ_eq_ciInf]
  exact Continuous.finset_inf'_apply _ (fun _ _ => continuous_evalHeight _)

end Distance

/-! ## Restriction along the Gauss section -/

section Gauss
open MvTate Filter

variable {σ : Type} [IsUltrametricDist R]

/-- Gauss point: maximum of coefficient values. -/
private def Gauss (x : BerkovichSpectrum R) (y : BerkovichSpectrum (UnitPolydisc σ R)) : Prop :=
  ∀ h, (∀ d, x.val (coeff d h) ≤ y.val h) ∧ ∃ d, x.val (coeff d h) = y.val h

private theorem gauss_spectrumPoint (f : R →+*₁ M) :
    Gauss (spectrumPoint f)
      (spectrumPoint (MvTate.map f : UnitPolydisc σ R →+*₁ UnitPolydisc σ M)) := by
  intro h
  obtain ⟨d, ed⟩ := exists_norm_coeff_mul_weight_eq (MvTate.map f h)
  refine ⟨fun i => ?_, d, ?_⟩
  · have hle := norm_coeff_le (MvTate.map f h) i
    rw [weight_one, mul_one, coeff_map] at hle
    exact NNReal.coe_le_coe.mp hle
  · rw [weight_one, mul_one, coeff_map] at ed
    exact NNReal.eq ed

private theorem Gauss.unique {x : BerkovichSpectrum R} {y z : BerkovichSpectrum (UnitPolydisc σ R)}
    (hy : Gauss x y) (hz : Gauss x z) : y = z := by
  refine BerkovichSpectrum.isEmbedding_eval.injective (funext fun h => ?_)
  obtain ⟨d, ed⟩ := (hy h).2
  obtain ⟨c, ec⟩ := (hz h).2
  exact le_antisymm (ed.symm.trans_le ((hz h).1 d)) (ec.symm.trans_le ((hy h).1 c))

private theorem gauss_continuous {G : BerkovichSpectrum R → BerkovichSpectrum (UnitPolydisc σ R)}
    (hG : ∀ x, Gauss x (G x)) : Continuous G := by
  refine (BerkovichSpectrum.continuous_iff _).mpr (fun h => continuous_iff_continuousAt.mpr fun x =>
    tendsto_order.mpr ⟨?_, ?_⟩)
  · intro r hr
    obtain ⟨d, ed⟩ := (hG x h).2
    have hr : r < x.val (coeff d h) := lt_of_lt_of_eq hr ed.symm
    exact (((BerkovichSpectrum.continuous_eval _).tendsto x).eventually (lt_mem_nhds hr)).mono
      (fun y hy => hy.trans_le ((hG y h).1 d))
  · intro r hr
    have rpos : 0 < (r : ℝ) := NNReal.coe_pos.mpr (zero_le.trans_lt hr)
    let A := {d | ¬ ‖coeff d h‖ < r}
    have fin : A.Finite := eventually_cofinite.mp (by
      simpa only [weight_one, mul_one] using
        h.tendsto_norm_coeff_mul_weight.eventually (gt_mem_nhds rpos))
    have ev : ∀ᶠ y in 𝓝 x, ∀ d ∈ A, y.val (coeff d h) < r :=
      (eventually_all_finite fin).mpr fun d _ =>
        ((BerkovichSpectrum.continuous_eval _).tendsto x).eventually
          (gt_mem_nhds (((hG x h).1 d).trans_lt hr))
    filter_upwards [ev] with y hy
    obtain ⟨d, ed⟩ := (hG y h).2
    rw [← ed]
    by_cases hd : ‖coeff d h‖ < r
    · exact (y.apply_le_nnnorm _).trans_lt (NNReal.coe_lt_coe.mp hd)
    · exact hy d hd

public section

/-- The Gauss norm of a series over a point of the coefficient spectrum. -/
noncomputable def gaussNorm (g : UnitPolydisc σ R) (x : BerkovichSpectrum R) : ℝ :=
  ⨆ d, (x.val (coeff d g) : ℝ)

private theorem Gauss.norm_eq {x : BerkovichSpectrum R} {y : BerkovichSpectrum (UnitPolydisc σ R)}
    (h : Gauss x y) (g : UnitPolydisc σ R) : gaussNorm g x = (y.val g : ℝ) := by
  obtain ⟨hle, d, hd⟩ := h g
  have hm : IsGreatest (Set.range (fun i => (x.val (coeff i g) : ℝ))) (y.val g : ℝ) :=
    ⟨⟨d, congrArg (fun z : NNReal => (z : ℝ)) hd⟩, by
      rintro _ ⟨i, rfl⟩
      exact NNReal.coe_le_coe.mpr (hle i)⟩
  exact hm.csSup_eq

theorem gaussNorm_apply (g : UnitPolydisc σ R) (k : R →+*₁ M) :
    gaussNorm g (spectrumPoint k) = ‖MvTate.map k g‖ :=
  (gauss_spectrumPoint k).norm_eq g

theorem continuous_gaussNorm (g : UnitPolydisc σ R) : Continuous (gaussNorm g) := by
  choose G hG using (show ∀ x, ∃ y : BerkovichSpectrum (UnitPolydisc σ R), Gauss x y by
    intro x
    obtain ⟨_, _, _, _, _, f, rfl⟩ := exists_hom_of_spectrumPoint x
    exact ⟨_, gauss_spectrumPoint f⟩)
  have eq : gaussNorm g = fun x => ((G x).val g : ℝ) := funext fun x => (hG x).norm_eq g
  rw [eq]
  exact (BerkovichSpectrum.continuous_eval g).subtype_val.comp (gauss_continuous hG)

/-- Minimum frame ratio norm characterized on algebraically closed overfields. -/
def IsMinRatioNorm (g : Unitriangular n D) (α : D →+*₁ N) (β : C →+*₁ N) (d : ℝ) : Prop :=
  ∀ {L : Type u} [NormedField L] [IsUltrametricDist L] [IsAlgClosed L] (f : N →+*₁ L),
    minRatioNorm g (f.comp β) (mapFrame (f.comp α) g) = d

theorem IsMinRatioNorm.le_one {g : Unitriangular n D} {α : D →+*₁ N} {β : C →+*₁ N} {d : ℝ}
    (hd : IsMinRatioNorm g α β d) (e : ∀ c, α (algebraMap C D c) = β c) :
    d ≤ 1 := by
  obtain ⟨L, _, _, _, _, _, -⟩ := CompletedClosure.exists_dense_isAlgClosed N
  let f := ContractiveHom.algebraMap N L
  rw [← hd f]
  refine (minRatioNorm_le (β := f.comp β) _ _ ⟨f.comp α, fun c => congrArg f (e c)⟩).trans ?_
  simp only [div_self', Unitriangular.norm_one, le_refl]

variable [Algebra.IsSeparable C D] [FiniteDimensional C D]
  [IsUltrametricDist C] [CompleteSpace C]

theorem IsMinRatioNorm.exists_lift [CompleteSpace N] {g : Unitriangular n D}
    {α : D →+*₁ N} {β : C →+*₁ N} {d Δ : ℝ}
    (hd : IsMinRatioNorm g α β d) (gap : SeparatedBranches C g Δ) (h : d < Δ) :
    ∃ l : Lift D β, ‖mapFrame l.hom g / mapFrame α g‖ = d := by
  let L := AlgebraicClosure N
  let := CompletedClosure.normedField N L
  let := CompletedClosure.normedAlgebra N L
  have := CompletedClosure.isUltrametricDist N L
  exact gap.exists_lift (N := L) β _ (hd _) h

/-- Continuous measure of branch distance at Gauss points. -/
theorem exists_continuous_minRatioNorm [NormOneLeOne R] (g : Unitriangular n D)
    (α : D →+*₁ UnitPolydisc σ R) (β : C →+*₁ UnitPolydisc σ R) :
    ∃ d : BerkovichSpectrum R → ℝ, Continuous d ∧
    ∀ {M N : Type u} [NormedField M] [IsUltrametricDist M] [NormedField N]
      (f : R →+*₁ M) (i : UnitPolydisc σ M →+*₁ N), Isometry i →
      IsMinRatioNorm g (i.comp ((MvTate.map f).comp α))
        (i.comp ((MvTate.map f).comp β)) (d (spectrumPoint f)) := by
  obtain ⟨d, hd⟩ := exists_computesDistance g β (mapFrame α g)
  choose G hG using (show ∀ x, ∃ y : BerkovichSpectrum (UnitPolydisc σ R), Gauss x y by
    intro x
    obtain ⟨_, _, _, _, _, f, rfl⟩ := exists_hom_of_spectrumPoint x
    exact ⟨_, gauss_spectrumPoint f⟩)
  refine ⟨d ∘ G, (computesDistance_continuous _ _ _ hd).comp (gauss_continuous hG), ?_⟩
  intro M N _ _ _ f i hi L _ _ _ j
  have e : G (spectrumPoint f) = spectrumPoint ((j.comp i).comp (MvTate.map f)) := by
    refine ((hG _).unique (gauss_spectrumPoint f)).trans ?_
    have hiso : Isometry (j.comp i) := j.isometry.comp hi
    exact BerkovichSpectrum.isEmbedding_eval.injective (funext fun h =>
      NNReal.eq (hiso.norm_map_of_map_zero (map_zero _) _).symm)
  rw [Function.comp_apply, e, hd]
  rfl

end
end Gauss

/-! ## Separable tests from clopen sets -/

variable {H : Type u} [NormedField H] [NormedAlgebra H C] [NormedAlgebra H D]
  [IsScalarTower H C D] [IsUltrametricDist H] [IsUltrametricDist C] [IsUltrametricDist D]
  [CompleteSpace H] [CompleteSpace C] [CompleteSpace D]
  [IsUltrametricDist R] [CompleteSpace R] [NormOneLeOne R]

open scoped Tensor

/-- Suppose a continuous function on the spectrum of the pushout of `C`
and `D` over `H` avoids `δ` and is less than `δ` on the diagonal. Then it
is less than `δ` whenever the two embeddings agree on a certain finite
family of elements of `C` separable over `H`. -/
public theorem exists_separable_tests (p : ℕ) [Fact p.Prime] [CharP H p]
    {i : C →+*₁ R} {j : D →+*₁ R}
    (po : Tensor.IsPushout (.algebraMap H C) (.algebraMap H D) i j)
    {d : BerkovichSpectrum R → ℝ} (hd : Continuous d)
    {δ : ℝ} (avoid : ∀ x, d x ≠ δ)
    (diag : ∀ {M : Type u} [NormedField M] [IsUltrametricDist M]
      [CompleteSpace M] [IsAlgClosed M] (f : R →+*₁ M),
      (∀ c, f (j (algebraMap C D c)) = f (i c)) → d (spectrumPoint f) < δ) :
    ∃ (m : ℕ) (t : Fin m → C), (∀ k, IsSeparable H (t k)) ∧
      ∀ {M : Type u} [NormedField M] [IsUltrametricDist M]
        [CompleteSpace M] [IsAlgClosed M] (f : R →+*₁ M),
        (∀ k, f (j (algebraMap C D (t k))) = f (i (t k))) → d (spectrumPoint f) < δ := by
  classical
  let U := {x | d x < δ}
  have cl : IsClopen U := by
    refine ⟨?_, isOpen_lt hd continuous_const⟩
    have : U = {x | d x ≤ δ} :=
      Set.ext fun x => show d x < δ ↔ d x ≤ δ from ⟨le_of_lt, fun h => lt_of_le_of_ne h (avoid x)⟩
    rw [this]
    exact isClosed_le hd continuous_const
  have hp : (p : R) = 0 := by
    rw [← map_natCast (i.comp (.algebraMap H C)), CharP.cast_eq_zero H p, map_zero]
  obtain ⟨e, he, cut⟩ := BerkovichSpectrum.exists_idempotent norm_one_le hp cl
  -- Descend idempotent, then choose decomposition with separable support on the left.
  obtain ⟨l, hi, dense, hl⟩ := po.exists_dense_isometry rfl rfl
  obtain ⟨z, hz, ze⟩ := Tensor.idempotent_descends p l.toRingHom hi dense e he
  obtain ⟨t, b, eqn, sep⟩ := Tensor.exists_separable_decomposition p z hz
  have formula : e = ∑ k, i (t k) * j (b k) := by
    change l z = e at ze
    rw [← ze, congrArg l eqn, map_sum]
    simp only [hl]
  refine ⟨_, t, sep, ?_⟩
  intro M _ _ _ _ f hf
  -- Compare to diagonal.
  let s := f.comp j
  obtain ⟨g, hg, hg'⟩ := po.exists_lift (s.comp (.algebraMap C D)) s
    (ContractiveHom.ext fun x => congrArg s (IsScalarTower.algebraMap_apply H C D x).symm)
  have left (c : C) : g (i c) = f (j (algebraMap C D c)) := DFunLike.congr_fun hg c
  have right (a : D) : g (j a) = f (j a) := DFunLike.congr_fun hg' a
  have agree : g e = f e := by simp only [formula, map_sum, map_mul, left, right, hf]
  have gu : spectrumPoint g ∈ U := diag g (by simp only [left, right, implies_true])
  change spectrumPoint f ∈ U
  by_contra fu
  have a := cut (spectrumPoint g)
  have b := cut (spectrumPoint f)
  rw [ite_eq_left gu] at a
  rw [ite_eq_right fu, sub_zero] at b
  change ‖g (e - 1)‖₊ < 1 at a
  rw [map_sub, map_one, agree, ← map_one f, ← map_sub] at a
  have := (spectrumPoint f).val.map_sub_lt b a
  simp at this

end OAI.AlgebraicGeometry.Resolution.Arcs.BranchDistance
