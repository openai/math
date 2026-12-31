module

public import OAI.AlgebraicGeometry.Langlands.Stability.Laurent
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

/-! The value lattice after Cartesian extension. -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Stability

open IntermediateField Module

variable {ι : Type} [Fintype ι]

section lattice

private lemma lattice [DecidableEq ι] {G : Type} [AddCommGroup G] {v : ι → G}
    (h : LinearIndependent ℤ v) (d : ℕ)
    (hd : Nat.card (G ⧸ Submodule.span ℤ (Set.range v)) = d)
    (ht : ∀ z : G, d • z = 0 → z = 0) :
    ∃ (b : Basis ι ℤ G) (M : Matrix ι ι ℤ), M.det.natAbs = d ∧
      ∀ i, ∑ j, M i j • b j = v i := by
  let U := Submodule.span ℤ (Set.range v)
  change Nat.card (G ⧸ U) = d at hd
  have hmem (z : G) : d • z ∈ U := by
    rw [← Submodule.Quotient.mk_eq_zero]
    change U.mkQ _ = 0
    rw [map_nsmul, ← hd]
    exact card_nsmul_eq_zero'
  let f : G →ₗ[ℤ] U :=
    (d • (LinearMap.id : G →ₗ[ℤ] G)).codRestrict U hmem
  have hi := (injective_iff_map_eq_zero f).mpr (fun z e ↦ ht z (congrArg Subtype.val e))
  let a : Basis ι ℤ U := Basis.span h
  have := Module.Finite.of_basis a
  have := Module.Free.of_basis a
  have := Module.Finite.of_injective f hi
  have := Module.Free.of_equiv (LinearEquiv.ofInjective f hi).symm
  have rank : finrank ℤ G = Fintype.card ι := by
    rw [← finrank_eq_card_basis a]
    exact le_antisymm (LinearMap.finrank_le_finrank_of_injective hi) U.finrank_le
  let b := (finBasisOfFinrankEq ℤ G rank).reindex (Fintype.equivFin ι).symm
  refine ⟨b, (b.toMatrix v).transpose, ?_, fun i ↦ b.sum_repr (v i)⟩
  have eq := (Submodule.natAbs_det_basis_change b U a).trans hd
  have he : Subtype.val ∘ a = v := funext fun i ↦ congrArg Subtype.val (Basis.span_apply h i)
  rw [he] at eq
  rw [Matrix.det_transpose, ← Basis.det_apply]
  exact eq

end lattice

variable (K F L : Type) [NormedField K] [NontriviallyNormedField F] [NormedField L]

private def weights : Submodule ℤ (Γ K) where
  carrier := {r | ∃ z : L, z ≠ 0 ∧ wt K z = r}
  zero_mem' := ⟨1, one_ne_zero, wt_one K⟩
  add_mem' := by
    rintro _ _ ⟨z, hz, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨_, mul_ne_zero hz hy, wt_mul K hz hy⟩
  smul_mem' := by
    rintro n _ ⟨z, hz, rfl⟩
    exact ⟨_, zpow_ne_zero n hz, wt_zpow K z n⟩

variable {F L}

private def w (z : L) : weights K L := ⟨wt K z, by
  by_cases e : z = 0
  · exact ⟨1, one_ne_zero, by simp [e, wt]⟩
  · exact ⟨z, e, rfl⟩⟩

private lemma exists_weight (r : weights K L) : ∃ z : L, z ≠ 0 ∧ w K z = r := by
  obtain ⟨z, hz, e⟩ := r.2
  exact ⟨_, hz, Subtype.ext e⟩

private lemma weights_torsion [IsAlgClosed K] {d : ℕ} (hd : 0 < d)
    (r : weights K L) (h : d • r = 0) : r = 0 := by
  obtain ⟨z, hz, rfl⟩ := exists_weight K r
  have h' : d • wt K z = 0 := congrArg Subtype.val h
  rw [← wt_pow, wt_eq_zero] at h'
  obtain ⟨c, hc⟩ := h'
  rw [norm_pow] at hc
  exact Subtype.ext ((wt_eq_zero K z).mpr (value_root (norm_nonneg _) hd hc))

variable (L) [NormedAlgebra F L]

private def rows (x : ι → F) (i : ι) : weights K L := w K (algebraMap F L (x i))
private def latticeSpan (x : ι → F) := Submodule.span ℤ (Set.range (rows K L x))

omit [Fintype ι] in
private lemma coeRows (x : ι → F) (i : ι) : (rows K L x i : Γ K) = wt K (x i) :=
  wt_congr K (norm_algebraMap' L _)

variable {K} {x : ι → F}

private lemma rows_sum (hx : ∀ i, x i ≠ 0) (e : ι → ℤ) :
    ((∑ i, e i • rows K L x i : weights K L) : Γ K) = wt K (zmon x e) := by
  rw [wt_zmon K x hx]
  simp [coeRows]

private lemma rows_lin (h : Independent K x) : LinearIndependent ℤ (rows K L x) := by
  apply LinearIndependent.of_comp (weights K L).subtype
  have he : ⇑(weights K L).subtype ∘ rows K L x = fun i ↦ wt K (x i) :=
    funext (coeRows K L x)
  rw [he]
  exact (independent_iff K x h.1).mp h

variable {L} [NormedAlgebra K F] [IsUltrametricDist F]

private lemma mem_span (h : ValueChart K x) {z : L} (hz : z ≠ 0) :
    w K z ∈ latticeSpan K L x ↔ wt F z = 0 := by
  rw [latticeSpan, Submodule.mem_span_range_iff_exists_fun, wt_eq_zero]
  constructor
  · rintro ⟨e, he⟩
    let y := zmon x e
    have hy := zmon_ne x h.1.1 e
    have hw : wt K z = wt K (algebraMap F L y) := by
      calc
        _ = wt K y := (congrArg Subtype.val he).symm.trans (rows_sum L h.1.1 e)
        _ = _ := wt_congr K (norm_algebraMap' L _).symm
    obtain ⟨c, hc⟩ := (wt_eq K hz ((map_ne_zero (algebraMap F L)).mpr hy)).mp hw
    exact ⟨c • y, by simpa [norm_smul] using hc⟩
  · rintro ⟨y, hy⟩
    obtain ⟨e, he⟩ := h.weight y
    exact ⟨e, Subtype.ext ((rows_sum L h.1.1 e).trans ((wt_congr K hy).trans he).symm)⟩

private lemma class_eq (h : ValueChart K x) {z y : L} (hz : z ≠ 0) (hy : y ≠ 0) :
    (latticeSpan K L x).mkQ (w K z) = (latticeSpan K L x).mkQ (w K y) ↔ wt F z = wt F y := by
  have e : w K z - w K y = w K (z / y) := Subtype.ext (wt_div K hz hy).symm
  rw [← sub_eq_zero, ← map_sub, e]
  exact (Submodule.Quotient.mk_eq_zero _).trans ((mem_span h (div_ne_zero hz hy)).trans
    (by rw [wt_div F hz hy, sub_eq_zero]))

section
variable {α : Type} [Fintype α] {b : Basis α F L}

omit [IsUltrametricDist F] in
private lemma orth_inj (hb : Orth F b) (hr : SameRes F L) :
    Function.Injective (fun i ↦ wt F (b i)) := by
  classical
  intro i j he
  by_contra ne
  obtain ⟨c, hc⟩ := hr.lead (hb.1 i) (hb.1 j) he
  have hbnd := hb.repr_bound (b i - c • b j) i
  simp [Ne.symm ne] at hbnd
  exact hc.not_ge hbnd

omit [IsUltrametricDist F] in
private lemma orth_cover [IsUltrametricDist L] (hb : Orth F b)
    {z : L} (hz : z ≠ 0) : ∃ i, wt F z = wt F (b i) := by
  by_contra! h
  have hm (i) : ‖b.repr z i • b i‖ < ‖z‖ := by
    refine (hb.repr_bound z i).lt_of_ne fun e ↦ h i ?_
    exact (wt_eq F hz (hb.1 i)).mpr ⟨b.repr z i, by rw [← norm_smul, e]⟩
  have hh := nsum_lt (s := Finset.univ) (norm_pos_iff.mpr hz) (fun i _ ↦ hm i)
  rw [b.sum_repr] at hh
  exact lt_irrefl _ hh

end

variable [IsUltrametricDist L] [FiniteDimensional F L]

private lemma card_lattice (h : ValueChart K x) (hc : Cartesian F L) (hr : SameRes F L) :
    Nat.card (weights K L ⧸ latticeSpan K L x) = finrank F L := by
  obtain ⟨b, hb⟩ := hc.basis
  let f (i) := (latticeSpan K L x).mkQ (w K (b i))
  have bi : Function.Bijective f := by
    constructor
    · exact fun i j e ↦ orth_inj hb hr ((class_eq h (hb.1 _) (hb.1 _)).mp e)
    · intro q
      obtain ⟨r, rfl⟩ := (latticeSpan K L x).mkQ_surjective q
      obtain ⟨z, hz, rfl⟩ := exists_weight K r
      obtain ⟨i, he⟩ := orth_cover hb hz
      exact ⟨i, (class_eq h (hb.1 _) hz).mpr he.symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective f bi), Nat.card_fin]

variable [IsAlgClosed K] [NormedAlgebra K L] [IsScalarTower K F L] [DecidableEq ι]

lemma ValueChart.replace [IsUltrametricDist K] (h : ValueChart K x) (hc : Cartesian F L) :
    ∃ (y : ι → L) (M : Matrix ι ι ℤ) (c : ι → K), ValueChart K y ∧
      M.det.natAbs = finrank F L ∧
      ∀ i, ‖algebraMap F L (x i) - algebraMap K L (c i) * ∏ j, y j ^ M i j‖ < ‖x i‖ := by
  have hr := h.sameRes.extend L
  obtain ⟨b, M, hd, he⟩ := lattice (rows_lin L h.1) _ (card_lattice h hc (hr.up L))
    (weights_torsion K finrank_pos)
  choose y hy eq using fun i ↦ exists_weight K (b i)
  have coe (i) : (b i : Γ K) = wt K (y i) := congrArg Subtype.val (eq i).symm
  have ind : Independent K y := by
    rw [independent_iff K y hy, ← show ⇑(weights K L).subtype ∘ b = fun i ↦ wt K (y i)
      from funext coe]
    exact b.linearIndependent.map' _ (by simp)
  have zw (e : ι → ℤ) : wt K (zmon y e) = ((∑ i, e i • b i : weights K L) : Γ K) := by
    rw [wt_zmon K y hy]
    simp [coe]
  have hv : ValueChart K y := by
    apply h.up hc hr ind
    intro z
    refine ⟨b.repr (w K z), ?_⟩
    rw [zw, b.sum_repr]
    rfl
  have hw (i) : wt K (algebraMap F L (x i)) = wt K (zmon y (M i)) := by
    rw [zw, he]
    rfl
  choose c hs using fun i ↦ hr.lead ((map_ne_zero _).mpr (h.1.1 i)) (zmon_ne _ hy _) (hw i)
  refine ⟨y, M, c, hv, hd, fun i ↦ ?_⟩
  simpa [Algebra.smul_def, zmon] using hs i

end OAI.AlgebraicGeometry.Langlands.Stability
