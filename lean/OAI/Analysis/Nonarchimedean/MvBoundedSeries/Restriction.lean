module

public import OAI.Analysis.Nonarchimedean.MvBoundedSeries.Map
public import OAI.Analysis.Nonarchimedean.MvTate.Map

/-!
# Bounded series on smaller polydiscs

The unit Tate algebra embeds isometrically into the algebra of bounded series.
For finitely many variables a bounded series restricts to each strictly smaller
polydisc. The Gauss norms on these polydiscs recover the supremum norm in the
limit as the radii tend to one.
-/

@[expose] public section

noncomputable section

namespace OAI.Analysis.Nonarchimedean.MvBoundedSeries

variable {σ R S : Type*}
  [NormedCommRing R] [IsUltrametricDist R]
  [NormedCommRing S] [IsUltrametricDist S]

open Filter
open scoped Topology

/-- Embedding of unit Tate algebra. -/
def ofTate : MvTate R (1 : σ → Radius) →+*₁ MvBoundedSeries σ R :=
  mkHom MvTate.toSeriesHom fun f d => by
    change ‖MvTate.coeff d f‖ ≤ _
    simpa only [MvTate.weight_one, mul_one] using f.norm_coeff_le d

@[simp] theorem coeff_ofTate (f : MvTate R (1 : σ → Radius)) (d) :
    coeff d (ofTate f) = MvTate.coeff d f := rfl

@[simp] theorem toSeries_ofTate (f : MvTate R (1 : σ → Radius)) :
    (ofTate f).toSeries = f.toSeries := rfl

@[simp] theorem constantCoeff_ofTate (f : MvTate R (1 : σ → Radius)) :
    constantCoeff (ofTate f) = MvTate.constantCoeff f := rfl

@[simp] theorem ofTate_C (a : R) : ofTate (σ := σ) (MvTate.C a) = C a := rfl

@[simp] theorem ofTate_algebraMap {A : Type*} [CommSemiring A] [Algebra A R] (a : A) :
    ofTate (σ := σ) (R := R) (algebraMap _ _ a) = algebraMap _ _ a := rfl

@[simp] theorem ofTate_monomial (d) (a : R) :
    ofTate (σ := σ) (MvTate.monomial d a) = monomial d a := rfl

@[simp] theorem ofTate_X (i : σ) : ofTate (R := R) (MvTate.X i) = X i := rfl

@[simp] theorem norm_ofTate (f : MvTate R (1 : σ → Radius)) : ‖ofTate f‖ = ‖f‖ := by
  simp [norm_eq, MvTate.norm_eq]

theorem isometry_ofTate : Isometry (ofTate (σ := σ) (R := R)) :=
  (AddMonoidHomClass.isometry_iff_norm _).mpr norm_ofTate

theorem map_ofTate (φ : R →+*₁ S) (f : MvTate R (1 : σ → Radius)) :
    map φ (ofTate f) = ofTate (MvTate.map φ f) := rfl

variable [Finite σ] {r s : σ → Radius}

variable (hr : ∀ i, r i < 1)

/-- Restriction to a smaller closed disc. -/
def restrict : MvBoundedSeries σ R →+*₁ MvTate R r :=
  MvTate.mkHom toSeriesHom
    (fun f d => by
      have : MvTate.weight r d ≤ 1 :=
        (MvTate.weight_mono d (show r ≤ 1 from fun i => (hr i).le)).trans_eq
          (MvTate.weight_one d)
      exact (mul_le_of_le_one_right (norm_nonneg _) this).trans (norm_coeff_le f d))
    fun f => squeeze_zero
      (fun d => mul_nonneg (norm_nonneg _) (MvTate.weight_pos _ d).le)
      (fun d => mul_le_mul_of_nonneg_right (norm_coeff_le f d) (MvTate.weight_pos _ d).le)
      (by simpa using (MvTate.tendsto_weight hr).const_mul ‖f‖)

@[simp] theorem coeff_restrict (f : MvBoundedSeries σ R) (d) :
    MvTate.coeff d (restrict hr f) = coeff d f := rfl

@[simp] theorem toSeries_restrict (f : MvBoundedSeries σ R) :
    (restrict hr f).toSeries = f.toSeries := rfl

@[simp] theorem constantCoeff_restrict (f : MvBoundedSeries σ R) :
    MvTate.constantCoeff (restrict hr f) = constantCoeff f := rfl

theorem restrict_injective :
    Function.Injective (restrict (R := R) hr) :=
  fun _ _ h => toSeries_injective (congrArg MvTate.toSeries h)

@[simp] theorem restrict_C (a : R) : restrict hr (C a) = MvTate.C a := rfl

@[simp] theorem restrict_algebraMap {A : Type*} [CommSemiring A] [Algebra A R] (a : A) :
    restrict (R := R) hr (algebraMap _ _ a) = algebraMap _ _ a := rfl

@[simp] theorem restrict_monomial (d) (a : R) :
    restrict hr (monomial d a) = MvTate.monomial d a := rfl

@[simp] theorem restrict_X (i : σ) : restrict (R := R) hr (X i) = MvTate.X i := rfl

@[simp] theorem restrict_ofTate (f : MvTate R 1) :
    restrict hr (ofTate f) = MvTate.restrict (fun i => (hr i).le) f := rfl

theorem restrict_map (φ : R →+*₁ S) (f : MvBoundedSeries σ R) :
    restrict hr (map φ f) = MvTate.map φ (restrict hr f) := rfl

@[simp] theorem restrict_restrict (hs : s ≤ r) (f : MvBoundedSeries σ R) :
    MvTate.restrict hs (restrict hr f) = restrict (fun i => (hs i).trans_lt (hr i)) f := rfl

theorem tendsto_norm_restrict {ι : Type*} {l : Filter ι}
    (t : ι → Radius) (ht : ∀ i, t i < 1) (h : Tendsto (fun i => (t i : ℝ)) l (𝓝 1))
    (f : MvBoundedSeries σ R) :
    Tendsto (fun i => ‖restrict (r := fun _ => t i) (fun _ => ht i) f‖) l (𝓝 ‖f‖) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨d, hd⟩ : ∃ d, b < ‖coeff d f‖ := by
      by_contra! h
      exact hb.not_ge (norm_le_iff.mpr h)
    have m : Tendsto (fun i => ‖coeff d f‖ * MvTate.weight (fun _ => t i) d) l
        (𝓝 ‖coeff d f‖) := by
      simpa [MvTate.weight_const] using (h.pow d.degree).const_mul ‖coeff d f‖
    filter_upwards [m.eventually (lt_mem_nhds hd)] with i hi using
      lt_of_lt_of_le hi (MvTate.norm_coeff_le (restrict (r := fun _ => t i) (fun _ => ht i) f) d)
  · exact fun _ hb => Eventually.of_forall fun i => ((restrict _).norm_le f).trans_lt hb

theorem norm_le_restrict_iff {f : MvBoundedSeries σ R} {b : ℝ} :
    ‖f‖ ≤ b ↔ ∀ (t : Radius) (ht : t < 1),
      ‖restrict (r := fun _ => t) (fun _ => ht) f‖ ≤ b := by
  refine ⟨fun h t ht => ((restrict _).norm_le f).trans h, fun h => ?_⟩
  obtain ⟨u, _, hu, hu'⟩ := exists_seq_strictMono_tendsto' (show (0:ℝ) < 1 from one_pos)
  exact le_of_tendsto
    (tendsto_norm_restrict (fun i => ⟨u i, (hu i).1⟩) (fun i => (hu i).2) hu' f)
    (Eventually.of_forall fun _ => h _ _)

instance [NormMulClass R] : NormMulClass (MvBoundedSeries σ R) where
  norm_mul f g := by
    obtain ⟨u, _, hu, hu'⟩ := exists_seq_strictMono_tendsto' (show (0:ℝ) < 1 from one_pos)
    have h := tendsto_norm_restrict (R := R) (σ := σ)
      (fun i => ⟨u i, (hu i).1⟩) (fun i => (hu i).2) hu'
    apply tendsto_nhds_unique (h (f * g))
    simp only [map_mul, norm_mul]
    exact (h f).mul (h g)

end OAI.Analysis.Nonarchimedean.MvBoundedSeries
