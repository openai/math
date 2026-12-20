module

public import OAI.Analysis.Nonarchimedean.MvTate.Evaluation
public import OAI.Analysis.Nonarchimedean.Reduction

/-!
# Reduction of the closed unit polydisc

Reduction of the unit Tate algebra at any positive threshold is the polynomial
ring over the corresponding reduction of the coefficient ring. The equivalence
commutes with coefficient maps and evaluation.
-/

@[expose] public section

noncomputable section

open OAI.Analysis.Nonarchimedean.Reduction

namespace OAI.Analysis.Nonarchimedean.MvTate

variable {σ R S : Type*}
  [NormedCommRing R] [IsUltrametricDist R] [NormOneLeOne R]
  [NormedCommRing S] [IsUltrametricDist S] [NormOneLeOne S]

variable {r : ℝ}

/-- The coordinate variable in the closed unit ball. -/
def XBall (i : σ) : UnitBall (MvTate R (1 : σ → Radius)) := ⟨X i, norm_X_le i⟩

@[simp] theorem coe_XBall (i : σ) : (XBall (R := R) i).val = X i := rfl

omit [NormOneLeOne R] in
theorem norm_coeff_le_one_disc (d : σ →₀ ℕ) (f : MvTate R 1) :
    ‖coeff d f‖ ≤ ‖f‖ := by
  simpa using f.norm_coeff_le d

/-- Coefficient extraction on the closed unit ball. -/
def coeffBall (d : σ →₀ ℕ) : UnitBall (MvTate R (1 : σ → Radius)) →+ UnitBall R where
  toFun f := ⟨coeff d f.val, (norm_coeff_le_one_disc _ _).trans f.norm_le⟩
  map_zero' := UnitBall.ext (map_zero (coeff d))
  map_add' _ _ := UnitBall.ext (map_add (coeff d) _ _)

def ofMvPolynomialBall :
    MvPolynomial σ (UnitBall R) →+* UnitBall (MvTate R (1 : σ → Radius)) :=
  UnitBall.lift ((ofMvPolynomial _).toRingHom.comp (MvPolynomial.map UnitBall.coe))
    fun p => norm_le_iff.mpr fun d => by
      simpa [MvPolynomial.coeff_map] using (p.coeff d).norm_le

@[simp] theorem coe_coeffBall (d : σ →₀ ℕ) (f : UnitBall (MvTate R 1)) :
    (coeffBall d f : R) = coeff d f.val := rfl

theorem coe_ofMvPolynomialBall (p : MvPolynomial σ (UnitBall R)) :
    (ofMvPolynomialBall p).val = ofMvPolynomial 1 (MvPolynomial.map UnitBall.coe p) := rfl

@[simp] theorem ofMvPolynomialBall_C (a : UnitBall R) :
    ofMvPolynomialBall (σ := σ) (MvPolynomial.C a) = UnitBall.map C a := by
  apply UnitBall.ext
  rw [coe_ofMvPolynomialBall, MvPolynomial.map_C, ofMvPolynomial_C]
  rfl

@[simp] theorem ofMvPolynomialBall_X (i : σ) :
    ofMvPolynomialBall (R := R) (MvPolynomial.X i) = XBall i := by
  apply UnitBall.ext
  simp [coe_ofMvPolynomialBall]

@[simp] theorem coeffBall_ofMvPolynomialBall (d) (p : MvPolynomial σ (UnitBall R)) :
    coeffBall d (ofMvPolynomialBall p) = p.coeff d :=
  UnitBall.ext (MvPolynomial.coeff_map UnitBall.coe p d)

theorem denseRange_ofMvPolynomialBall :
    DenseRange (ofMvPolynomialBall (σ := σ) (R := R)) := by
  intro f
  let p d := MvPolynomial.monomial d (coeffBall d f)
  have h : HasSum (fun d => ofMvPolynomialBall (p d)) f := by
    rw [HasSum, UnitBall.isometry_coe.isUniformInducing.isInducing.tendsto_nhds_iff]
    simpa [HasSum, Function.comp_def, p, coe_ofMvPolynomialBall] using f.val.hasSum
  exact mem_closure_of_tendsto h (Filter.Eventually.of_forall fun s =>
    ⟨_, map_sum ofMvPolynomialBall p s⟩)

/-- Constants and coordinates induce the polynomial map on reductions. -/
def reductionPolynomial (r : ℝ) :
    MvPolynomial σ (Reduction r R) →+* Reduction r (MvTate R (1 : σ → Radius)) :=
  MvPolynomial.eval₂Hom (Reduction.map r C) fun i => Reduction.mk r (XBall i)

@[simp] theorem reductionPolynomial_C (a : Reduction r R) :
    reductionPolynomial (σ := σ) r (MvPolynomial.C a) = Reduction.map r C a :=
  MvPolynomial.eval₂Hom_C ..

@[simp] theorem reductionPolynomial_X (i : σ) :
    reductionPolynomial (R := R) r (MvPolynomial.X i) = Reduction.mk r (XBall i) :=
  MvPolynomial.eval₂Hom_X' ..

@[simp] theorem reductionPolynomial_map_mk (p : MvPolynomial σ (UnitBall R)) :
    reductionPolynomial r (MvPolynomial.map (Reduction.mk r) p) =
      Reduction.mk r (ofMvPolynomialBall p) := by
  have h : (reductionPolynomial (σ := σ) (R := R) r).comp (MvPolynomial.map (Reduction.mk r)) =
      (Reduction.mk r).comp ofMvPolynomialBall := by
    apply MvPolynomial.ringHom_ext <;> simp
  exact DFunLike.congr_fun h p

theorem reductionPolynomial_surjective (hr : 0 < r) :
    Function.Surjective (reductionPolynomial (σ := σ) (R := R) r) := by
  intro f
  obtain ⟨f, rfl⟩ := Reduction.mk_surjective f
  obtain ⟨p, hp⟩ := denseRange_ofMvPolynomialBall.exists_dist_lt f hr
  exact ⟨_, (reductionPolynomial_map_mk p).trans
    (Reduction.mk_eq_mk_of_lt (by rwa [← dist_eq_norm_sub, dist_comm]))⟩

theorem coeff_of_reductionPolynomial_eq {p : MvPolynomial σ (Reduction r R)}
    {f : UnitBall (MvTate R (1 : σ → Radius))}
    (h : reductionPolynomial r p = Reduction.mk r f) (d) :
    p.coeff d = Reduction.mk r (coeffBall d f) := by
  obtain ⟨p, rfl⟩ := MvPolynomial.map_surjective _ Reduction.mk_surjective p
  rw [reductionPolynomial_map_mk, Reduction.mk_eq_mk'] at h
  rw [MvPolynomial.coeff_map, ← coeffBall_ofMvPolynomialBall]
  rcases h with h|rfl
  · apply Reduction.mk_eq_mk_of_lt
    rw [← map_sub]
    exact lt_of_le_of_lt (norm_coeff_le_one_disc ..) h
  · rfl

theorem reductionPolynomial_injective :
    Function.Injective (reductionPolynomial (σ := σ) (R := R) r) := by
  intro p q h
  obtain ⟨f, hf⟩ := Reduction.mk_surjective (reductionPolynomial r q)
  apply MvPolynomial.ext
  intro d
  rw [coeff_of_reductionPolynomial_eq (h.trans hf.symm), coeff_of_reductionPolynomial_eq hf.symm]

/-- Polynomial description of reduction of unit Tate algebra. -/
def reductionEquiv (hr : 0 < r) :
    Reduction r (MvTate R (1 : σ → Radius)) ≃+* MvPolynomial σ (Reduction r R) :=
  (RingEquiv.ofBijective (reductionPolynomial r)
    ⟨reductionPolynomial_injective, reductionPolynomial_surjective hr⟩).symm

abbrev residueEquiv :
    ResidueRing (MvTate R (1 : σ → Radius)) ≃+* MvPolynomial σ (ResidueRing R) := reductionEquiv one_pos

variable (hr : 0 < r)

@[simp] theorem coe_reductionEquiv_symm :
    ⇑(reductionEquiv (σ := σ) (R := R) hr).symm = reductionPolynomial r := rfl

@[simp] theorem reductionEquiv_reductionPolynomial (p : MvPolynomial σ (Reduction r R)) :
    reductionEquiv hr (reductionPolynomial r p) = p := (reductionEquiv hr).apply_symm_apply p

@[simp] theorem reductionPolynomial_reductionEquiv (f : Reduction r (MvTate R (1 : σ → Radius))) :
    reductionPolynomial r (reductionEquiv hr f) = f := (reductionEquiv hr).symm_apply_apply f

@[simp] theorem coeff_reductionEquiv_mk (f : UnitBall (MvTate R (1 : σ → Radius))) (d) :
    (reductionEquiv hr (Reduction.mk r f)).coeff d = Reduction.mk r (coeffBall d f) :=
  coeff_of_reductionPolynomial_eq (reductionPolynomial_reductionEquiv ..) _

@[simp] theorem reductionEquiv_map_C (a : Reduction r R) :
    reductionEquiv (σ := σ) hr (Reduction.map r C a) = MvPolynomial.C a := by
  rw [← reductionPolynomial_C, reductionEquiv_reductionPolynomial]

@[simp] theorem reductionEquiv_mk_map_C (a : UnitBall R) :
    reductionEquiv (σ := σ) hr (Reduction.mk r (UnitBall.map C a)) =
      MvPolynomial.C (Reduction.mk r a) := by
  rw [← Reduction.map_mk, reductionEquiv_map_C]

@[simp] theorem reductionEquiv_mk_XBall (i : σ) :
    reductionEquiv (R := R) hr (Reduction.mk r (XBall i)) = MvPolynomial.X i := by
  rw [← reductionPolynomial_X, reductionEquiv_reductionPolynomial]

@[simp] theorem reductionEquiv_mk_ofMvPolynomialBall (p : MvPolynomial σ (UnitBall R)) :
    reductionEquiv hr (Reduction.mk r (ofMvPolynomialBall p)) =
      MvPolynomial.map (Reduction.mk r) p := by
  rw [← reductionPolynomial_map_mk, reductionEquiv_reductionPolynomial]

include hr in
theorem reduction_hom_ext {D : Type*} [Semiring D]
    {f g : Reduction r (MvTate R (1 : σ → Radius)) →+* D}
    (hC : ∀ a, f (Reduction.map r C a) = g (Reduction.map r C a))
    (hX : ∀ i, f (Reduction.mk r (XBall i)) = g (Reduction.mk r (XBall i))) :
    f = g := by
  have h : f.comp (reductionPolynomial r) = g.comp (reductionPolynomial r) := by
    apply MvPolynomial.ringHom_ext <;> simp [hC, hX]
  apply RingHom.ext
  intro x
  obtain ⟨p, rfl⟩ := reductionPolynomial_surjective hr x
  exact DFunLike.congr_fun h p

theorem reductionEquiv_weaken {s : ℝ} (h : r ≤ s)
    (f : Reduction r (MvTate R (1 : σ → Radius))) :
    reductionEquiv (hr.trans_le h) (Reduction.weaken h f) =
      MvPolynomial.map (Reduction.weaken h) (reductionEquiv hr f) := by
  obtain ⟨f, rfl⟩ := Reduction.mk_surjective f
  ext; simp [MvPolynomial.coeff_map]

variable (φ : R →+*₁ S)

@[simp] theorem coeffBall_map (d) (f : UnitBall (MvTate R (1 : σ → Radius))) :
    coeffBall d (UnitBall.map (map φ) f) = UnitBall.map φ (coeffBall d f) := rfl

theorem reductionEquiv_map (f : Reduction r (MvTate R (1 : σ → Radius))) :
    reductionEquiv hr (Reduction.map r (map φ) f) =
      MvPolynomial.map (Reduction.map r φ) (reductionEquiv hr f) := by
  obtain ⟨f, rfl⟩ := Reduction.mk_surjective f
  ext; simp [MvPolynomial.coeff_map]

@[simp] theorem constantCoeff_reductionEquiv (f : Reduction r (MvTate R (1 : σ → Radius))) :
    MvPolynomial.constantCoeff (reductionEquiv hr f) = Reduction.map r constantCoeff f := by
  obtain ⟨f, rfl⟩ := Reduction.mk_surjective f
  rw [Reduction.map_mk]
  exact coeff_reductionEquiv_mk hr f 0

variable [CompleteSpace S] (x : σ → UnitBall S)

@[simp] theorem Ball_map_eval₂_XBall (i : σ) :
    UnitBall.map (eval₂ φ (fun i => x i) (fun i => (x i).norm_le)) (XBall i) = x i :=
  UnitBall.ext (eval₂_X ..)

theorem map_eval₂_reductionPolynomial (p : MvPolynomial σ (Reduction r R)) :
    Reduction.map r (eval₂ φ (fun i => x i) (fun i => (x i).norm_le)) (reductionPolynomial r p) =
      MvPolynomial.eval₂Hom (Reduction.map r φ) (fun i => Reduction.mk r (x i)) p := by
  have h : (Reduction.map r (eval₂ φ (fun i => x i) (fun i => (x i).norm_le))).comp
      (reductionPolynomial r) =
      MvPolynomial.eval₂Hom (Reduction.map r φ) (fun i => Reduction.mk r (x i)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, reductionPolynomial_C,
        ← RingHom.comp_apply, ← Reduction.map_comp, eval₂_comp_C]
    · simp
  exact DFunLike.congr_fun h p

theorem map_eval₂ (f : Reduction r (MvTate R (1 : σ → Radius))) :
    Reduction.map r (eval₂ φ (fun i => x i) (fun i => (x i).norm_le)) f =
      MvPolynomial.eval₂Hom (Reduction.map r φ) (fun i => Reduction.mk r (x i)) (reductionEquiv hr f) := by
  rw [← map_eval₂_reductionPolynomial, reductionPolynomial_reductionEquiv]

end OAI.Analysis.Nonarchimedean.MvTate
