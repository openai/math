module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.Purity
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Dyadic.Cocharacters
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Dyadic.Group

/-!
# A parabolic test at a dyadic prime

Diagonalize the test in rational basis. This yields the
contraction criterion needed for Hecke iteration.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi.Dyadic

open OAI.NumberTheory.Transcendence Groups OAI.NumberTheory.Transcendence.MumfordTate.J Arith.Local Pink Matrix

variable {G : QGrp}

structure ParabolicTest (u : ℂˣ →* G) where
  test : Purity.Test u
  μ : Cochar G.n ℚ
  val (t) : (u t).val = (μ.base ℂ).hom t

lemma axle {u : ℂˣ →* G} (h : Purity.Test u) : Nonempty (ParabolicTest u) := by
  obtain ⟨μ,e⟩ := diagonalize ℚ (G.std.comp u) h.regular.subtype_val
    (fun σ _ t => congrArg Subtype.val (h.gal σ t).symm)
  exact ⟨⟨h,μ,e⟩⟩

namespace ParabolicTest

abbrev mult (R : Type) [CommRing R] [Algebra ℚ R] : ℚˣ →* Rˣ :=
  Units.map (algebraMap ℚ R).toMonoidHom

variable {u : ℂˣ →* G} (A : ParabolicTest u)

def point (t : ℚˣ) : G.pts ℚ :=
  ⟨u (mult ℂ t), ⟨A.μ.hom t,(A.val _ |>.trans (A.μ.map_hom ..).symm).symm⟩⟩

lemma coords (t) : coordsLift _ _ (A.point t) = A.μ.hom t := by
  have e := (map_coordsLift (A.point t)).trans
    ((A.val _).trans (A.μ.map_hom ..).symm)
  exact Units.ext (Matrix.ext fun i j => (algebraMap ℚ ℂ).injective
    (congrArg (fun x => x.val i j) e))

lemma at_field (R : Type) [CommRing R] [Algebra ℚ R] (t) :
    GeneralLinearGroup.map (algebraMap ℚ R) (coordsLift _ _ (A.point t)) =
      (A.μ.base R).hom (mult R t) := by
  rw [coords]
  exact A.μ.map_hom ..

lemma at_two (t) : (rat G (A.point t)).val = (A.μ.base ℚ_[2]).hom (mult _ t) :=
  A.at_field _ t

abbrev w := A.μ.1
abbrev b (R : Type) [CommRing R] [Algebra ℚ R] := (A.μ.base R).2

lemma b_two : dmap (A.b ℚ_[2]) = A.b ℂ :=
  Units.ext (Matrix.ext fun _ _ => dAlg.commutes _)

/-- Read in the weight basis. -/
abbrev read {R : Type} [CommRing R] [Algebra ℚ R] : GL G.n R ≃* GL G.n R :=
  MulAut.conj (A.b R)⁻¹

lemma read_two (g : group G) : dmap (A.read g.val) = A.read (emb G g).val := by
  rw [read,read,MulAut.conj_apply,MulAut.conj_apply,map_mul,map_mul,map_inv,b_two,inv_inv,
    b_two,inv_inv];rfl

lemma read_μ {R : Type} [CommRing R] [Algebra ℚ R] (t : Rˣ) :
    A.read ((A.μ.base R).hom t) = weightDiag A.w t := by
  change (A.b R)⁻¹ * (A.b R * weightDiag A.w t * (A.b R)⁻¹) * (A.b R)⁻¹⁻¹ = _
  group

lemma read_val (t) : A.read (u t).val = weightDiag A.w t := by rw [A.val,A.read_μ]

lemma witness (det : ∀ g : G, g.val.det ^ 2 = 1) :
    ∃ i, 0 < A.w i := by
  have sum : ∑ i, A.w i = 0 := by
    let z : ℂˣ := Units.mk0 2 (by norm_num)
    have h := det (u z)
    rw [A.val,Cochar.hom,det_weightedBasisHom] at h
    have e : (∑ i, A.w i) * (2:ℤ) = 0 := by
      apply two_zpow_injective (k := ℂ)
      dsimp only
      rw [zpow_mul,zpow_zero]
      have hh := congrArg Units.val h
      rw [Units.val_pow_eq_pow_val,Units.val_zpow_eq_zpow_val] at hh
      exact hh
    omega
  by_contra! n
  have z := (Finset.sum_eq_zero_iff_of_nonpos (fun i _ => n i)).mp sum
  apply A.test.ne
  refine MonoidHom.ext fun t => Subtype.ext (show (u t).val = 1 from A.read.injective ?_)
  rw [read_val,map_one]
  apply Units.ext
  simp [weightDiag_val,z]

lemma expands (det : ∀ g : G, g.val.det ^ 2 = 1) {t : ℚˣ} (ht : 1 < t.val) :
    ∃ q : ℚ, 1 < |q| ∧ ∃ v, v ≠ 0 ∧ (A.point t).val.val.val *ᵥ v = (q:ℂ) • v := by
  obtain ⟨i,hi⟩ := A.witness det
  refine ⟨_,(one_lt_zpow₀ ht hi).trans_le (le_abs_self _),(A.b ℂ).val.col i,?_,?_⟩
  · intro z
    have h : ((A.b ℂ)⁻¹.val * (A.b ℂ).val) i i = 0 := by
      change dotProduct _ ((A.b ℂ).val.col i) = 0
      rw [z,dotProduct_zero]
    simp at h
  · change (u _).val.val *ᵥ _ = _
    rw [A.val,Cochar.hom,weightedBasisHom_mulVec_col,Units.val_zpow_eq_zpow_val,Rat.cast_zpow]
    rfl

end ParabolicTest
end OAI.AlgebraicGeometry.ZilberPink.Jacobi.Dyadic
