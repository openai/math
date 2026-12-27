module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.TracePlusTate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Flute.BSDP8FluteGallery
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Flute.Forms
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute.Sound
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute.Chimes.Bells.Frobenius
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Dense
import OAI.NumberTheory.BirchSwinnertonDyer.Frobenius
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Fiber
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Conj
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LatticeTate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.BettiConj
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LatticeRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.TorsionImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.PolarizationIsogeny
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Duality

/-!
# From eigensystem to projected Tate representation

The coefficient embedding cuts out a two-dimensional summand of the Tate module of the dual abelian variety after extending scalars. Main result `stage` at the end.

-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute

open Nat (Primes)

/-!
## Forcing the determinant in dimension two

A quadratic annihilator need not at first force the characteristic polynomial
at **scalar** elements. Suppose constant terms agree with a character and we're
on a dense subset. Then everywhere, "scalar *or* determinant equals character".
If there's even one nonscalar element, the determinant is forced everywhere, and
any initial quadratic as above has to be the characteristic polynomial.
-/

section

open BSDSpec.Trace Polynomial
open scoped BSDSpec.Abelian

section

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (ρ : Representation ℂ G V)
  (two : Module.finrank ℂ V = 2)

include two

private lemma cp (f : Module.End ℂ V) : f.charpoly =
    X^2 - C (LinearMap.trace _ _ f) * X + C f.det := by
  let b := Module.finBasisOfFinrankEq ℂ V two
  rw [← LinearMap.charpoly_toMatrix f b, Matrix.charpoly_fin_two,
    LinearMap.trace_eq_matrix_trace ℂ b, LinearMap.det_toMatrix]

private lemma ch {f : Module.End ℂ V} {a d : ℂ}
    (h : a • f = f^2 + d • (1 : Module.End ℂ V)) :
    (a - LinearMap.trace _ _ f) • f = (d - f.det) • (1 : Module.End ℂ V) := by
  have k := LinearMap.aeval_self_charpoly f
  rw [cp two, map_add, map_sub, map_pow, map_mul, aeval_X, aeval_C, aeval_C,
    ← Algebra.smul_def, Algebra.algebraMap_eq_smul_one] at k
  rw [sub_smul, h, sub_smul]
  apply sub_eq_zero.mp
  rw [←k]
  abel

private def scalar (f : Module.End ℂ V) : Prop :=
  ∃ z : ℂ, f = z • (1 : Module.End ℂ V)

private lemma scalar_or_det {f : Module.End ℂ V} {a d : ℂ}
    (h : a • f = f^2 + d • (1 : Module.End ℂ V)) : scalar f ∨ f.det = d := by
  have k := ch two h
  by_cases h' : a - LinearMap.trace _ _ f = 0
  · have : Nontrivial V := Module.nontrivial_of_finrank_pos (show 0 < Module.finrank ℂ V by omega)
    right
    rwa [h', zero_smul, eq_comm, smul_eq_zero, or_iff_left one_ne_zero, sub_eq_zero, eq_comm] at k
  left
  exact ⟨(a - LinearMap.trace _ _ f)⁻¹ * (d - f.det), by rw [← smul_smul, ←k, inv_smul_smul₀ h']⟩

section
variable [TopologicalSpace G] (ℓ : Primes) [Algebra ℚ_[ℓ] ℂ]
  (hr : ∀ x : V, ∀ l : V →ₗ[ℂ] ℂ, Weak ℓ (fun g => l (ρ g x)))
include hr

private lemma closed : IsClosed {g | scalar (ρ g)} := by
  let b := Module.finBasisOfFinrankEq ℂ V two
  let z := fun g => b.coord 0 (ρ g (b 0))
  have : {g | scalar (ρ g)} =
      ⋂ x : V, ⋂ l : V →ₗ[ℂ] ℂ, {g | l (ρ g x) = z g * l x} := by
    ext g
    simp only [_root_.Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · rintro ⟨a, ha⟩ x l
      simp [z, ha]
    · intro h
      refine ⟨z g, LinearMap.ext fun x => sub_eq_zero.mp ?_⟩
      rw [← Module.forall_dual_apply_eq_zero_iff ℂ]
      intro l
      simp [h]
  rw [this]
  exact isClosed_iInter fun x => isClosed_iInter fun l =>
    (hr x l).isClosed_eq ((hr (b 0) (b.coord 0)).mul_const _)

private lemma weak_det [CompactSpace G] : Weak ℓ (fun g => (ρ g).det) := by
  let b := Module.finBasisOfFinrankEq ℂ V two
  simp_rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two, LinearMap.toMatrix_apply]
  exact ((hr (b 0) (b.coord 0)).mul (hr (b 1) (b.coord 1))).sub
    ((hr (b 1) (b.coord 0)).mul (hr (b 0) (b.coord 1)))
end

omit two [FiniteDimensional ℂ V] in
private lemma scalar_mul_cancel (g h : G)
    (hg : scalar (ρ g)) (hgh : scalar (ρ (g*h))) : scalar (ρ h) := by
  obtain ⟨z, hz⟩ := hg
  obtain ⟨w, hw⟩ := hgh
  rw [map_mul, hz, smul_mul_assoc, one_mul] at hw
  cases subsingleton_or_nontrivial V
  · exact ⟨0, Subsingleton.elim _ _⟩
  by_cases z0 : z = 0
  · rw [z0, zero_smul] at hz
    exact absurd hz (Units.ne_zero (MonoidHom.toHomUnits ρ g))
  exact ⟨z⁻¹ * w, by rw [mul_smul, ←hw, inv_smul_smul₀ z0]⟩

private lemma nonscalar {g : G} (h : LinearMap.trace _ _ (ρ g) = 0) : ¬scalar (ρ g) := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (show 0 < Module.finrank ℂ V by omega)
  rintro ⟨z, hz⟩
  rw [hz, map_smul, LinearMap.trace_one, two] at h
  have : z = 0 := by simpa using h
  rw [this, zero_smul] at hz
  exact Units.ne_zero (MonoidHom.toHomUnits ρ g) hz

private lemma scalar_or_det_conj (χ : G →* ℂ) {g : G} {a : ℂ}
    (h : a • ρ g = (ρ g)^2 + χ g • (1 : Module.End ℂ V)) (σ : G) :
    scalar (ρ (σ*g*σ⁻¹)) ∨ (ρ (σ*g*σ⁻¹)).det = χ (σ*g*σ⁻¹) := by
  rcases scalar_or_det two h with ⟨z, hz⟩|hd
  · left; refine ⟨z, ?_⟩
    rw [map_mul, map_mul, hz, mul_smul_comm, mul_one, smul_mul_assoc, ← map_mul, mul_inv_cancel, map_one]
  · right
    have t (f : G →* ℂ) : f (σ*g*σ⁻¹)=f g := by
      rw [map_mul, map_mul, mul_comm (f σ), mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
    rw [t]
    exact (t (LinearMap.det.comp ρ)).trans hd

variable [TopologicalSpace G] [CompactSpace G]

private lemma force (ℓ : Primes) [Algebra ℚ_[ℓ] ℂ]
    (hr : ∀ x : V, ∀ l : V →ₗ[ℂ] ℂ, Weak ℓ (fun g => l (ρ g x)))
    (h0 : ∃ g, LinearMap.trace _ _ (ρ g) = 0)
    (χ : G →* ℂ) (hχ : Weak ℓ (⇑χ))
    (hd : Dense {g | ∃ t σ, g = σ*t*σ⁻¹ ∧ ∃ a : ℂ,
      a • ρ t = (ρ t)^2 + χ t • (1 : Module.End ℂ V)})
    (g : G) : (ρ g).det = χ g := by
  have h (g : G) : scalar (ρ g) ∨ (ρ g).det = χ g := by
    apply closure_minimal _
      ((closed ρ two ℓ hr).union ((weak_det ρ two ℓ hr).isClosed_eq hχ)) (hd g)
    rintro _ ⟨t, σ, rfl, a, ha⟩
    exact scalar_or_det_conj ρ two χ ha σ
  rcases h g with hg | hg
  · obtain ⟨t, ht0⟩ := h0
    have ht := nonscalar ρ two ht0
    have hgt : ¬scalar (ρ (g*t)) := fun k => ht (scalar_mul_cancel ρ g t hg k)
    apply mul_right_cancel₀ (show χ t ≠ 0 from Units.ne_zero (MonoidHom.toHomUnits χ t))
    simpa only [map_mul, (h t).resolve_left ht] using (h (g*t)).resolve_left hgt
  · exact hg

omit [TopologicalSpace G] [CompactSpace G] in
private lemma cp_of_det (g : G) {a d : ℂ} (hd : (ρ g).det = d)
    (h : a • ρ g = (ρ g)^2 + d • (1 : Module.End ℂ V)) :
    (ρ g).charpoly = X^2 - C a * X + C d := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (show 0 < Module.finrank ℂ V by omega)
  have hn : ρ g ≠ 0 := Units.ne_zero (MonoidHom.toHomUnits ρ g)
  have t := ch two h
  rw [hd, sub_self, zero_smul, smul_eq_zero, or_iff_left hn, sub_eq_zero] at t
  rw [t, ← hd, cp two]

end

open Common Filter

variable (ℓ : Primes) [Algebra ℚ_[ℓ] ℂ] {N : ℕ} [NeZero N]

private lemma cyc_path [Places ℚ] (d : ZMod N →* ℂ) :
    ∃ χ : GalAbs ℚ →* ℂ, Weak ℓ (⇑χ) ∧
      ∀ v : FPlace ℚ, ¬v.p.val ∣ N → ℓ ≠ v.p →
        χ v.arithFrob = v.p.val * d v.p.val := by
  let χ : GalAbs ℚ →* ℂ :=
    { toFun := fun g => algebraMap ℚ_[ℓ] ℂ ((cyc ℚ ℓ g).val : ℚ_[ℓ]) * d (cycMod ℚ N g).val
      map_one' := by simp
      map_mul' := by intro a b; simp; ring }
  refine ⟨χ, ?_, ?_⟩
  · have c : Continuous (fun g => ((cyc ℚ ℓ g).val : ℚ_[ℓ])) :=
      (show Continuous (fun x : ℤ_[ℓ] => (x : ℚ_[ℓ])) from continuous_subtype_val).comp
        (Units.continuous_val.comp (cyc_continuous _ _))
    have h : IsLocallyConstant (fun g => d (cycMod ℚ N g).val) := by
      rw [IsLocallyConstant.iff_exists_open]
      intro x
      refine ⟨_, (cycMod_open_ker ℚ N).preimage (continuous_id.div_const x), ?_, ?_⟩
      · change cycMod ℚ N (x/x) = 1; simp
      · intro y hy
        change cycMod ℚ N (y/x) = 1 at hy
        rw [_root_.map_div, div_eq_one] at hy
        rw [hy]
    exact ((Weak.of_isLocallyConstant h).smul c).congr fun g => Algebra.smul_def _ _
  · intro v hn hl
    dsimp [χ]
    rw [cycMod_arithFrob v hn, cyc_arithFrob v hl.symm, v.q_eq_p_pow,
      show DivisionRing.toRatAlgebra = Algebra.id ℚ from Subsingleton.elim _ _, v.inertiaDeg_self, pow_one]
    simp

private lemma cp_of_es {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Places ℚ] (ρ : Representation ℂ (GalAbs ℚ) V) (two : Module.finrank ℂ V = 2)
    (hr : ∀ x : V, ∀ l : V →ₗ[ℂ] ℂ, Weak ℓ (fun g => l (ρ g x)))
    (h0 : ∃ g, LinearMap.trace _ _ (ρ g) = 0)
    (d : ZMod N →* ℂ) (a : ℕ → ℂ)
    (es : ∀ v : FPlace ℚ, ¬v.p.val ∣ N → ℓ ≠ v.p →
      a v.p • ρ v.arithFrob = (ρ v.arithFrob)^2 +
        (v.p.val * d v.p.val) • (1 : Module.End ℂ V))
    (v : FPlace ℚ) (hn : ¬v.p.val ∣ N) (hl : ℓ ≠ v.p) :
    (ρ v.arithFrob).charpoly = X^2 - C (a v.p) * X + C (v.p.val * d v.p.val) := by
  have s : {w : FPlace ℚ | ¬w.p.val ∣ N ∧ ℓ ≠ w.p} ∈ cofinite := by
    filter_upwards [FPlace.tendsto_p.eventually (eventually_cofinite_ne ℓ),
      (Subtype.val_injective.tendsto_cofinite.comp FPlace.tendsto_p).eventually
        (by simpa [Nat.cofinite_eq_atTop] using eventually_gt_atTop N)]
      with w h1 h2
    exact ⟨Nat.not_dvd_of_pos_of_lt (NeZero.pos _) h2, h1.symm⟩
  obtain ⟨χ, hχ, eq⟩ := cyc_path ℓ d
  refine cp_of_det ρ two _ ?_ (es v hn hl)
  rw [←eq v hn hl]
  apply force ρ two ℓ hr h0 χ hχ
  apply (dense_arithFrob s).mono
  rintro _ ⟨w, ⟨hn, hl⟩, σ, rfl⟩
  refine ⟨_, _, rfl, a w.p, ?_⟩
  rw [eq w hn hl]
  exact es w hn hl

end

/-!
## Trace of complex conjugation zero

It stays zero on the range of **any** base-field idempotent with complex
coefficients. Use the Betti–Tate comparison, and that multiplication by
`I` anti-commutes with conjugation and commutes with endomorphisms.
-/

section

open Common CategoryTheory
open scoped TensorProduct

private lemma trace_bc {M V R : Type*} [CommRing R]
    [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M] [AddCommGroup V] [Module R V]
    {ι : M →ₗ[ℤ] V} (h : IsBaseChange R ι)
    (f : Module.End ℤ M) (g : Module.End R V)
    (hfg : ∀ x, g (ι x) = ι (f x)) :
    LinearMap.trace R V g = (LinearMap.trace ℤ M f : R) := by
  have : g = h.equiv.conj (f.baseChange R) := by
    apply h.algHom_ext
    intro x
    rw [hfg, LinearEquiv.conj_apply_apply, h.equiv_symm_apply, LinearMap.baseChange_tmul,
      h.equiv_tmul, one_smul]
  rw [this, LinearMap.trace_conj', LinearMap.trace_baseChange]
  rfl

private lemma trace_antilinear {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V]
    [IsScalarTower ℝ ℂ V] (g : Module.End ℝ V)
    (h : ∀ x, g (Complex.I • x) = -(Complex.I • g x)) :
    LinearMap.trace ℝ V g = 0 := by
  let j : Module.End ℝ V := (Complex.I • LinearMap.id)
  have k : j * (g * j) = g := by
    ext x
    change Complex.I • g (Complex.I • x) = _
    rw [h, smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
  have l : g * j * j = -g := by
    ext x
    change g (Complex.I • Complex.I • x) = -g x
    rw [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg]
  have t := LinearMap.trace_mul_comm ℝ j (g * j)
  rw [k, l, map_neg] at t
  linarith

variable (A : GS ℚ) [A.IsAV]

local notation "c" => Complex.conjAe.restrictScalars ℚ

private lemma trace_betti_conj (f : End A) :
    LinearMap.trace ℤ _ (A.bettiConj * f.onBetti) = 0 := by
  let conj : Module.End ℝ (A.LieOver ℂ) :=
    { toFun := fun x => c • x
      map_add' := smul_add _
      map_smul' := fun r x => by
        change c • (r • x) = r • c • x
        rw [← algebraMap_smul ℂ r, A.smul_smul_lie,
          show c (algebraMap ℝ ℂ r) = _ from Complex.conj_ofReal r]
        exact algebraMap_smul ℂ r _ }
  let g := conj * (f.lieOver ℂ).restrictScalars ℝ
  have bc : IsBaseChange ℝ A.betti.subtype :=
    Arch.lattice_isBaseChange (A.bc (algebraMap ℚ ℂ)).lattice
  apply_fun ((↑) : ℤ → ℝ)
  · rw [← trace_bc bc _ g (fun _ => rfl), Int.cast_zero]
    refine trace_antilinear _ fun x => ?_
    change c • f.lieOver ℂ (Complex.I • x) = _
    rw [map_smul, A.smul_smul_lie, show c Complex.I = -Complex.I from Complex.conj_I, neg_smul]
    rfl
  · exact_mod_cast Int.cast_injective

variable (ℓ : Primes)

private lemma conj_bettiT (x : A.betti) :
    A.ρT ℓ qbarConj (A.bettiT qbarComplex ℓ x) =
    A.bettiT qbarComplex ℓ (A.bettiConj x) := by
  refine Tate.ext fun n => A.mapPts_injective qbarComplex ?_
  change A.mapPts _ (A.mapPts qbarConj.toAlgHom (A.bettiT _ _ x n)) = _
  have : qbarComplex.comp qbarConj.toAlgHom = (c).toAlgHom.comp qbarComplex :=
    AlgHom.ext qbarComplex_qbarConj
  rw [A.mapPts_mapPts, this, ← A.mapPts_mapPts, ← A.smul_pts,
    A.bettiT_apply, A.bettiT_apply, A.conj_exp, A.smul_smul_lie, map_inv₀, map_pow, map_natCast,
    A.bettiConj_coe]

private lemma trace_t_conj (f : End A) :
    LinearMap.trace _ _ (A.ρT ℓ qbarConj * f.onTp ℓ) = 0 := by
  rw [trace_bc (A.bettiT_baseChange qbarComplex ℓ) (A.bettiConj * f.onBetti),
    trace_betti_conj, Int.cast_zero]
  intro x
  rw [Module.End.mul_apply, f.onTp_bettiT, conj_bettiT]
  rfl

variable [Algebra ℚ_[ℓ] ℂ]

private lemma trace_act_conj (e : ℂ ⊗[ℤ] End A) :
    LinearMap.trace _ _ (A.ρVC ℓ qbarConj * A.actVpC ℓ e) = 0 := by
  induction e using _root_.TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, mul_add, map_add, hx, hy, add_zero]
  | tmul z f =>
    rw [GS.actVpC_tmul, mul_smul_comm, map_smul]
    suffices t : LinearMap.trace _ _ (A.ρVC ℓ qbarConj * f.onVpC ℓ) = 0 by rw [t, smul_zero]
    change LinearMap.trace _ _
      ((((A.ρT ℓ qbarConj).baseChange ℚ_[ℓ]).baseChange ℂ) *
        (((f.onTp ℓ).baseChange ℚ_[ℓ]).baseChange ℂ)) = 0
    rw [← LinearMap.baseChange_mul, LinearMap.trace_baseChange,
      ← LinearMap.baseChange_mul, LinearMap.trace_baseChange,
      trace_t_conj, map_zero, map_zero]

private lemma trace_proj_conj {e : ℂ ⊗[ℤ] End A} (he : IsIdempotentElem e) :
    LinearMap.trace _ _ (A.projρVC ℓ e qbarConj) = 0 := by
  let p := A.actVpC ℓ e
  let r := A.projρVC ℓ e qbarConj
  let i := r ∘ₗ p.rangeRestrict
  have eq : i ∘ₗ p.range.subtype = r := by
    refine LinearMap.ext fun ⟨x, y, h⟩ => ?_
    subst x
    refine congrArg r (Subtype.ext ?_)
    exact DFunLike.congr_fun (he.map (A.actVpC ℓ)).eq y
  change LinearMap.trace _ _ r = 0
  rw [← eq, LinearMap.trace_comp_comm']
  exact trace_act_conj A ℓ e

end

open Common CategoryTheory BSDSpec.P8.Flute
open scoped TensorProduct

/-! ## Dual coefficients -/

variable {F : Type} [Field F] [CharZero F]

section

variable (B : AV ℚ)

private def transposeZ : End B.toGS →ₗ[ℤ] End B.dual.toGS :=
  (AddMonoidHom.mk' _ (AV.dualHom_add (A := B) (B := B))).toIntLinearMap

private def transposeQ : ℚ ⊗[ℤ] End B.toGS →ₗ[ℚ] ℚ ⊗[ℤ] End B.dual.toGS :=
  (transposeZ B).baseChange ℚ

private lemma transpose_mul (x y) :
    transposeQ B (x * y) = transposeQ B y * transposeQ B x := by
  induction x with
  | add _ _ h k => rw [add_mul, map_add, h, k, map_add, mul_add]
  | tmul a f =>
    induction y with
    | add _ _ h k => rw [mul_add, map_add, h, k, map_add, add_mul]
    | tmul b g =>
      have : transposeZ B (f*g) = transposeZ B g * transposeZ B f :=
        AV.dualHom_comp (A:=B) (B:=B) (C:=B) g f
      rw [transposeQ, Algebra.TensorProduct.tmul_mul_tmul, LinearMap.baseChange_tmul,
        LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, this, mul_comm a b]

variable (ρ : F →ₐ[ℚ] ℚ ⊗[ℤ] End B.toGS)

private def shadow : F →ₐ[ℚ] ℚ ⊗[ℤ] End B.dual.toGS :=
  AlgHom.ofLinearMap (transposeQ B ∘ₗ ρ.toLinearMap)
    (by
      have : transposeZ B 1 = 1 := B.dualHom_id
      change transposeQ B (ρ 1) = _
      rw [map_one, transposeQ, Algebra.TensorProduct.one_def,
        LinearMap.baseChange_tmul, this, ← Algebra.TensorProduct.one_def])
    (fun x y => by
      change transposeQ B (ρ (x*y)) = transposeQ B (ρ x) * transposeQ B (ρ y)
      rw [mul_comm x y, map_mul, transpose_mul])

private lemma glint (x : F) (f : End B.toGS) (h : ρ x = 1 ⊗ₜ[ℤ] f) :
    shadow B ρ x = 1 ⊗ₜ[ℤ] (AV.dualHom f : End B.dual.toGS) := by
  change transposeQ B (ρ x) = _
  rw [h, transposeQ, LinearMap.baseChange_tmul]
  rfl

end

/-! ## Pass to one embedding -/

section

variable {A : GS ℚ} [A.IsAV] (ℓ : Primes) [Algebra ℚ_[ℓ] ℂ]

private lemma honest_trace (f : End A) :
    ∃ q : ℚ, LinearMap.trace _ _ (A.actVpC ℓ (1 ⊗ₜ[ℤ] f)) = q := by
  refine ⟨LinearMap.trace ℤ _ f.onBetti, ?_⟩
  rw [GS.actVpC_tmul, one_smul]
  change LinearMap.trace _ _ (((f.onTp ℓ).baseChange ℚ_[ℓ]).baseChange ℂ) = _
  rw [LinearMap.trace_baseChange, LinearMap.trace_baseChange,
    trace_bc (A.bettiT_baseChange qbarComplex ℓ) f.onBetti _ (fun x => f.onTp_bettiT ..),
    map_intCast, map_intCast, Rat.cast_intCast]

variable [FiniteDimensional ℚ F] {ρ : F →ₐ[ℚ] ℚ ⊗[ℤ] End A}
  {e : (F →ₐ[ℚ] ℂ) → ℂ ⊗[ℤ] End A}
  (g : Gallery ρ e)
  (σ : F →ₐ[ℚ] ℂ)

include g

private lemma two (hdim : A.dim = Module.finrank ℚ F) :
    (A.projRep ℓ (e σ)).dim = 2 := by
  have h := g.balanced _ (honest_trace ℓ) σ
  rw [A.finrank_VpC, hdim] at h
  exact mul_right_cancel₀ (Module.finrank_pos (R:=ℚ) (M:=F)).ne' h

omit [A.IsAV]

private lemma color (a : F) (T : End A) (ha : ρ a = 1 ⊗ₜ[ℤ] T)
    (x : (A.actVpC ℓ (e σ)).range) :
    T.onVpC ℓ x = σ a • x.val := by
  have h := congrArg (A.actVpC ℓ) (g.up_mul a σ)
  rw [ha, up_one_tmul, map_mul, GS.actVpC_tmul, one_smul, map_smul] at h
  rcases x with ⟨x, y, hy⟩
  subst x
  exact DFunLike.congr_fun h y

private lemma focus (a d : F) (T D : End A)
    (ha : ρ a = 1 ⊗ₜ[ℤ] T) (hd : ρ d = 1 ⊗ₜ[ℤ] D)
    (φ : GalAbs ℚ) (q : ℕ)
    (h : T.onVpC ℓ * A.ρVC ℓ φ = (A.ρVC ℓ φ)^2 + q • D.onVpC ℓ) :
    σ a • A.projρVC ℓ (e σ) φ = (A.projρVC ℓ (e σ) φ)^2 + (q * σ d) • 1 := by
  rw [pow_two, mul_smul, Nat.cast_smul_eq_nsmul]
  refine LinearMap.ext fun x => Subtype.ext ?_
  change σ a • (A.projρVC ℓ (e σ) φ x).val =
    (A.ρVC ℓ φ * A.ρVC ℓ φ) x.val + q • σ d • x.val
  rw [← color ℓ g σ a T ha, ← color ℓ g σ d D hd, ←pow_two]
  exact DFunLike.congr_fun h x.val

end

/-! ## The attachment -/

open Polynomial BSDSpec.Trace

/-- The characteristic polynomials on an eigenspace, at all good primes. -/
structure Lens (N : ℕ) (a d : ℕ → ℂ) (ℓ : Primes) (V : Rho (GalAbs ℚ)) : Prop where
  dim : V.dim = 2
  good [Places ℚ] (v : FPlace ℚ) (hn : ¬v.p.val ∣ N) (hl : ℓ ≠ v.p) :
    v.inertia ≤ V.ρ.ker ∧
      (V.ρ v.arithFrob).charpoly = X^2 - C (a v.p) * X + C (v.p.val * d v.p)

private theorem castLens {N : ℕ} [NeZero N] [FiniteDimensional ℚ F]
    (a : ℕ → F) (d : ZMod N →* F)
    {B : AV ℚ} {x : B.pt (Chimes.via (Modular.GF.F.levelField N))}
    {T D : Primes → End B.toGS}
    (hb : Chimes.Bells B x T D)
    (hdim : B.dim = Module.finrank ℚ F)
    (ρ : F →ₐ[ℚ] ℚ ⊗[ℤ] End B.toGS)
    (ht : ∀ p : Primes, ρ (a p) = 1 ⊗ₜ[ℤ] T p)
    (hd : ∀ p : Primes, ρ (d p.val) = 1 ⊗ₜ[ℤ] D p) :
    ∃ (A : AV ℚ) (ρ' : F →ₐ[ℚ] ℚ ⊗[ℤ] End A.toGS) (e : _),
      A.dim = Module.finrank ℚ F ∧ Gallery ρ' e ∧
      ∀ (σ : F →ₐ[ℚ] ℂ) (ℓ : Primes) [Algebra ℚ_[ℓ] ℂ],
        Lens N (fun n => σ (a n)) (fun n => σ (d n)) ℓ (A.projRep ℓ (e σ)) := by
  obtain ⟨e, g, _⟩ := Gallery.exists_unique (shadow B ρ)
  have hdim' := B.isogenous_dual.dim_eq.symm.trans hdim
  refine ⟨B.dual, _, e, hdim', g, fun σ ℓ _ => ⟨two ℓ g σ hdim', ?_⟩⟩
  intro _ v hn hl
  constructor
  · intro s hs
    have hh := MonoidHom.mem_ker.mp ((hb.complex v hn hl).1 hs)
    exact LinearMap.ext fun x => Subtype.ext (DFunLike.congr_fun hh x.val)
  · refine cp_of_es ℓ (B.dual.projRep ℓ (e σ)).ρ (two ℓ g σ hdim')
      (B.dual.soft_projRep ℓ _)
      ⟨qbarConj, trace_proj_conj _ ℓ (g.idem σ)⟩
      (σ.toMonoidHom.comp d) (fun n => σ (a n)) ?_ v hn hl
    intro w hwn hwl
    exact focus ℓ g σ (a w.p) (d w.p.val) _ _
      (glint B ρ _ _ (ht w.p)) (glint B ρ _ _ (hd w.p))
      _ _ (hb.complex w hwn hwl).2

variable {N : ℕ}

/-- Attach a model over ℚ with good-prime Galois compatibility on the
projected Tate modules for all embeddings. -/
structure Stage (a : ℕ → ℂ) (η : DirichletCharacter ℂ N) : Prop where
  finite : FiniteDimensional ℚ (E a)
  mem : etaMem a η
  conjugate (σ : ℂ ≃+* ℂ) : Eigen (σ ∘ a) (η.ringHomComp σ.toRingHom)
  model : ∃ (A : AV ℚ) (ρ : E a →ₐ[ℚ] ℚ ⊗[ℤ] End A.toGS) (e : _),
    A.dim = Module.finrank ℚ (E a) ∧ Gallery ρ e ∧
    ∀ (σ : E a →ₐ[ℚ] ℂ) (ℓ : Primes) [Algebra ℚ_[ℓ] ℂ],
      Lens N (fun n => σ (toE a n)) (fun n => σ (toEta mem (n : ZMod N))) ℓ (A.projRep ℓ (e σ))

theorem stage [NeZero N] {a : ℕ → ℂ} {η : DirichletCharacter ℂ N} (h : Eigen a η) :
    Stage a η := by
  have s := sounds h
  refine ⟨s.finite, s.mem, s.conjugate, ?_⟩
  obtain ⟨B, x, T, D, ρ, hb, hdim, ht, hd⟩ := s.model
  let d : ZMod N →* E a :=
    { toFun := toEta s.mem
      map_one' := Subtype.ext (map_one η)
      map_mul' := fun x y => Subtype.ext (map_mul η x y) }
  have := s.finite
  exact castLens _ d hb hdim ρ ht hd

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute
