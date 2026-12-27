module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CoeffQ
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Cof
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.FrameBuild.FrameBuild
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Conj
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Factors.Factors
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Result
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler

/-!
# Patching hypotheses on elliptic coordinates

Spread (rational and vertical) and latch: no common eigenline by Bore.
Complex conjugation has determinant -1. After choosing a diagonal basis,
pick h moving both conjugation eigenspaces; yields both matrix spanning
and a commutator with no eigenvalue one.

Local polynomial: reverse characteristic of Frobenius on inertia invariants,
by Vp compatibility, also for arithmetic dual via the alternating form.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.PatchImpl

open BSD.P6.Patch Module Filter _root_.Matrix Matrix
open Nat (Primes)
-- private imports: Modular namespace
open Modular

/-! ## Bright label -/

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (E : EC ℚ) {p q : Primes}

private lemma skew {R : Type} [CommRing R] (hd : Fintype.card ι = 2) :
    ∃ J : Matrix ι ι R, IsUnit J ∧ ∀ A, A * J * Aᵀ = A.det • J := by
  let e := Fintype.equivFinOfCardEq hd
  let t := reindexAlgEquiv R R e
  let j : Matrix (Fin 2) (Fin 2) R := !![0,1;-1,0]
  have hu : IsUnit j := (isUnit_iff_isUnit_det _).mpr (by simp [j, det_fin_two])
  refine ⟨_, hu.map t.symm, fun A => ?_⟩
  apply t.injective
  rw [map_mul, map_mul, map_smul, t.apply_symm_apply,
    show t Aᵀ = (t A)ᵀ from rfl,
    ← show (t A).det = A.det from det_reindex_self ..]
  ext k l
  fin_cases k <;> fin_cases l <;>
    simp [j, det_fin_two, mul_apply, Fin.sum_univ_two] <;> ring

private def IntFrame (σ : RepMat Γ ι ℤ_[p]) : Prop :=
  ∃ b : Basis ι ℤ_[p] (E.Tp p), ∀ g, LinearMap.toMatrix b b (E.ρT p g) = σ g

private lemma intFrame (p : Primes) : IntFrame E (E.cof.act p) := E.exists_basis_cof p

private lemma dual (p : Primes) : IntFrame E (arithDual (E.cof.act p)) := by
  obtain ⟨J,hJ,hs⟩ := skew (R := ℤ_[p]) E.card_cof
  obtain ⟨b,hb⟩ := intFrame E p
  obtain ⟨c,hc⟩ := FrameBuild.basis_change b hJ
  refine ⟨c, fun g => ?_⟩
  apply hJ.mul_right_inj.mp
  rw [← hc, hb, arithDual, starM_apply, mul_smul_comm,
    ← show (E.cof.act p g).det = κ p g from E.det_cof_act p g,
    ← smul_mul_assoc, ← hs, mul_assoc (_ * J),
    ← transpose_mul, ← map_mul, inv_mul_cancel, map_one, transpose_one, mul_one]

private lemma rational {σ : RepMat Γ ι ℤ_[p]} (h : IntFrame E σ) :
    ∃ b : Basis ι ℚ_[p] (E.Vp p), ∀ g,
      LinearMap.toMatrix b b (E.ρV p g) = pushM (algebraMap ℤ_[p] ℚ_[p]) σ g := by
  obtain ⟨b,hb⟩ := h
  refine ⟨Algebra.TensorProduct.basis ℚ_[p] b,fun g => ?_⟩
  rw [pushM_apply, ← hb]
  exact LinearMap.toMatrix_baseChange ..

private lemma rotate {R j : Type} [CommRing R] [Fintype j] [DecidableEq j]
    (A : Matrix ι j R) (B : Matrix j ι R) :
    (A*B).charpolyRev = (B*A).charpolyRev := by
  rw [charpolyRev, charpolyRev, Matrix.map_mul, Matrix.map_mul, ← Matrix.smul_mul,
    Matrix.det_one_sub_mul_comm, Matrix.mul_smul]

private lemma coord {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (b : Basis ι k V) (f : End k V) (x : V) :
    LinearMap.toMatrix b b f *ᵥ b.equivFun x = b.equivFun (f x) :=
  LinearMap.toMatrix_mulVec_repr b b f x

private lemma project {k V : Type} [Field k] [AddCommGroup V] [Module k V] [Module.Finite k V]
    (ρ : Representation k Γ V) (τ : RepMat Γ ι k)
    (b : Basis ι k V) (h : ∀ g, LinearMap.toMatrix b b (ρ g) = τ g) (q : Primes) :
    ∃ L : Matrix ι ι k,
      (∀ v : ι → k, Held τ q v → act L v = v) ∧
      (∀ v : ι → k, Held τ q (act L v)) ∧
      (frobPoly true ρ (ratPlace q)).reverse =
        (τ ((ratPlace q).arithFrob⁻¹) * L).charpolyRev := by
  let W := inertiaSpace ρ (ratPlace q).inertia
  obtain ⟨l,hl⟩ := W.subtype.exists_leftInverse_of_injective (by simp)
  have he (x : V) : Held τ q (b.equivFun x) ↔ x ∈ W := by
    simp only [Held, act_eq, ← h, coord, W, mem_inertiaSpace, b.equivFun.injective.eq_iff]
  refine ⟨LinearMap.toMatrix b b (W.subtype ∘ₗ l), ?_, ?_, ?_⟩
  · intro v
    obtain ⟨x,rfl⟩ := b.equivFun.surjective v
    rw [he, act_eq, coord]
    intro hx
    exact congrArg (fun y : W => b.equivFun y.val) (DFunLike.congr_fun hl ⟨x,hx⟩)
  · intro v
    obtain ⟨x,rfl⟩ := b.equivFun.surjective v
    rw [act_eq, coord, he]
    exact (l x).prop
  · let c := finBasis k W
    have e : ρ ((ratPlace q).arithFrob⁻¹) ∘ₗ W.subtype =
        W.subtype ∘ₗ frobOp true ρ (ratPlace q) := rfl
    rw [← h, ← LinearMap.toMatrix_comp, ← LinearMap.comp_assoc, e,
      LinearMap.toMatrix_comp b c b, rotate, ← LinearMap.toMatrix_comp,
      ← LinearMap.comp_assoc, hl, LinearMap.id_comp, ← Matrix.reverse_charpoly,
      LinearMap.charpoly_toMatrix, frobPoly_eq]

private lemma label (hq : q ≠ p) {σ : RepMat Γ ι ℤ_[p]} (h : IntFrame E σ) :
    Label σ q (E.localPoly p q) := by
  obtain ⟨b,hb⟩ := rational E h
  unfold Label; dsimp only
  rw [E.map_localPoly hq, ← reverse_map, E.eulerCompatible.map_eulerQ_padic q p hq.symm]
  exact project _ _ _ hb q

theorem patch_bright (hq : q ≠ p) :
    Bright (E.cof.act p) q (E.localPoly p q) :=
  ⟨E.coeff_zero_localPoly p q, E.localPoly_coprime hq,
    label E hq (intFrame E p), label E hq (dual E p)⟩

private lemma unram (hq : q ≠ p) {σ : RepMat Γ ι ℤ_[p]} (h : IntFrame E σ) :
    (∀ g ∈ (ratPlace q).inertia, σ g = 1) ↔ E.degree q = 2 := by
  obtain ⟨b,hb⟩ := rational E h
  rw [Factors.full_iff E hq.symm]
  refine forall_congr' fun g => imp_congr_right fun _ => ?_
  rw [MonoidHom.mem_ker, ← (LinearMap.toMatrix b b).injective.eq_iff,
    hb, LinearMap.toMatrix_one]
  symm
  refine map_eq_one_iff (algebraMap ℤ_[p] ℚ_[p]).mapMatrix ?_
  intro A B e
  ext i j
  exact IsFractionRing.injective _ _ (congrArg (fun M => M i j) e)

theorem cof_unram_iff (hq : q ≠ p) :
    (∀ g ∈ (ratPlace q).inertia, E.cof.act p g = 1) ↔ E.degree q = 2 :=
  unram E hq (intFrame E p)

theorem cof_dual_unram (hq : q ≠ p) (hd : E.degree q = 2) :
    ∀ g ∈ (ratPlace q).inertia, arithDual (E.cof.act p) g = 1 :=
  (unram E hq (dual E p)).mpr hd

/-! ## Spanning test -/

variable {k : Type} [Field k]

private structure Large (k : Type) [Field k] {A : Type} [Ring A] [Algebra k A]
    (r : Γ →* A) : Prop where
  span : Submodule.span k (Set.range r) = ⊤
  arch : ∀ a : k, a • r qbarConj ≠ 1
  comm : ∃ g, IsUnit (r (qbarConj * g * qbarConj⁻¹ * g⁻¹) - 1)

private lemma pull {A B : Type} [Ring A] [Ring B] [Algebra k A] [Algebra k B]
    (e : A ≃ₐ[k] B) (r : Γ →* A) (s : Γ →* B)
    (he : ∀ g, e (r g) = s g) (hs : Large k s) : Large k r := by
  constructor
  · apply top_unique
    have sub : (⊤ : Submodule k B) ≤ (Submodule.span k (Set.range r)).comap e.symm.toLinearMap := by
      rw [← hs.span, Submodule.span_le]
      rintro _ ⟨g,rfl⟩
      change e.symm (s g) ∈ Submodule.span k (Set.range r)
      rw [← he, e.symm_apply_apply]
      exact Submodule.subset_span ⟨_,rfl⟩
    intro x _
    obtain ⟨y,rfl⟩ := e.symm.surjective x
    exact sub (show y ∈ (⊤ : Submodule k B) from Submodule.mem_top)
  · intro a ha
    apply hs.arch a
    rw [← he, ← map_smul, ha, map_one]
  · obtain ⟨g,hg⟩ := hs.comm
    refine ⟨g,?_⟩
    rw [← he] at hg
    simpa using hg.map e.symm

private def NoLine (r : RepMat Γ ι k) : Prop :=
  ∀ v : ι → k, (∀ g, ∃ a : k, r g *ᵥ v = a • v) → v = 0

private lemma moving {r : RepMat Γ (Fin 2) k} (hr : NoLine r) :
    ∃ g, r g 0 1 ≠ 0 ∧ r g 1 0 ≠ 0 := by
  obtain ⟨x,hx⟩ : ∃ x, r x 0 1 ≠ 0 := by
    by_contra! h
    refine one_ne_zero (congrFun (hr ![0,1] ?_) 1)
    intro g
    refine ⟨r g 1 1, ?_⟩
    ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, h]
  obtain ⟨y,hy⟩ : ∃ y, r y 1 0 ≠ 0 := by
    by_contra! h
    refine one_ne_zero (congrFun (hr ![1,0] ?_) 0)
    intro g
    refine ⟨r g 0 0, ?_⟩
    ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, h]
  by_cases hx' : r x 1 0 ≠ 0
  · exact ⟨x,hx,hx'⟩
  by_cases hy' : r y 0 1 ≠ 0
  · exact ⟨y,hy',hy⟩
  push Not at hx' hy'
  have d (g) : (r g).det ≠ 0 :=
    ((isUnit_iff_isUnit_det _).mp ((Group.isUnit g).map r)).ne_zero
  have dx := d x
  have dy := d y
  simp [det_fin_two,hx',hy'] at dx dy
  exact ⟨x*y, by simp [Matrix.mul_apply, Fin.sum_univ_two, hx',hy',hx,hy,dx,dy]⟩

private lemma diag_span (h2 : (2 : k) ≠ 0)
    (V : Submodule k (Mat k)) (h1 : 1 ∈ V) (hc : signMat k ∈ V)
    (A : Mat k) (h : A 0 1 = 0) (h' : A 1 0 = 0) : A ∈ V := by
  have he : A = ((A 0 0 + A 1 1) / 2) • 1 + ((A 0 0 - A 1 1) / 2) • signMat k := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [signMat,h,h'] <;> field_simp <;> ring
  rw [he]
  exact V.add_mem (V.smul_mem _ h1) (V.smul_mem _ hc)

private lemma large_sign {r : RepMat Γ (Fin 2) k} (hr : NoLine r) (h2 : (2:k) ≠ 0)
    (hc : r qbarConj = signMat k) :
    Large k r := by
  obtain ⟨g,hg,ht⟩ := moving hr
  constructor
  · apply top_unique
    intro A _
    let V := Submodule.span k (Set.range r)
    have rv (x) : r x ∈ V := Submodule.subset_span ⟨_,rfl⟩
    let B : Mat k :=
      ((A 0 1 / r g 0 1 + A 1 0 / r g 1 0) / 2) • r g +
      ((A 0 1 / r g 0 1 - A 1 0 / r g 1 0) / 2) • r (qbarConj * g)
    rw [← sub_add_cancel A B]
    refine V.add_mem (diag_span h2 V (by simpa using rv 1) (hc ▸ rv qbarConj) _ ?_ ?_)
      (V.add_mem (V.smul_mem _ (rv _)) (V.smul_mem _ (rv _)))
    all_goals
      simp only [B, map_mul, hc, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.mul_apply, Fin.sum_univ_two]
      simp [signMat]
      field_simp
      ring
  · intro a ha
    rw [hc] at ha
    have e := congrArg (fun M => M 0 0 + M 1 1) ha
    apply h2
    simpa [signMat, one_add_one_eq_two] using e.symm
  · have hd : (r qbarConj * r g - r g * r qbarConj).det =
        2 * 2 * r g 0 1 * r g 1 0 := by
      rw [hc]
      simp only [det_fin_two, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
      simp [signMat]
      ring
    have hu : IsUnit (r qbarConj * r g - r g * r qbarConj) := by
      rw [isUnit_iff_isUnit_det, hd]; simp [h2,hg,ht]
    have hc' := hu.mul ((Group.isUnit (qbarConj⁻¹ * g⁻¹)).map r)
    rw [sub_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
      mul_assoc g, mul_inv_cancel_left, mul_inv_cancel, map_one, ← mul_assoc] at hc'
    exact ⟨g,hc'⟩

private def NoEigen {V : Type} [AddCommGroup V] [Module k V] (ρ : Γ →* End k V) : Prop :=
  ∀ x : V, (∀ g, ∃ a : k, ρ g x = a • x) → x = 0

private lemma to_matrix {V : Type} [AddCommGroup V] [Module k V]
    (ρ : Γ →* End k V) (h : NoEigen ρ) (b : Basis ι k V)
    (r : RepMat Γ ι k) (hr : ∀ g, LinearMap.toMatrix b b (ρ g) = r g) :
    NoLine r := by
  intro v hv
  obtain ⟨x,rfl⟩ := b.equivFun.surjective v
  rw [h x, map_zero]
  intro g
  obtain ⟨a,ha⟩ := hv g
  rw [← hr, coord, ← map_smul] at ha
  exact ⟨a, b.equivFun.injective ha⟩

private lemma large_linear {V : Type} [AddCommGroup V] [Module k V]
    (ρ : Γ →* End k V) (h : NoEigen ρ) (b : Basis (Fin 2) k V)
    (hd : LinearMap.det (ρ qbarConj) = -1) (h2 : (2:k) ≠ 0) :
    Large k ρ := by
  have hs : LinearMap.toMatrix b b (ρ qbarConj) * LinearMap.toMatrix b b (ρ qbarConj) = 1 := by
    rw [← LinearMap.toMatrix_mul, ← map_mul, qbarConj_mul_qbarConj, map_one,
      LinearMap.toMatrix_one]
  obtain ⟨U,hU,hc⟩ := FrameBuild.sign_diagonal hs (by rwa [LinearMap.det_toMatrix])
    (isUnit_iff_ne_zero.mpr h2)
  obtain ⟨c,he⟩ := FrameBuild.basis_change b hU
  let e := LinearMap.toMatrixAlgEquiv c
  refine pull e ρ (e.toMonoidHom.comp ρ) (fun _ => rfl) ?_
  refine large_sign (to_matrix ρ h c _ (fun _ => rfl)) h2 ?_
  exact hU.mul_right_inj.mp ((he _).symm.trans hc)

private lemma large_matrix {r : RepMat Γ ι k} (hi : Fintype.card ι = 2)
    (hr : NoLine r) (hd : (r qbarConj).det = -1) (h2 : (2:k) ≠ 0) :
    Large k r := by
  let e : Matrix ι ι k ≃ₐ[k] End k (ι → k) := Matrix.toLinAlgEquiv'
  refine pull e r (e.toMonoidHom.comp r)
    (fun _ => rfl) (large_linear _ hr ?_ ?_ h2)
  · exact (Pi.basisFun _ _).reindex (Fintype.equivFinOfCardEq hi)
  · exact (LinearMap.det_toLin' _).trans hd

private lemma large_push {i : ℤ_[p] →+* k} (h2 : (2:k) ≠ 0)
    (h : NoLine (pushM i (E.cof.act p))) :
    Large k (pushM i (E.cof.act p)) := by
  refine large_matrix E.card_cof h ?_ h2
  rw [pushM_apply]
  change (i.mapMatrix _).det = _
  rw [← RingHom.map_det, E.det_cof_act, cyc_qbarConj]
  simp

private lemma large_Q (p : Primes) :
    Large ℚ_[p] (pushM (algebraMap ℤ_[p] ℚ_[p]) (E.cof.act p)) := by
  obtain ⟨b,hb⟩ := rational E (intFrame E p)
  exact large_push E (by norm_num) (to_matrix (E.ρV p) (E.no_eigen_Vp p) b _ hb)

open TorScope in
private lemma large_mod : ∀ᶠ p : Primes in cofinite, 5 ≤ p.val ∧
    Large (ZMod p) (pushM PadicInt.toZMod (E.cof.act p)) := by
  have hp : ∀ᶠ p : Primes in cofinite, 5 ≤ p.val :=
    (Set.finite_Iio 5).preimage (Subtype.val_injective.injOn) |>.subset
      (fun _ h => lt_of_not_ge h)
  filter_upwards [E.eventually_no_eigen_mod, hp] with p hn hp
  refine ⟨hp, large_push E ?_ ?_⟩
  · rw [← Nat.cast_ofNat, Ne, CharP.cast_eq_zero_iff _ p]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  obtain ⟨b,hb⟩ := intFrame E p
  obtain ⟨e,he⟩ := FrameBuild.torsion b
  intro v hv
  apply e.injective
  rw [map_zero]
  apply Subtype.ext
  refine hn (e v).val (e v).prop (fun g => ?_)
  obtain ⟨a,ha⟩ := hv g
  refine ⟨a.val,?_⟩
  refine (he g v).symm.trans ?_
  rw [pushM_apply, ← hb] at ha
  rw [ha, show a • v = a.val • v by
    rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val], map_nsmul]
  rfl

/-! ## Frame and vertical -/

theorem patch_frame {S : Finset Primes} (hp : p ∈ S)
    (h : ∀ q ∉ S, E.degree q = 2) (a : ℤ_[p]) :
    Frame S (E.cof.act p) (E.localPoly p) a where
  pos := by rw [E.card_cof]; decide
  le := E.card_cof.le
  mem := hp
  ready :=
    { continuous := E.cof.continuous_act _
      quiet := fun q hq =>
        (cof_unram_iff E (fun e : q = p => hq (e ▸ hp))).mpr (h q hq) }
  bright _ _ := patch_bright E
  spread := ⟨(large_Q E p).span, (large_Q E p).arch _⟩

theorem patch_vertical :
    ∀ᶠ p : Primes in cofinite, ∀ a : ℤ_[p], Vertical (E.cof.act p) a := by
  filter_upwards [large_mod E] with p hp
  exact fun _ => ⟨hp.2.span,hp.2.arch _⟩

private lemma test {i : ℤ_[p] →+* k} (h : Large k (pushM i (E.cof.act p))) :
    ∃ g : GalAbs ℚ, i (E.cof.act p (qbarConj * g * qbarConj⁻¹ * g⁻¹) - 1).det ≠ 0 := by
  obtain ⟨g,hg⟩ := h.comm
  refine ⟨g,?_⟩
  rw [RingHom.map_det, map_sub, map_one]
  exact ((isUnit_iff_isUnit_det _).mp hg).ne_zero

theorem exists_comm_det (p : Primes) :
    ∃ h : GalAbs ℚ, (E.cof.act p (qbarConj * h * qbarConj⁻¹ * h⁻¹) - 1).det ≠ 0 := by
  obtain ⟨h,hh⟩ := test E (large_Q E p)
  exact ⟨h,fun e => hh (by rw [e, map_zero])⟩

theorem exists_comm_unit :
    ∀ᶠ p : Primes in cofinite, ∃ h : GalAbs ℚ,
      IsUnit (E.cof.act p (qbarConj * h * qbarConj⁻¹ * h⁻¹) - 1).det := by
  filter_upwards [large_mod E] with p hp
  obtain ⟨h,hh⟩ := test E hp.2
  refine ⟨h,?_⟩
  rw [PadicInt.isUnit_iff]
  exact le_antisymm (PadicInt.norm_le_one _) (not_lt.mp ((red_eq_zero _).not.mp hh))

theorem patch_latch (p : Primes) : Latch (E.cof.act p) := by
  obtain ⟨h,hh⟩ := exists_comm_det E p
  refine ⟨qbarConj * h * qbarConj⁻¹ * h⁻¹, ?_, ?_⟩
  · rw [map_mul, map_mul, map_mul, mul_comm (κ p qbarConj), mul_assoc (κ p h),
      ← map_mul, mul_inv_cancel, map_one, mul_one, ← map_mul, mul_inv_cancel, map_one]
  · rwa [← neg_sub, det_neg, E.card_cof, neg_one_sq, one_mul]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.PatchImpl
