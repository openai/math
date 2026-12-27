module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.FrameDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Big
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.FrameLocal.FrameLocal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Conj
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Cof
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Continuous

/-!
# Choosing elliptic frames

Coordinates in any basis give a frame. Reduction identifies the torsion
representation (also higher powers). For odd p we can normalize complex
conjugation as signMat. If desired we can obtain any prescribed normalized
residual that realizes the torsion.

The normalization uses averaging over the order-two action on
intertwiners; we only need invertibility over the residue field.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.FrameBuild

open Common Function Module _root_.Matrix Matrix
open Nat (Primes)
open TorScope

variable {E : EC ℚ} {p : Primes}

section Tor

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma quotient {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A →+ B) (g : A →+ C) (hf : Surjective f) (hg : Surjective g)
    (h : ∀ x, f x = 0 ↔ g x = 0) :
    ∃ e : B ≃+ C, ∀ x, e (f x) = g x := by
  obtain ⟨s,hs⟩ := hf.hasRightInverse
  have he (x : A) : g (s (f x)) = g x := by
    rw [← sub_eq_zero, ← map_sub, ← h, map_sub, hs, sub_self]
  let F : B →+ C :=
    { toFun := fun b => g (s b)
      map_zero' := (h _).mp (hs 0)
      map_add' := by
        intro b b'
        obtain ⟨x,rfl⟩ := hf b
        obtain ⟨y,rfl⟩ := hf b'
        rw [← map_add, he, he, he, map_add] }
  refine ⟨AddEquiv.ofBijective F ⟨?_,?_⟩, he⟩
  · rw [injective_iff_map_eq_zero]
    intro b hb
    exact (hs b).symm.trans ((h _).mpr hb)
  · intro c
    obtain ⟨x,rfl⟩ := hg c
    exact ⟨f x, he x⟩

private theorem torsion_aux {d n : ℕ} (he : d = p.val ^ n)
    (r : ℤ_[p] →+* ZMod d) (hr : RingHom.ker r = Ideal.span {(d:ℤ_[p])})
    (b : Basis ι ℤ_[p] (E.Tp p)) :
    ∃ e : (ι → ZMod d) ≃+ Tor E d, ∀ (g : Gℚ) v,
      (e (((LinearMap.toMatrix b b (E.ρT p g)).map r) *ᵥ v)).val = g • (e v).val := by
  subst d
  let f : E.Tp p →+ (ι → ZMod (p.val^n)) :=
    { toFun := fun x => r ∘ b.equivFun x
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp }
  have hf : Surjective f := by
    intro v
    obtain ⟨x,hx⟩ := b.equivFun.surjective (fun i => ↑(v i).val)
    refine ⟨x, funext fun i => ?_⟩
    change r (b.equivFun x i) = _
    rw [hx, map_natCast, ZMod.natCast_zmod_val]
  have hz (x : E.Tp p) : f x = 0 ↔ Tate.proj n x = 0 := by
    rw [Subtype.ext_iff, Tate.proj_val]
    change _ ↔ x n = 0
    rw [Tate.apply_eq_zero_iff]
    constructor
    · intro h
      have hd (i : ι) : (↑(p.val^n) : ℤ_[p]) ∣ b.equivFun x i := by
        rw [← Ideal.mem_span_singleton, ← hr, RingHom.mem_ker]
        exact congrFun h i
      choose y hy using hd
      refine ⟨b.equivFun.symm y, b.equivFun.injective ?_⟩
      funext i
      rw [map_nsmul, LinearEquiv.apply_symm_apply, Pi.smul_apply, nsmul_eq_mul, hy]
    · rintro ⟨y,rfl⟩
      funext i
      rw [map_nsmul, Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul, Pi.zero_apply]
  obtain ⟨e,he⟩ := quotient f (Tate.proj n) hf (E.surjective_proj p n) hz
  refine ⟨e, fun g v => ?_⟩
  obtain ⟨x,rfl⟩ := hf v
  have hw : (LinearMap.toMatrix b b (E.ρT p g)).map r *ᵥ f x = f (E.ρT p g x) := by
    funext i
    rw [show f x = r ∘ b.repr x from rfl, ← RingHom.map_mulVec,
      LinearMap.toMatrix_mulVec_repr]
    rfl
  rw [hw, he, he]
  rfl

theorem torsion_power (b : Basis ι ℤ_[p] (E.Tp p)) (n : ℕ) :
    ∃ e : (ι → ZMod (p.val ^ n)) ≃+ Tor E (p.val ^ n), ∀ (g : Gℚ) v,
      (e ((LinearMap.toMatrix b b (E.ρT p g)).map (PadicInt.toZModPow n) *ᵥ v)).val =
        g • (e v).val :=
  torsion_aux rfl _ (by rw [PadicInt.ker_toZModPow, Nat.cast_pow]) b

theorem torsion (b : Basis ι ℤ_[p] (E.Tp p)) :
    ∃ e : (ι → ZMod p) ≃+ Tor E p, ∀ (g : Gℚ) v,
      (e ((LinearMap.toMatrix b b (E.ρT p g)).map PadicInt.toZMod *ᵥ v)).val =
        g • (e v).val :=
  torsion_aux (pow_one _).symm _ (by rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p]) b

theorem realizes {ρ : GRep Gℚ ℤ_[p]} (h : Framed E p ρ) :
    Realizes E p (ρ.extend (ZMod p)) := by
  obtain ⟨b,hb⟩ := h
  obtain ⟨e,he⟩ := torsion b
  refine ⟨e, fun g v => ?_⟩
  rw [GRep.extend_apply, ← hb]
  exact he g v

end Tor

section Intertwine

theorem intertwine {d : ℕ} {I : Type*} {A B : I → Mat (ZMod d)}
    (f : (Fin 2 → ZMod d) ≃+ (Fin 2 → ZMod d))
    (h : ∀ i v, A i *ᵥ f v = f (B i *ᵥ v)) :
    ∃ U : Mat (ZMod d), IsUnit U ∧ ∀ i, A i * U = U * B i := by
  refine ⟨LinearMap.toMatrix' (f.toAddMonoidHom.toZModLinearMap d), ?_, ?_⟩
  · rw [← mulVec_surjective_iff_isUnit]
    intro v
    refine ⟨f.symm v, ?_⟩
    rw [LinearMap.toMatrix'_mulVec]
    exact f.apply_symm_apply _
  · intro i
    apply ext_of_mulVec_single
    intro j
    rw [← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
    exact h i _

private lemma related {r s : GRep Gℚ (ZMod p)}
    (hr : Realizes E p r) (hs : Realizes E p s) :
    ∃ U : Mat (ZMod p), IsUnit U ∧ ∀ g, r g * U = U * s g := by
  obtain ⟨e,he⟩ := hr
  obtain ⟨f,hf⟩ := hs
  refine intertwine (f.trans e.symm) fun g v => ?_
  apply e.injective
  apply Subtype.ext
  rw [he, AddEquiv.trans_apply, AddEquiv.trans_apply, AddEquiv.apply_symm_apply,
    AddEquiv.apply_symm_apply, hf]

end Intertwine

theorem basis_change {R ι M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Fintype ι] [DecidableEq ι]
    (b : Basis ι R M) {U : Matrix ι ι R} (hU : IsUnit U) :
    ∃ c : Basis ι R M, ∀ f : End R M,
      LinearMap.toMatrix b b f * U = U * LinearMap.toMatrix c c f := by
  let u := (LinearMap.toMatrixAlgEquiv b).symm U
  have hu : IsUnit u := hU.map _
  let e := LinearEquiv.ofBijective u ((End.isUnit_iff _).mp hu)
  have he : LinearMap.toMatrix (b.map e) b LinearMap.id = U := by
    calc
      _ = LinearMap.toMatrix b b u := by
        ext
        rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, Basis.map_apply]
        rfl
      _ = U := (LinearMap.toMatrixAlgEquiv b).apply_symm_apply U
  refine ⟨b.map e, fun f => ?_⟩
  rw [← he, ← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp]
  rfl

section Sign

variable {R : Type*} [CommRing R]

private lemma sign_sq : signMat R * signMat R = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [signMat, Matrix.mul_apply, Fin.sum_univ_two]

private def project (C A : Mat R) := A + C * A * signMat R

private lemma project_comm {C : Mat R} (hc : C*C = 1) (A : Mat R) :
    C * project C A = project C A * signMat R := by
  rw [project, mul_add, ← mul_assoc, ← mul_assoc, hc, one_mul, add_mul, mul_assoc (C*A),
    sign_sq, mul_one, add_comm]

theorem sign_diagonal [IsLocalRing R] {C : Mat R} (hc : C*C = 1) (hd : C.det = -1)
    (h2 : IsUnit (2:R)) :
    ∃ U : Mat R, IsUnit U ∧ C * U = U * signMat R := by
  let B : Mat R := !![0,1;1,0]
  have h : (project C 1).det + -(project C B).det = 2*2 := by
    simp [B, project, signMat, det_fin_two, mul_apply, Fin.sum_univ_two]
    rw [det_fin_two] at hd
    linear_combination -2 * hd
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add (h.symm ▸ h2.mul h2 :
      IsUnit ((project C 1).det + -(project C B).det)) with ha|hb
  · exact ⟨_, (isUnit_iff_isUnit_det _).mpr ha, project_comm hc _⟩
  · exact ⟨project C B, (isUnit_iff_isUnit_det _).mpr (by simpa only [neg_neg] using hb.neg), project_comm hc _⟩

end Sign

private theorem of_rep {M : Type} [AddCommGroup M] [Module ℤ_[p] M]
    [TopologicalSpace M] [IsModuleTopology ℤ_[p] M]
    (b : Basis (Fin 2) ℤ_[p] M) (r : Representation ℤ_[p] Gℚ M)
    (h : Continuous (fun x : Gℚ × M => r x.1 x.2)) :
    ∃ ρ : GRep Gℚ ℤ_[p], ∀ g, LinearMap.toMatrix b b (r g) = ρ g := by
  refine ⟨{ __ := (LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp r
            continuous_toFun := ?_ }, fun _ => rfl⟩
  apply continuous_matrix
  intro i j
  change Continuous (fun g => LinearMap.toMatrix b b (r g) i j)
  simp_rw [LinearMap.toMatrix_apply]
  exact (IsModuleTopology.continuous_of_linearMap (b.coord i)).comp
    (h.comp (continuous_id.prodMk (continuous_const (y := b j))))

private theorem from_basis (b : Basis (Fin 2) ℤ_[p] (E.Tp p)) :
    ∃ ρ : GRep Gℚ ℤ_[p], ∀ g, LinearMap.toMatrix b b (E.ρT p g) = ρ g :=
  of_rep b _ (E.TpRep p).cont

variable {ρ : GRep Gℚ ℤ_[p]}

private theorem exists_framed_aux (E : EC ℚ) (p : Primes) : ∃ ρ, Framed E p ρ := by
  obtain ⟨ρ,hρ⟩ := from_basis (finBasisOfFinrankEq _ _ (E.finrank_Tp_eq_two p))
  exact ⟨ρ,_,hρ⟩

theorem change_basis (h : Framed E p ρ) {U : Mat ℤ_[p]} (hU : IsUnit U) :
    ∃ σ, Framed E p σ ∧ ∀ g, ρ g * U = U * σ g := by
  obtain ⟨b,hb⟩ := h
  obtain ⟨c,hc⟩ := basis_change b hU
  obtain ⟨σ,hσ⟩ := from_basis c
  exact ⟨σ,⟨c,hσ⟩,fun g => by rw [← hb, ← hσ, hc]⟩

private theorem unit_red {x : ℤ_[p]} (h : algebraMap ℤ_[p] (ZMod p) x ≠ 0) : IsUnit x := by
  rw [PadicInt.isUnit_iff]
  exact le_antisymm (PadicInt.norm_le_one _) (not_lt.mp ((red_eq_zero x).not.mp h))

private theorem two_ne (hp : 2 < p.val) : (2 : ZMod p) ≠ 0 := by
  rw [← Nat.cast_ofNat, Ne, CharP.cast_eq_zero_iff _ p]
  exact Nat.not_dvd_of_pos_of_lt (by decide) hp

private lemma square :
    ρ qbarConj * ρ qbarConj = 1 := by rw [← map_mul, qbarConj_mul_qbarConj, map_one]

theorem exists_framed (E : EC ℚ) (p : Primes) :
    ∃ ρ, Framed E p ρ ∧ (2 < p.val → ρ qbarConj = signMat _) := by
  obtain ⟨ρ,h⟩ := exists_framed_aux E p
  by_cases hp : 2 < p.val
  swap
  · exact ⟨ρ,h,fun ha => (hp ha).elim⟩
  have hd : (ρ qbarConj).det = -1 := by
    rw [FrameLocal.cyclo h, cyc_qbarConj]; rfl
  obtain ⟨U,hU,hc⟩ := sign_diagonal square hd (unit_red (by rw [map_ofNat]; exact two_ne hp))
  obtain ⟨σ,hσ,hu⟩ := change_basis h hU
  exact ⟨σ,hσ,fun _ => hU.mul_right_inj.mp ((hu qbarConj).symm.trans hc)⟩

theorem realize_restore {X : Start p} (hx : Realizes E p X.r) :
    ∃ σ, Framed E p σ ∧ X.Restore σ := by
  obtain ⟨ρ,h⟩ := exists_framed_aux E p
  obtain ⟨M,hM,hr⟩ := related (realizes h) hx
  let A : Mat ℤ_[p] := M.map fun x => x.val
  let π := (algebraMap ℤ_[p] (ZMod p)).mapMatrix (m := Fin 2)
  let U := project (ρ qbarConj) A
  have ha : π A = M := by
    ext i j
    change algebraMap _ _ (↑(M i j).val : ℤ_[p]) = M i j
    rw [map_natCast, ZMod.natCast_zmod_val]
  have hm : π U = M + M := by
    rw [show U = A + _ from rfl, map_add, map_mul, map_mul, ha]
    have hs : π (signMat _) = signMat _ := signMat_map _
    change M + ((ρ.extend (ZMod p)) qbarConj * M) * _ = _
    rw [hr, X.conj, hs, mul_assoc, sign_sq, mul_one]
  have hu : IsUnit U := by
    rw [isUnit_iff_isUnit_det]
    apply unit_red
    rw [RingHom.map_det]
    change (π U).det ≠ 0
    rw [hm, ← two_smul (ZMod p) M, det_smul]
    exact mul_ne_zero (pow_ne_zero _ X.two_ne) ((isUnit_iff_isUnit_det _).mp hM).ne_zero
  obtain ⟨σ,hσ,he⟩ := change_basis h hu
  refine ⟨σ,hσ,FrameLocal.cyclo hσ,
    hu.mul_right_inj.mp ((he _).symm.trans (project_comm square A)), ?_⟩
  refine ContinuousMonoidHom.ext fun g => ?_
  apply (hu.map π).mul_right_inj.mp
  change π U * π (σ g) = _
  rw [← map_mul, ← he, map_mul, hm, mul_add, add_mul]
  rw [show π (ρ g) = ρ.extend (ZMod p) g from rfl, hr]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.FrameBuild
