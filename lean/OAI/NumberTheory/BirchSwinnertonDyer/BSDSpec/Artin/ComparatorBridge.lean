module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Artin.Artin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.P1Signed
import OAI.NumberTheory.BirchSwinnertonDyer.Representation.Character
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Factor
import OAI.NumberTheory.BirchSwinnertonDyer.Arch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Continue
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.InterpolationMain

/-! # Proof of the standalone statement

For prolongations and arithmetic Frobenius we reuse and adapt work
in `OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Factor`, here with arithmetic not geometric convention.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Artin

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open NumberField BSD BSD.Common BSD.P1

variable {K : Type} [Field K] [NumberField K]

section finite

variable [Places K]

def prolonged (v : FPlace K) : Prolong v.toPrime where
  __ := Abelian.Prolong.canon v

omit [Places K] in
def ab {v : FinitePrime K} (w : Prolong v) : Abelian.Prolong v where
  __ := w

theorem prolonged_arithmetic (v : FPlace K) : arithmetic (prolonged v) v.arithFrob :=
  Abelian.Prolong.canon_arithmetic v

theorem prolonged_inertia (v : FPlace K) (σ) :
    inertia (prolonged v) σ ↔ σ ∈ v.inertia :=
  Abelian.Prolong.canon_inertia v σ

theorem arithmetic_exists (v : FPlace K) (w : Prolong v.toPrime) : ∃ σ, arithmetic w σ :=
  Abelian.Prolong.exists_arithmetic v (ab w)

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (G K) V) (v : FPlace K)

def fct (s : ℂ) :=
  (LinearMap.det (1 - ((q v.toPrime : ℂ) ^ (-s)) • frobOp false ρ v))⁻¹

lemma euler_fct (w : Prolong v.toPrime) (τ) (hτ : arithmetic w τ) :
    ∃ (W : Submodule ℂ V) (F : Module.End ℂ W),
      (∀ x, x ∈ W ↔ ∀ g, inertia w g → ρ g x = x) ∧
      (∀ x : W, (F x : V) = ρ τ x) ∧
      (∀ s, fct ρ v s = (LinearMap.det (1 - ((q v.toPrime : ℂ) ^ (-s)) • F))⁻¹) := by
  obtain ⟨σ,h⟩ := Abelian.Prolong.conjugate v (ab w)
  let W := (inertiaSpace ρ v.inertia).comap (ρ σ)
  let e : V ≃ₗ[ℂ] V :=
    { ρ σ with invFun := ρ (σ⁻¹), left_inv := ρ.inv_self_apply σ, right_inv := ρ.self_inv_apply σ }
  let f : W ≃ₗ[ℂ] inertiaSpace ρ v.inertia := e.ofSubmodule' _
  refine ⟨W, f.symm.conj (frobOp false ρ v), ?_, ?_, ?_⟩
  · intro x
    rw [Submodule.mem_comap, mem_inertiaSpace]
    have hm (τ) : inertia w τ ↔ σ * τ * σ⁻¹ ∈ v.inertia :=
      Abelian.Prolong.inertia_iff v (ab w) h τ
    simp_rw [hm]
    conv_lhs => rw [Function.Surjective.forall (MulAut.conj σ).surjective]
    simp only [MulAut.conj_apply, map_mul, Module.End.mul_apply, Representation.inv_self_apply]
    have hi : Function.Injective (ρ σ) := e.injective
    simp [hi.eq_iff]
  · intro x
    let y := frobOp false ρ v (f x)
    have hmem := (Abelian.Prolong.arithmetic_iff v (ab w) h _).mp hτ
    have he := (mem_inertiaSpace _ _).mp y.prop _ hmem
    change ρ _ (ρ v.arithFrob (ρ σ (x : V))) = _ at he
    simp only [map_mul, Module.End.mul_apply, Representation.inv_self_apply] at he
    change ρ σ (ρ τ x) = (y : V) at he
    change ρ σ⁻¹ (y : V) = _
    rw [← he, Representation.inv_self_apply]
  · intro s
    rw [fct, ← LinearMap.det_conj _ f.symm]
    congr 2
    ext x
    simp

theorem finite_eq (D : Factors ρ) (s : ℂ) :
    D.finite v.toPrime s = fct ρ v s := by
  obtain ⟨W,F',hW,hF,e⟩ := D.euler _ _ (prolonged_arithmetic v)
  have : W = inertiaSpace ρ v.inertia := by
    ext; simp [hW, prolonged_inertia]
  subst W
  have he : F' = frobOp false ρ v := LinearMap.ext fun x => Subtype.ext (hF x)
  rw [e, he, fct]

end finite

section arch

variable [Places K] (v : IPlace K)

lemma vclosure (x : K) : ‖v.complexClosure (algebraMap _ _ x)‖ = v.toInfinite x := by
  rw [v.complexClosure_algebraMap, v.norm_complexEmbedding]

lemma conjugation_conj (hv : v.IsReal) : conjugation v.toInfinite v.conj :=
  ⟨v.complexClosure.toRingHom, vclosure v, v.conj_spec hv⟩

lemma conjugate (hv : v.IsReal) {σ} (hc : conjugation v.toInfinite σ) :
    ∃ τ : G K, σ = τ⁻¹ * v.conj * τ := by
  obtain ⟨j,hj,hs⟩ := hc
  let r := j.comp (algebraMap K (AlgebraicClosure K))
  have hr : r = v.complexEmbedding := by
    have h : InfinitePlace.mk r = InfinitePlace.mk v.complexEmbedding := by
      ext x; exact (hj x).trans (v.norm_complexEmbedding x).symm
    refine (InfinitePlace.mk_eq_iff.mp h).elim id fun e => ?_
    rw [← e]
    ext x
    exact (congrArg j (σ.commutes x)).symm.trans (hs _)
  let := v.complexEmbedding.toAlgebra
  let f : AlgebraicClosure K →ₐ[K] ℂ :=
    { v.complexClosure.toRingHom with commutes' := v.complexClosure_algebraMap }
  let g : AlgebraicClosure K →ₐ[K] ℂ := { j with commutes' := DFunLike.congr_fun hr }
  obtain ⟨τ,ht⟩ := exists_gal_precomp f g
  change ∀ x, v.complexClosure (τ x) = j x at ht
  refine ⟨τ, ?_⟩
  rw [mul_assoc, eq_inv_mul_iff_mul_eq]
  ext x
  apply v.complexClosure.injective
  change v.complexClosure _ = v.complexClosure _
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, v.conj_spec hv, ht, hs, ht]
  rfl

lemma arch_eq (A : ArtinRep K) (hv : v.IsReal) (σ) (hc : conjugation v.toInfinite σ) :
    A.dPlusAt v = Module.finrank ℂ (1 - A.ρ σ).ker ∧
    A.dMinusAt v = Module.finrank ℂ (1 + A.ρ σ).ker := by
  obtain ⟨τ,e⟩ := conjugate v hv hc
  have h : (A.ρ σ)^2 = 1 := by
    rw [← map_pow, e, show (τ⁻¹ * v.conj * τ)^2 = τ⁻¹ * v.conj^2 * τ by simp [sq, mul_assoc],
      v.conj_sq, mul_one, inv_mul_cancel, map_one]
  have ht : A.character v.conj = LinearMap.trace ℂ A (A.ρ σ) := by
    change _ = A.ρ.character σ
    rw [e]
    simpa using (A.ρ.char_conj v.conj (τ⁻¹)).symm
  constructor <;> apply Nat.cast_injective (R := ℂ)
  · rw [ArtinRep.even_dim _ h, A.dPlusAt_eq, ht]
  · rw [← sub_neg_eq_add, ArtinRep.even_dim _ (by rw [neg_sq]; exact h), map_neg,
      A.dMinusAt_real _ hv, ht, ← sub_eq_add_neg]

end arch

section general

variable [Places K] (A : ArtinRep K)

def data : Factors A.ρ where
  finite v := fct A.ρ (FPlace.equivPrime.symm v)
  euler := by
    intro v
    obtain ⟨v,rfl⟩ := FPlace.equivPrime.surjective v
    simp_rw [Equiv.symm_apply_apply]
    exact euler_fct A.ρ v
  plus v := A.dPlusAt (IPlace.equivInfinite.symm v)
  minus v := A.dMinusAt (IPlace.equivInfinite.symm v)
  real := by
    intro v
    obtain ⟨v,rfl⟩ := IPlace.equivInfinite.surjective v
    simp_rw [Equiv.symm_apply_apply]
    exact arch_eq v A
  complex := by
    intro v
    obtain ⟨v,rfl⟩ := IPlace.equivInfinite.surjective v
    simp_rw [Equiv.symm_apply_apply]
    exact fun h => ⟨A.dPlusAt_complex _ h, A.dMinusAt_complex _ h⟩

variable (D : Factors A.ρ)

lemma gamma_eq (s : ℂ) :
    Gamma D s = Complex.Gammaℝ s ^ (A.coind ℚ).dPlus *
      Complex.Gammaℝ (s+1) ^ (A.coind ℚ).dMinus := by
  let := Fintype.ofFinite (IPlace K)
  have h (v : IPlace K) :
      D.plus v.toInfinite = A.dPlusAt v ∧ D.minus v.toInfinite = A.dMinusAt v := by
    by_cases hv : v.IsReal
    · obtain ⟨e,f⟩ := arch_eq v A hv _ (conjugation_conj v hv)
      rw [e,f]
      exact D.real hv _ (conjugation_conj v hv)
    · rw [A.dPlusAt_complex _ hv, A.dMinusAt_complex _ hv]
      exact D.complex hv
  rw [A.dPlus_coind, A.dMinus_coind, Gamma,
      ← IPlace.equivInfinite.sum_comp D.plus, ← IPlace.equivInfinite.sum_comp D.minus]
  simp_rw [show ∀ v : IPlace K, IPlace.equivInfinite v = v.toInfinite from fun _ => rfl, fun v => (h v).1, fun v => (h v).2]

lemma prod_L (s : ℂ) (hs : 1 < s.re) :
    HasProd (fun v => D.finite v s) (A.euler.L s) := by
  rw [← FPlace.equivPrime.hasProd_iff]
  have h := finiteL_hasProd A hs
  rw [finiteL_right A s hs] at h
  convert h using 1
  funext v
  change D.finite v.toPrime s = _
  rw [finite_eq, fct, show q v.toPrime = v.q from v.q_eq.symm]

lemma L_eq (s : ℂ) (hs : 1 < s.re) : L D s = A.euler.L s :=
  (prod_L A D s hs).tprod_eq

open Complex (exp)

def twist (c : ℝ) (s : ℂ) := exp (s * ((c : ℂ) - (A.coind ℚ).logConductor) / 2)

def clear (c : ℝ) (s : ℂ) := twist A c s * xi (A.coind ℚ) s

omit [Places K] in
lemma twist_ne (c : ℝ) (s : ℂ) : twist A c s ≠ 0 := Complex.exp_ne_zero _

omit [Places K] in
lemma twist_diff (c : ℝ) : Differentiable ℂ (twist A c) := by unfold twist; fun_prop

lemma diff_xi : Differentiable ℂ (xi (A.coind ℚ)) := by
  have h := (artin_entire A).2.1
  rw [pole_mul_Lambda] at h
  exact h

lemma cleared (c : ℝ) : IsXi D c (clear A c) := by
  refine ⟨(twist_diff A c).mul (diff_xi A), ?_⟩
  intro s hs
  rw [clear, xi_coind_right A _ hs, Y, arch, L_eq A D _ hs, gamma_eq A]
  have e : exp (s * c / 2) = twist A c s * exp (s * (A.coind ℚ).logConductor / 2) := by
    rw [twist, ← Complex.exp_add]; congr 1; ring
  rw [e, show a A.ρ = A.invDim from rfl]
  ring

lemma locus (c : ℝ) (s : ℂ) (h : clear A c s = 0) : s.re = 1/2 := by
  have hl := (artin_entire A).2.2.2.2
  rw [pole_mul_Lambda] at hl
  exact hl s ((mul_eq_zero.mp h).resolve_left (twist_ne A c s))

end general

theorem holomorphy : Holomorphy := by
  intro k _ _
  let := Places.canonical k
  refine ⟨?_,?_,?_⟩
  · intro v
    obtain ⟨v,rfl⟩ := FPlace.equivPrime.surjective v
    exact ⟨⟨prolonged v⟩,arithmetic_exists v⟩
  · intro v
    obtain ⟨v,rfl⟩ := IPlace.equivInfinite.surjective v
    exact fun h => ⟨_,conjugation_conj v h⟩
  intro V _ _ _ ρ ho
  let A : ArtinRep k := ⟨FiniteRep.of ρ,ho⟩
  refine ⟨⟨data A⟩, fun D => ⟨?_,?_,?_⟩⟩
  · intro s hs
    rw [L_eq A D _ hs]
    exact ⟨prod_L A D _ hs,A.euler_good.L_ne_zero (by simpa)⟩
  · intro c
    exact ⟨_, cleared A D c, fun h => by have := locus A c _ h; norm_num at this,
      fun h => by have := locus A c _ h; norm_num at this,
      locus A c⟩
  · intro h
    exact ⟨_, (artin_no_invariants A h).1,
      fun s hs => (finiteL_right A _ hs).trans (L_eq A D _ hs).symm⟩

theorem order_eq_aux (A : ArtinRep ℚ) (D : Factors A.ρ)
    (c : ℝ) (ξ) (h : IsXi D c ξ) (s : ℂ) :
    analyticOrderAt ξ s = ((xi A).ord s).toNat := by
  have hc := cleared A D c
  have e : ξ = clear A c := by
    refine AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => h.1.analyticAt z)
      (fun z _ => hc.1.analyticAt z) (z₀ := 2) ?_
    filter_upwards [Complex.continuous_re.continuousAt (x := 2) |>.eventually
      (lt_mem_nhds (show 1 < (2 : ℂ).re by norm_num))]
      with z hz using (h.2 _ hz).trans (hc.2 _ hz).symm
  have ht := (twist_diff A c).analyticAt s
  have hd := (diff_xi A).analyticAt s
  rw [e, ← xi_coind_self]
  change analyticOrderAt (twist A c * (xi (A.coind ℚ)).toFun) s = _
  erw [analyticOrderAt_mul ht hd, ht.analyticOrderAt_eq_zero.mpr (twist_ne A c s), zero_add]
  have ho := hd.meromorphicOrderAt_eq
  rw [MFunc.order_eq] at ho
  suffices ∀ (n : ℤ) (m : ℕ∞), (n : WithTop ℤ) = m.map Nat.cast → m = n.toNat from this _ _ ho
  intro n m h
  cases m with
  | top => simp at h
  | coe m =>
    have h' : n = m := WithTop.coe_eq_coe.mp h
    simp [h']

variable [IsGalois ℚ K]
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable (ρ : Representation ℂ Gal(K/ℚ) V)

lemma open_inflate (j) : OpenKernel (inflate ρ j) :=
  ((FiniteRep.of ρ).artinWith j).openKer

lemma order_eq' (j) (D : Factors (inflate ρ j)) (c : ℝ) (ξ) (h : IsXi D c ξ) (s : ℂ) :
    analyticOrderAt ξ s = ((xi (FiniteRep.of ρ).artin).ord s).toNat := by
  have e : xi (FiniteRep.of ρ).artin = xi ((FiniteRep.of ρ).artinWith j) :=
    xi_eq ((FiniteRep.of ρ).character_artin j)
  rw [e]
  exact order_eq_aux _ D c ξ h s

lemma order_char (j) (D : Factors (inflate ρ j)) (c : ℝ) (ξ) (h : IsXi D c ξ) (s : ℂ) :
    analyticOrderAt ξ s = order ρ s :=
  Classical.epsilon_spec (p := fun m : ℕ =>
    ∀ j (D : Factors (inflate ρ j)) c ξ, IsXi D c ξ → analyticOrderAt ξ s = m)
    ⟨_, fun j D c ξ h => order_eq' ρ j D c ξ h s⟩ j D c ξ h

theorem orderSpec : OrderSpec :=
  fun _ _ _ _ => ⟨⟨IsAlgClosed.lift⟩, fun _ _ _ _ σ j => ⟨open_inflate σ j,order_char σ j⟩⟩

lemma order_eq (s : ℂ) : order ρ s = ((xi (FiniteRep.of ρ).artin).ord s).toNat := by
  let j : K →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let A := (FiniteRep.of ρ).artinWith j
  have hc := cleared A (data A) 0
  exact_mod_cast (order_char ρ j (data A) _ _ hc s).symm.trans
    (order_eq' ρ j (data A) _ _ hc s)

public theorem order_mult (h : ρ.IsIrreducible) (s : ℂ) :
    order ρ s = if s.re = 1/2 then mult (Irr.of ρ h) s.im else 0 := by
  let j : K →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  have e : xi (FiniteRep.of ρ).artin = xi (Irr.of ρ h).artin := xi_eq fun g => by
    rw [(FiniteRep.of ρ).character_artin j, (Irr.of ρ h).character_artin j]; rfl
  rw [order_eq,e,xi_ord_irr]; split <;> simp

open scoped Matrix.Norms.Frobenius

omit [IsGalois ℚ K] in
lemma scalar_entry (r : Irr Gal(K/ℚ)) (hr : r.char = ρ.character)
    (ℓ : Module.Dual ℂ (Module.End ℂ V)) :
    ∃ u : r.Mat →L[ℂ] ℂ, ∀ h, F ρ ℓ h = u ∘ fourier r h := by
  obtain ⟨e⟩ := Representation.equiv_of_character_eq (r.character_rep.trans hr)
  let B := e.toLinearEquiv.conj
  let u : r.Mat →L[ℂ] ℂ := (ℓ.comp (B.toLinearMap.comp Matrix.toLin'.toLinearMap)).toContinuousLinearMap
  have hu (g) : u (r.matrix g) = ℓ (ρ g) := by
    change ℓ (B (r.rep g)) = _
    congr 1
    ext x
    change e (r.rep g (e.symm x)) = _
    rw [e.comm]
    simp
  refine ⟨u, fun h => ?_⟩
  funext s
  let := Fintype.ofFinite Gal(K/ℚ)
  rw [F, tsum_fintype, div_eq_inv_mul, Function.comp_apply, fourier, fourierC,
      Irr.fourier_apply, map_smul, map_sum]
  simp_rw [map_smul,hu]
  rfl

lemma jet_map {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (u : E →L[ℂ] ℂ) {f : ℂ → E} {s} (h : AnalyticAt ℂ f s) (k : ℕ) :
    iteratedDeriv k (u ∘ f) s = u (iteratedDeriv k f s) := by
  rw [iteratedDeriv, u.iteratedFDeriv_comp_left h.contDiffAt le_rfl]
  rfl

theorem interpolation_statement : BSDSpec.Artin.Interpolation := by
  intro k _ _ _ I hI B hB h hs hc
  obtain ⟨a₀,ha₀,hdec⟩ : ∃ a₀, 0 < a₀ ∧ HasDecay a₀ h := by
    rcases hc with hc|⟨a₀,ha₀,hc⟩
    · exact ⟨B,hB, .of_compact (Set.finite_range h) hs hc⟩
    refine ⟨a₀,ha₀,hs,fun n => ?_⟩
    obtain ⟨C,hC⟩ := hc n
    refine ⟨C,fun j x => ?_⟩
    rw [Real.norm_eq_abs, mul_comm, ← le_div_iff₀ (Real.exp_pos _)]
    simpa only [neg_mul, Real.exp_neg, div_eq_mul_inv] using hC j x
  obtain ⟨_,_,_,h'⟩ := interpolation_at_artin_zeros k (lt_min ha₀ (half_pos hB))
    (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hB)) le_rfl
  obtain ⟨T,hI⟩ := hI
  have ⟨hE,hT⟩ : IsClosed I ∧ Room I T 1 := by
    rcases hI with rfl|rfl
    · exact ⟨isClosed_Ici,.Ici _⟩
    · exact ⟨isClosed_Iic,.Iic _⟩
  obtain ⟨P,d,n,t,hP,_⟩ := h' hE hT (hdec.mono (min_le_left ..))
  refine ⟨P,n,d.smooth,t,fun j => ⟨_,d.iteratedDeriv_le (le_refl j)⟩,?_⟩
  intro V _ _ _ σ hσ s hz
  let r := Irr.of σ hσ
  have eo : (Lambda r.artin).ord s = order σ s := by
    apply (zeros_irr _ _ _ hz).mpr
    rw [order_mult σ hσ] at hz ⊢
    split at hz
    next he => exact ⟨s.im,(center_im_eq he).symm,(_root_.ite_eq_left he).symm⟩
    next => omega
  obtain ⟨hp,hf,hap,haf,hj⟩ := hP r s (by omega)
  constructor
  · rw [Filter.eventually_all]
    intro g
    exact (continuousAt_id.sub continuousAt_const).eventually ((hp g).and (hf g))
  intro ℓ
  obtain ⟨u,hu⟩ := scalar_entry σ r rfl ℓ
  rw [hu,hu]
  refine ⟨u.analyticAt _ |>.comp hap, u.analyticAt _ |>.comp haf, fun n hn => ?_⟩
  erw [jet_map u hap, jet_map u haf, hj n (by omega)]

public theorem headline : Statement := ⟨holomorphy, orderSpec, interpolation_statement⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Artin
