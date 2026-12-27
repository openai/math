module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Basic
public import Mathlib.NumberTheory.ModularForms.Derivative
import Mathlib.NumberTheory.ModularForms.Discriminant

/-!
Weight filtration V(N,k) of quasimodular forms via powers of E₂.
Multiplication, differentiation. Three distinguished functions A,X,Y
with integral q-expansions (for X,Y see below in formal series files).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi

open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

open Filter Topology
open scoped Real Manifold
open Function.Periodic (qParam)

section
open Derivative

def A : ℍ → ℂ := EisensteinSeries.E2

def ω : ℂ := 2 * π * Complex.I
theorem ω_ne : ω ≠ 0 := Complex.two_pi_I_ne_zero

/-- Denominator-linear form. -/
def J (γ : SL(2,ℤ)) (τ : ℍ) : ℂ := γ 1 0 * τ + γ 1 1

theorem J_ne (γ : SL(2,ℤ)) (τ : ℍ) : J γ τ ≠ 0 := by
  rw [J, ← ModularGroup.denom_apply]
  exact denom_ne_zero _ _


def coeffA (n : ℕ) : ℤ := if n = 0 then 1 else -24 * (ArithmeticFunction.sigma 1 n : ℤ)

theorem seriesA : QSeries 1 A (fun n => coeffA n) := by
  intro τ
  apply (EisensteinSeries.hasSum_qExpansion_E2 τ).congr_fun
  intro n
  simp [coeffA, Function.Periodic.qParam]

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound (Poly) in
theorem controlA : Controlled A := by
  refine seriesA.controlled zero_lt_one ?_
  have p := Poly.refl (fun n : ℕ => (n:ℝ))
  refine ((Poly.const _ 1).add ((Poly.const _ 24).mul (p.pow 2))).of_le' ?_
  intro n
  simp only [abs_norm, coeffA]
  split
  · norm_num
  · push_cast
    rw [norm_mul, norm_neg, Complex.norm_natCast]
    norm_num
    apply le_add_of_nonneg_of_le (by norm_num)
    gcongr
    exact_mod_cast ArithmeticFunction.sigma_le_pow_succ 1 n

private def defect (γ : SL(2,ℤ)) (τ : ℍ) : ℂ :=
  (γ 1 0 : ℂ) / J γ τ / ω

private theorem slashA (γ : SL(2,ℤ)) :
    A ∣[(2:ℤ)] γ = A + (12:ℂ) • defect γ := by
  rw [A, EisensteinSeries.E2_slash_action, riemannZeta_two]
  funext τ
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, EisensteinSeries.D2,
    ModularGroup.denom_apply, defect, ω]
  change _ - _ * (_ / J γ τ) = _
  rw [sub_eq_add_neg]
  congr 1
  have := J_ne γ τ
  have : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  rw [Complex.I_sq]
  ring

theorem transformA (γ : SL(2,ℤ)) (τ : ℍ) :
    A (γ • τ) = J γ τ^2 * A τ + 12 / ω * γ 1 0 * J γ τ := by
  have h := congrFun (slashA γ) τ
  rw [ModularForm.SL_slash_apply, ModularGroup.denom_apply, ← J, zpow_neg,
    zpow_ofNat, ← div_eq_mul_inv, Pi.add_apply, Pi.smul_apply, smul_eq_mul, defect] at h
  have := J_ne γ τ
  rw [(div_eq_iff (pow_ne_zero _ this)).mp h]
  have := ω_ne
  field_simp

private theorem defect_rule (γ : SL(2,ℤ)) :
    MDiff (defect γ) ∧ D (defect γ) = -(defect γ * defect γ) := by
  have h (τ : ℍ) : HasDerivAt (defect γ ∘ ofComplex)
      (-((γ 1 0 : ℂ)^2)/J γ τ ^ 2 / ω) (τ:ℂ) := by
    have d := ((hasDerivAt_const (τ:ℂ) (γ 1 0:ℂ)).div
      (((hasDerivAt_id' (τ:ℂ)).const_mul (γ 1 0:ℂ)).add_const (γ 1 1:ℂ))
      (J_ne γ τ)).div_const ω
    simp only [zero_mul, mul_one, zero_sub, ← pow_two] at d
    apply d.congr_of_eventuallyEq
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz
    rw [Function.comp_apply, ofComplex_apply_of_im_pos hz]
    rfl
  refine ⟨fun τ => mdifferentiableAt_iff.mpr (h τ).differentiableAt, ?_⟩
  funext τ
  rw [normalizedDerivOfComplex, ← ω, (h τ).deriv, Pi.neg_apply, Pi.mul_apply, defect]
  ring

def E : ℍ → ℂ := A*A + (-12:ℂ) • D A

theorem formE : IsForm ⊤ 4 E := by
  have cd : Controlled (D A) := controlA.normalizedDeriv
  refine ⟨(controlA.mul controlA).add (cd.smul _), fun γ _ => ?_⟩
  have h := normalizedDerivOfComplex_SL_slash (k:=2) (γ:=γ) controlA.holo
  obtain ⟨hd,hdd⟩ := defect_rule γ
  rw [slashA, normalizedDerivOfComplex_add _ _ controlA.holo (hd.const_smul _),
    normalizedDerivOfComplex_smul _ _ hd, hdd, eq_sub_iff_add_eq] at h
  rw [E, show (4:ℤ) = 2+2 by norm_num, SlashAction.add_slash,
    ModularForm.mul_slash_SL2, ModularForm.SL_smul_slash, slashA, ← h]
  funext τ
  simp only [Pi.add_apply, Pi.mul_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
    ModularGroup.denom_apply, defect]
  rw [← J, ← ω]
  push_cast
  ring

variable {f g : ℍ → ℂ}

def G : ℍ → ℂ := A*E + (-3:ℂ) • D E

theorem serre {Γ : Subgroup SL(2,ℤ)} {k : ℤ} (hf : IsForm Γ k f) :
    IsForm Γ (k+2) (D f - ((k:ℂ)*12⁻¹) • (A*f)) := by
  refine ⟨hf.controlled.normalizedDeriv.sub ((controlA.mul hf.controlled).smul _), ?_⟩
  have e : D f - ((k:ℂ)*12⁻¹) • (A*f) = serreDerivative k f := by
    rw [serreDerivative_eq, A]; funext z; simp [mul_assoc]
  rw [e]
  exact fun γ h => serreDerivative_slash_invariant hf.controlled.holo (hf.invariant γ h)

theorem formG : IsForm ⊤ 6 G := by
  convert (serre formE).smul (-3) using 1
  · norm_num
  funext z
  simp [G]
  ring

def X : ℍ → ℂ := E^3
def Y : ℍ → ℂ := G^2

theorem formX : IsForm ⊤ 12 X := formE.pow 3
theorem formY : IsForm ⊤ 12 Y := formG.pow 2

theorem transform {Γ : Subgroup SL(2,ℤ)} {k : ℤ} (hf : IsForm Γ k f)
    {γ : SL(2,ℤ)} (h : γ ∈ Γ) (τ : ℍ) :
    f (γ • τ) = f τ * J γ τ ^ k := by
  have t := congrFun (hf.invariant γ h) τ
  rw [ModularForm.SL_slash_apply, ModularGroup.denom_apply, ← J, zpow_neg,
      ← div_eq_mul_inv] at t
  exact (div_eq_iff (zpow_ne_zero _ (J_ne γ τ))).mp t

/-- Weight filtration (mixed weights allowed). -/
def V (N k : ℕ) : Submodule ℂ (ℍ → ℂ) :=
  Submodule.span ℂ {f | ∃ i j g, 2*i+j ≤ k ∧ IsForm (Gamma N) (j:ℤ) g ∧ A^i*g = f}

namespace V
variable {N i j k l : ℕ}

@[elab_as_elim]
theorem induction {p : (ℍ → ℂ) → Prop}
    (gen : ∀ i j f, 2*i+j ≤ k → IsForm (Gamma N) (j:ℤ) f → p (A^i * f))
    (add : ∀ f g, f ∈ V N k → g ∈ V N k → p f → p g → p (f+g))
    (smul : ∀ (c:ℂ) f, f ∈ V N k → p f → p (c • f))
    (h : f ∈ V N k) : p f := by
  refine Submodule.span_induction (p:=fun f _ => p f) ?_ ?_ add smul h
  · rintro _ ⟨i,j,g,h,hg,rfl⟩; exact gen _ _ _ h hg
  · simpa using gen 0 0 0 (by omega) .zero

theorem gen (h : 2*i+j ≤ k) (hf : IsForm (Gamma N) (j:ℤ) f) : A^i * f ∈ V N k :=
  Submodule.subset_span ⟨i,j,f,h,hf,rfl⟩

theorem mono (h : k ≤ l) : V N k ≤ V N l :=
  Submodule.span_mono (by
    rintro _ ⟨i,j,g,t,hg,rfl⟩; exact ⟨i,j,g,t.trans h,hg,rfl⟩)

theorem control (hf : f ∈ V N k) : Controlled f := by
  refine induction ?_ ?_ ?_ hf
  · exact fun _ _ _ _ h => (controlA.pow _).mul h.controlled
  · exact fun _ _ _ _ h h' => h.add h'
  · exact fun _ _ _ h => h.smul _

theorem mul (hf : f ∈ V N k) (hg : g ∈ V N l) : f*g ∈ V N (k+l) := by
  refine induction ?_ ?_ ?_ hf
  · intro i j x h hx
    refine induction ?_ ?_ ?_ hg
    · intro i' j' y h' hy
      rw [mul_mul_mul_comm, ← pow_add]
      exact gen (j:=j+j') (by omega) (by rw [Nat.cast_add]; exact hx.mul hy)
    · intro _ _ _ _ hx hy
      rw [mul_add]; exact Submodule.add_mem _ hx hy
    · intro _ _ _ hx
      rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx
  · intro _ _ _ _ hx hy
    rw [add_mul]; exact Submodule.add_mem _ hx hy
  · intro _ _ _ hx
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx

theorem ofForm (hf : IsForm (Gamma N) (k:ℤ) f) : f ∈ V N k := by
  simpa using gen (i:=0) (k:=k) (by omega) hf

theorem one : (1 : ℍ → ℂ) ∈ V N k :=
  mono k.zero_le (ofForm .one)

theorem A_pow (i : ℕ) : A^i ∈ V N (2*i) := by
  simpa using gen (N:=N) (i:=i) (j:=0) (k:=2*i) (by omega) .one

theorem mem_A : A ∈ V N 2 := by simpa using A_pow (N:=N) 1
theorem mem_X : X ∈ V N 12 := ofForm (formX.mono le_top)
theorem mem_Y : Y ∈ V N 12 := ofForm (formY.mono le_top)

theorem DA : D A ∈ V N 4 := by
  have e : E ∈ V N 4 := ofForm (formE.mono le_top)
  have t : D A = (12⁻¹:ℂ) • (A*A-E) := by
    funext z; simp [E]
  rw [t]
  have b := mul (N:=N) mem_A mem_A
  rw [show 2+2=4 by rfl] at b
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _ b e)

theorem DForm (hf : IsForm (Gamma N) (k:ℤ) f) : D f ∈ V N (k+2) := by
  have h := serre hf
  rw [show (k:ℤ)+2 = ((k+2:ℕ):ℤ) by simp] at h
  rw [← sub_add_cancel (D f) (((k:ℂ)*12⁻¹) • (A*f))]
  push_cast at h
  apply Submodule.add_mem _ (ofForm (by push_cast; exact h))
  exact Submodule.smul_mem _ _ (mono (by omega) (mul mem_A (ofForm hf)))

private theorem DGen (i : ℕ) (hf : IsForm (Gamma N) (k:ℤ) f) :
    D (A^i * f) ∈ V N (2*i+k+2) := by
  induction i with
  | zero =>
    rw [pow_zero, one_mul, mul_zero, zero_add]
    exact DForm hf
  | succ i ih =>
    have g := mul (A_pow i) (ofForm hf)
    rw [pow_succ', mul_assoc, normalizedDerivOfComplex_mul _ _ controlA.holo (control g).holo]
    exact Submodule.add_mem _ (mono (by omega) (mul DA g)) (mono (by omega) (mul mem_A ih))

theorem derivative (hf : f ∈ V N k) : D f ∈ V N (k+2) := by
  refine induction ?_ ?_ ?_ hf
  · intro i j g h hg
    exact mono (by omega) (DGen i hg)
  · intro _ _ hx hy dx dy
    rw [normalizedDerivOfComplex_add _ _ (control hx).holo (control hy).holo]
    exact Submodule.add_mem _ dx dy
  · intro _ _ hx dx
    rw [normalizedDerivOfComplex_smul _ _ (control hx).holo]
    exact Submodule.smul_mem _ _ dx

end V
end

/-!
## Dimension via vanishing against Delta powers
-/

theorem tail_series {w : ℝ} {f : ℍ → ℂ} {a : ℕ → ℂ} (hf : QSeries w f a)
    (k : ℕ) (ha : ∀ n < k, a n = 0) :
    QSeries w (fun τ => f τ / qParam w τ ^ k) (fun n => a (n+k)) := by
  intro τ
  have h : HasSum (fun n => a (n+k) * qParam w τ ^ (n+k)) (f τ) := by
    refine (hasSum_nat_add_iff k (f:=fun n => a n * qParam w τ ^ n)).mpr ?_
    rw [Finset.sum_eq_zero, add_zero]
    · exact hf τ
    · exact fun n hn => by rw [ha _ (Finset.mem_range.mp hn), zero_mul]
  apply (h.div_const _).congr_fun
  intro n
  have ne : qParam w τ ≠ 0 := Complex.exp_ne_zero _
  rw [pow_add, ← mul_assoc, mul_div_cancel_right₀ _ (pow_ne_zero _ ne)]

namespace Dim

local notation "Δ" => ModularForm.discriminant

private theorem ratio_limit :
    Tendsto (fun τ : ℍ => Δ τ / qParam 1 τ) atImInfty (𝓝 1) := by
  apply ModularForm.tendsto_atImInfty_tprod_one_sub_eta_q_pow.congr
  intro τ
  rw [ModularForm.discriminant_eq_q_prod, mul_div_cancel_left₀]
  exact Complex.exp_ne_zero _

variable {N : ℕ} [NeZero N] {k : ℕ} {f : ℍ → ℂ}

private theorem bounded (hf : QSeries N f (qcoef N f))
    (low : ∀ n < N*k, qcoef N f n = 0) :
    IsBoundedAtImInfty (f / Δ^k) := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have t := ((tail_series hf (N*k) low).limit hp).div (ratio_limit.pow k) (by simp)
  have tend : Tendsto (f / Δ^k) atImInfty _ := t.congr (by
    intro τ
    have eq : qParam N τ ^ N = qParam 1 τ := by
      have : (N:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
      simp [Function.Periodic.qParam, ← Complex.exp_nat_mul, mul_div_cancel₀ _ this]
    rw [Pi.div_apply, Pi.div_apply, Pi.pow_apply, pow_mul, eq, div_pow, div_div_div_cancel_right₀]
    exact pow_ne_zero _ (Complex.exp_ne_zero _))
  exact tend.isBigO_one _

private theorem slash (k : ℕ) (w : ℤ) (f : ℍ → ℂ) (γ : SL(2,ℤ)) :
    (f / Δ^k) ∣[w - 12*k] γ = (f ∣[w] γ) / Δ^k := by
  have hΔ : Δ ∣[(12:ℤ)] γ = Δ :=
    CuspForm.discriminant.slash_action_eq' _ ⟨γ,rfl⟩
  funext τ
  have h := congrFun hΔ τ
  rw [ModularForm.SL_slash_apply] at h
  rw [ModularForm.SL_slash_apply, Pi.div_apply, Pi.div_apply, Pi.pow_apply, Pi.pow_apply,
    ModularForm.SL_slash_apply, ← h,
    neg_sub, zpow_sub₀ (denom_ne_zero _ _), zpow_mul, zpow_natCast, zpow_neg, zpow_neg]
  simp only [div_eq_mul_inv, ← inv_pow, mul_inv, inv_inv]
  ring

theorem zero (hf : IsForm (Gamma N) (k:ℤ) f)
    (low : ∀ γ : SL(2,ℤ), ∀ n < N*(k+1), qcoef N (f ∣[(k:ℤ)] γ) n = 0) :
    f = 0 := by
  have Φ : IsForm (Gamma N) ((k:ℤ) - 12*((k+1:ℕ):ℤ)) (f / Δ^(k+1)) := by
    apply IsForm.of_bounded
    · have d : MDiff Δ := CuspForm.discriminant.holo'
      exact hf.controlled.holo.div (d.pow _) (fun τ => pow_ne_zero _
        (ModularForm.discriminant_ne_zero τ))
    · intro γ h
      rw [slash, hf.invariant γ h]
    · intro γ
      rw [slash]
      exact bounded (hf.slash_gamma γ).qseries (low γ)
  have h := Φ.zero_of_neg (by omega)
  funext τ
  exact (div_eq_zero_iff.mp (congrFun h τ)).resolve_right
    (pow_ne_zero _ (ModularForm.discriminant_ne_zero τ))

abbrev M (N k : ℕ) := IsForm.submodule (Gamma N) (k:ℤ)

def rate (N : ℕ) := Nat.card (SL(2,ℤ) ⧸ Gamma N) * N

variable (N k)

theorem forms :
    Module.Finite ℂ (M N k) ∧ Module.finrank ℂ (M N k) ≤ rate N * (k+1) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have form (x : M N k) : IsForm (Gamma N) (k:ℤ) x := x.property
  let Q := SL(2,ℤ) ⧸ Gamma N
  let B : (M N k) →ₗ[ℂ] (Q × Fin (N*(k+1)) → ℂ) := {
    toFun := fun x p => qcoef N ((x : ℍ → ℂ) ∣[(k:ℤ)] (p.1.out⁻¹)) p.2
    map_add' := by
      intro x y; funext p
      simp only [Submodule.coe_add, Pi.add_apply, SlashAction.add_slash]
      exact congrFun ((((form x).slash_gamma _).qseries.add
        ((form y).slash_gamma _).qseries).qcoef_eq hn) p.2
    map_smul' := by
      intro c x; funext p
      simp only [Submodule.coe_smul_of_tower, ModularForm.SL_smul_slash, RingHom.id_apply,
        Pi.smul_apply]
      exact congrFun ((((form x).slash_gamma _).qseries.smul c).qcoef_eq hn) p.2
  }
  have hb : Function.Injective B := by
    refine (injective_iff_map_eq_zero B).mpr ?_
    intro x hx
    refine Subtype.ext (zero (form x) ?_)
    intro γ n hn
    obtain ⟨h,e⟩ := QuotientGroup.mk_out_eq_mul (Gamma N) γ⁻¹
    have t := congrFun hx (↑(γ⁻¹),⟨n,hn⟩)
    change qcoef N ((x : ℍ → ℂ) ∣[(k:ℤ)] ((γ⁻¹ : SL(2,ℤ)) : Q).out⁻¹) n = 0 at t
    rw [e, mul_inv_rev, inv_inv, SlashAction.slash_mul,
      (form x).invariant _ ((Gamma N).inv_mem h.property)] at t
    exact t
  refine ⟨Module.Finite.of_injective B hb, (B.finrank_le_finrank_of_injective hb).trans ?_⟩
  let : Fintype Q := Fintype.ofFinite Q
  simp [rate, Nat.card_eq_fintype_card, Q, mul_assoc]

theorem quasi :
    Module.Finite ℂ (V N k) ∧ Module.finrank ℂ (V N k) ≤ rate N * (k+1)^3 := by
  let B := Fin (k+1) × Fin (k+1)
  have (n : ℕ) : Module.Finite ℂ (M N n) := (forms N n).1
  let φ : ((p : B) → (M N p.2)) →ₗ[ℂ] (ℍ → ℂ) := {
    toFun v := ∑ p, A^(p.1:ℕ) * (v p : ℍ → ℂ)
    map_add' _ _ := by simp [mul_add, Finset.sum_add_distrib]
    map_smul' _ _ := by simp [Finset.smul_sum]
  }
  have h : V N k ≤ φ.range := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,j,f,h,hf,rfl⟩
    let b : B := (⟨i,by omega⟩,⟨j,by omega⟩)
    refine ⟨Pi.single b ⟨f,hf⟩, ?_⟩
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single b, Pi.single_eq_same]
    · intro p _ hp
      rw [Pi.single_eq_of_ne hp]; simp
    · simp
  refine ⟨Module.Finite.of_injective _ (Submodule.inclusion_injective h),
    (Submodule.finrank_mono h).trans (φ.finrank_range_le.trans ?_)⟩
  rw [Module.finrank_pi_fintype]
  refine (Finset.sum_le_sum (g:=fun _ => rate N * (k+1)) ?_).trans ?_
  · intro p _
    exact (forms ..).2.trans (Nat.mul_le_mul_left _ p.2.isLt)
  · simp [B]; exact le_of_eq (by ring)

end Dim

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi
