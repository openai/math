module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HasLead
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CommonEulerDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Bearings.Gauss
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.TwistDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.MulChar.Dirichlet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.WeilTrace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.MFunc.Reflection
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TwistAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Rational.Trace
import OAI.NumberTheory.BirchSwinnertonDyer.Inertia
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldFactor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler

/-!
# Coefficients and reflection at zero

Unlike `HasLead`, no zero-free region needed. Shifted variable `z = s-1`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P8.Bearings

open Set Filter Topology Common
open scoped ComplexConjugate

structure Continues (F L : ℂ → ℂ) : Prop where
  mer : MeromorphicOn F {z | 0 < z.re ∨ z = 0}
  eq (z : ℂ) : 1/2 < z.re → F z = L z

def Can (L : ℂ → ℂ) := ∃ F, Continues F L

def lead (L : ℂ → ℂ) : ℂ :=
  meromorphicTrailingCoeffAt (Classical.epsilon (Continues · L)) 0

variable {F F' L L' : ℂ → ℂ}

lemma Continues.can (h : Continues F L) : Can L := ⟨F,h⟩

lemma Continues.at_zero (h : Continues F L) : MeromorphicAt F 0 := h.mer _ (.inr rfl)

lemma Continues.congr (h : Continues F L) (e : ∀ z : ℂ, 1/2 < z.re → L z = L' z) :
    Continues F L' :=
  ⟨h.mer, fun z hz => (h.eq z hz).trans (e z hz)⟩

private lemma pre : IsPreconnected {z : ℂ | 0 < z.re ∨ z = 0} :=
  (HasLead.starConvex.isPathConnected (.inr rfl)).isConnected.isPreconnected

private lemma near : ∀ᶠ z : ℂ in 𝓝[≠] 1, 1/2 < z.re :=
  (Complex.continuous_re.tendsto 1).mono_left nhdsWithin_le_nhds |>.eventually
    (lt_mem_nhds (by norm_num))

lemma Continues.unique (h : Continues F L) (h' : Continues F' L) :
    F =ᶠ[𝓝[≠] 0] F' := by
  have : meromorphicOrderAt (F-F') 0 = ⊤ := by
    by_contra! hz
    apply (h.mer.sub h'.mer).meromorphicOrderAt_ne_top_of_isPreconnected
      (y := 1) pre (.inr rfl) (.inl (by simp)) hz
    rw [meromorphicOrderAt_eq_top_iff]
    filter_upwards [near] with z hz
    simp [h.eq z hz, h'.eq z hz]
  filter_upwards [meromorphicOrderAt_eq_top_iff.mp this] with z hz
  exact sub_eq_zero.mp hz

lemma Continues.coeff (h : Continues F L) : lead L = meromorphicTrailingCoeffAt F 0 :=
  meromorphicTrailingCoeffAt_congr_nhdsNE ((Classical.epsilon_spec h.can).unique h)

lemma Can.congr (h : Can L) (e : ∀ z : ℂ, 1/2 < z.re → L z = L' z) :
    Can L' ∧ lead L' = lead L := by
  obtain ⟨_,H⟩ := h
  exact ⟨(H.congr e).can, (H.congr e).coeff.trans H.coeff.symm⟩

lemma Can.prod {ι : Type*} {l : ι → ℂ → ℂ} (s : Finset ι) (h : ∀ i, Can (l i))
    (e : ∀ z : ℂ, 1/2 < z.re → L z = ∏ i ∈ s, l i z) :
    Can L ∧ lead L = ∏ i ∈ s, lead (l i) := by
  choose f hf using h
  have H : Continues (∏ i ∈ s, f i) L := by
    refine ⟨MeromorphicOn.prod fun i _ => (hf i).mer, fun z hz => ?_⟩
    rw [Finset.prod_apply, e z hz]
    exact Finset.prod_congr rfl fun i _ => (hf i).eq z hz
  refine ⟨H.can, ?_⟩
  rw [H.coeff, meromorphicTrailingCoeffAt_prod fun i _ => (hf i).at_zero]
  exact Finset.prod_congr rfl fun i _ => (hf i).coeff.symm

lemma compat_hasLead {m c} (h : HasLead L m c) : Can L ∧ lead L = c := by
  obtain ⟨u,hu,he,rfl⟩ := h
  have H : Continues (fun z => z^m * u z) L :=
    ⟨fun z hz => (analyticAt_id.meromorphicAt.zpow _).mul (hu z hz).1.meromorphicAt,
      fun z hz => (he z hz).symm⟩
  obtain ⟨a,b⟩ := hu 0 (.inr rfl)
  exact ⟨H.can, H.coeff.trans
    (a.meromorphicTrailingCoeffAt_of_ne_zero_of_eq_nhdsNE (n := m) b
      (by simp))⟩

lemma Continues.limit (h : Continues F L) :
    ∃ k : ℤ, Tendsto (fun z => z^k * F z) (𝓝[≠] 0) (𝓝 (lead L)) := by
  rw [h.coeff]
  refine ⟨-(meromorphicOrderAt F 0).untop₀, ?_⟩
  simpa using! h.at_zero.tendsto_nhds_meromorphicTrailingCoeffAt

variable {ω : ℂ}

/-- Functional equation (needed only as a germ at zero). The analytic unit
incorporates conductor powers and gamma factors. -/
def Reflects (L : ℂ → ℂ) (ω : ℂ) : Prop :=
  ∃ F, Continues F L ∧
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ u 0 = ω ∧
      ∀ᶠ z : ℂ in 𝓝[≠] 0, F z = u z * conj (F (-conj z))

lemma Reflects.can (h : Reflects L ω) : Can L := ⟨_, h.choose_spec.1⟩

lemma Reflects.angle (h : Reflects L ω) (hc : lead L ≠ 0) :
    ang (lead L) + ang (lead L) = ang ω := by
  obtain ⟨F,h,u,a,rfl,e⟩ := h
  obtain ⟨k,t⟩ := h.limit
  have eq : (-1 : ℂ)^k * lead L = u 0 * conj (lead L) := by
    have t' : Tendsto (fun z : ℂ => -conj z) (𝓝[≠] 0) (𝓝[≠] 0) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · simpa using! (Complex.continuous_conj.neg.tendsto 0).mono_left nhdsWithin_le_nhds
      · simpa using (eventually_mem_nhdsWithin (a := (0:ℂ)) (s := {0}ᶜ))
    apply tendsto_nhds_unique_of_eventuallyEq (t.const_mul ((-1 : ℂ)^k))
      ((a.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul
        ((Complex.continuous_conj.tendsto _).comp (t.comp t')))
    filter_upwards [e] with z hz
    simp only [hz, Function.comp_apply, map_mul, map_zpow₀, map_neg, starRingEnd_self_apply]
    rw [show (-z)^k = (-1)^k*z^k from by rw [← mul_zpow, neg_one_mul]]
    ring
  have pm : (-1 : ℂ)^k ≠ 0 := zpow_ne_zero _ (by simp)
  have nz : u 0 * conj (lead L) ≠ 0 := eq ▸ mul_ne_zero pm hc
  apply_fun ang at eq
  have pm' : ang ((-1 : ℂ)^k) = 0 := by simpa using ang_real ((-1)^k)
  rw [ang_mul pm hc, pm', zero_add, ang_mul (left_ne_zero_of_mul nz)
    (right_ne_zero_of_mul nz), ang_conj hc] at eq
  exact eq_sub_iff_add_eq.mp eq

lemma Continues.simple (h : Continues F L) (a : AnalyticAt ℂ F 0) (z : F 0 = 0)
    (d : deriv F 0 ≠ 0) : lead L = deriv F 0 := by
  have o : analyticOrderAt F 0 = ↑(1:ℕ) :=
    (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero a).mpr (by simp [z,d])
  obtain ⟨u,b,nz,e⟩ := a.analyticOrderAt_eq_natCast.mp o
  have t : deriv F 0 = u 0 := by
    simp only [sub_zero, smul_eq_mul] at e
    simpa using HasLead.iteratedDeriv_lead b e
  rw [t,h.coeff]
  apply b.meromorphicTrailingCoeffAt_of_ne_zero_of_eq_nhdsNE (n:=1) nz
  simpa using! e.filter_mono nhdsWithin_le_nhds

variable {ι : Type*} [Euler.Base ι] {E : Euler ι}

lemma Continues.conjugate (h : Continues F L)
    (e : ∀ z : ℂ, 1/2 < z.re → conj (L (conj z)) = L' z) :
    Continues (fun z => conj (F (conj z))) L' := by
  constructor
  · intro z hz
    obtain ⟨n,hn⟩ := h.mer (conj z) (by simpa using hz)
    exact ⟨n, by simpa [Function.comp_def] using P1.MFunc.analytic_conjugate hn⟩
  · intro z hz
    rw [h.eq _ (by simpa using hz), e z hz]

lemma conj_germ {F' : ℂ → ℂ} (h : Continues F L) (h' : Continues F' L')
    (e : ∀ z : ℂ, 1/2 < z.re → conj (L (conj z)) = L' z) :
    F' =ᶠ[𝓝[≠] 0] fun z => conj (F (conj z)) :=
  h'.unique (h.conjugate e)

lemma conj_L (g : E.Good (-1/2)) (r : E.IsReal) (z : ℂ) (hz : 1/2 < z.re) :
    conj (E.L (conj z)) = E.L z := by
  rw [← g.exp_logL (by simp; linarith), ← g.exp_logL (by linarith),
    ← Complex.exp_conj, r.conj_logL, starRingEnd_self_apply]

lemma Can.real (h : Can E.L) (g : E.Good (-1/2)) (r : E.IsReal) :
    conj (lead E.L) = lead E.L := by
  obtain ⟨f,h⟩ := h
  obtain ⟨k,t⟩ := h.limit
  have tc : Tendsto conj (𝓝[≠] (0:ℂ)) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa using (Complex.continuous_conj.tendsto 0).mono_left nhdsWithin_le_nhds
    · simpa using (eventually_mem_nhdsWithin (a := (0:ℂ)) (s := {0}ᶜ))
  apply tendsto_nhds_unique_of_eventuallyEq
    ((Complex.continuous_conj.tendsto _).comp (t.comp tc)) t
  filter_upwards [conj_germ h h (conj_L g r)] with z hz
  simp [hz]

lemma Can.ne (h : Can E.L) (g : E.Good (-1/2)) : lead E.L ≠ 0 := by
  obtain ⟨f,h⟩ := h
  rw [h.coeff]
  apply h.at_zero.meromorphicTrailingCoeffAt_ne_zero
  apply h.mer.meromorphicOrderAt_ne_top_of_isPreconnected (x := 1) pre
    (.inl (by simp)) (.inr rfl)
  rw [meromorphicOrderAt_ne_top_iff_eventually_ne_zero (h.mer _ (.inl (by simp)))]
  filter_upwards [near] with z hz
  rw [h.eq z hz]
  exact g.L_ne_zero (by linarith)

end BSD.P8.Bearings


namespace BSD.P8.Bearings

open Common _root_.Representation Representation
open scoped ComplexConjugate

local instance (priority := 2000) acAlg (K : Type) [Field K] :
    Algebra K (AlgebraicClosure K) := inferInstance

section Twist

variable {q : ℕ} [NeZero q] (A : AV ℚ) (χ : DirichletCharacter ℂ q)

def twisted : Euler (FPlace ℚ) := A.twistEuler 1 (line χ.geo)

def theta := ang (lead (twisted A χ).L)

lemma open_ker : IsOpen ((line χ.geo).ker : Set (GalAbs ℚ)) := by
  refine (line χ.geo).ker.isOpen_of_mem_nhds (Filter.mem_of_superset
    (χ.geo_open_ker.mem_nhds χ.geo.ker.one_mem) fun g hg => ?_)
  change line χ.geo g = 1
  ext
  simp [show χ.geo g = 1 from hg]

lemma good : (twisted A χ).Good (-1/2) :=
  A.twistEuler_good IsIdempotentElem.one (open_ker χ)

lemma lead_ne (h : Can (twisted A χ).L) : lead (twisted A χ).L ≠ 0 := h.ne (good A χ)

lemma twisted_one : twisted A (1 : DirichletCharacter ℂ q) = A.euler := by
  rw [twisted, ← A.twistEuler_one_trivial]
  congr 1
  ext g
  rw [line_apply,MulChar.geo_apply,MulChar.one_apply_coe,one_mul]
  rfl

lemma theta_one (h : Can (twisted A (1 : DirichletCharacter ℂ q)).L) :
    theta A (1 : DirichletCharacter ℂ q) = 0 := by
  rw [theta, twisted_one]
  rw [twisted_one] at h
  rw [← Complex.conj_eq_iff_re.mp (h.real A.eulerCompatible.good A.eulerCompatible.isReal),
    ang_real]

end Twist

namespace Dial
variable {q : Nat.Primes} (A : AV ℚ)

variable {m : ℕ} (D : Dial q m)
  {F : Type} [Field F] [NumberField F] [Algebra ℚ F] [IsGalois ℚ F]

def Cut (i : F →ₐ[ℚ] AlgebraicClosure ℚ) : Prop := (GalAbs.quotient i).ker = D.ψ.geo.ker

theorem exists_cut :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : Algebra ℚ F) (_ : IsGalois ℚ F)
      (i : F →ₐ[ℚ] AlgebraicClosure ℚ), D.Cut i := by
  obtain ⟨F,h⟩ := GalAbs.exists_quotient_ker_eq _ D.ψ.geo_open_ker
  refine ⟨F, inferInstance, NumberField.of_module_finite ℚ _, _, ?_, F.val, h⟩
  infer_instance

variable {i : F →ₐ[ℚ] AlgebraicClosure ℚ}

omit [NumberField F] in
lemma descend (c : D.Cut i) :
    ∃ η : Gal(F/ℚ) →* ℂ, Function.Injective η ∧
      ∀ g, D.ψ.geo g = η (GalAbs.quotient i g) := by
  obtain ⟨η,e⟩ := exists_factor_of_surjective _ (GalAbs.quotient_surjective i)
    D.ψ.geo c.le
  refine ⟨η, (η.ker_eq_bot_iff).mp (le_bot_iff.mp ?_), DFunLike.ext_iff.mp e⟩
  intro σ h
  obtain ⟨g,rfl⟩ := GalAbs.quotient_surjective i σ
  exact c.ge (show D.ψ.geo g = 1 from (DFunLike.ext_iff.mp e g).trans h)

variable [NeZero m]

lemma inertial_primitive : ∃ g ∈ (ratPlace q).inertia, IsPrimitiveRoot (D.ψ.geo g) m := by
  obtain ⟨y,p,h⟩ := D.generator
  have hy := p.ne_zero (Nat.sub_pos_of_lt q.2.one_lt).ne'
  have : (ratPlace q).inertia.map (cycMod ℚ q) = ⊤ := by
    have step (n : ℕ) [NeZero n] (e : (ratPlace q).p.val ^ 1 = n) :
        (ratPlace q).inertia.map (cycMod ℚ n) = ⊤ := by
      subst n
      exact inertia_cycMod_prime_pow _ _
    exact step _ (pow_one _)
  obtain ⟨g,hg,e⟩ := this.ge (Subgroup.mem_top ((Units.mk0 y hy)⁻¹))
  refine ⟨g,hg,?_⟩
  rw [MulChar.geo_apply,e,inv_inv]
  exact h

lemma degree (c : D.Cut i) : Module.finrank ℚ F = m := by
  obtain ⟨η,j,h⟩ := D.descend c
  obtain ⟨g,-,p⟩ := D.inertial_primitive
  let τ := GalAbs.quotient i g
  have p' : IsPrimitiveRoot (η τ) m := h g ▸ p
  rw [← IsGalois.card_aut_eq_finrank]
  refine Eq.trans (Nat.card_congr
    (Equiv.ofBijective (fun a : Fin m => τ ^ a.val) ?_).symm) (Nat.card_fin m)
  constructor
  · intro a b e
    dsimp only at e
    exact Fin.ext (p'.pow_inj a.isLt b.isLt (by rw [← map_pow, ← map_pow η,e]))
  · intro σ
    obtain ⟨s,rfl⟩ := GalAbs.quotient_surjective i σ
    obtain ⟨n,hn,e⟩ := p'.eq_pow_of_pow_eq_one (show D.ψ.geo s ^ m = 1 from D.m_pow (Units.ne_zero _))
    exact ⟨⟨n,hn⟩, j (by rw [map_pow,e,h])⟩

def bearings (j : ZMod m) := theta A (D.twist j)

def Valid := ∀ j, Can (twisted A (D.twist j)).L

omit [NeZero m] in
lemma zero (h : D.Valid A) : D.bearings A 0 = 0 := by
  have h0 := h 0
  rw [bearings,twist_zero]
  rw [twist_zero] at h0
  exact theta_one _ h0

private lemma factor (c : D.Cut i) (j : Fin m) (z : ℂ) (hz : 1/2 < z.re) :
    (twisted (A.traceKernel F) (D.twist j.val)).L z =
      ∏ k : {k : Fin m // k ≠ j}, (twisted A (D.twist k.val.val)).L z := by
  obtain ⟨η,inj,e⟩ := D.descend c
  have h (b : Fin m) :
      (line (η ^ b.val)).pull (GalAbs.quotient i).toMonoidHom =
        line (D.twist b.val).geo := by
    ext g
    change (η ^ b.val) (GalAbs.quotient i g) * _ = _
    rw [twist, ZMod.val_natCast_of_lt b.isLt, line_apply, MulChar.geo_apply,
      MulChar.pow_apply_coe, ← MulChar.geo_apply, e]
    rfl
  simpa only [h] using! Rational.traceKernel_L A i η inj (D.degree c) j hz

private lemma cut_out (c : D.Cut i) (h : D.Valid A) (j : ZMod m) :
    Can (twisted (A.traceKernel F) (D.twist j)).L ∧
    lead (twisted A (D.twist j)).L * lead (twisted (A.traceKernel F) (D.twist j)).L =
      ∏ k : Fin m, lead (twisted A (D.twist k.val)).L := by
  let k : Fin m := ⟨j.val,ZMod.val_lt _⟩
  obtain ⟨can,e⟩ := Can.prod _ (fun _ => h _) (D.factor A c k)
  rw [← show (k.val : ZMod m) = j from ZMod.natCast_zmod_val j]
  exact ⟨can, by rw [e, Fintype.prod_eq_mul_prod_subtype_ne (fun k : Fin m =>
    lead (twisted A (D.twist k.val)).L) k]⟩

theorem trace (c : D.Cut i) (h : D.Valid A) :
    D.Valid (A.traceKernel F) ∧ ∀ j, D.bearings (A.traceKernel F) j = -D.bearings A j := by
  have ht : D.Valid (A.traceKernel F) := fun j => (D.cut_out A c h j).1
  have e (j) : D.bearings A j + D.bearings (A.traceKernel F) j =
      ang (∏ k : Fin m, lead (twisted A (D.twist k.val)).L) := by
    rw [← (D.cut_out A c h j).2, ang_mul (lead_ne _ _ (h j)) (lead_ne _ _ (ht j))]
    rfl
  exact ⟨ht, fun j => neg_eq_of_add_eq_zero_right (by
    rw [e,← e 0,D.zero A h,D.zero _ ht,zero_add]) |>.symm⟩

end Dial
end BSD.P8.Bearings

end OAI.NumberTheory.BirchSwinnertonDyer
