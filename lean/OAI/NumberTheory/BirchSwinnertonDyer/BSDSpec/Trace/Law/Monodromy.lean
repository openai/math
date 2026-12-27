module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Law.Law
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.LawAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Law.Space
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.CompactAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TracePlusMixed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.SS
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EulerTrace
import OAI.NumberTheory.BirchSwinnertonDyer.Decomposition

/-!
# The monodromy model, its compact form law and polynomial test representations

Here we prove:

* Existence of the literal matrix Zariski closure model.
* For any such model: reductivity, weight-operation, maximal compact
  subgroup and spectral tuple map.
* Normalization at each good place into that compact form.
* Each test term reads the character of a regular representation,
  pure on pullback, with good dimension and field control.
* Consequently, by Stone–Weierstrass and the fundamental trace lemma
  (imports), the tuple law is a `RegularLaw`.

Exact discrepancies for this law are next.
-/

@[expose] public section

noncomputable section

/-! ## Joint monodromy models -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSDSpec.Trace.Law

open Abelian Module

variable {I D : Type} [Fintype I] [Group D] [Finite D]
  {n : Type} [Fintype n] [DecidableEq n]
  {M : Subgroup (GL n ℂ)} {G : Type} [Group G]

lemma bundle_induction (T : I → Rho G) (χ : G →* ℂ) (pr : G →* D)
    {P : Rho G → Prop}
    (hprod : ∀ {A B}, P A → P B → P (A.prod B))
    (hT : ∀ i, P (T i)) (hχ : P (Rho.line χ))
    (hp : P ((leftRegular D).pull pr)) : P (bundle T χ pr) := by
  unfold bundle
  generalize (Finset.univ : Finset I).toList = l
  induction l with
  | nil => exact hprod hχ hp
  | cons i _ ih => exact hprod (hT i) ih

lemma bundle_pull (T : I → Rho M) (χ : M →* ℂ) (pr : M →* D) (j : G →* M) :
    (bundle T χ pr).pull j =
      bundle (fun i => (T i).pull j) (χ.comp j) (pr.comp j) := by
  unfold bundle
  generalize (Finset.univ : Finset I).toList = l
  induction l with
  | nil => rfl
  | cons _ _ ih => rw [List.foldr_cons, List.foldr_cons, Rho.pull_prod, ih]

-- A representation extending regularly along j.
private def Extends (j : G →* M) (A : Rho G) : Prop :=
  ∃ W : Rho M, W.Regular ∧ A.Iso (W.pull j)

variable {j : G →* M} {A B : Rho G}

private lemma Extends.concrete (hd : ZDense M (Set.range j)) (h : Extends j A) :
    ∃ σ : Representation ℂ M A, (Rho.of σ).Regular ∧ σ.comp j = A.ρ := by
  obtain ⟨W, hW, ⟨e⟩⟩ := h
  obtain ⟨σ, hσ, hj, -⟩ := hW.lift hd A e.toLinearMap e.toLinearEquiv.injective
    (fun x => LinearMap.congr_fun (e.isIntertwining' x))
  exact ⟨σ, hσ, hj⟩

private lemma Extends.of_prod (hd : ZDense M (Set.range j)) (h : Extends j (A.prod B)) :
    Extends j A ∧ Extends j B := by
  obtain ⟨W, hW, e⟩ := h
  obtain ⟨A', B', hA, hB, rfl, rfl⟩ := hW.exists_pull_prod hd e
  exact ⟨⟨A', hA, .refl _⟩, ⟨B', hB, .refl _⟩⟩

private lemma Extends.of_bundle (hd : ZDense M (Set.range j))
    {T : I → Rho G} {χ : G →* ℂ} {pr : G →* D} (h : Extends j (bundle T χ pr)) :
    (∀ i, Extends j (T i)) ∧ Extends j (Rho.line χ) ∧
      Extends j ((leftRegular D).pull pr) := by
  suffices (∀ i ∈ Finset.univ.toList, Extends j (T i)) ∧
      Extends j (Rho.line χ) ∧ Extends j ((leftRegular D).pull pr) by simpa
  unfold bundle at h
  generalize (Finset.univ : Finset I).toList = l at *
  induction l with
  | nil => exact ⟨by simp, h.of_prod hd⟩
  | cons i _ ih =>
    rw [List.foldr_cons] at h
    obtain ⟨h1, h2⟩ := h.of_prod hd
    obtain ⟨h3, h4⟩ := ih h2
    exact ⟨by simpa using And.intro h1 h3, h4⟩

private lemma Extends.of_line (hd : ZDense M (Set.range j)) {χ : G →* ℂ}
    (h : Extends j (Rho.line χ)) :
    ∃ χ' : M →* ℂ, ⇑χ' ∈ reg M ∧ χ'.comp j = χ := by
  obtain ⟨σ, hσ, hj⟩ := h.concrete hd
  change Representation ℂ M ℂ at σ
  let χ' : M →* ℂ := {
    toFun g := σ g 1
    map_one' := by simp
    map_mul' x y := by
      rw [map_mul, End.mul_apply, mul_comm]
      simpa using (σ x).map_smul (σ y 1) 1
  }
  refine ⟨χ', hσ 1 LinearMap.id, MonoidHom.ext fun x => ?_⟩
  exact (DFunLike.congr_fun (DFunLike.congr_fun hj x) 1).trans (mul_one _)

lemma char_leftRegular [DecidableEq D] (d : D) :
    (leftRegular D).char d = if d = 1 then (Nat.card D : ℂ) else 0 :=
  Representation.character_leftRegular _ _

lemma injective_leftRegular : Function.Injective (leftRegular D).ρ := by
  classical
  apply (injective_iff_map_eq_one _).mpr
  intro d hd
  have he : (leftRegular D).char d = (leftRegular D).char 1 :=
    congrArg (LinearMap.trace ℂ (leftRegular D)) (hd.trans (map_one _).symm)
  by_contra h
  rw [char_leftRegular, _root_.ite_eq_right h, char_leftRegular, _root_.ite_eq_left rfl] at he
  exact (Nat.cast_ne_zero.mpr Nat.card_pos.ne') he.symm

private lemma takes_values {D : Type} [Finite D]
    (hd : ZDense M (Set.range j)) {W : Rho M} (hW : W.Regular)
    (A : D → End ℂ W) (h : ∀ x, ∃ d, W.ρ (j x) = A d) (y : M) :
    ∃ d, W.ρ y = A d := by
  have := Fintype.ofFinite D
  by_contra! hy
  choose v hv using fun d => DFunLike.ne_iff.mp (hy d)
  choose e he using fun d => DFunLike.ne_iff.mp ((eval_apply_injective ℂ).ne (hv d))
  let f d (x : M) := e d (W.ρ x (v d)) - e d (A d (v d))
  apply (show ∏ d, f d y ≠ 0 from Finset.prod_ne_zero_iff.mpr
    fun d _ => sub_ne_zero.mpr (he d))
  refine hd _ (RegFn.prod fun d _ => RegFn.sub (hW (v d) (e d)) (RegFn.const _)) ?_ y
  rintro _ ⟨x, rfl⟩
  obtain ⟨d, hx⟩ := h x
  exact Finset.prod_eq_zero (Finset.mem_univ d) (by rw [hx, sub_self])

private lemma Extends.of_leftRegular (hd : ZDense M (Set.range j)) {π : G →* D}
    (h : Extends j ((leftRegular D).pull π)) :
    ∃ p : M →* D, (∀ f : D → ℂ, (fun x => f (p x)) ∈ reg M) ∧ p.comp j = π := by
  obtain ⟨σ, hσ, hj⟩ := h.concrete hd
  change Representation ℂ M (leftRegular D) at σ
  have hj' x : σ (j x) = (leftRegular D).ρ (π x) := DFunLike.congr_fun hj x
  choose p hp using takes_values hd hσ (leftRegular D).ρ fun x => ⟨_, hj' x⟩
  change ∀ y, σ y = _ at hp
  let p' : M →* D := {
    toFun := p
    map_one' := injective_leftRegular (by rw [← hp, map_one, map_one])
    map_mul' x y := injective_leftRegular (by rw [map_mul, ← hp, ← hp, ← hp, map_mul])
  }
  refine ⟨p', ?_, MonoidHom.ext fun x =>
    injective_leftRegular ((hp (j x)).symm.trans (hj' x))⟩
  intro f
  let e := (Finsupp.linearCombination ℂ f).comp (MonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap
  refine RegFn.congr (hσ (MonoidAlgebra.single 1 1) e) fun y => ?_
  change e (σ y _) = f (p y)
  rw [hp]
  change e (Representation.ofMulAction ℂ D D (p y) _) = _
  simp [e]

omit [Finite D] in
lemma regular_pull {p : M →* D} (hp : ∀ f : D → ℂ, (fun x => f (p x)) ∈ reg M)
    (τ : Rho D) : (τ.pull p).Regular :=
  fun v e => hp (fun d => e (τ.ρ d v))

variable {K : Type} [Field K]

private lemma Extends.exists_pull (hd : ZDense M (Set.range j)) (h : Extends j A) :
    ∃ T : Rho M, T.Regular ∧ T.pull j = A := by
  obtain ⟨σ, hσ, hj⟩ := h.concrete hd
  exact ⟨Rho.of σ, hσ, congrArg Rho.of hj⟩

lemma model (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] (V : I → Rho (Galois K))
    (π : Galois K →* D) :
    Nonempty (Model ℓ V π) := by
  let A := bundle (fun i => (V i).ss) (cyclo K ℓ) π
  let b := finBasis ℂ A
  let M := zcl (A.toGL b).range
  let j : Galois K →* M := zfactor (A.toGL b)
  have hd : ZDense M (Set.range j) := zdense_zfactor _
  have hi : A.Iso ((Rho.ofGL M.subtype).pull j) := A.iso_toGL b
  have he : Extends j A := ⟨_, Rho.regular_ofGL M, hi⟩
  obtain ⟨het, hec, hep⟩ := he.of_bundle hd
  choose T hT hTj using fun i => (het i).exists_pull hd
  obtain ⟨χ, hχ, hχj⟩ := hec.of_line hd
  obtain ⟨p, hp, hpj⟩ := hep.of_leftRegular hd
  refine ⟨⟨_, M, j, zclosed_zcl, hd, T, χ, p, hT, hχ, hp,
    fun i => by rw [hTj]; exact .refl _, hχj, hpj, ?_⟩⟩
  have hr : (bundle T χ p).Regular :=
    bundle_induction _ _ _ Rho.Regular.prod hT (Rho.regular_line hχ) (regular_pull hp _)
  apply (Rho.regular_ofGL M).iso_of_pull hr hd
  rw [bundle_pull, funext hTj, hχj, hpj]
  exact hi.symm

namespace Model

variable {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ] {V : I → Rho (Galois K)}
  {π : Galois K →* D} (m : Model ℓ V π)

lemma roots (i : I) (x : Galois K) : (m.T i).roots (m.j x) = (V i).roots x :=
  (congrFun (m.pull i).roots_eq x).trans ((V i).roots_ss x)

lemma dim (i : I) : (m.T i).dim = (V i).dim :=
  (m.pull i).dim_eq.trans (V i).dim_ss

lemma regular_finite (τ : Rho D) : (τ.pull m.pr).Regular :=
  regular_pull m.regular_pr τ

lemma defining_pull :
    ((Rho.ofGL m.M.subtype).pull m.j).Iso
      (bundle (fun i => (m.T i).pull m.j) (cyclo K ℓ) π) := by
  simpa only [bundle_pull, m.chi_comp, m.pr_comp] using m.defining.pull m.j

lemma reductive : IsReductive m.M := by
  refine ⟨m.closed, ((Rho.regular_ofGL _).semisimple_pull_iff m.dense).mp
    (m.defining_pull.semisimple_iff.mpr ?_)⟩
  refine bundle_induction _ _ _ Rho.Semisimple.prod
    (fun i => (m.pull i).semisimple_iff.mpr (V i).semisimple_ss) (Rho.semisimple_line _) ?_
  exact (leftRegular D).semisimple_of_finite.pull π inferInstance

lemma reductive_ker : IsReductive (charKer m.χ) :=
  m.reductive.charKer m.regular_chi

lemma le_ker_j (H : Subgroup (Galois K))
    (hv : ∀ i, H ≤ (V i).ρ.ker)
    (hc : H ≤ (cyclo K ℓ).ker)
    (hf : H ≤ ((leftRegular D).pull π).ρ.ker) : H ≤ m.j.ker := by
  have h : m.j.ker = ((Rho.ofGL m.M.subtype).pull m.j).ρ.ker := by
    rw [Rho.ker_pull, Rho.ker_ofGL]
    simp
  rw [h, m.defining_pull.ker_eq]
  refine bundle_induction _ _ _ (P := fun W => H ≤ W.ρ.ker) ?_ ?_ ?_ hf
  · intro A B hA hB
    rw [Rho.ker_prod]
    exact le_inf hA hB
  · intro i
    rw [(m.pull i).ker_eq]
    exact (hv i).trans (V i).ker_le_ss
  · rwa [Rho.ker_line]

lemma roots_ofGL (g : m.M) {P : ℂ → Prop}
    (ht : ∀ i, ∀ z ∈ (m.T i).roots g, P z) (hc : P (m.χ g))
    (hf : ∀ z ∈ (leftRegular D).roots (m.pr g), P z) :
    ∀ z ∈ g.val.val.charpoly.roots, P z := by
  change ∀ z ∈ (m.M.subtype g).val.charpoly.roots, P z
  rw [← Rho.roots_ofGL, m.defining.roots_eq]
  refine bundle_induction _ _ _ (P := fun W => ∀ z ∈ W.roots g, P z) ?_ ht ?_ hf
  · intro A B hA hB z
    rw [Rho.roots_prod, Multiset.mem_add]
    exact Or.rec (hA z) (hB z)
  · simpa [Rho.roots_line] using hc

end Model
end BSDSpec.Trace.Law

/-! ## Normalizing Frobenius into the compact form -/

namespace BSDSpec.Trace.Law

open Abelian BSD Filter MeasureTheory

variable {K : Type} [Field K] [NumberField K] [Places K]
  {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ] {E : IntermediateField ℚ ℂ}
  {I D : Type} [Fintype I] [Group D] [Finite D]
  {V : I → Rho (Galois K)} {w d : I → ℕ} {π : Galois K →* D}
  (h : Input (standard K) ℓ E V w d π) (m : Model ℓ V π)
  {U : Subgroup (GL (Fin m.n) ℂ)} (hu : IsMaxCompact (charKer m.χ) U)

namespace Input

include h

omit [Finite D] in
lemma good : ∀ᶠ v in cofinite, Good (standard K) ℓ V w v := by
  filter_upwards [FPlace.tendsto_p.eventually (eventually_cofinite_ne ℓ),
    eventually_all.mpr (fun i => (h.pure i).pureAt)] with v hv ht
  exact ⟨cyclo_frob v hv, fun i z hz => (ht i).norm z hz (.id _)⟩

omit [Fintype I] [Finite D] in
lemma artin (τ : Rho D) : (τ.pull π).Artin :=
  Subgroup.isOpen_mono (fun _ hx =>
    show τ.ρ _ = 1 from (congrArg τ.ρ hx).trans (map_one _)) h.open_kernel

lemma unram : ∀ᶠ v : FPlace K in cofinite, v.inertia ≤ m.j.ker := by
  filter_upwards [FPlace.tendsto_p.eventually (eventually_cofinite_ne ℓ),
    eventually_all.mpr (fun i => (h.pure i).unram),
    FPlace.eventually_inertia_le (h.artin (leftRegular D))] with v hv ht hp
  exact m.le_ker_j _ ht (fun _ => cyclo_inertia v hv) hp

lemma pure_pull (i : I) :
    IsPure (standard K) ℓ E (w i) ((m.T i).pull m.j) :=
  ((h.pure i).of_char (V i).char_ss_fun (V i).ker_le_ss).iso (m.pull i).symm

end Input

def Scalar (w : I → ℕ) (m : Model ℓ V π) (z : ℂ) (c : m.M) : Prop :=
  m.χ c = z^2 ∧ m.pr c = 1 ∧ ∀ i, (m.T i).ρ c = z ^ w i • 1

omit [NumberField K] [Places K] in
lemma Model.chi_j (x) : m.χ (m.j x) = cyclo K ℓ x := DFunLike.congr_fun m.chi_comp x
omit [NumberField K] [Places K] in
lemma Model.pr_j (x) : m.pr (m.j x) = π x := DFunLike.congr_fun m.pr_comp x

include h in
lemma Input.scalar (z : ℂ) (hz : z ≠ 0) : ∃ c, Scalar w m z c := by
  obtain ⟨v,hv⟩ := h.good.exists
  change FPlace K at v
  have hq : 1 < (v.q : ℝ) := by exact_mod_cast v.one_lt_q
  obtain ⟨c,hc⟩ := deligne_scalar m.closed (m.j v.arithFrob) hq hz
  refine ⟨c, ?_, ?_, fun i => hc _ (m.regular i) _ (m.roots i _ ▸ hv.2 i)⟩
  · have he := hc _ (Rho.regular_line m.regular_chi) 2 (by
      have hχ : m.χ (m.j v.arithFrob) = v.q := (m.chi_j _).trans hv.1
      simp [Rho.roots_line, hχ])
    have he' : m.χ c * 1 = z^2 * 1 := LinearMap.congr_fun he (1 : ℂ)
    simpa using he'
  · have he := hc _ (m.regular_finite (leftRegular D)) 0 (by
      rw [Rho.roots_pull]
      intro a ha
      simp [(leftRegular D).norm_root _ ha])
    apply injective_leftRegular
    rw [map_one]
    simpa using! he

-- The spectral tuple map and law from the model

omit [NumberField K] [Places K] in
include hu in
lemma max_le : U ≤ m.M := hu.le.trans (charKer_le _)

abbrev inc : U →* m.M := Subgroup.inclusion (max_le m hu)

omit [NumberField K] [Places K] in
lemma chi_inc (u : U) : m.χ (inc m hu u) = 1 :=
  val_mem_charKer.mp (hu.le u.prop)

namespace Input

def readout (u : U) : Space d D :=
  (fun i => ⟨_, (m.T i).roots (inc m hu u),
    by rw [Rho.card_roots, m.dim, h.dim],
    fun _ => (m.regular i).norm_root (max_le m hu) hu.isCompact u.prop,
    fun _ => rfl⟩, cl (m.pr (inc m hu u)))

lemma continuous_readout : Continuous (h.readout m hu) := by
  have hi : Continuous (inc m hu) := (RegularMap.inclusion _).continuous
  refine Continuous.prodMk (continuous_pi fun i =>
    Continuous.subtype_mk (continuous_pi fun k => ?_) _) ?_
  · simp_rw [← Rho.char_wedge]
    exact (continuous_of_mem_reg (((m.regular i).wedge k).char_mem)).comp hi
  · refine Continuous.comp (g := fun x => cl (m.pr x)) ?_ hi
    classical
    apply continuous_def.mpr
    intro s _
    have hc := continuous_of_mem_reg (m.regular_pr (fun d => if cl d ∈ s then 1 else 0))
    simpa [Set.preimage] using isOpen_ne_fun hc (continuous_const (y := 0))

variable [CompactSpace U] [MeasurableSpace U] [BorelSpace U]

def measure : Measure (Space d D) := (haarProb U).map (h.readout m hu)

instance : IsProbabilityMeasure (h.measure m hu) :=
  (Measure.isProbabilityMeasure_map_iff (h.continuous_readout m hu).measurable.aemeasurable).mpr inferInstance

lemma pos (Ω : Set (Space d D)) (ho : IsOpen Ω) (hn : ∃ u, h.readout m hu u ∈ Ω) :
    0 < h.measure m hu Ω := by
  rw [measure, Measure.map_apply (h.continuous_readout m hu).measurable ho.measurableSet]
  exact (ho.preimage (h.continuous_readout m hu)).measure_pos _ hn

end Input

-- Given unit spectrum, find a point of U with the same spectra
-- (Jordan decomposition then conjugation).

omit [NumberField K] [Places K] in
lemma to_compact (x : m.M) (hc : m.χ x = 1)
    (hx : ∀ i, ∀ z ∈ (m.T i).roots x, ‖z‖ = 1) :
    ∃ u, ∀ T : Rho m.M, T.Regular → T.roots (inc m hu u) = T.roots x := by
  obtain ⟨y,hym,hj⟩ := m.reductive_ker.zclosed.exists_jordan (val_mem_charKer.mpr hc)
  have hs : ∀ z ∈ y.val.charpoly.roots, ‖z‖ = 1 := by
    rw [hj.roots_eq]
    exact m.roots_ofGL x hx (by simp [hc]) (fun _ => (leftRegular D).norm_root _)
  obtain ⟨g,hg,hu'⟩ := m.reductive_ker.conj_mem hu hym hj.eigen hs
  refine ⟨⟨_, hu'⟩, fun T hT => ?_⟩
  let y' : m.M := ⟨y, charKer_le _ hym⟩
  let g' : m.M := ⟨g, charKer_le _ hg⟩
  exact (T.roots_conj g' y').trans (hj.rep_roots (y := y') m.closed hT)

/-- T respects weight-h scalars. -/
def Weight (w : I → ℕ) (m : Model ℓ V π) (T : Rho m.M) (k : ℕ) : Prop :=
  ∀ z : ℂ, z ≠ 0 → ∀ c, Scalar w m z c → T.ρ c = z ^ k • 1

abbrev growth (v : FPlace K) (k : ℕ) : ℝ := (v.q : ℝ) ^ ((k : ℝ) / 2)

lemma growth_pos (v : FPlace K) (k : ℕ) : 0 < growth v k :=
  Real.rpow_pos_of_pos (by exact_mod_cast v.q_pos) _

open Polynomial in
private lemma roots_divide {G : Type} [Group G] (T : Rho G) (x c : G) (z : ℂ)
    (hc : T.ρ c = z⁻¹ • 1) : T.roots (x*c) = (T.roots x).map (· / z) := by
  rw [Rho.roots, Rho.roots, map_mul, hc, mul_smul_comm, mul_one]
  have eq : z⁻¹ • T.ρ x = aeval (T.ρ x) (C (z⁻¹) * X) := by
    rw [map_mul, aeval_C, aeval_X, Algebra.smul_def]
  rw [eq, Common.roots_charpoly_aeval]
  exact Multiset.map_congr rfl fun _ _ => by rw [eval_mul, eval_C, eval_X, div_eq_inv_mul]

/-- Normalize at a good place. The second output works for all
polynomial test representations at once. -/
lemma Input.normalize (v : FPlace K) (hv : Good (standard K) ℓ V w v) :
    ∃ u : U, Matches (standard K) V w d π v (h.readout m hu u) ∧
      ∀ (T : Rho m.M) k, T.Regular → Weight w m T k →
        T.char (m.j v.arithFrob) = growth v k * T.char (inc m hu u) := by
  let z : ℂ := (growth v 1 : ℂ)⁻¹
  have hz : z ≠ 0 := inv_ne_zero (by exact_mod_cast (growth_pos v 1).ne')
  have hp (k : ℕ) : z ^ k = (growth v k : ℂ)⁻¹ := by
    dsimp [z]
    rw [inv_pow, ← Complex.ofReal_pow]
    unfold growth
    rw [← Real.rpow_mul_natCast (by positivity)]
    congr 3; push_cast; ring
  obtain ⟨c,hc⟩ := h.scalar m z hz
  let x := m.j v.arithFrob * c
  have hχ : m.χ x = 1 := by
    have hχ' : m.χ (m.j v.arithFrob) = v.q := (m.chi_j _).trans hv.1
    rw [map_mul, hχ', hc.1, hp]
    simp [growth]
  have ht (i) : (m.T i).roots x =
      ((V i).roots v.arithFrob).map (· / (growth v (w i) : ℂ)) := by
    rw [roots_divide (z := growth v (w i)), m.roots]
    rw [hc.2.2, hp]
  have hn (i) : ∀ a ∈ (m.T i).roots x, ‖a‖ = 1 := by
    rw [ht]
    intro a ha
    obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp ha
    have hb' : ‖b‖ = growth v (w i) := hv.2 i b hb
    rw [norm_div, hb', Complex.norm_real, Real.norm_of_nonneg (growth_pos _ _).le,
      div_self (growth_pos _ _).ne']
  obtain ⟨u,hu'⟩ := to_compact m hu x hχ hn
  have htr (T : Rho m.M) (hr : T.Regular) : T.char (inc m hu u) = T.char x := by
    rw [← T.sum_roots, hu' T hr, T.sum_roots]
  refine ⟨u, ⟨fun i k => congrArg (·.esymm k) ((hu' _ (m.regular i)).trans (ht i)), ?_⟩, ?_⟩
  · change cl (m.pr _) = cl (π v.arithFrob)
    rw [show π v.arithFrob = m.pr x by rw [map_mul, hc.2.1, mul_one, m.pr_j]]
    exact cl_eq_of_char fun τ => htr _ (m.regular_finite τ)
  · intro T k hr hw
    rw [htr T hr, Rho.char, Representation.character, Representation.character, map_mul,
      hw z hz c hc, hp, mul_smul_comm, mul_one, map_smul, smul_eq_mul,
      mul_inv_cancel_left₀ (by exact_mod_cast (growth_pos _ _).ne')]

include h in
lemma Input.x :
    ∃ x : FPlace K → Space d D, ∀ v, Good (standard K) ℓ V w v →
      Matches (standard K) V w d π v (x v) := by
  obtain ⟨m⟩ := model ℓ V π
  obtain ⟨U,hu⟩ := m.reductive_ker.exists_maxCompact
  refine Classical.skolem (p := fun v y =>
    Good (standard K) ℓ V w v → Matches (standard K) V w d π v y) |>.mp <| ?_
  intro v
  by_cases hv : Good (standard K) ℓ V w v
  · obtain ⟨u,hm,-⟩ := h.normalize m hu v hv
    exact ⟨_, fun _ => hm⟩
  · exact ⟨h.readout m hu 1, fun h' => (hv h').elim⟩

omit [Fintype I] [Finite D] in
lemma Matches.unique {v} {x y : Space d D}
    (hx : Matches (standard K) V w d π v x)
    (hy : Matches (standard K) V w d π v y) : x = y :=
  Prod.ext (funext fun i => Subtype.ext (funext fun k => (hx.1 i k).trans (hy.1 i k).symm))
    (hx.2.trans hy.2.symm)

end BSDSpec.Trace.Law

/-! ## Tensor representations for polynomial tests -/

namespace BSDSpec.Trace.Law

open Abelian BSD Filter MeasureTheory

variable {K : Type} [Field K] [NumberField K] [Places K]
  {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ] {E : IntermediateField ℚ ℂ}
  {I D : Type} [Fintype I] [Group D] [Finite D]
  {V : I → Rho (Galois K)} {w d : I → ℕ} {π : Galois K →* D}
  (h : Input (standard K) ℓ E V w d π) (m : Model ℓ V π)
  {U : Subgroup (GL (Fin m.n) ℂ)} (hu : IsMaxCompact (charKer m.χ) U)

/-- Representation realizing a test function. -/
structure Realizes (F : IntermediateField ℚ ℂ)
    (k n : ℕ) (f : Space d D → ℂ) (T : Rho m.M) : Prop where
  continuous : Continuous f
  regular : T.Regular
  dim : T.dim = n
  weight : Weight w m T k
  pure : IsPure (standard K) ℓ F k (T.pull m.j)
  eval (u : U) : f (h.readout m hu u) = T.char (inc m hu u)

namespace Realizes

open scoped ComplexConjugate

variable {h m hu} {F : IntermediateField ℚ ℂ} {k n : ℕ}
  {f : Space d D → ℂ} {T : Rho m.M}
  (r : Realizes h m hu F k n f T)
include r

lemma ss : (T.pull m.j).Semisimple :=
  (r.regular.semisimple_pull_iff m.dense).mpr (r.regular.semisimple m.reductive)

lemma scalar (z : ℂ) (hz : z ≠ 0) : ∃ c : m.M, m.χ c = z^2 ∧ T.ρ c = z^k • 1 := by
  obtain ⟨c,hc⟩ := h.scalar m z hz
  exact ⟨c,hc.1,r.weight z hz c hc⟩

lemma mean [CompactSpace U] [MeasurableSpace U] [BorelSpace U] :
    (∫ y, f y ∂(h.measure m hu)) =
      ∫ u : U, T.char (inc m hu u) ∂(haarProb U) := by
  rw [Input.measure, integral_map (h.continuous_readout m hu).measurable.aemeasurable
    r.continuous.aestronglyMeasurable]
  simp_rw [r.eval]

lemma trace {x : FPlace K → Space d D}
    (hx : ∀ᶠ v in cofinite, Matches (standard K) V w d π v (x v)) :
    ∀ᶠ v : FPlace K in cofinite,
      (T.pull m.j).char v.arithFrob = growth v k * f (x v) := by
  filter_upwards [hx, h.good] with v hx hv
  obtain ⟨u,hm,hn⟩ := h.normalize m hu v hv
  rw [hx.unique hm, r.eval]
  exact hn T k r.regular r.weight

lemma mono {F' : IntermediateField ℚ ℂ} [FiniteDimensional ℚ F'] (he : F ≤ F') :
    Realizes h m hu F' k n f T := { r with pure := r.pure.mono he }

lemma mul {k' n' : ℕ} {g : Space d D → ℂ} {T' : Rho m.M}
    (s : Realizes h m hu F k' n' g T') :
    Realizes h m hu F (k+k') (n*n') (f*g) (T.tprod T') where
  continuous := r.continuous.mul s.continuous
  regular := r.regular.tprod s.regular
  dim := by rw [Rho.dim_tprod, r.dim, s.dim]
  weight := by
    intro z hz c hc
    change TensorProduct.map (T.ρ c) (T'.ρ c) =
      z ^ (k+k') • (1 : Module.End ℂ (TensorProduct ℂ T T'))
    rw [r.weight z hz c hc, s.weight z hz c hc, TensorProduct.map_smul_left,
      TensorProduct.map_smul_right, smul_smul, TensorProduct.map_one, pow_add]
  pure := by rw [Rho.pull_tprod]; exact r.pure.tprod s.pure
  eval _ := by rw [Pi.mul_apply, r.eval, s.eval, Rho.char_tprod]

lemma conjugate :
    Realizes h m hu F k n (fun y => conj (f y)) (T.dual.twist (m.χ ^ k)) where
  continuous := r.continuous.star
  regular := r.regular.dual.twist (RegFn.pow m.regular_chi k)
  dim := by simp [r.dim]
  weight := by
    intro z hz c hc
    have hci : (z ^ k) • T.ρ c⁻¹ = 1 := by
      rw [← one_mul (T.ρ c⁻¹), ← smul_mul_assoc, ← r.weight z hz c hc, ← map_mul]
      simp
    change (m.χ ^ k) c • Module.Dual.transpose (T.ρ c⁻¹) =
      z ^ k • (1 : Module.End ℂ (Module.Dual ℂ T))
    rw [MonoidHom.pow_apply, hc.1, pow_right_comm, sq, mul_smul,
      ← map_smul, hci]
    rfl
  pure := by
    rw [Rho.pull_twist, Rho.pull_dual, show (m.χ ^ k).comp m.j = cyclo K ℓ ^ k by
      ext; simp [m.chi_j]]
    exact r.pure.adj
  eval u := by
    rw [r.eval, Rho.char_twist, MonoidHom.pow_apply, chi_inc, one_pow, one_mul,
      ← T.sum_roots, map_multiset_sum, ← T.dual.sum_roots, T.roots_dual]
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun a ha =>
      (Complex.inv_eq_conj (r.regular.norm_root (max_le m hu) hu.isCompact u.prop ha)).symm)

end Realizes

namespace Input

lemma realize_letter (a : Letter I) :
    ∃ T, Realizes h m hu E (a.k * w a.i) ((d a.i).choose a.k) a.eval T := by
  obtain ⟨i,k,b⟩ := a
  have r : Realizes h m hu E (k * w i) ((d i).choose k)
      (Letter.eval ⟨i,k,false⟩) ((m.T i).wedge k) := {
    continuous := Letter.continuous _
    regular := (m.regular i).wedge _
    dim := by rw [Rho.dim_wedge, m.dim, h.dim]
    weight := by
      intro z _ c hc
      rw [Rho.scalar_wedge _ _ (hc.2.2 i), ← pow_mul, mul_comm]
    pure := (h.pure_pull m i).wedge k
    eval := fun u => ((m.T i).char_wedge k _).symm
  }
  cases b
  · exact ⟨_, r⟩
  · exact ⟨_, r.conjugate⟩

lemma realize_finite (τ : Rho D) {F : IntermediateField ℚ ℂ}
    [FiniteDimensional ℚ F] (he : ∀ g, τ.char g ∈ F) :
    Realizes h m hu F 0 τ.dim (fun y => τ.char y.2.out) (τ.pull m.pr) where
  continuous := (continuous_of_discreteTopology (f := τ.char ∘ Classes.out)).comp continuous_snd
  regular := m.regular_finite τ
  dim := rfl
  weight := by
    intro z _ c hc
    change τ.ρ (m.pr c) = _
    rw [hc.2.1, map_one, pow_zero, one_smul]
  pure := by
    change IsPure _ _ _ _ (τ.pull (m.pr.comp m.j))
    rw [m.pr_comp]
    exact (h.artin τ).isPure fun _ => he _
  eval _ := char_out τ _

lemma realize_term (l : List (Letter I)) (τ : Rho D) :
    ∃ T, Realizes h m hu (E ⊔ IntermediateField.adjoin ℚ (Set.range τ.char))
      (height w l) (size d l * τ.dim) (term l τ) T := by
  have := h.field_finite
  have := τ.finite_charField
  induction l with
  | nil =>
    rw [show term (d := d) [] τ = (fun y => τ.char y.2.out) by ext; simp [term],
      show size d [] = 1 from rfl, one_mul]
    exact ⟨_, h.realize_finite m hu τ (fun g =>
      (le_sup_right : _ ≤ E ⊔ _) (IntermediateField.subset_adjoin ℚ _ ⟨g,rfl⟩))⟩
  | cons a l ih =>
    obtain ⟨_,r⟩ := h.realize_letter m hu a
    obtain ⟨_,s⟩ := ih
    rw [show size d (a :: l) = (d a.i).choose a.k * size d l from rfl, mul_assoc,
      show term (d := d) (a :: l) τ = a.eval * term l τ by ext; simp [term,mul_assoc]]
    exact ⟨_, (r.mono le_sup_left).mul s⟩

variable {x : FPlace K → Space d D}
  (hx : ∀ᶠ v in cofinite, Matches (standard K) V w d π v (x v))

include h hx

include hu in
lemma admitted (l : List (Letter I)) (τ : Rho D) :
    Admissible (standard K) w x l τ (E ⊔ IntermediateField.adjoin ℚ (Set.range τ.char)) := by
  obtain ⟨T,r⟩ := h.realize_term m hu l τ
  refine ⟨r.pure.finite, ?_⟩
  filter_upwards [r.trace hx, r.pure.pureAt] with v he hp
  change (growth v (height w l) : ℂ) * _ ∈ _
  rw [← he, ← Rho.sum_roots]
  simpa using hp.moment 1

lemma law [CompactSpace U] [MeasurableSpace U] [BorelSpace U] :
    RegularLaw (standard K) ℓ m.j x (h.measure m hu) where
  compact := by infer_instance
  metrizable := by infer_instance
  borel := by infer_instance
  prob := by infer_instance
  closed := m.closed
  dense := m.dense
  unram := h.unram m
  cyclo := ⟨m.χ,m.regular_chi,m.chi_comp⟩
  total := by
    refine dense_terms.mono (Submodule.span_mono ?_)
    rintro - ⟨l,τ,rfl⟩
    obtain ⟨T,r⟩ := h.realize_term m hu l τ
    refine ⟨T,_,_,r.regular,r.pure,r.ss,r.trace hx,?_⟩
    change ∃ Z, Sums.Rate _ _ _ (∫ y, term l τ y ∂(h.measure m hu)) Z
    rw [r.mean]
    exact ⟨_, fundamental m.dense m.reductive m.regular_chi m.chi_comp hu (max_le m hu)
      r.regular r.pure r.scalar (r.trace hx)⟩

end Input
end BSDSpec.Trace.Law

end OAI.NumberTheory.BirchSwinnertonDyer
