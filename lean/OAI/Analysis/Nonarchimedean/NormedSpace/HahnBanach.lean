module

public import OAI.Analysis.Nonarchimedean.NormedSpace.Basis
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.LinearPMap
import Mathlib.Order.Zorn

/-!
# Nonarchimedean completeness and Hahn–Banach

Finite-dimensional ultrametric spaces inherit completeness and spherical
completeness from the scalar field. Maps into a spherically complete space
extend from a subspace with the same norm bound. For a complete target,
countably many additional vectors of dense span suffice for an extension
with an arbitrarily small loss in the bound.

A projection which need only be contractive on a prescribed finite family
exists without completeness or a restriction on dimension.
-/

public section

namespace OAI.Analysis.Nonarchimedean.NormedSpace

open Module IsUltrametricDist

section Complete

variable {K E : Type*} [NormedField K]
  [SeminormedAddCommGroup E] [NormedSpace K E] [IsUltrametricDist E]

/-- Transfer a nested balls property of sequences from `K` to `E`. -/
private lemma finite_nested {ι : Type*} [Fintype ι] {b : Basis ι K E}
    {C D : ℝ} (hb : NearOrthogonal K C b) (hD : 0 ≤ D)
    (hK : ∀ (c : ℕ → K) (r : ℕ → ℝ),
      (∀ i j, i ≤ j → dist (c i) (c j) ≤ r i) → ∃ x, ∀ i, dist x (c i) ≤ D * r i)
    (c : ℕ → E) (r : ℕ → ℝ)
    (h : ∀ i j, i ≤ j → dist (c i) (c j) ≤ r i) :
    ∃ x, ∀ i, dist x (c i) ≤ (D*C) * r i := by
  have hnonneg (i : ℕ) : 0 ≤ (D*C) * r i :=
    mul_nonneg (mul_nonneg hD hb.nonneg) (dist_nonneg.trans (h i i le_rfl))
  have hcoord (k : ι) : ∃ x, ∀ i, dist x (b.repr (c i) k) * ‖b k‖ ≤ (D*C) * r i := by
    rcases (norm_nonneg (b k)).eq_or_lt with he|hp
    · exact ⟨0, fun i => by rw [← he, mul_zero]; exact hnonneg i⟩
    obtain ⟨x, hx⟩ := hK (fun i => b.repr (c i) k) (fun i => C * r i / ‖b k‖) (by
      intro i j hij
      rw [le_div_iff₀ hp, dist_eq_norm, ← Finsupp.sub_apply, ← map_sub]
      refine (hb.bound_repr _ _).trans ?_
      rw [← dist_eq_norm]
      exact mul_le_mul_of_nonneg_left (h i j hij) hb.nonneg)
    refine ⟨x, fun i => ?_⟩
    rw [← le_div_iff₀ hp, mul_assoc, mul_div_assoc]
    exact hx i
  choose x hx using hcoord
  refine ⟨∑ k, x k • b k, fun i => ?_⟩
  rw [dist_eq_norm, ← b.sum_repr (c i), ← Finset.sum_sub_distrib]
  refine norm_sum_le_of_forall_le_of_nonneg (hnonneg i) fun k _ => ?_
  rw [← sub_smul, norm_smul, ← dist_eq_norm]
  exact hx k i

private lemma compatible_of_nested {X : Type*} [PseudoMetricSpace X]
    {c : ℕ → X} {r : ℕ → ℝ} (h : ∀ i j, i ≤ j → dist (c i) (c j) ≤ r i) :
    ∀ i j, dist (c i) (c j) ≤ max (r i) (r j) := by
  intro i j
  rcases le_total i j with hij|hji
  · exact le_max_of_le_left (h i j hij)
  · rw [dist_comm]
    exact le_max_of_le_right (h j i hji)

variable (K E) [IsUltrametricDist K] [FiniteDimensional K E]

/-- Finite-dimensional seminormed spaces over a complete field are complete. -/
theorem finiteDimensional_complete [CompleteSpace K] : CompleteSpace E := by
  obtain ⟨b, hb⟩ := exists_nearOrthogonal_basis K E one_lt_two
  obtain ⟨r, -, hr, hr'⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  apply Metric.complete_of_convergent_controlled_sequences r hr
  intro c hc
  obtain ⟨x, hx⟩ := finite_nested hb zero_le_two
    (fun _ _ h => exists_approx_center one_lt_two _ _ (compatible_of_nested h))
    c r (fun i j hij => (hc _ _ _ le_rfl hij).le)
  refine ⟨x, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  have ht := hr'.const_mul (2*2 : ℝ)
  rw [mul_zero] at ht
  exact ((tendsto_order.mp ht).2 _ hε).mono fun i hi => by
    rw [dist_comm]
    exact (hx i).trans_lt hi

/-- Over a spherically complete field, finite-dimensional seminormed spaces too
are spherically complete. -/
theorem finiteDimensional_sphericallyComplete [SphericallyComplete K] :
    SphericallyComplete E := by
  obtain ⟨b, hb⟩ := exists_orthogonal_basis K E
  constructor
  intro c r _ h
  simpa only [one_mul] using finite_nested hb zero_le_one
    (fun _ _ h' => by
      simp only [one_mul]
      exact SphericallyComplete.exists_dist_le _ _ (compatible_of_nested h')) c r h

end Complete

section Extension

variable {K E F : Type*} [NormedField K]
  [SeminormedAddCommGroup E] [NormedSpace K E] [IsUltrametricDist E]
  [SeminormedAddCommGroup F] [NormedSpace K F] [IsUltrametricDist F]
  [CompleteSpace F]

private def Controlled (f : E →ₗ.[K] F) (C : ℝ) : Prop :=
  ∀ z : f.domain, ‖f z‖ ≤ C * ‖(z : E)‖

omit [IsUltrametricDist E] [IsUltrametricDist F] [CompleteSpace F] in
private lemma Controlled.mono {f : E →ₗ.[K] F} {C D : ℝ} (hf : Controlled f C)
    (h : C ≤ D) : Controlled f D :=
  fun z => (hf z).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

private lemma exists_value {f : E →ₗ.[K] F} {C D : ℝ} (hf : Controlled f C)
    (hC : 0 ≤ C) (hD : 1 ≤ D)
    (h : 1 < D ∨ SphericallyComplete F ∨ Dense (f.domain : Set E))
    (x : E) :
    ∃ y, ∀ z : f.domain, dist y (f z) ≤ D * (C * dist x (z : E)) := by
  let r (z : E) := C * dist x z
  have hdist (z w : f.domain) : dist (f z) (f w) ≤ max (r z) (r w) := by
    rw [dist_eq_norm, ← f.map_sub]
    refine (hf _).trans ?_
    rw [Submodule.coe_sub, ← dist_eq_norm]
    dsimp only [r]
    rw [← mul_max_of_nonneg _ _ hC]
    exact mul_le_mul_of_nonneg_left ((IsUltrametricDist.dist_triangle_max _ x _).trans
      (by rw [dist_comm _ x])) hC
  rcases hD.eq_or_lt with he|hlt
  · subst D
    simp only [one_mul]
    rcases h.resolve_left (lt_irrefl _) with hs|hd
    · exact SphericallyComplete.exists_dist_le f (fun z => r z) hdist
    -- Density improves an approximate center to an exact one
    obtain ⟨y, hy⟩ := exists_approx_center one_lt_two f (fun z => r z) hdist
    refine ⟨y, fun z => ?_⟩
    have ha (w : E) (hw : w ∈ f.domain) :
        dist y (f z) ≤ max (2 * r w) (max (r w) (r z)) :=
      (IsUltrametricDist.dist_triangle_max _ (f ⟨w, hw⟩) _).trans
        (max_le_max (hy ⟨w, hw⟩) (hdist ⟨w, hw⟩ z))
    have hr : Continuous r := continuous_const.mul (continuous_const.dist continuous_id)
    have := le_on_closure ha continuousOn_const
      (((continuous_const.mul hr).max (hr.max continuous_const)).continuousOn) (hd x)
    have hz := mul_nonneg hC (dist_nonneg (x := x) (y := (z : E)))
    simpa only [r, dist_self, mul_zero, max_eq_right hz] using this
  · exact exists_approx_center hlt f (fun z => r z) hdist

private lemma extension_step {f : E →ₗ.[K] F} {C D : ℝ} (hf : Controlled f C)
    (hC : 0 ≤ C) (hD : 1 ≤ D)
    (h : 1 < D ∨ SphericallyComplete F ∨ Dense (f.domain : Set E))
    {x : E} (hx : x ∉ f.domain) :
    ∃ g, f ≤ g ∧ x ∈ g.domain ∧ Controlled g (D * C) := by
  obtain ⟨y, hy⟩ := exists_value hf hC hD h x
  refine ⟨f.supSpanSingleton x y hx, ?_,
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self x), ?_⟩
  · refine ⟨le_sup_left, ?_⟩
    rintro ⟨z, hz⟩ ⟨w, hw⟩ hzw
    change z = w at hzw
    subst w
    exact (f.supSpanSingleton_apply_mk_of_mem y hx hz).symm
  rintro ⟨z, hz⟩
  change z ∈ f.domain ⊔ Submodule.span K ({x} : Set E) at hz
  obtain ⟨w, hw, z', hz', rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz'
  rw [f.supSpanSingleton_apply_mk _ _ _ w hw a, RingHom.id_apply]
  change ‖f ⟨w, hw⟩ + a • y‖ ≤ _ * ‖w + a • x‖
  by_cases ha : a = 0
  · subst a
    simp only [zero_smul, add_zero]
    exact hf.mono (le_mul_of_one_le_left hC hD) ⟨_, hw⟩
  specialize hy (-(a⁻¹ • (⟨w, hw⟩ : f.domain)))
  rw [dist_eq_norm, dist_eq_norm, f.map_neg, f.map_smul,
    Submodule.coe_neg, Submodule.coe_smul_of_tower,
    sub_neg_eq_add, sub_neg_eq_add] at hy
  have h' := mul_le_mul_of_nonneg_left hy (norm_nonneg a)
  rw [← mul_assoc D, mul_left_comm _ (D*C), ← norm_smul, ← norm_smul, smul_add, smul_add,
    smul_inv_smul₀ ha, smul_inv_smul₀ ha] at h'
  rwa [add_comm, add_comm w]

omit [IsUltrametricDist E] [IsUltrametricDist F] [CompleteSpace F] in
private lemma controlled_sSup {s : Set (E →ₗ.[K] F)}
    (hs : s.Nonempty) (hd : DirectedOn (· ≤ ·) s)
    {C : ℝ} (h : ∀ f ∈ s, Controlled f C) :
    Controlled (LinearPMap.sSup s hd) C := by
  rintro ⟨x, hx⟩
  obtain ⟨f, hf, hx'⟩ := (LinearPMap.mem_domain_sSup_iff hs hd).mp hx
  rw [show (LinearPMap.sSup s hd) ⟨x, hx⟩ = f ⟨x, hx'⟩ from
    LinearPMap.sSup_apply hd hf ⟨_, hx'⟩]
  exact h f hf ⟨_, hx'⟩

private lemma exists_extension_of_controlled {p : Submodule K E} (f : p →ₗ[K] F)
    {C D : ℝ} (hC : 0 ≤ C) (hf : ∀ z, ‖f z‖ ≤ C * ‖z‖)
    (v : ℕ → E) (hD : 1 ≤ D)
    (h : SphericallyComplete F ∨
      (1 < D ∧ Dense ((p ⊔ Submodule.span K (Set.range v) : Submodule K E) : Set E))) :
    ∃ g : E →ₗ[K] F, (∀ z : p, g z = f z) ∧ ∀ x, ‖g x‖ ≤ (D * C) * ‖x‖ := by
  classical
  -- The admissible loss increases strictly unless the target is spherically complete.
  obtain ⟨b, hb₁, hbD, hbm, hbs⟩ : ∃ b : ℕ → ℝ, (∀ n, 1 ≤ b n) ∧ (∀ n, b n ≤ D) ∧
      Monotone b ∧ (StrictMono b ∨ SphericallyComplete F) := by
    rcases h with hs|⟨hlt, -⟩
    · exact ⟨fun _ => 1, fun _ => le_rfl, fun _ => hD, monotone_const, .inr hs⟩
    · obtain ⟨b, hs, hb, -⟩ := exists_seq_strictMono_tendsto' hlt
      exact ⟨b, fun n => (hb n).1.le, fun n => (hb n).2.le, hs.monotone, .inl hs⟩
  -- Keep the tighter bound while the domain omits the n-th vector.
  let s : Set (E →ₗ.[K] F) := {g | Controlled g (D * C) ∧
    ∀ n, v n ∉ g.domain → Controlled g (b n * C)}
  let f₀ : E →ₗ.[K] F := ⟨p, f⟩
  have hf₀ : Controlled f₀ C := hf
  have hmem : f₀ ∈ s :=
    ⟨hf₀.mono (le_mul_of_one_le_left hC hD), fun n _ =>
      hf₀.mono (le_mul_of_one_le_left hC (hb₁ n))⟩
  obtain ⟨g, hfg, ⟨hg, hg'⟩, hmax⟩ := zorn_le_nonempty₀ s (by
    intro t ht hc a ha
    have hn : t.Nonempty := ⟨a, ha⟩
    have hd := hc.directedOn
    refine ⟨LinearPMap.sSup t hd, ⟨controlled_sSup hn hd (fun _ hk => (ht hk).1), ?_⟩,
      fun _ => LinearPMap.le_sSup hd⟩
    intro n hv
    exact controlled_sSup hn hd (fun _ hk => (ht hk).2 n
      (fun hh => hv ((LinearPMap.le_sSup hd hk).1 hh)))) _ hmem
  have hv : ∀ n, v n ∈ g.domain := by
    by_contra! hex
    let n := Nat.find hex
    have hn : v n ∉ g.domain := Nat.find_spec hex
    have hpos : 0 < b n := zero_lt_one.trans_le (hb₁ n)
    obtain ⟨g', hgg, hv', hg'⟩ := extension_step (hg' n hn)
      (mul_nonneg hpos.le hC)
      ((one_le_div hpos).mpr (hbm (Nat.le_succ n)))
      (hbs.imp (fun h' => (one_lt_div hpos).mpr (h' (Nat.lt_succ_self _))) Or.inl) hn
    rw [← mul_assoc, div_mul_cancel₀ _ hpos.ne'] at hg'
    refine hn ((hmax ?_ hgg).1 hv')
    refine ⟨hg'.mono (mul_le_mul_of_nonneg_right (hbD _) hC), fun m hm => ?_⟩
    have hlt : n < m := lt_of_le_of_ne
      (Nat.find_min' hex (fun hh => hm (hgg.1 hh)))
      (fun e => hm (e ▸ hv'))
    exact hg'.mono (mul_le_mul_of_nonneg_right (hbm hlt) hC)
  have hfinal : SphericallyComplete F ∨ Dense (g.domain : Set E) := by
    refine h.imp_right (fun h' => h'.2.mono ?_)
    exact sup_le hfg.1 (Submodule.span_le.mpr (Set.range_subset_iff.mpr hv))
  have hall (x : E) : x ∈ g.domain := by
    by_contra hx
    obtain ⟨g', hgg, hx', hg'⟩ := extension_step hg
      (mul_nonneg (zero_le_one.trans hD) hC) le_rfl (.inr hfinal) hx
    rw [one_mul] at hg'
    exact hx ((hmax ⟨hg', fun n hn => (hn (hgg.1 (hv n))).elim⟩ hgg).1 hx')
  exact ⟨g.toFun.comp (LinearMap.id.codRestrict _ hall),
    fun z => (@hfg.2 z ⟨z, hall z⟩ rfl).symm, fun x => hg ⟨x, hall x⟩⟩

variable {p : Submodule K E} {C D : ℝ}

omit [CompleteSpace F] in
/-- Ultrametric Hahn–Banach into a spherically complete space. -/
theorem exists_extension_of_sphericallyComplete [SphericallyComplete F] (f : p →ₗ[K] F)
    (hC : 0 ≤ C) (hf : ∀ z, ‖f z‖ ≤ C * ‖z‖) :
    ∃ g : E →ₗ[K] F, (∀ z : p, g z = f z) ∧ ∀ x, ‖g x‖ ≤ C * ‖x‖ := by
  simpa only [one_mul] using exists_extension_of_controlled f hC hf (fun _ => 0) le_rfl (.inl ‹_›)

/-- Approximate Hahn–Banach into a complete space if adjoining countably many vectors
to `p` gives dense span. -/
theorem exists_extension_of_countable_span (f : p →ₗ[K] F)
    (hC : 0 ≤ C) (hf : ∀ z, ‖f z‖ ≤ C * ‖z‖)
    {s : Set E} (hs : s.Countable)
    (hd : Dense ((p ⊔ Submodule.span K s : Submodule K E) : Set E))
    (hD : 1 < D) :
    ∃ g : E →ₗ[K] F, (∀ z : p, g z = f z) ∧ ∀ x, ‖g x‖ ≤ (D * C) * ‖x‖ := by
  obtain ⟨v, hv⟩ := (hs.insert 0).exists_eq_range ⟨0, Set.mem_insert ..⟩
  refine exists_extension_of_controlled f hC hf v hD.le (.inr ⟨hD, hd.mono ?_⟩)
  rw [← hv]
  change p ⊔ Submodule.span K s ≤ p ⊔ Submodule.span K (insert 0 s)
  exact sup_le_sup le_rfl (Submodule.span_mono (Set.subset_insert ..))

/-- Contractive projection onto a spherically complete subspace. -/
theorem exists_retraction_of_sphericallyComplete (p : Submodule K E) [SphericallyComplete p] :
    ∃ g : E →ₗ[K] p, (∀ z : p, g z = z) ∧ ∀ x, ‖g x‖ ≤ ‖x‖ := by
  simpa only [one_mul, LinearMap.id_apply] using
    exists_extension_of_sphericallyComplete (p := p) LinearMap.id zero_le_one (by simp)

/-- Close to contractive projection onto a complete subspace. -/
theorem exists_retraction_of_countable_span (p : Submodule K E) [CompleteSpace p]
    {s : Set E} (hs : s.Countable)
    (hd : Dense ((p ⊔ Submodule.span K s : Submodule K E) : Set E))
    (hD : 1 < D) :
    ∃ g : E →ₗ[K] p, (∀ z : p, g z = z) ∧ ∀ x, ‖g x‖ ≤ D * ‖x‖ := by
  simpa only [mul_one, LinearMap.id_apply] using
    exists_extension_of_countable_span (p := p) LinearMap.id zero_le_one (by simp) hs hd hD

theorem exists_retraction_of_finiteDimensional [CompleteSpace K] [IsUltrametricDist K]
    [FiniteDimensional K E] (p : Submodule K E) (hD : 1 < D) :
    ∃ g : E →ₗ[K] p, (∀ z : p, g z = z) ∧ ∀ x, ‖g x‖ ≤ D * ‖x‖ := by
  have := finiteDimensional_complete K p
  exact exists_retraction_of_countable_span p (Set.countable_range (finBasis K E))
    (by rw [Basis.span_eq, sup_top_eq]; exact dense_univ) hD

omit [CompleteSpace F] [IsUltrametricDist F] in
theorem exists_extension_of_finiteDimensional [CompleteSpace K] [IsUltrametricDist K]
    [FiniteDimensional K E] (f : p →ₗ[K] F)
    (hC : 0 ≤ C) (hf : ∀ z, ‖f z‖ ≤ C * ‖z‖)
    (hD : 1 < D) :
    ∃ g : E →ₗ[K] F, (∀ z : p, g z = f z) ∧ ∀ x, ‖g x‖ ≤ (D * C) * ‖x‖ := by
  obtain ⟨π, hπ, hπ'⟩ := exists_retraction_of_finiteDimensional p hD
  refine ⟨f.comp π, fun z => congrArg f (hπ z), fun x => (hf _).trans ?_⟩
  rw [mul_comm D, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hπ' x) hC

end Extension

section Factor

variable {K E F V : Type*} [NormedField K]
  [SeminormedAddCommGroup E] [NormedSpace K E] [IsUltrametricDist E]
  [NormedAddCommGroup F] [NormedSpace K F] [IsUltrametricDist F]
  [AddCommGroup V] [Module K V]
  {C D : ℝ}

omit [IsUltrametricDist E] [IsUltrametricDist F] in
private lemma factor_range (e : V →ₗ[K] E) (f : V →ₗ[K] F)
    (hf : ∀ z, ‖f z‖ ≤ C * ‖e z‖) :
    ∃ g : e.range →ₗ[K] F, (∀ z, g (e.rangeRestrict z) = f z) ∧ ∀ x, ‖g x‖ ≤ C * ‖x‖ := by
  obtain ⟨s, hs⟩ := e.rangeRestrict.exists_rightInverse_of_surjective (by simp)
  have he (x : e.range) : e (s x) = x :=
    congrArg Subtype.val (LinearMap.congr_fun hs x)
  refine ⟨f.comp s, fun z => ?_, fun x => (hf _).trans ?_⟩
  · rw [LinearMap.comp_apply, ← sub_eq_zero, ← norm_le_zero_iff, ← map_sub]
    refine (hf _).trans ?_
    rw [map_sub, he, LinearMap.codRestrict_apply, sub_self, norm_zero, mul_zero]
  · rw [he]
    exact le_rfl

/-- Factor a map to a spherically complete space through a linear map `e`, given an
appropriate bound. -/
theorem exists_factor_of_sphericallyComplete [SphericallyComplete F] (e : V →ₗ[K] E) (f : V →ₗ[K] F)
    (hC : 0 ≤ C) (hf : ∀ z, ‖f z‖ ≤ C * ‖e z‖) :
    ∃ g : E →ₗ[K] F, (∀ z, g (e z) = f z) ∧ ∀ x, ‖g x‖ ≤ C * ‖x‖ := by
  obtain ⟨g, hg, hg'⟩ := factor_range e f hf
  obtain ⟨k, hk, hk'⟩ := exists_extension_of_sphericallyComplete g hC hg'
  exact ⟨k, fun z => (hk (e.rangeRestrict z)).trans (hg z), hk'⟩

theorem exists_factor_of_countable_span [CompleteSpace F] (e : V →ₗ[K] E) (f : V →ₗ[K] F)
    (hC : 0 ≤ C) (hf : ∀ z, ‖f z‖ ≤ C * ‖e z‖)
    {s : Set E} (hs : s.Countable)
    (hd : Dense ((e.range ⊔ Submodule.span K s : Submodule K E) : Set E))
    (hD : 1 < D) :
    ∃ g : E →ₗ[K] F, (∀ z, g (e z) = f z) ∧ ∀ x, ‖g x‖ ≤ (D * C) * ‖x‖ := by
  obtain ⟨g, hg, hg'⟩ := factor_range e f hf
  obtain ⟨k, hk, hk'⟩ := exists_extension_of_countable_span g hC hg' hs hd hD
  exact ⟨k, fun z => (hk (e.rangeRestrict z)).trans (hg z), hk'⟩

omit [IsUltrametricDist F] in
theorem exists_factor_of_finiteDimensional [CompleteSpace K] [IsUltrametricDist K] [FiniteDimensional K E]
    (e : V →ₗ[K] E) (f : V →ₗ[K] F)
    (hC : 0 ≤ C) (hf : ∀ z, ‖f z‖ ≤ C * ‖e z‖)
    (hD : 1 < D) :
    ∃ g : E →ₗ[K] F, (∀ z, g (e z) = f z) ∧ ∀ x, ‖g x‖ ≤ (D * C) * ‖x‖ := by
  obtain ⟨g, hg, hg'⟩ := factor_range e f hf
  obtain ⟨k, hk, hk'⟩ := exists_extension_of_finiteDimensional g hC hg' hD
  exact ⟨k, fun z => (hk (e.rangeRestrict z)).trans (hg z), hk'⟩

variable {ι : Type*} {v : ι → E} {d : ℝ}

/-- Interpolate arbitrary controlled values on a nearly orthogonal family. -/
lemma NearOrthogonal.exists_map_of_sphericallyComplete [SphericallyComplete F]
    (hv : NearOrthogonal K C v) (w : ι → F)
    (hd : 0 ≤ d) (hw : ∀ i, ‖w i‖ ≤ d * ‖v i‖) :
    ∃ g : E →ₗ[K] F, (∀ i, g (v i) = w i) ∧ ∀ x, ‖g x‖ ≤ d * C * ‖x‖ := by
  obtain ⟨g, hg, hg'⟩ := exists_factor_of_sphericallyComplete _ _
    (mul_nonneg hd hv.nonneg) (hv.norm_linearCombination_le hd hw)
  exact ⟨g, fun i => by simpa using hg (Finsupp.single i 1), hg'⟩

lemma NearOrthogonal.exists_map_of_finiteDimensional
    [CompleteSpace K] [IsUltrametricDist K] [FiniteDimensional K E]
    (hv : NearOrthogonal K C v) (w : ι → F)
    (hd : 0 ≤ d) (hw : ∀ i, ‖w i‖ ≤ d * ‖v i‖) (hD : 1 < D) :
    ∃ g : E →ₗ[K] F, (∀ i, g (v i) = w i) ∧ ∀ x, ‖g x‖ ≤ D * (d * C) * ‖x‖ := by
  obtain ⟨g, hg, hg'⟩ := exists_factor_of_finiteDimensional _ _
    (mul_nonneg hd hv.nonneg) (hv.norm_linearCombination_le hd hw) hD
  exact ⟨g, fun i => by simpa using hg (Finsupp.single i 1), hg'⟩

variable (K)

lemma exists_map_singleton_of_sphericallyComplete [SphericallyComplete F] (x : E) (y : F)
    (hd : 0 ≤ d) (hy : ‖y‖ ≤ d * ‖x‖) :
    ∃ g : E →ₗ[K] F, g x = y ∧ ∀ z, ‖g z‖ ≤ d * ‖z‖ := by
  have h : NearOrthogonal K 1 (fun _ : Unit => x) := .subsingleton
  obtain ⟨g, hg, hg'⟩ := h.exists_map_of_sphericallyComplete (fun _ => y) hd (fun _ => hy)
  rw [mul_one] at hg'
  exact ⟨g, hg (), hg'⟩

lemma exists_map_singleton_of_finiteDimensional
    [CompleteSpace K] [IsUltrametricDist K] [FiniteDimensional K E]
    (x : E) (y : F) (hd : 0 ≤ d) (hy : ‖y‖ ≤ d * ‖x‖) (hD : 1 < D) :
    ∃ g : E →ₗ[K] F, g x = y ∧ ∀ z, ‖g z‖ ≤ D * d * ‖z‖ := by
  have h : NearOrthogonal K 1 (fun _ : Unit => x) := .subsingleton
  obtain ⟨g, hg, hg'⟩ := h.exists_map_of_finiteDimensional (fun _ => y) hd (fun _ => hy) hD
  rw [mul_one] at hg'
  exact ⟨g, hg (), hg'⟩

end Factor

/-!
## Projections contractive on a finite family

Choose a linear functional vanishing on the target submodule. Among the
vectors on which it is nonzero, minimize the ratio of vector norm to absolute
value of the functional. A rank-one correction kills this vector without
increasing norms on the family, so induction on the family applies.
-/

variable {K M : Type*} [NormedField K]
  [SeminormedAddCommGroup M] [Module K M] [IsBoundedSMul K M]
  [IsUltrametricDist M]

private theorem exists_map_annihilating_vector (S : Submodule K M) {ι : Type*} (s : Finset ι) (x : ι → M)
    (h : ¬ ∀ i ∈ s, x i ∈ S) :
    ∃ j ∈ s, ∃ p : M →ₗ[K] M,
      (∀ y ∈ S, p y = y) ∧ p (x j) = 0 ∧ ∀ i ∈ s, ‖p (x i)‖ ≤ ‖x i‖ := by
  let : NormedSpace K M := { norm_smul_le := norm_smul_le }
  classical
  obtain ⟨k, hk, hnk⟩ : ∃ k ∈ s, x k ∉ S := by simpa using h
  obtain ⟨f, hn, hf⟩ := Submodule.exists_le_ker_of_notMem hnk
  obtain ⟨j, hj, hm⟩ := (s.filter (fun i => f (x i) ≠ 0)).exists_min_image
    (fun i => ‖x i‖ / ‖f (x i)‖) ⟨k, Finset.mem_filter.mpr ⟨hk, hn⟩⟩
  obtain ⟨hj, hnj⟩ := Finset.mem_filter.mp hj
  let v := (f (x j))⁻¹ • x j
  refine ⟨j, hj, LinearMap.id - f.smulRight v, ?_, ?_, ?_⟩
  · intro y hy
    have zero : f y = 0 := hf hy
    change y - f y • v = y
    simp [zero]
  · change x j - f (x j) • v = 0
    simp [v, smul_smul, hnj]
  · intro i hi
    change ‖x i - f (x i) • v‖ ≤ ‖x i‖
    rw [sub_eq_add_neg]
    refine (norm_add_le_max ..).trans (max_le le_rfl ?_)
    rw [norm_neg, norm_smul]
    by_cases hni : f (x i) = 0
    · simpa only [hni, norm_zero, zero_mul] using norm_nonneg (x i)
    apply (le_div_iff₀' (norm_pos_iff.mpr hni)).mp
    simpa only [v, norm_smul, norm_inv, div_eq_inv_mul] using
      hm i (Finset.mem_filter.mpr ⟨hi, hni⟩)

/-- There is a projection onto a given submodule which does not increase
the norm of any member of a prescribed finite family. -/
theorem exists_projection_on_finset (S : Submodule K M) {ι : Type*} (s : Finset ι) (x : ι → M) :
    ∃ p : M →ₗ[K] S,
      (∀ y : S, p y = y) ∧ ∀ i ∈ s, ‖p (x i)‖ ≤ ‖x i‖ := by
  classical
  induction s using Finset.strongInductionOn generalizing x with
  | _ s ih =>
    by_cases h : ∀ i ∈ s, x i ∈ S
    · obtain ⟨p, hp⟩ := (LinearMap.id : S →ₗ[K] S).exists_extend
      have hp' (y : S) : p y = y := LinearMap.congr_fun hp y
      refine ⟨p, hp', fun i hi => ?_⟩
      let yi : S := ⟨x i, h i hi⟩
      change ‖p yi‖ ≤ ‖yi‖
      rw [hp']
    · obtain ⟨j, hj, f, hs, hz, hf⟩ := exists_map_annihilating_vector S s x h
      obtain ⟨p, hp, hle⟩ := ih _ (Finset.erase_ssubset hj) (fun i => f (x i))
      refine ⟨p ∘ₗ f, fun y => ?_, fun i hi => ?_⟩
      · rw [LinearMap.comp_apply, hs y y.property, hp]
      · rw [LinearMap.comp_apply]
        by_cases hij : i = j
        · rw [hij, hz, map_zero, norm_zero]
          exact norm_nonneg _
        · exact (hle i (Finset.mem_erase.mpr ⟨hij, hi⟩)).trans (hf i hi)

variable {X : Type*} [SeminormedAddCommGroup X] [Module K X]

/-- An injection admits a left inverse whose corresponding projection is
contractive on any prescribed finite family. -/
theorem exists_retraction_on_finset (f : X →ₗ[K] M) (hf : Function.Injective f)
    {ι : Type*} (s : Finset ι) (m : ι → M) :
    ∃ p : M →ₗ[K] X, p ∘ₗ f = LinearMap.id ∧ ∀ i ∈ s, ‖f (p (m i))‖ ≤ ‖m i‖ := by
  obtain ⟨p, hp, hle⟩ := exists_projection_on_finset (LinearMap.range f) s m
  let e := LinearEquiv.ofInjective f hf
  refine ⟨e.symm.toLinearMap ∘ₗ p, LinearMap.ext fun x => ?_, fun i hi => ?_⟩
  · change e.symm (p (e x)) = x
    rw [hp, e.symm_apply_apply]
  · change ‖e (e.symm (p (m i)))‖ ≤ _
    rw [e.apply_symm_apply]
    exact hle i hi

end OAI.Analysis.Nonarchimedean.NormedSpace
