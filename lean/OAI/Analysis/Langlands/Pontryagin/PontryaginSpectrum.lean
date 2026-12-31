module

public import OAI.Analysis.Langlands.PontryaginAPI
public import Mathlib.Analysis.CStarAlgebra.GelfandDuality

/-!
# Spectral lemmas for Pontryagin duality

For W an algebraic unitary representation in a commutative C\*-algebra, each
point of the spectrum of the algebra restricts to an algebraic character on
the group. On the open set defined by an element a for which x ↦ W(x) * a is
continuous, the characters are continuous and in fact the restriction map
is continuous into the Pontryagin dual.

* Therefore x ↦ W(x) * a is continuous in the topology induced from the
  bidual (cut off the spectrum where a is small).
* We can localize spectrally: find nonzero element disjoint from its own
  modulations by all characters outside a given neighborhood.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Topology Set Function Filter

namespace OAI.Analysis.Langlands.Pontryagin

variable {G : Type*} [CommGroup G] [TopologicalSpace G]

open WeakDual

variable {A : Type*} [CommCStarAlgebra A]
variable (W : G →* A) (hs : ∀ x, star (W x) = W x⁻¹)
variable {a : A} (ha : Continuous (fun x => W x * a))

include hs

omit [TopologicalSpace G] in
lemma norm_restrict (p : characterSpace ℂ A) (x : G) : ‖p (W x)‖ = 1 := by
  have h : star (p (W x)) * p (W x) = 1 := by
    rw [← map_star, ← map_mul, hs, ← map_mul, inv_mul_cancel, map_one, map_one]
  have := congrArg norm h
  rw [norm_mul, norm_star, norm_one, ← sq] at this
  exact (sq_eq_one_iff.mp this).resolve_right (by linarith [norm_nonneg (p (W x))])

include ha

set_option backward.isDefEq.respectTransparency.types false in
lemma continuous_restrict {S : Set (characterSpace ℂ A)}
    (h : ∀ p ∈ S, p a ≠ 0) :
    ∃ R : S → PontryaginDual G, Continuous R ∧ ∀ p x, (R p x : ℂ) = p.val (W x) := by
  let c (p : S) (x : G) : Circle :=
    ⟨p.val (W x), mem_sphere_zero_iff_norm.2 (norm_restrict W hs p x)⟩
  have hc : Continuous (uncurry c) := by
    apply continuous_induced_rng.mpr
    have eq : (fun z : S × G => z.1.val (W z.2)) =
        fun z => gelfandTransform ℂ A (W z.2 * a) z.1.val / gelfandTransform ℂ A a z.1.val := by
      funext z
      change _ = z.1.val _ / z.1.val a
      rw [map_mul, mul_div_cancel_right₀ _ (h z.1 z.1.2)]
    change Continuous (fun z : S × G => z.1.val (W z.2))
    rw [eq]
    have hv := continuous_subtype_val.comp (continuous_fst (Y := G) (X := S))
    exact (((gelfandTransform_isometry A).continuous.comp (ha.comp continuous_snd)).eval hv).div
      ((gelfandTransform ℂ A a).continuous.comp hv) (fun z => h z.1 z.1.2)
  let R (p : S) : G →ₜ* Circle := {
    toFun := c p
    map_one' := Subtype.ext (by simp [c])
    map_mul' := fun x y => Subtype.ext (by simp [c])
    continuous_toFun := hc.comp (continuous_const.prodMk continuous_id)
  }
  exact ⟨R, ContinuousMonoidHom.continuous_of_continuous_uncurry R hc, fun _ _ => rfl⟩

lemma tendsto_mul_of_bidual [LocallyCompactSpace G]
    {ι : Type*} {l : Filter ι} {x : ι → G}
    (hx : Tendsto (fun i => bidual G (x i)) l (𝓝 1)) :
    Tendsto (fun i => W (x i) * a) l (𝓝 a) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let b := gelfandTransform ℂ A a
  let S := {p | ε / 4 ≤ ‖b p‖}
  have hc : IsClosed S := isClosed_le continuous_const b.continuous.norm
  let : CompactSpace S := isCompact_iff_compactSpace.mp hc.isCompact
  obtain ⟨R, hR, hR'⟩ := continuous_restrict W hs ha (S := S)
    (fun _ hp => norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hp))
  let U := Metric.ball (1 : Circle) ((ε / 2) / (‖b‖ + 1))
  have ho : IsOpen {χ : PontryaginDual (PontryaginDual G) | MapsTo χ (range R) U} :=
    isOpen_induced (ContinuousMap.isOpen_setOfPred_mapsTo (isCompact_range hR) Metric.isOpen_ball)
  have h1 : (1 : Circle) ∈ U := Metric.mem_ball_self (by positivity)
  filter_upwards [hx (ho.mem_nhds (by exact fun _ _ => h1))] with i hi
  apply lt_of_le_of_lt _ (half_lt_self hε)
  rw [← (gelfandTransform_isometry A).dist_eq, ContinuousMap.dist_le (by positivity)]
  intro p
  change dist (p _) (p a) ≤ _
  rw [map_mul, dist_eq_norm_sub, ← sub_one_mul, norm_mul]
  by_cases hp : p ∈ S
  · have hi' : R ⟨p, hp⟩ (x i) ∈ U := hi (mem_range_self _)
    change dist (R ⟨p, hp⟩ (x i) : ℂ) 1 < _ at hi'
    rw [hR', dist_eq_norm_sub, lt_div_iff₀ (by positivity)] at hi'
    refine le_trans ?_ hi'.le
    gcongr
    exact (b.norm_coe_le_norm p).trans (le_add_of_nonneg_right zero_le_one)
  · calc
      _ ≤ 2 * (ε / 4) := by
        gcongr
        · refine (norm_sub_le ..).trans ?_
          rw [norm_restrict W hs, norm_one]; norm_num
        · exact (lt_of_not_ge hp).le
      _ = _ := by ring

omit hs ha in
private lemma exists_localized_aux {V : Set (characterSpace ℂ A)} (hV : IsOpen V)
    (hne : V.Nonempty) : ∃ b : A, b ≠ 0 ∧ ∀ p : characterSpace ℂ A, p b ≠ 0 → p ∈ V := by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨f, hf, hp', -⟩ := exists_continuous_zero_one_of_isClosed
    hV.isClosed_compl isClosed_singleton
    (disjoint_compl_left.mono_right (singleton_subset_iff.mpr hp))
  obtain ⟨b, hb⟩ := (gelfandTransform_bijective A).2 ⟨_, Complex.continuous_ofReal.comp f.continuous⟩
  have hb' (q : characterSpace ℂ A) : q b = (f q : ℂ) := DFunLike.congr_fun hb q
  refine ⟨b, ?_, fun q hq => ?_⟩
  · intro hb0
    simpa [hb0, hp' (mem_singleton p)] using hb' p
  · by_contra h
    exact hq (by simp [hb', hf h])

lemma exists_spectral_localized (ha₀ : a ≠ 0) {U : Set (PontryaginDual G)}
    (hU : U ∈ 𝓝 1) :
    ∃ b : A, b ≠ 0 ∧ ∀ c : PontryaginDual G, c ∉ U →
      ∀ φ : A →⋆ₐ[ℂ] A, (∀ x, (c x : ℂ) • φ (W x) = W x) → star b * φ b = 0 := by
  let S := Function.support (gelfandTransform ℂ A a)
  have hopen : IsOpen S := isOpen_ne_fun (ContinuousMap.continuous _) continuous_const
  obtain ⟨R, hR, hR'⟩ := continuous_restrict W hs ha (S := S) (fun _ hp => hp)
  have hex : S.Nonempty := by
    by_contra! h
    apply ha₀
    apply (gelfandTransform_bijective A).1
    rw [map_zero]
    exact ContinuousMap.ext (fun p => by_contra fun hn => by
      have : p ∈ S := hn
      simp [h] at this)
  let p₀ : S := ⟨hex.some, hex.some_mem⟩
  have hc : Continuous (fun z : S × S => R z.1 / R z.2) :=
    (hR.comp continuous_fst).div' (hR.comp continuous_snd)
  obtain ⟨J, hJ, K, hK, h⟩ := mem_nhds_prod_iff.mp (hc.tendsto (p₀, p₀)
    (show U ∈ 𝓝 (R p₀ / R p₀) from by simpa using hU))
  obtain ⟨V, hsub, hop, hmem⟩ := mem_nhds_iff.mp (inter_mem hJ hK)
  obtain ⟨b, hb, hb'⟩ := exists_localized_aux (hopen.isOpenMap_subtype_val V hop)
    (Nonempty.image _ ⟨p₀, hmem⟩)
  refine ⟨b, hb, fun c hc φ hφ => ?_⟩
  apply (gelfandTransform_bijective A).1
  rw [map_zero]
  refine ContinuousMap.ext (fun p => ?_)
  let q := CharacterSpace.compContinuousMap φ p
  change p (star b * φ b) = 0
  rw [map_mul, map_star]
  change star (p b) * q b = 0
  rw [mul_eq_zero, star_eq_zero]
  by_contra! hn
  obtain ⟨p', hp', hp⟩ := hb' p hn.1
  obtain ⟨q', hq', hq⟩ := hb' q hn.2
  apply hc
  have heq : c * R q' = R p' := by
    refine PontryaginDual.ext (fun x => Subtype.ext ?_)
    change (c x : ℂ) * (R q' x : ℂ) = (R p' x : ℂ)
    rw [hR', hR', hp, hq]
    change _ * p (φ (W x)) = _
    rw [← smul_eq_mul, ← map_smul, hφ]
  rw [show c = R p' / R q' by rw [← heq, mul_div_cancel_right]]
  exact h (show (p', q') ∈ J ×ˢ K from ⟨(hsub hp').1, (hsub hq').2⟩)

end OAI.Analysis.Langlands.Pontryagin
