module

public import OAI.Analysis.Nash.AlgebraicClosure
import OAI.NumberTheory.Transcendence.Fields.TopAuto
import OAI.NumberTheory.Transcendence.Geo.An.SolDense
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.Algebra.Algebra.Hom.Rat

/-!
# Lifting nearby tuples to field automorphisms

Near an algebraically independent tuple, other independent tuples lift to
automorphisms of the complex field that converge pointwise to the identity
and fix the algebraic numbers. Finite orbit separation extends agreement
to finite subsets of a relative algebraic closure.
-/

noncomputable section

namespace OAI.Analysis.Nash

open OAI.NumberTheory.Transcendence

open Set Function IntermediateField Filter Topology

local notation "G" => ℂ ≃+* ℂ

variable {ι : Type*} {x : ι → ℂ} {K L : IntermediateField ℚ ℂ}

public lemma le_galNear_iff {l : Filter G} :
    l ≤ galNear K ↔ ∀ z ∈ K, Tendsto (fun σ : G => σ z) l (𝓝 z) := by
  rw [galNear, ← map_le_iff_le_comap, ← Tendsto, tendsto_pi_nhds, Subtype.forall]

public lemma tendsto_galNear_iff {σ : ι → G} {l : Filter ι} :
    Tendsto σ l (galNear K) ↔ ∀ z ∈ K, Tendsto (fun i => σ i z) l (𝓝 z) := by
  simp only [Tendsto, le_galNear_iff, Filter.map_map]
  rfl

public lemma pure_le_galNear (K : IntermediateField ℚ ℂ) : pure 1 ≤ galNear K :=
  le_galNear_iff.mpr fun _ _ => tendsto_pure_nhds _ _

public lemma of_eventually_galNear {P : G → Prop} (h : ∀ᶠ σ in galNear K, P σ) : P 1 :=
  eventually_pure.mp (h.filter_mono (pure_le_galNear _))

public lemma tendsto_galNear_apply {z : ℂ} (hz : z ∈ K) :
    Tendsto (fun σ : G => σ z) (galNear K) (𝓝 z) :=
  le_galNear_iff.mp le_rfl z hz

public lemma tendsto_galNear_pi (hx : ∀ i, x i ∈ K) :
    Tendsto (fun σ : G => σ ∘ x) (galNear K) (𝓝 x) :=
  tendsto_pi_nhds.mpr fun i => tendsto_galNear_apply (hx i)

public lemma tendsto_galNear_aclQ (x : ι → ℂ) :
    Tendsto (fun σ : G => σ ∘ x) (galNear (aclQ x)) (𝓝 x) :=
  tendsto_galNear_pi (apply_mem_aclQ x)

public lemma galNear_anti (h : K ≤ L) : galNear L ≤ galNear K :=
  le_galNear_iff.mpr fun _ hz => tendsto_galNear_apply (h hz)

/-- Translate basis coordinates by constants. -/
private lemma shift_basis {I : Type} {b : I → ℂ} (hb : IsTranscendenceBasis K b)
    (c : I → K) :
    ∃ τ : ℂ ≃ₐ[K] ℂ, ∀ i, τ (b i) = b i + c i := by
  let d i := b i + c i
  have h i (L : IntermediateField K ℂ) (hi : d i ∈ L) : b i ∈ L := by
    simpa [d] using L.sub_mem hi (L.algebraMap_mem (c i))
  refine Fields.exists_equiv_tb (b := d) hb (tb_iff.mpr ⟨hb.1.replace_singletons ?_, ?_⟩)
  · exact fun i => mem_acl.mp (le_acl _ (h i _ (mem_adjoin_simple_self _ _)))
  · apply top_unique
    rw [← (tb_iff.mp hb).2]
    exact acl_mono (adjoin_le_iff.mpr (range_subset_iff.mpr fun i =>
      h i _ (subset_adjoin _ _ (mem_range_self _))))

/-- A finite independent image can be prescribed while sending an entire
complement in a transcendence basis arbitrarily close to itself. -/
private lemma set_on_basis {ι κ : Type} [Finite ι] {x y : ι → ℂ} {b : κ → ℂ}
    [IsAlgClosed K] (hb : IsTranscendenceBasis K (Sum.elim x b))
    (hy : AlgebraicIndependent K y) {ε : ℝ} (hε : 0 < ε) :
    ∃ σ : ℂ ≃ₐ[K] ℂ, (∀ i, σ (x i) = y i) ∧ ∀ j, dist (σ (b j)) (b j) < ε := by
  obtain ⟨σ, hσ⟩ := Fields.exists_auto_ai (ai_sum_iff.mp hb.1).1 hy
  choose c hc using fun j =>
    (Sol.dense_embedding_complex (algebraMap K ℂ)).exists_dist_lt (b j - σ (b j)) hε
  obtain ⟨τ, hτ⟩ := shift_basis hb (Sum.elim (fun _ => 0) c)
  refine ⟨τ.trans σ, fun i => ?_, fun j => ?_⟩
  · have : τ (x i) = x i := by simpa using hτ (.inl i)
    rw [AlgEquiv.trans_apply, this, hσ]
  · have : τ (b j) = b j + algebraMap K ℂ (c j) := hτ (.inr j)
    rw [AlgEquiv.trans_apply, this, map_add, σ.commutes, dist_comm]
    simpa only [dist_eq_norm, sub_sub] using hc j

/-- A near-identity action on a transcendence basis can be adjusted to
one near the identity everywhere, using an ultralimit. -/
private lemma correct_on_basis {b : ι → ℂ} (hb : IsTranscendenceBasis K b)
    {J : Type*} (l : Ultrafilter J) (σ : J → ℂ ≃ₐ[K] ℂ)
    (h : ∀ i, Tendsto (fun j => σ j (b i)) l (𝓝 (b i))) :
    ∃ σ' : J → ℂ ≃ₐ[K] ℂ, (∀ j i, σ' j (b i) = σ j (b i)) ∧
      Tendsto (fun j => (σ' j).toRingEquiv) l (galNear ⊤) := by
  let L := adjoin K (range b)
  have hlim (a : ℂ) (ha : a ∈ L) : Tendsto (fun j => σ j a) l (𝓝 a) := by
    induction ha using adjoin_induction with
    | mem a ha =>
      obtain ⟨i, rfl⟩ := ha
      exact h i
    | algebraMap a => simp_rw [AlgEquiv.commutes]; exact tendsto_const_nhds
    | add _ _ _ _ ih jh => simp_rw [map_add]; exact ih.add jh
    | mul _ _ _ _ ih jh => simp_rw [map_mul]; exact ih.mul jh
    | inv a _ ih =>
      by_cases h : a = 0
      · simp [h]
      simp_rw [map_inv₀]
      exact ih.inv₀ h
  have : Algebra.IsAlgebraic L ℂ := hb.isAlgebraic_field
  obtain ⟨τ, hτ⟩ := Fields.limit_equiv (F := L) l
    (fun j => (σ j).toRingEquiv.toRingHom) (fun a => hlim _ a.2)
  refine ⟨fun j => (τ.symm.restrictScalars K).trans (σ j), fun j i => ?_,
    tendsto_galNear_iff.mpr fun y _ => ?_⟩
  · exact congrArg (σ j) (τ.symm.commutes ⟨_, subset_adjoin _ _ (mem_range_self i)⟩)
  · have ht := hτ (τ.symm y)
    rw [AlgEquiv.apply_symm_apply] at ht
    exact ht

variable {ι : Type} {x : ι → ℂ}

/-- Over an algebraically closed field, lift nearby independent tuples by
field automorphisms near the identity. -/
public lemma eventually_lift_independent [Finite ι] [IsAlgClosed K]
    (hx : AlgebraicIndependent K x)
    {P : G → Prop} (hp : ∀ᶠ σ in galNear ⊤, P σ) :
    ∀ᶠ y in 𝓝[{y | AlgebraicIndependent K y}] x,
      ∃ σ : ℂ ≃ₐ[K] ℂ, P σ.toRingEquiv ∧ σ ∘ x = y := by
  obtain ⟨t, ht⟩ := exists_tb_sum hx
  by_contra hf
  obtain ⟨y, hy, h⟩ := frequently_iff_seq_forall.mp
    (frequently_nhdsWithin_iff.mp (not_eventually.mp hf))
  choose σ hσ hb using fun n =>
    set_on_basis ht (h n).2 (show 0 < 1 / ((n : ℝ) + 1) by positivity)
  have hlim (i : ι ⊕ t) :
      Tendsto (fun n => σ n (Sum.elim x Subtype.val i)) atTop
        (𝓝 (Sum.elim x Subtype.val i)) := by
    cases i with
    | inl i => simpa only [Sum.elim_inl, hσ] using tendsto_pi_nhds.mp hy i
    | inr j => exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero
        (fun _ => dist_nonneg) (fun n => (hb n j).le)
        tendsto_one_div_add_atTop_nhds_zero_nat)
  obtain ⟨τ, he, hτ⟩ := correct_on_basis ht (Ultrafilter.of atTop) σ
    (fun i => (hlim i).mono_left (Ultrafilter.of_le _))
  obtain ⟨n, hn⟩ := (hτ.eventually hp).exists
  exact (h n).1 ⟨τ n, hn, funext fun i => (he n (.inl i)).trans (hσ n i)⟩

public lemma eventually_lift_ai [Finite ι] (hx : AlgebraicIndependent ℚ x)
    {P : G → Prop} (hp : ∀ᶠ σ in galNear ⊤, P σ) :
    ∀ᶠ y in 𝓝[{y | AlgebraicIndependent ℚ y}] x,
      ∃ σ : G, (∀ z : ℂ, IsAlgebraic ℚ z → σ z = z) ∧ P σ ∧ σ ∘ x = y := by
  have h := eventually_lift_independent
    (ai_acl_iff.mpr (ai_bot.mpr hx)) hp
  simp_rw [ai_acl_iff, ai_bot] at h
  filter_upwards [h]
  rintro _ ⟨σ, hσ, rfl⟩
  refine ⟨σ.toRingEquiv, fun z hz => σ.commutes ⟨z, ?_⟩, hσ, rfl⟩
  rwa [acl_bot, mem_algebraicClosure_iff]

public lemma tendsto_galNear_ai (hx : AlgebraicIndependent ℚ x) (hK : ∀ i, x i ∈ K) :
    Tendsto (fun σ : G => σ ∘ x) (galNear K) (𝓝[{y | AlgebraicIndependent ℚ y}] x) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_galNear_pi hK, Eventually.of_forall fun σ =>
    hx.map' (f := σ.toRingHom.toRatAlgHom) σ.injective⟩

section

variable [Finite ι]

public lemma map_galNear_eq (hx : AlgebraicIndependent ℚ x)
    (hK : ∀ i, x i ∈ K) {l : Filter G} (h : l ≤ galNear K)
    (hl : galNear ⊤ ⊓ 𝓟 {σ : G | ∀ z, IsAlgebraic ℚ z → σ z = z} ≤ l) :
    Filter.map (fun σ : G => σ ∘ x) l = 𝓝[{y | AlgebraicIndependent ℚ y}] x := by
  refine le_antisymm ((tendsto_galNear_ai hx hK).mono_left h) (le_map_iff.mpr fun s hs => ?_)
  filter_upwards [eventually_lift_ai hx (eventually_inf_principal.mp (hl hs))]
  rintro _ ⟨σ, hσ, hm, rfl⟩
  exact ⟨σ, hm hσ, rfl⟩

public lemma map_galNear_top_fixed (hx : AlgebraicIndependent ℚ x) :
    Filter.map (fun σ : G => σ ∘ x)
      (galNear ⊤ ⊓ 𝓟 {σ : G | ∀ z, IsAlgebraic ℚ z → σ z = z}) =
    𝓝[{y | AlgebraicIndependent ℚ y}] x :=
  map_galNear_eq hx (K := ⊤) (fun _ => trivial) inf_le_left le_rfl

public lemma map_galNear_top (hx : AlgebraicIndependent ℚ x) :
    Filter.map (fun σ : G => σ ∘ x) (galNear ⊤) = 𝓝[{y | AlgebraicIndependent ℚ y}] x :=
  map_galNear_eq hx (K := ⊤) (fun _ => trivial) le_rfl inf_le_left

public lemma map_galNear_fixed (hx : AlgebraicIndependent ℚ x) :
    Filter.map (fun σ : G => σ ∘ x)
      (galNear (aclQ x) ⊓ 𝓟 {σ : G | ∀ z, IsAlgebraic ℚ z → σ z = z}) =
    𝓝[{y | AlgebraicIndependent ℚ y}] x :=
  map_galNear_eq hx (apply_mem_aclQ x) inf_le_left (inf_le_inf (galNear_anti le_top) le_rfl)

public lemma map_galNear (hx : AlgebraicIndependent ℚ x) :
    Filter.map (fun σ : G => σ ∘ x) (galNear (aclQ x)) = 𝓝[{y | AlgebraicIndependent ℚ y}] x :=
  map_galNear_eq hx (apply_mem_aclQ x) le_rfl (le_trans inf_le_left (galNear_anti le_top))

end

/-- An element algebraic over the field generated by a tuple has finite orbit
under automorphisms fixing the tuple. -/
public lemma finite_image_aut_stabilizer {z : ℂ} (hz : z ∈ aclQ x) :
    ((fun σ : G => σ z) '' {σ : G | σ ∘ x = x}).Finite := by
  let L := adjoin ℚ (range x)
  have hi : IsIntegral L z := (mem_acl.mp hz).isIntegral
  refine ((minpoly L z).rootSet_finite ℂ).subset ?_
  rintro _ ⟨σ, h, rfl⟩
  have he : σ.toRingHom.toRatAlgHom.comp L.val = L.val :=
    adjoin_algHom_ext _ (by rintro _ ⟨i, rfl⟩; exact congrFun h i)
  let τ : ℂ ≃ₐ[L] ℂ := { σ with commutes' := fun a => AlgHom.congr_fun he a }
  exact (isConjRoot_iff_mem_minpoly_rootSet hi).mp (isConjRoot_of_algEquiv z τ)

/-- If two near-identity actions agree on the base tuple, then they
also agree on a given algebraic element; for one action (`σ`), it's
enough to know nearness there rather than on the whole acl. -/
private lemma eventually_agree_one {z : ℂ} (hz : z ∈ aclQ x) (hK : z ∈ K) :
    ∀ᶠ (st : G × G) in galNear K ×ˢ galNear ⊤,
      st.1 ∘ x = st.2 ∘ x → st.1 z = st.2 z := by
  have e : ∀ᶠ (st : G × G) in galNear K ×ˢ galNear ⊤,
      ∀ w ∈ (fun σ : G => σ z) '' {σ : G | σ ∘ x = x}, st.1 z = st.2 w → z = w := by
    refine (eventually_all_finite (finite_image_aut_stabilizer hz)).mpr fun w _ => ?_
    by_cases h : z = w
    · exact Eventually.of_forall fun _ _ => h
    have t : Tendsto (fun st : G × G => (st.1 z, st.2 w)) (galNear K ×ˢ galNear ⊤)
        (𝓝 (z, w)) :=
      ((tendsto_galNear_apply hK).comp tendsto_fst).prodMk_nhds
        ((tendsto_galNear_apply (K := ⊤) trivial).comp tendsto_snd)
    filter_upwards [t.eventually
      ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds h)]
    exact fun _ h' he => False.elim (h' he)
  filter_upwards [e]
  rintro ⟨σ, τ⟩ h he
  change σ ∘ x = τ ∘ x at he
  have fix : (σ.trans τ.symm) ∘ x = x := by
    change τ.symm ∘ σ ∘ x = x
    rw [he]
    exact funext fun i => τ.symm_apply_apply _
  have hval : σ z = τ ((σ.trans τ.symm) z) := (τ.apply_symm_apply _).symm
  exact hval.trans (congrArg τ (h _ ⟨_, fix, rfl⟩ hval).symm)

/-- Any sufficiently near action on finitely many elements of K can be
matched there by an automorphism near the identity globally (to prescribed
accuracy), fixing all algebraic numbers. -/
public lemma galNear_agreement {s : Set ℂ} (hs : s.Finite) (hK : s ⊆ K)
    {p : G → Prop} (hp : ∀ᶠ τ in galNear ⊤, p τ) :
    ∀ᶠ σ in galNear K, ∃ τ : G, (∀ z, IsAlgebraic ℚ z → τ z = z) ∧
      p τ ∧ ∀ z ∈ s, τ z = σ z := by
  obtain ⟨t, hsub, hi, hspan⟩ := exists_basis_subset ℚ s
  let x : t → ℂ := Subtype.val
  have : Finite t := (hs.subset hsub).to_subtype
  have e : ∀ᶠ (st : G × G) in galNear K ×ˢ galNear ⊤, ∀ z ∈ s,
      st.1 ∘ x = st.2 ∘ x → st.1 z = st.2 z := by
    refine (eventually_all_finite hs).mpr fun z hz => eventually_agree_one ?_ (hK hz)
    rw [aclQ, show range x = t from Subtype.range_coe]
    exact hspan hz
  obtain ⟨_, hA, _, hB, h⟩ := eventually_prod_iff.mp e
  filter_upwards [hA, (tendsto_galNear_ai (K := K) hi (fun i => hK (hsub i.prop))).eventually
    (eventually_lift_ai hi (hp.and hB))]
  rintro σ hσ ⟨τ, hfix, ⟨hp, hτ⟩, he⟩
  exact ⟨τ, hfix, hp, fun z hz => (h hσ hτ z hz he.symm).symm⟩

end OAI.Analysis.Nash
