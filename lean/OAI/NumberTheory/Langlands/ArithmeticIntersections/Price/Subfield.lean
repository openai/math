module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.PoolFormula
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Pools
public import OAI.NumberTheory.Langlands.GField.Restrict
public import OAI.NumberTheory.Langlands.FinPlace.Valuation
public import OAI.NumberTheory.Langlands.Place.Map
import OAI.NumberTheory.Langlands.FinPlace.StrongApprox
import OAI.NumberTheory.Langlands.FinPlace.FrobRestrict
import OAI.NumberTheory.Langlands.PlacesRational

/-!
# The subfield dictionary for pooled apertures

This justifies using labels in G, grouped into pools and with uniform
measure, for simultaneous claims on all subfields. Choose a hom into
a normal field K; our labels are the embeddings into K.

* label map is onto, fibers are the pools and have constant card
* orbit formula
* label count

Use with:

* `poolFormula` (use `v.intValuation_exists_uniformizer` for
  existence): exact non-Galois contact coefficient for distinct
  pooled legs; `poolCoeff_zero_of_unmatched`
* `overlap_poolContact` and `hasSum_poolContact`: sum-integral formula;
  `integrable_overlap`
* `IsActive.pool_depths` and `Aperture`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

open ArithmeticGeometry.Langlands

section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  (f : L →+* K)

/-- The subgroup to pool by. -/
def fixer : Subgroup Gal(K/ℚ) :=
  f.toRatAlgHom.fieldRange.fixingSubgroup


lemma mem_fixer (g) : g ∈ fixer f ↔ ∀ x, g (f x) = f x :=
  ⟨fun h x ↦ h ⟨_, x, rfl⟩, fun h ⟨_, x, e⟩ ↦ by cases e; exact h x⟩

lemma poolMap_eq_iff (g h) : poolMap f g = poolMap f h ↔ g ∈ pool (fixer f) h := by
  rw [pool, Set.mem_ofPred, mem_fixer]
  constructor
  · intro he x
    change g (poolMap f h x) = _
    rw [← he]
    exact g.apply_symm_apply _
  · intro he
    ext x
    apply g.injective
    exact (g.apply_symm_apply _).trans (he x).symm

private lemma card_hom {Ω : Type} [Field Ω] [CharZero Ω]
    (h : ∀ x : L, ((minpoly ℚ x).map (algebraMap ℚ Ω)).Splits) :
    Nat.card (L →+* Ω) = Module.finrank ℚ L :=
  (Nat.card_congr (RingHom.equivRatAlgHom L Ω)).trans (AlgHom.natCard_of_splits _ _ _ h)

variable [IsGalois ℚ K]

lemma poolMap_surjective : Function.Surjective (poolMap f) := by
  intro i
  let := f.toAlgebra
  let g := i.toRatAlgHom.liftNormal K
  refine ⟨(AlgEquiv.ofBijective g (g.normal_bijective ..)).symm, ?_⟩
  ext x
  exact i.toRatAlgHom.liftNormal_commutes K x

include f in
lemma card_label : Nat.card (L →+* K) = Module.finrank ℚ L := by
  refine card_hom fun x ↦ ?_
  rw [← minpoly.algHom_eq f.toRatAlgHom f.injective x]
  exact Normal.splits inferInstance _

include f in
private lemma fin_label : Finite (L →+* K) :=
  Finite.of_surjective _ (poolMap_surjective f)

include f in
lemma bijective_label {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    (i : K →+* Ω) : Function.Bijective (fun g : L →+* K ↦ i.comp g) := by
  have card : Nat.card (L →+* Ω) = Module.finrank ℚ L :=
    card_hom fun _ ↦ IsAlgClosed.splits _
  have := fin_label f
  have : Finite (L →+* Ω) :=
    (Nat.card_pos_iff.mp (by rw [card]; exact Module.finrank_pos)).2
  let := Fintype.ofFinite (L →+* Ω)
  let := Fintype.ofFinite (L →+* K)
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro g h e
    ext x
    exact i.injective (RingHom.congr_fun e x)
  · simp only [← Nat.card_eq_fintype_card, card_label f, card]

lemma ncard_poolMap (s : Set (L →+* K)) :
    (poolMap f ⁻¹' s).ncard = s.ncard * Nat.card (fixer f) := by
  classical
  have := fin_label f
  let := Fintype.ofFinite (L →+* K)
  have hm : Set.MapsTo (poolMap f) (poolMap f ⁻¹' s).toFinset s.toFinset := by
    rw [Set.coe_toFinset, Set.coe_toFinset]; exact fun _ hx ↦ hx
  rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card',
    Finset.card_eq_sum_card_fiberwise hm, ← smul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨g, rfl⟩ := poolMap_surjective f i
  rw [Nat.card_congr (poolEquiv _ g), Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card']
  congr 1
  ext h
  rw [Finset.mem_filter, Set.mem_toFinset, Set.mem_toFinset, ← poolMap_eq_iff]
  exact and_iff_right_of_imp (fun h ↦ Set.mem_preimage.mpr (h.symm ▸ Set.mem_toFinset.mp hi))

/-- Normalized size in the pooled tape is normalized embedding count. -/
lemma prob_poolMap (s : Set (L →+* K)) :
    ((poolMap f ⁻¹' s).ncard : ℝ) / Nat.card Gal(K/ℚ) =
      s.ncard / (Module.finrank ℚ L : ℝ) := by
  have e := ncard_poolMap f Set.univ
  rw [Set.preimage_univ, Set.ncard_univ, Set.ncard_univ, card_label f] at e
  rw [ncard_poolMap, e, Nat.cast_mul, Nat.cast_mul,
    mul_div_mul_right _ _ (by exact_mod_cast Nat.card_pos.ne')]

/-- Orbit identity in inverse labels. -/
lemma matched_pool_iff (v : FinPlace K) (g h : Gal(K/ℚ)) (j : ℤ) :
    (∃ b ∈ pool (fixer f) h, Matched v j g b) ↔
      ∃ i ∈ v.inertia ℚ, ∀ x, poolMap f h x =
        i ((v.arFrob ℚ ^ (-j)) (poolMap f g x)) := by
  rw [zpow_neg]
  let φ := v.arFrob ℚ ^ j
  constructor
  · rintro ⟨b, hb, m⟩
    have hi := m.symm
    rw [Matched, zpow_neg, inv_inv] at hi
    refine ⟨_, hi, fun x ↦ ?_⟩
    rw [← (poolMap_eq_iff ..).mpr hb]
    change b.symm _ = b.symm (g (φ (φ.symm (g.symm _))))
    rw [φ.apply_symm_apply, g.apply_symm_apply]
  · rintro ⟨i, hi, eq⟩
    refine ⟨g * φ * i⁻¹, (poolMap_eq_iff ..).mp ?_, ?_⟩
    · ext x
      rw [eq x]
      change ((g * φ * i⁻¹)⁻¹ : Gal(K/ℚ)) (f x) = _
      rw [mul_inv_rev, inv_inv, mul_inv_rev]
      rfl
    · have he : Matched v (-j) (g * φ * i⁻¹) g := by
        rw [Matched, zpow_neg, inv_inv]
        change _ * φ ∈ _
        rw [mul_assoc, mul_inv_rev, inv_inv, inv_mul_cancel_right]
        exact hi
      simpa using he.symm

end

section

variable {L M : LField} {K N : GField} (l : L ≤ K.toLField)

/-- Inverse label restricted to an arbitrary located subfield.
To choose `K`, see `LField.le_normal`. -/
def fieldLabel (g : K.G) : L →+* AlgClosure ℚ :=
  K.emb.comp (poolMap (LField.incl l) g)

lemma fieldLabel_surjective : Function.Surjective (fieldLabel l) :=
  (bijective_label (LField.incl l) K.emb).surjective.comp
    (poolMap_surjective (LField.incl l))

lemma fieldLabel_eq (g h : K.G) :
    fieldLabel l g = fieldLabel l h ↔ g ∈ pool (fixer (LField.incl l)) h :=
  (bijective_label (LField.incl l) K.emb).injective.eq_iff.trans (poolMap_eq_iff ..)

lemma prob_fieldLabel (s : Set (L →+* AlgClosure ℚ)) :
    ((fieldLabel l ⁻¹' s).ncard : ℝ) / Nat.card K.G = s.ncard / (L.d : ℝ) := by
  have e : ((fun i : L →+* K ↦ K.emb.comp i) ⁻¹' s).ncard = s.ncard :=
    congrArg ENat.toNat (Set.encard_preimage_of_bijective (bijective_label (LField.incl l) K.emb) s)
  rw [← e]
  exact prob_poolMap (LField.incl l) ((fun i : L →+* K ↦ K.emb.comp i) ⁻¹' s)

lemma fieldLabel_res (h : K ≤ N) (g : N.G) :
    fieldLabel l (GField.res h g) =
      fieldLabel (l.trans (GField.toLField_le.mpr h)) g := by
  ext x
  change K.emb ((GField.res h g)⁻¹ (LField.incl l x)) =
    N.emb (g⁻¹ (LField.incl _ x))
  rw [← map_inv, ← GField.emb_incl h, GField.incl_res]
  simp [GField.incl]

lemma fieldLabel_comp (h : M ≤ L) (g : K.G) :
    (fieldLabel l g).comp (LField.incl h) = fieldLabel (h.trans l) g := by
  ext x
  change K.emb (g⁻¹ (LField.incl l (LField.incl h x))) = _
  rw [LField.incl_incl]
  rfl

end

section

open _root_.NumberField

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

/-- In particular the zero-shift contact uses the difference
on any uniformizer. Prime-normalized absolute value
(so minus log absolute value includes logPrime). We take a global
integral uniformizer as is sufficient and always possible. -/
lemma coeff_uniformizer [BoxBranchAPI] (v : FinPlace K)
    {τ : Gal(K/ℚ)} (hi : τ ∈ v.inertia ℚ) (hne : τ ≠ 1)
    (π : 𝓞 K) (hπ : v.intValuation π = WithZero.exp (-1)) (g : Gal(K/ℚ)) :
    (π : K) - τ π ≠ 0 ∧
      coeff v 0 g (g * τ) = -Real.log (v.toPlace.abv ((π : K) - τ π)) := by
  have hm : Matched v 0 1 τ⁻¹ := by simpa using hi
  have k := (poolFormula v ⊥ (RingHom.id K) (by
    intro a
    rw [Subgroup.mem_bot]
    exact ⟨by rintro rfl; exact fun _ ↦ rfl, fun he ↦ AlgEquiv.ext he⟩)
    (h := τ⁻¹) ⟨_, mem_pool_self _ _, hm⟩ (.inr (by simpa using Ne.symm (inv_ne_one.mpr hne)))).2.2
    rfl π hπ
  rw [poolCoeff_bot, hm.coeff_zero, inv_one, one_mul, v.inertiaNum_inv] at k
  rw [(show Matched v 0 g (g * τ) from by simpa using hi).coeff_zero, inv_mul_cancel_left]
  exact k

end

open _root_.NumberField

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

/-- The contact equalities stated on global integral uniformizers
(`poolFormula`, `coeff_uniformizer`) work also on arbitrary local
uniformizers, by continuity. -/
lemma uniformizer_difference_local (w : FinPlace L) (v : FinPlace K)
    (g h : L →+* K) (hg : v.toPlace.restrict g = w.toPlace)
    (hh : v.toPlace.restrict h = w.toPlace) {d : ℝ}
    (he : ∀ π : 𝓞 L, w.intValuation π = WithZero.exp (-1) →
      g π - h π ≠ 0 ∧ d = -Real.log (v.toPlace.abv (g π - h π))) :
    ∀ y : integers w.Comp, ord w.Comp y = 1 →
      ‖Place.map g hg y - Place.map h hh y‖ = Real.exp (-d) := by
  intro y
  refine w.denseRange_int.induction_on y ?_ ?_
  · have hop : IsOpen {y : integers w.Comp | ord w.Comp y = 1} := by
      apply isOpen_iff_mem_nhds.mpr
      intro y hy
      change ord w.Comp y = 1 at hy
      have hn : (y : w.Comp) ≠ 0 := by intro hz; simp [hz] at hy
      filter_upwards [continuous_subtype_val.continuousAt.eventually
        (eventually_ord_eq hn)] with _ h using h.trans hy
    simp_rw [imp_iff_not_or]
    exact hop.isClosed_compl.union (isClosed_eq
      ((((Place.continuous_map ..).sub (Place.continuous_map ..)).norm).comp
        continuous_subtype_val) continuous_const)
  intro π hπ
  change ord w.Comp (algebraMap L _ π) = 1 at hπ
  have hn : (π : L) ≠ 0 := by intro hz; simp [hz] at hπ
  have hv : w.valuation L π = WithZero.exp (-1) := by
    rw [w.ord_alg hn] at hπ
    have hu : -(w.valuation L π).log = 1 := by exact_mod_cast hπ
    rw [← hu, neg_neg, WithZero.exp_log]
    exact (map_ne_zero _).mpr hn
  rw [show (π : L) = algebraMap _ _ π from rfl, w.valuation_of_algebraMap] at hv
  obtain ⟨hn, hd⟩ := he π hv
  change ‖Place.map g hg (algebraMap L _ π) - Place.map h hh (algebraMap L _ π)‖ = _
  rw [Place.map_algebraMap, Place.map_algebraMap, ← map_sub, Place.norm_algebraMap,
    hd, neg_neg, Real.exp_log]
  exact (v.toPlace.abv.pos_iff).mpr hn

lemma frobenius_iff (v : FinPlace K) (φ : Gal(K/ℚ)) :
    IsArithFrobAt (𝓞 ℚ) φ v.asIdeal ↔ ∀ x : 𝓞 K, φ • x - x ^ v.p.val ∈ v.asIdeal := by
  rw [FinPlace.isArithFrobAt_iff rfl, FinPlace.q_rat, FinPlace.p_restrict]

/-- Matching via any arithmetic Frobenius lift. -/
lemma matched_lift [IsGalois ℚ K] {v : FinPlace K} {φ : Gal(K/ℚ)}
    (hf : IsArithFrobAt (𝓞 ℚ) φ v.asIdeal)
    (j : ℤ) (g h : Gal(K/ℚ)) :
    Matched v j g h ↔ g⁻¹ * h * (φ ^ j)⁻¹ ∈ v.inertia ℚ := by
  have one (y) : Matched v 1 y (y * φ) := by
    rw [Matched, zpow_one, inv_mul_cancel_left]
    exact hf.mul_inv_mem_inertia (v.isArithFrobAt ℚ)
  have hm : Matched v (-j) h (h * φ ^ (-j)) := by
    induction -j using Int.induction_on with
    | zero => simp
    | succ i ih => rw [zpow_add, zpow_one, ← mul_assoc]; exact ih.trans (one _)
    | pred i ih =>
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one, ← mul_assoc]
      apply ih.trans
      simpa using (one ((h * φ ^ (-(i : ℤ))) * φ⁻¹)).symm
  rw [mul_assoc, ← matched_zero, ← zpow_neg]
  exact ⟨fun hg => by simpa using hg.trans hm, fun hg => by simpa using hg.trans hm.symm⟩

lemma inertia_displacement [IsGalois ℚ K] [BoxBranchAPI] (v : FinPlace K)
    {τ : Gal(K/ℚ)} (hi : τ ∈ v.inertia ℚ) (hne : τ ≠ 1) :
    ∃ h : v.toPlace.restrict τ.toRingHom = v.toPlace,
    ∀ y : integers v.Comp, ord v.Comp y = 1 →
      ‖Place.map τ.toRingHom h y - y‖ = Real.exp (-(logPrime v.p * v.inertiaNum τ)) := by
  have h := (Place.mem_decomp_iff ..).mp (v.inertia_le_decomp ℚ hi)
  refine ⟨h, fun y hy => ?_⟩
  rw [norm_sub_rev]
  have he := uniformizer_difference_local v v (RingHom.id K) τ.toRingHom
    (Place.restrict_id v.toPlace) h (d := logPrime v.p * v.inertiaNum τ)
  rw [Place.map_id] at he
  refine he (fun π hπ => ?_) y hy
  have hm : Matched v 0 1 (1 * τ) := by simpa using hi
  have hu := coeff_uniformizer v hi hne π hπ 1
  rw [hm.coeff_zero, inv_mul_cancel_left] at hu
  exact hu

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
