module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Line.Hecke
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Line.Ray
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ProductImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalDegree
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Square
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FixedField
import Mathlib.Topology.Algebra.ClopenNhdofOne
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Dense

/-!
# From rational to integral exponents

Compare valuations at a split prime chosen so Frobenius is near the
identity; the no-collision condition ensures a Frobenius root actually
lies in the desired coefficient field.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Line

open Filter Topology
open Nat (Primes)

variable {K : Type} [Field K] [NumberField K] [Places K]

open GalAbs

private lemma deconj (N : OpenNormalSubgroup (GalAbs ℚ)) {σ g}
    (h : σ * g * σ⁻¹ ∈ N.toSubgroup) : g ∈ N.toSubgroup := by
  simpa [mul_assoc] using N.isNormal'.conj_mem _ h σ⁻¹

private lemma split_decomp (N : OpenNormalSubgroup (GalAbs ℚ))
    {B : Set Primes} (hB : B ∈ cofinite) :
    ∃ p ∈ B, (ratPlace p).decomp ≤ N.toSubgroup := by
  have ho : IsOpen (N.toSubgroup : Set (GalAbs ℚ)) := N.isOpen
  have hs : {v : FPlace ℚ | v.p ∈ B ∧ v.inertia ≤ N.toSubgroup} ∈ cofinite :=
    inter_mem hB (FPlace.eventually_inertia_le ho)
  obtain ⟨_, hg, v, ⟨hv, hi⟩, σ, rfl⟩ :=
    (Common.dense_arithFrob hs).inter_open_nonempty _ ho ⟨1, N.toSubgroup.one_mem⟩
  refine ⟨v.p, hv, ?_⟩
  rintro _ ⟨τ, rfl⟩
  change v.loc τ ∈ N.toSubgroup
  apply GalAbs.local_induction τ
  · exact fun _ h => hi ⟨_, h, rfl⟩
  · exact deconj N hg
  · intro x y hx hy
    rw [map_mul]
    exact N.toSubgroup.mul_mem hx hy
  · exact N.isClosed.preimage v.loc.continuous

private lemma into_local (v : FPlace ℚ) {E : Type} [Field E] [Algebra ℚ E]
    [FiniteDimensional ℚ E]
    (h : v.decomp ≤ (GalAbs.restrict (GalAbs.lift ℚ E)).range) :
    Nonempty (E →+* v.Completion) := by
  let i := GalAbs.lift ℚ E
  let j := v.prolong.comp (embedding i)
  let a := algebraMap v.Completion (AlgebraicClosure v.Completion)
  have hx (x : E) : j x ∈ Set.range a := by
    refine (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr (fun τ => ?_)
    have e := (mem_range_restrict i (v.loc τ)).mp (h ⟨τ, rfl⟩) x
    exact (v.loc_apply _ _).symm.trans (congrArg v.prolong e)
  choose t ht using hx
  exact ⟨{
    toFun := t
    map_zero' := a.injective (by rw [ht, map_zero, map_zero])
    map_one' := a.injective (by rw [ht, map_one, map_one])
    map_add' := fun _ _ => a.injective (by simp [ht])
    map_mul' := fun _ _ => a.injective (by simp [ht]) }⟩

private lemma split_place (N : OpenNormalSubgroup (GalAbs ℚ))
    {U : Set (GalAbs K)} (hU : (N : Set (GalAbs ℚ)) ⊆ GalAbs.restrict (lift ℚ K) '' U)
    (w : FPlace K) (hn : (ratPlace w.p).decomp ≤ N.toSubgroup) :
    w.arithFrob ∈ U := by
  obtain ⟨σ, sq⟩ := w.isCompletionTower_rat.exists_square_fin (lift ℚ K) (lift _ _)
  have hx : GalAbs.restrict (lift ℚ K) w.arithFrob ∈ N.toSubgroup :=
    deconj N (hn ⟨_, (sq.restrict_loc_fin _).symm⟩)
  obtain ⟨τ, ht, e⟩ := hU hx
  exact restrict_injective _ e ▸ ht

lemma split_prime (E : Type) [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E]
    {U : Set (GalAbs K)} (hU : U ∈ 𝓝 1)
    {P : FPlace K → Prop} (hP : ∀ᶠ v in cofinite, P v) :
    ∃ (p : Primes) (_ : E →+* ℚ_[p]),
      ∀ v : FPlace K, v.p = p → P v ∧ v.arithFrob ∈ U := by
  have hu := (restrict_isOpenEmbedding (lift ℚ K)).isOpenMap.image_mem_nhds hU
  rw [map_one] at hu
  have he := (isOpen_range_restrict (lift ℚ E)).mem_nhds (Subgroup.one_mem _)
  obtain ⟨_, hs, ho, h1⟩ := mem_nhds_iff.mp (inter_mem he hu)
  obtain ⟨N, hn⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ho h1
  have hf : {v | ¬ P v}.Finite := hP
  obtain ⟨p, hp, hd⟩ := split_decomp N (hf.image FPlace.p).compl_mem_cofinite
  obtain ⟨i⟩ := into_local (E := E) (ratPlace p) (fun _ hx => (hs (hn (hd hx))).1)
  refine ⟨p, i, fun v hv => ⟨by_contra fun h => hp ⟨v, h, hv⟩, ?_⟩⟩
  exact split_place N (fun _ hx => (hs (hn hx)).2) _ (by rwa [hv])

open CFT

variable {ℓ : Primes} [Algebra ℚ_[ℓ] ℂ]
  {F : Type} [NontriviallyNormedField F] [NormedAlgebra ℚ_[ℓ] F]
  {h : F →ₐ[ℚ_[ℓ]] ℂ} {A : Ide K →* Fˣ} {θ : GalAbs K →* ℂ}
  {L : Labels K h} {Y : Hecke K} {n : ℤ}

private def HasRoot (Y : Hecke K) (n : ℤ) (E : IntermediateField ℚ ℂ)
    (v : FPlace K) : Prop :=
  ∀ x : v.Completionˣ, ∃ z : E, z ≠ 0 ∧
    (Y.char (inject (.finite v) x) : ℂ) = (z : ℂ) ^ n

/-- Near identity the power is not just in a fixed finite extension, but
an nth power there. -/
private lemma rooted (pa : Packet h θ A) (ht : Thin θ) (hc : Collision θ)
    (hy : Y.Sounds L A n) :
    ∃ E : IntermediateField ℚ ℂ, FiniteDimensional ℚ E ∧ center K ≤ E ∧
      ∃ U ∈ 𝓝 (1 : GalAbs K), ∀ᶠ v : FPlace K in cofinite,
        v.arithFrob ∈ U → HasRoot Y n E v := by
  have he := FPlace.tendsto_p (K := K) |>.eventually (eventually_cofinite_ne ℓ)
  obtain ⟨B, d, hs, hb⟩ := Y.number_field
  by_cases hn : n = 0
  · subst n
    refine ⟨B, d, hs, Set.univ, univ_mem, ?_⟩
    filter_upwards [he] with v hv _ x
    exact ⟨1, one_ne_zero, by rw [hy.other hv, zpow_zero, zpow_zero]⟩
  obtain ⟨D, d', ha⟩ := hc
  obtain ⟨U, hu, ha⟩ := ha n.natAbs (Int.natAbs_pos.mpr hn)
  let E := B ⊔ D
  refine ⟨E, inferInstance, hs.trans le_sup_left, U, hu, ?_⟩
  filter_upwards [he, ht, ha] with v hv hi ha hu
  have hr : θ v.arithFrob ∈ E := by
    obtain ⟨y, hy'⟩ := exists_parameter v
    refine (Common.mem_subfield _ _).mpr (fun σ hf => ?_)
    let e : ℂ ≃ₐ[D] ℂ := { σ with
      commutes' := fun x => hf _ ((le_sup_right : D ≤ E) x.property) }
    apply ha hu e
    apply pow_abs_eq
    rw [← map_zpow₀, ← pa.other hy hv hi hy']
    exact hf _ ((le_sup_left : B ≤ E) (hb _))
  intro x
  let m := (LocalFld.ord v.Completion x).toAdd
  rw [hy.other hv, pa.frob _ hi x m (v.modulus_eq _)]
  refine ⟨⟨_, zpow_mem hr m⟩, ?_, rfl⟩
  have : θ v.arithFrob ≠ 0 := (Group.isUnit _ |>.map θ).ne_zero
  exact fun e => zpow_ne_zero _ this (congrArg Subtype.val e)

variable {E : IntermediateField ℚ ℂ} (hs : center K ≤ E)
    {p : Primes} (j : E →+* ℚ_[p])

omit [Places K] in
private def pretag (hs : center K ≤ E) (σ : Tag K) : K →+* E :=
  σ.toRingHom.codRestrict _ (fun x => hs (mem_center σ x))

omit [Places K] in
private lemma tag_ext (σ τ : Tag K)
    (he : ∀ x, ‖j (pretag hs σ x)‖ = ‖j (pretag hs τ x)‖) : σ = τ := by
  refine AlgHom.ext (fun x => congrArg Subtype.val
    (show pretag hs σ x = pretag hs τ x from j.injective ?_))
  have hx (y) : ‖j (pretag hs σ x) - y‖ = ‖j (pretag hs τ x) - y‖ := by
    refine (Padic.denseRange_ratCast p).induction_on y (isClosed_eq (by fun_prop)
      (by fun_prop)) (fun r => ?_)
    simpa using he (x - r)
  simpa [sub_eq_zero] using hx (j (pretag hs τ x))

private lemma positions :
    ∃ w : Tag K → FPlace K, Function.Injective w ∧ (∀ σ, (w σ).p = p) ∧
      ∀ σ x, ‖j (pretag hs σ x)‖ = ‖algebraMap K (w σ).Completion x‖ := by
  choose v f hf hx using fun σ => focus_extension p (j.comp (pretag hs σ))
  let w σ := (v σ).1
  have he (σ) (x) : ‖j (pretag hs σ x)‖ = ‖algebraMap K (w σ).Completion x‖ :=
    (congrArg norm (hx σ x).symm).trans ((hf σ).norm_map_of_map_zero (map_zero _) _)
  refine ⟨w, ?_, fun σ => (mem_focus _).mp (v σ).2, he⟩
  exact fun σ τ hw => tag_ext hs j σ τ (fun x => by rw [he, he, hw])

include hs j in
private lemma integral (hroot : ∀ v : FPlace K, v.p = p → HasRoot Y n E v)
    (σ : Tag K) : n ∣ Y.b σ := by
  obtain ⟨w, hw, hp, he⟩ := positions hs j
  let v := w σ
  have hp1 : (1 : ℝ) < p.val := by exact_mod_cast p.property.one_lt
  -- local element p at v
  let x : v.Completionˣ := Units.mk0 p.val (by exact_mod_cast p.property.ne_zero)
  let y := inject (.finite v) x
  obtain ⟨z, hz, hzy⟩ := hroot v (hp σ) x
  obtain ⟨r, a, hr, hpow, ha⟩ := ray_witness _ Y.small y
  have eq : (z ^ n)^r = ∏ τ : Tag K, pretag hs τ a ^ Y.b τ := by
    apply E.val.injective
    simp_rw [map_pow, map_prod, map_zpow₀]
    change ((z : ℂ)^n)^r = ∏ τ : Tag K, τ a ^ Y.b τ
    rw [← hzy, ← Units.val_pow_eq_pow_val, hpow, Y.main, monomial_apply]
  have e := congrArg norm (congrArg j eq)
  simp_rw [map_pow, map_prod, map_zpow₀, norm_pow, norm_prod, norm_zpow, he, ha] at e
  rw [Finset.prod_eq_single_of_mem σ (Finset.mem_univ _) (by
    intro τ _ ht
    have hv : Place.finite (w τ) ≠ .finite v := fun h => ht (hw (Place.finite.inj h))
    rw [show y _ = 1 from inject_ne _ _ _ hv]
    simp)] at e
  rw [show y (.finite v) = x from inject_same _ _, Padic.norm_eq_zpow_neg_valuation
    ((map_ne_zero j).mpr hz)] at e
  have hx : ‖(x : v.Completion)‖ = (p.val : ℝ) ^ (-1 : ℤ) := by
    simpa [x, Padic.norm_p] using (he σ p.val).symm
  rw [hx] at e
  have e' : -(j z).valuation * n * r = -1 * (r : ℤ) * Y.b σ :=
    (zpow_right_strictMono₀ hp1).injective (by simpa only [zpow_mul, zpow_natCast] using e)
  refine ⟨(j z).valuation, mul_left_cancel₀ (show (r : ℤ) ≠ 0 by exact_mod_cast hr.ne') ?_⟩
  linear_combination e'

/-- From one nontrivial relation we get full local algebraicity. -/
lemma Packet.integral_germ [LocalFld F]
    (pa : Packet h θ A) (ht : Thin θ) (hc : Collision θ)
    {b : Tag K → ℤ} (hg : Germ L A b n) (hne : ¬ (b = 0 ∧ n = 0)) :
    ∃ b', Germ L A b' 1 := by
  obtain ⟨Y, rfl, hy⟩ := pa.sound ht hg
  obtain ⟨E, d, hs, U, hu, hr⟩ := rooted pa ht hc hy
  obtain ⟨p, j, hp⟩ := split_prime E hu hr
  have hd := integral hs j (fun v h => (hp v h).1 (hp v h).2)
  apply hg.of_dvd pa.cont _ hd
  rintro rfl
  exact hne ⟨funext (fun σ => zero_dvd_iff.mp (hd σ)), rfl⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Line
