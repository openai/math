module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TracePlusFrame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Pattern.PatternGoal
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Pattern.Twist
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Instance
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Pattern.Reduce
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Pattern.Quadratic
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Scan.Average
import OAI.NumberTheory.BirchSwinnertonDyer.Frobenius
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.FrameQ

/-!
# Disjointness excludes cyclotomic obstructions

Every coset of an open subgroup with disjoint fixed field remains
Zariski dense. This excludes all cyclotomic weights upon twisting by the
nontrivial characters under consideration. For the trivial twist use the
rate estimate.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Pattern

open BSD Abelian Filter MeasureTheory
open scoped Classical ContDiff

variable {K : Type} [Field K] {n : Type} [Fintype n] [DecidableEq n]
  {M : Subgroup (GL n ℂ)} {j : Galois K →* M}

private lemma closed_biUnion {I : Type} {s : I → Set (GL n ℂ)} {t : Set I}
    (ht : t.Finite) (hs : ∀ i, ZClosed (s i)) : ZClosed (⋃ i ∈ t, s i) := by
  induction t, ht using Set.Finite.induction_on with
  | empty => simpa using (ZClosed.empty (n := n))
  | insert _ _ ih => rw [Set.biUnion_insert]; exact (hs _).union ih

open IntermediateField

lemma subgroup_dense [NumberField K] (hd : ZDense M (Set.range j))
    {H : Subgroup (Galois K)} (ho : IsOpen (H : Set (Galois K)))
    (hk : Kc j ⊓ fixedField H = ⊥) :
    ZDense M (Set.range (fun x : H => j x)) := by
  let φ := M.subtype.comp j
  let B := (φ.comp H.subtype).range
  let A := zcl B
  let J := A.comap φ
  have ha : ZClosed (A : Set (GL n ℂ)) := zclosed_zcl
  have hj : H ≤ J := fun g hg => le_zcl (N := B) ⟨⟨g, hg⟩, rfl⟩
  have extend {U} (hu : ZClosed U) (h : ∀ g, φ g ∈ U) :
      (M : Set (GL n ℂ)) ⊆ U :=
    (zdense_range_iff.mp hd).trans (zclosure_minimal (Set.range_subset_iff.mpr h) hu)
  have : Finite (Galois K ⧸ H) := H.quotient_finite_of_isOpen ho
  let t := {i : Galois K ⧸ H | φ i.out ∉ A}
  let V (i : Galois K ⧸ H) := ((φ i.out)⁻¹ * ·) ⁻¹' (A : Set (GL n ℂ))
  let W := ⋃ i ∈ t, V i
  have hw : ZClosed W := closed_biUnion t.toFinite (fun i => ha.preimage_mul_left _)
  have cover : (M : Set (GL n ℂ)) ⊆ ↑A ∪ W := by
    refine extend (ha.union hw) fun g => ?_
    let i : Galois K ⧸ H := g
    have hi : (φ i.out)⁻¹ * φ g ∈ A := by
      rw [← map_inv, ← map_mul]
      exact hj (QuotientGroup.eq.mp i.out_eq)
    by_cases hm : φ i.out ∈ A
    · left; exact (A.mul_mem_cancel_left (A.inv_mem hm)).mp hi
    · right; exact Set.mem_iUnion₂.mpr ⟨i, hm, hi⟩
  have hc : component M ≤ A := by
    refine A.closure_le.mpr fun x hx => hx.2 _ _ ha hw cover ?_ A.one_mem
    intro y _ hy hy'
    obtain ⟨i, hi, hv⟩ := Set.mem_iUnion₂.mp hy'
    exact hi (A.inv_mem_iff.mp ((A.mul_mem_cancel_right hy).mp hv))
  have hjc : IsClosed (J : Set (Galois K)) :=
    J.isClosed_of_isOpen (J.isOpen_of_mem_nhds (Filter.mem_of_superset (ho.mem_nhds H.one_mem) hj))
  have he : fixedField J = ⊥ := by
    apply bot_unique
    rw [← hk]
    intro x hx
    rw [mem_fixedField_iff] at hx
    exact ⟨(mem_fixedField_iff _ _).mpr (fun σ h => hx σ (hc h)),
      (mem_fixedField_iff _ _).mpr fun σ h => hx σ (hj h)⟩
  have hjt : J = ⊤ := by
    have hi : (fixedField J).fixingSubgroup = J :=
      InfiniteGalois.fixingSubgroup_fixedField ⟨J, hjc⟩
    rwa [he, fixingSubgroup_bot, eq_comm] at hi
  rw [zdense_range_iff]
  change _ ⊆ zclosure (B : Set (GL n ℂ))
  rw [← coe_zcl]
  exact extend ha fun g => hjt.ge (Subgroup.mem_top g)

variable [NumberField K]

lemma coset_dense (hd : ZDense M (Set.range j))
    {H : Subgroup (Galois K)} (ho : IsOpen (H : Set (Galois K)))
    (hk : Kc j ⊓ fixedField H = ⊥) (g : Galois K) :
    ZDense M (Set.range (fun x : H => j (g*x))) := by
  intro f hf he y
  have h := subgroup_dense hd ho hk _ (reg_mul_left (j g) hf)
  rw [← mul_inv_cancel_left (j g) y]
  apply h
  rintro _ ⟨x, rfl⟩
  exact he _ ⟨x, map_mul _ _ _⟩

variable {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ]

lemma excludes (hd : ZDense M (Set.range j))
    {θ : Galois K →* ℂ} (hne : θ ≠ 1) (ho : IsOpen (θ.ker : Set (Galois K)))
    (hk : Kc j ⊓ fixedField θ.ker = ⊥)
    {χ : M →* ℂ} (hc : (⇑χ) ∈ reg M) (he : χ.comp j = cyclo K ℓ)
    {T : Rho M} (ht : T.Regular) :
    NoWeight ℓ ((T.pull j).twist θ) := by
  obtain ⟨g, hg⟩ : ∃ g, θ g ≠ 1 := not_forall.mp (fun h => hne (MonoidHom.ext h))
  intro r v hv
  change T at v
  apply (Module.evalEquiv ℂ T).injective
  refine LinearMap.ext fun f => ?_
  change f v = f 0
  have h := (coset_dense hd ho hk g).ext_range
    (RegFn.mul (RegFn.const (θ g)) (ht v f))
    (RegFn.mul (RegFn.pow hc r) (RegFn.const (f v)))
  have hi : θ g * f v = 1 * f v := by
    have h1 := congrFun (h (by
      intro x
      have he' : θ (g*x) • T.ρ (j (g*x)) v = χ (j (g*x)) ^ r • v := by
        rw [← MonoidHom.comp_apply χ, he]
        exact hv _
      rw [map_mul, MonoidHom.mem_ker.mp x.prop, mul_one] at he'
      simpa only [map_smul, smul_eq_mul] using congrArg f he')) 1
    simpa using h1
  rw [map_zero]
  exact by_contra fun hn => hg (mul_right_cancel₀ hn hi)

open Sums

variable [Places K]
  {S : Type} [TopologicalSpace S] [MeasurableSpace S]
  {x : FPlace K → S} {μ : Measure S}

private lemma principal_bound [CompactSpace S] {f : C(S, ℂ)} {Z : ℝ}
    (hr : Rate (aggregate FPlace.q (f ∘ x)) 0 0 (∫ y, f y ∂μ) Z)
    {ψ : ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in regions, ‖err (standard K) x μ z 1 ψ f‖ ≤ z.1 ^ (-1/2 + ε) := by
  obtain ⟨C, _, hb⟩ := hr.varies.sup hc (half_pos hε)
  obtain ⟨R, hR, hsup⟩ := sup_deriv hψ hc ⌈B Z⌉₊
  filter_upwards [sparse_error K ∅ ‖f‖ hψ.continuous hc (half_pos hε),
    absorb (1+C*R) hε, eventually_base (eventually_ge_atTop 2)] with z hs ha hx
  rw [err, _root_.ite_eq_left rfl]
  rw [add_mul, one_mul] at ha
  refine (norm_sub_le_norm_sub_add_norm_sub _ (smooth FPlace.q z.1 ψ (f ∘ x)) _).trans
    (le_trans (add_le_add ?_ ?_) ha)
  · refine hs _ _ (fun v => ?_) (fun v _ hv => ?_)
    · simp [twistMask]; split <;> simp [f.norm_coe_le_norm]
    · rw [Finset.empty_union] at hv
      rw [twistMask, _root_.ite_eq_right hv, MonoidHom.one_apply, mul_one]
  · rw [mul_right_comm C R]
    simpa [smooth, principal, L, neg_div] using
      hb _ hx 1 le_rfl ψ hψ (subset_tsupport _) R hR (by simpa)

private lemma regions₂ {P : ℝ → Finset Nat.Primes → Prop} :
    (∀ᶠ z in regions, P z.1 z.2) ↔
      ∃ b > (0:ℝ), ∀ᶠ X in atTop, ∀ R, cost R ≤ X^b → P X R :=
  Iff.rfl

theorem uniformTwist (K : Type) [Field K] [NumberField K] [Places K] :
    UniformTwist (standard K) := by
  intro l _ E w V h hs c hc m hm ψ hp hcs ε hε
  apply regions₂.mp
  filter_upwards [twist_bound h.quality hs hc hm hp hcs hε, eventually_pos]
    with z hz hx θ hpow ho hn hu
  rw [smoothed_eq hx hcs]
  exact hz θ hpow ho hn hu

theorem of_law (h : RegularLaw (standard K) ℓ j x μ) :
    Simultaneous (standard K) (Kc j) x μ := by
  have := h.compact
  have := h.metrizable
  have := h.borel
  have := h.prob
  obtain ⟨χ, hc, he⟩ := h.cyclo
  refine simultaneous_of_strong _ (standard_goodQ K) _ _ _ _ h.total ?_
  rintro m hm f ⟨T, w, E, ht, hp, hs, hf, Z, hr⟩ ψ hψ hcs ε hε
  have hb := uniformTwist K ℓ E w (T.pull j) hp hs (f ∘ x) hf m hm ψ hψ hcs ε hε
  filter_upwards [regions₂.mpr hb, principal_bound hr hψ hcs hε,
    eventually_pos] with z hz hp hx θ hv
  by_cases hne : θ = 1
  · subst θ; exact hp
  · have hn := excludes h.dense hne hv.isOpen hv.disjoint hc he ht
    rw [err, _root_.ite_eq_right hne, sub_zero]
    have hle := hz θ hv.exponent hv.isOpen hn hv.unram
    rwa [smoothed_eq hx hcs] at hle

open BSD.Common

private lemma first {j : Galois ℚ →* M}
    (h : ∀ᶠ v : FPlace ℚ in cofinite, v.inertia ≤ j.ker) :
    FirstFamily (standard ℚ) (Kc j) := by
  let π := (cycMod ℚ 4).rangeRestrict
  have ho : IsOpen (π.ker : Set (Galois ℚ)) := by
    have e : π.ker = (cycMod ℚ 4).ker := by
      ext g
      exact ⟨fun he => congrArg Subtype.val (MonoidHom.mem_ker.mp he),
        fun he => Subtype.ext he⟩
    rw [e]
    exact cycMod_open_ker ℚ 4
  let s := {v : FPlace ℚ | v.inertia ≤ j.ker ∧ 4 < v.p.val}
  have ht : Tendsto (fun v : FPlace ℚ => v.p.val) cofinite atTop :=
    Nat.cofinite_eq_atTop ▸ Function.Injective.tendsto_cofinite Subtype.val_injective
  have hs : s ∈ cofinite := h.and (ht.eventually (eventually_gt_atTop 4))
  have hd := Scan.density π (MonoidHom.rangeRestrict_surjective _) ho hs
    (show (3/4:ℝ) < 1 by norm_num)
  have hk : Tendsto (fun k : ℕ => (k : ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide)).comp tendsto_natCast_atTop_atTop
  apply firstFamily_of_many
  filter_upwards [hk.eventually hd, eventually_gt_atTop 1] with k hden hk1
  have hlt : (k : ℝ) < ((k : ℝ)^2) ^ (3/4 : ℝ) := by
    rw [← Real.rpow_natCast_mul (by positivity)]
    exact Real.self_lt_rpow_of_one_lt (by exact_mod_cast hk1) (by norm_num)
  refine lt_of_lt_of_le (Nat.cast_lt.mp (hlt.trans_le hden)) ?_
  refine Set.ncard_le_ncard_of_injOn FPlace.p ?_ (fun _ _ _ _ e => e)
    (((Set.finite_Iic (k^2)).preimage (f := fun p : Nat.Primes => p.val)
      Subtype.val_injective.injOn).subset fun p hp => hp.2)
  rintro v ⟨⟨hu, hv⟩, hq, he⟩
  refine ⟨⟨?_, ?_⟩, show v.q ≤ _ by exact_mod_cast hq⟩
  · have he' : cycMod ℚ 4 v.arithFrob = 1 := congrArg Subtype.val he
    have hc := cycMod_arithFrob v (Nat.not_dvd_of_pos_of_lt (by decide) hv)
    rw [he', Units.val_one] at hc
    change v.q % 4 = 1
    simpa [show (1 : ZMod 4).val = 1 by decide] using congrArg ZMod.val hc.symm
  · rintro w (hw : w = v)
    subst w
    intro g hg
    apply (IntermediateField.mem_fixingSubgroup_iff ..).mpr
    intro y hy
    exact (mem_fixedField_iff _ _).mp hy _ (by
      change (j g).val ∈ component M
      rw [MonoidHom.mem_ker.mp (hu hg)]
      exact (component M).one_mem)

theorem conclude : Goal canonical := by
  constructor
  · intro K _ _ ℓ _ n _ _ M j S _ _ x μ h
    let := choices K
    exact of_law h
  · intro ℓ _ n _ _ M j S _ _
    rw [canonical_rat]
    intro x μ h
    have := h.borel
    have := h.compact
    have := h.metrizable
    have := h.prob
    exact ⟨(of_law h).quadratic, first h.unram⟩
  · intro K _ _
    let := choices K
    exact uniformTwist K

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Pattern
