module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop.Spire
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop.Soundings.Soundings

/-!
# Finite averaging over the toric tower
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common.Hodge BSD.Modular.Geo Filter Topology
open scoped LaurentSeries PowerSeries

namespace BSD.P6.Spray.Drop


namespace Soundings

section
variable (p : Nat.Primes) (U K G : Type) [NormedField U] [IsUltrametricDist U]
  [NormedField K] [IsUltrametricDist K] [IsAlgClosed K] [CharZero K]
  [NormedAlgebra U K] [Group G] [MulSemiringAction G K]

structure Averageable : Prop where
  dense : Dense {x : K | IsAlgebraic U x}
  iso (g : G) (x : K) : ‖g • x‖ = ‖x‖
  over (g : G) (x : U) : g • algebraMap _ K x = algebraMap _ _ x
  lift {V : Type} [Field V] [Algebra U V] [FiniteDimensional U V] (u v : V →ₐ[U] K) :
    ∃ g : G, ∀ x, g • u x = v x
  scale : ∀ r < (1:ℝ), ∃ x : U, r < ‖x‖ ∧ ‖x‖ < 1
  small : ‖(p.val : K)‖ < 1
  frost : ∀ x : U, ‖x‖ ≤ 1 → ∃ y, ‖y‖ ≤ 1 ∧ ‖x - y ^ p.val‖ ≤ ‖(p.val : K)‖

namespace Averageable
variable {p U K G} (A : Averageable p U K G)
include A

omit [IsUltrametricDist U] [IsUltrametricDist K] in
private lemma stage_approx (x : K) {r : ℝ} (hr : 0 < r) :
    ∃ V : FiniteGaloisIntermediateField U K, ∃ y : V, ‖x - (y : K)‖ < r := by
  obtain ⟨y, hy, he⟩ := Metric.mem_closure_iff.mp (A.dense x) r hr
  have : CharZero U := (algebraMap U K).charZero
  have ha : IsAlgebraic U y := hy
  let R := IntermediateField.adjoin U {y}
  have : FiniteDimensional U R := IntermediateField.finiteDimensional_adjoin
    (by rintro _ rfl; exact ha.isIntegral)
  let V := IntermediateField.normalClosure U R (K)
  have : Normal U V := (Algebra.IsAlgebraic.isNormalClosure_normalClosure
    (fun _ => IsAlgClosed.splits _)).normal
  have : IsGalois U V := {}
  have hy : y ∈ V := R.le_normalClosure (IntermediateField.subset_adjoin _ _ rfl)
  rw [dist_eq_norm] at he
  exact ⟨.mk V, ⟨y, hy⟩, he⟩

private def wind (g : G) : Gal(K/U) where
  toRingEquiv := MulSemiringAction.toRingEquiv _ _ g
  commutes' x := A.over _ x

variable (V : FiniteGaloisIntermediateField U K)

/-- Restriction to V. -/
private def clip : G →* Gal(V/U) :=
  (AlgEquiv.restrictNormalHom V).comp {
    toFun := A.wind
    map_one' := AlgEquiv.ext (fun x => one_smul G x)
    map_mul' := fun g h => AlgEquiv.ext (mul_smul g h) }

section
omit [IsUltrametricDist U] [IsUltrametricDist K] [IsAlgClosed K] [CharZero K]

private lemma clip_apply (g : G) (x : V) : (A.clip V g x : K) = g • (x : K) :=
  by exact (A.wind g).restrictNormal_commutes V x

private lemma clip_surjective : Function.Surjective (A.clip V) := by
  intro σ
  let i := V.toIntermediateField.val
  obtain ⟨g, hg⟩ := A.lift i (i.comp σ.toAlgHom)
  refine ⟨g, AlgEquiv.ext fun x => Subtype.ext ?_⟩
  rw [clip_apply]; exact hg x

private lemma norm_aut (g : Gal(V/U)) (x : V) : ‖g x‖ = ‖x‖ := by
  obtain ⟨h, rfl⟩ := A.clip_surjective V g
  change ‖(A.clip V h x : K)‖ = _
  rw [clip_apply]; exact A.iso _ _

end

omit [IsAlgClosed K] [CharZero K] in
private lemma stage_trace :
    ∃ x : V, ‖x‖ ≤ 1 ∧ ∑ g : Gal(V/U), g x = p.val :=
  trace_p ⟨A.scale, A.small, A.frost, A.norm_aut V⟩

theorem descend (x : K) {r : ℝ} (hr : 0 < r) (hx : ∀ g : G, ‖g • x - x‖ ≤ r) :
    ∃ y : U, ‖algebraMap _ _ y - p.val * x‖ ≤ r := by
  obtain ⟨V, z, hz⟩ := A.stage_approx x hr
  obtain ⟨b, hb, ht⟩ := A.stage_trace V
  let y := ∑ σ : Gal(V/U), σ (b*z)
  obtain ⟨a, ha⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := U) y).mpr (fun g => by
    unfold y; rw [map_sum]
    exact Equiv.sum_comp (Equiv.mulLeft g) (fun σ => σ (b*z)))
  let i := algebraMap V K
  refine ⟨a, ?_⟩
  rw [IsScalarTower.algebraMap_apply _ V, ha, ← map_natCast i, ← ht]
  unfold y
  rw [map_sum, map_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr.le
  intro σ _
  rw [map_mul, map_mul, ← mul_sub, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) ((A.norm_aut V σ b).trans_le hb)).trans ?_
  obtain ⟨g, rfl⟩ := A.clip_surjective V σ
  change ‖(A.clip V g z : K) - x‖ ≤ r
  rw [clip_apply]
  refine NA.trans ?_ (hx g)
  rw [← smul_sub, A.iso, norm_sub_rev]; exact hz.le

omit [IsUltrametricDist U] in
private lemma cutoff (P : G → Prop)
    (h : ∀ F : Filter G, (∀ x : K, Tendsto (fun g => g • x) F (𝓝 x)) → ∀ᶠ g in F, P g) :
    ∃ V : FiniteGaloisIntermediateField U K, ∀ g, A.clip V g = 1 → P g := by
  by_contra! hn
  choose g hg hp using hn
  have ht (x : K) : Tendsto (fun g => g • x) (atTop.map g) (𝓝 x) := by
    rw [tendsto_map'_iff, Metric.tendsto_nhds]
    intro r hr
    obtain ⟨W, z, hz⟩ := A.stage_approx x hr
    filter_upwards [eventually_ge_atTop W] with V hV
    have e : g V • (z : K) = z := by
      let y : V := ⟨z, hV z.property⟩
      change g V • (y : K) = y
      rw [← A.clip_apply, hg]; rfl
    rw [Function.comp_apply, dist_eq_norm]
    refine NA.trans_lt (y := (z : K)) ?_ (by rwa [norm_sub_rev])
    rw [← e, ← smul_sub, A.iso]; exact hz
  obtain ⟨V, hV⟩ := (eventually_map.mp (h _ ht)).exists
  exact hp V hV

theorem kill {M : Type*} [CommRing M] [MulSemiringAction G M]
    (f : LocalInt K →+* M)
    (hf : ∀ (g : G) (x y : LocalInt K), g • x.val = y.val → g • f x = f y)
    (a : G → M) (ha : ∀ g h, a (g*h) = a g + g • a h)
    (h : ∀ F : Filter G, (∀ x : K, Tendsto (fun g => g • x) F (𝓝 x)) → ∀ᶠ g in F, a g = 0) :
    ∃ m, ∀ g, p.val * a g = m - g • m := by
  obtain ⟨V, hV⟩ := A.cutoff _ h
  let q := A.clip V
  choose l hl using A.clip_surjective V
  have ha' (g : G) (σ : Gal(V/U)) :
      a (l (q g * σ)) = a g + g • a (l σ) := by
    let k := (g * l σ)⁻¹ * l (q g * σ)
    have he := hV k (by
      unfold k q
      rw [map_mul, map_inv, map_mul, hl, hl, inv_mul_cancel])
    exact (show a (l (q g * σ)) = a ((g*l σ)*k) by unfold k; rw [mul_inv_cancel_left]).trans
      (by rw [ha, he, smul_zero, add_zero, ha])
  obtain ⟨b, hb, ht⟩ := A.stage_trace V
  let w (σ : Gal(V/U)) : LocalInt K := ⟨σ b, (A.norm_aut V σ b).trans_le hb⟩
  have hw : ∑ σ, w σ = p.val := by
    apply_fun (algebraMap (LocalInt K) K)
    · rw [map_sum, map_natCast]
      change ∑ σ : Gal(V/U), algebraMap V K (σ b) = _
      rw [← map_sum, ht, map_natCast]
    · exact fun _ _ => Subtype.ext
  refine ⟨∑ σ, f (w σ) * a (l σ), fun g => ?_⟩
  rw [eq_sub_iff_add_eq]
  have fw (σ) : g • f (w σ) = f (w (q g * σ)) :=
    hf _ _ _ (A.clip_apply V g (σ b)).symm
  rw [← Equiv.sum_comp (Equiv.mulLeft (q g)) w] at hw
  rw [← map_natCast f, ← hw, map_sum, Finset.sum_mul, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.mulLeft (q g)) (fun σ => f (w σ) * a (l σ)))
  apply Finset.sum_congr rfl; intro σ _
  rw [Equiv.coe_mulLeft, ha', mul_add, smul_mul', fw]

end Averageable
end
end Soundings

variable {p : Nat.Primes}

namespace Spire

variable (T : Spire p)

/-- The subgroup fixing the toric tower. -/
def H : Subgroup (Zephyr p) where
  carrier := {g | g.res = 1 ∧ ∀ x ∈ T.U, g • x = x}
  one_mem' := ⟨map_one _, fun x _ => one_smul _ _⟩
  mul_mem' := by
    rintro g h ⟨a, b⟩ ⟨c, d⟩
    exact ⟨by rw [map_mul, a, c, mul_one], fun x hx => by rw [mul_smul, d x hx, b x hx]⟩
  inv_mem' := by
    rintro g ⟨a, b⟩
    exact ⟨by rw [map_inv, a, inv_one], fun x hx => inv_smul_eq_iff.mpr (b x hx).symm⟩

lemma conj_H (g h : Zephyr p) (hh : h ∈ T.H) : g * h * g⁻¹ ∈ T.H :=
  ⟨by rw [map_mul, map_mul, map_inv, hh.1, mul_one, mul_inv_cancel],
    fun x hx => by rw [mul_smul, mul_smul, hh.2 _ (T.smul_constant _ hx).1, smul_inv_smul]⟩

instance : NormedAlgebra T.U (Sea p) where
  norm_smul_le x y := (norm_mul x.val y).le

private lemma scale (r : ℝ) (hr : r < 1) : ∃ x : T.U, r < ‖x‖ ∧ ‖x‖ < 1 := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
    (norm_pos_iff.mpr (Nat.cast_ne_zero (R := Cp p) |>.mpr p.2.ne_zero)) (max_lt zero_lt_one hr)
  have np : 0 < n := Nat.pos_of_ne_zero (fun h => by
    rw [h, pow_zero] at hn; exact hn.not_ge (norm_char_lt p).le)
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (p.val : Cp p) np
  refine ⟨algebraMap (Brine p) T.U (algebraMap _ _ y), ?_⟩
  change r < ‖algebraMap _ (Sea p) y‖ ∧ ‖algebraMap _ (Sea p) y‖ < 1
  rw [norm_algebraMap']
  rw [← hy, norm_pow] at hn
  constructor
  · by_contra! h
    exact hn.not_ge (pow_le_pow_left₀ (norm_nonneg _) (h.trans (le_max_right ..)) _)
  · by_contra! h
    exact (norm_char_lt p).not_ge (by rw [← hy, norm_pow]; exact one_le_pow₀ h)

theorem averageable : Soundings.Averageable p T.U (Sea p) T.H where
  dense := Sea.dense.mono (fun _ hx => IsAlgebraic.tower_top T.U hx)
  iso g := g.val.norm_smul
  over g x := g.property.2 _ x.property
  lift := by
    intro V _ _ _ u v
    let : Algebra (Brine p) V :=
      ((algebraMap T.U V).comp (algebraMap (Brine p) T.U)).toAlgebra
    have : IsScalarTower (Brine p) T.U V := .of_algebraMap_eq' rfl
    have : Algebra.IsAlgebraic (Brine p) V := .trans _ T.U _
    obtain ⟨g, hg, h⟩ := Zephyr.extend 1 u.toRingHom v.toRingHom
      ((u.restrictScalars (Brine p)).commutes)
      (fun x => by rw [one_smul]; exact (v.restrictScalars (Brine p)).commutes x)
    refine ⟨⟨g, hg, fun x hx => ?_⟩, h⟩
    let y : T.U := ⟨x, hx⟩
    have he : g • u (algebraMap _ _ y) = v (algebraMap _ _ y) := h _
    rw [u.commutes, v.commutes] at he; exact he
  scale := T.scale
  small := by
    rw [← map_natCast (algebraMap (Cp p) (Sea p)), norm_algebraMap']
    exact norm_char_lt p
  frost := by
    rw [← map_natCast (algebraMap (Cp p) (Sea p)), norm_algebraMap']
    exact T.frost

end Spire
end BSD.P6.Spray.Drop

end OAI.NumberTheory.BirchSwinnertonDyer
