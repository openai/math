module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Cyclo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.B.Parameter
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc.Dense
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc.Motion

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.LocalEps

open Common.Hodge

variable {p : Nat.Primes}

open Common Filter
open scoped Topology

variable {K : Subgroup (Gp p)}


/-!
# Finite trace grids in the tilt

For closed subgroups of H' we use smooth vectors in the tilt.
At cofinally small levels there are enough fixed vectors to separate
the cosets. Thus trace takes 1 on some element, and taking iterated
p-th roots, that element may be chosen with norm arbitrarily close to one.
-/

/-- A finite trace grid; level `N`, separating in the tilt. -/
structure Grid (K : Subgroup (Gp p)) where
  N : Subgroup K
  [fin : Fintype (K ⧸ N)]
  separates : ∀ g : K, g ∉ N → ∃ a : Tilt p, (∀ k ∈ N, k • a = a) ∧ g • a ≠ a

attribute [instance] Grid.fin

namespace Grid

variable (F : Grid K)

abbrev Ix := K ⧸ F.N

def rep (i : F.Ix) : K := i.out

lemma step (g : K) (i : F.Ix) :
    (F.rep (g • i))⁻¹ * (g * F.rep i) ∈ F.N := by
  apply QuotientGroup.eq.mp
  change (↑(F.rep _) : F.Ix) = g • (↑(F.rep i) : F.Ix)
  simp [rep]

lemma sep_rep {i j : F.Ix} (h : i ≠ j) :
    ∃ a : TiltInt p, (∀ k ∈ F.N, k • a = a) ∧ F.rep i • a ≠ F.rep j • a := by
  have he : (F.rep j)⁻¹ * F.rep i ∉ F.N := by
    rw [← QuotientGroup.eq]
    simpa [rep] using h.symm
  obtain ⟨a,ha,hn⟩ := F.separates _ he
  rw [mul_smul, Ne, inv_smul_eq_iff] at hn
  wlog hsmall : ‖a‖ ≤ 1 generalizing a
  · have inv (g : K) : g • a⁻¹ = (g • a)⁻¹ := map_inv₀ (MulSemiringAction.toRingHom _ _ g) _
    exact this a⁻¹ (fun k hk => by rw [inv,ha k hk]) (by rwa [inv,inv,inv_inj])
      (by rw [norm_inv]; exact inv_le_one_of_one_le₀ (le_of_not_ge hsmall))
  exact ⟨⟨a,hsmall⟩,fun k hk => Subtype.ext (ha k hk),fun e => hn (congrArg Subtype.val e)⟩

private lemma independent_aux (i : F.Ix) (S : Finset F.Ix) (hi : i ∉ S)
    (c : F.Ix → TiltInt p)
    (h : ∀ a : TiltInt p, (∀ k ∈ F.N, k • a = a) →
      c i * (F.rep i • a) + ∑ j ∈ S, c j * (F.rep j • a) = 0) : c i = 0 := by
  classical
  induction S using Finset.induction generalizing c with
  | empty => simpa using h 1 (by simp)
  | insert j S hj ih =>
    simp only [Finset.mem_insert, not_or] at hi
    obtain ⟨b, hb, hn⟩ := F.sep_rep hi.1
    let d k := c k * (F.rep k • b - F.rep j • b)
    suffices d i = 0 from (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hn)
    apply ih hi.2
    intro a ha
    have hd (k) : d k * (F.rep k • a) =
        c k * (F.rep k • (b*a)) - c k * (F.rep k • a) * (F.rep j • b) := by
      rw [smul_mul']; unfold d; ring
    have e := h a ha
    have e' := h (b*a) (fun k hk => by rw [smul_mul', hb k hk, ha k hk])
    rw [show (∑ k ∈ S, d k * (F.rep k • a)) =
      (∑ k ∈ insert j S, d k * (F.rep k • a)) by simp [hj,d]]
    simp only [hd, Finset.sum_sub_distrib, ← Finset.sum_mul]
    linear_combination e' - (F.rep j • b) * e

lemma independent (c : F.Ix → TiltInt p)
    (h : ∀ a : TiltInt p, (∀ k ∈ F.N, k • a = a) →
      ∑ j, c j * (F.rep j • a) = 0) (i : F.Ix) : c i = 0 := by
  classical
  apply F.independent_aux i (Finset.univ.erase i) (Finset.notMem_erase _ _) c
  intro a ha
  simpa [Finset.add_sum_erase _ _ (Finset.mem_univ i)] using h a ha

lemma step_act {E : Type*} [MulAction K E] (g : K) (i : F.Ix) (x : E)
    (hx : ∀ k ∈ F.N, k • x = x) :
    g • F.rep i • x = F.rep (g • i) • x := by
  rw [← mul_smul, ← inv_smul_eq_iff, ← mul_smul]
  exact hx _ (F.step g i)

lemma trace_fixed {E : Type*} [AddCommMonoid E] [DistribMulAction K E]
    (x : E) (hx : ∀ k ∈ F.N, k • x = x) (g : K) :
    g • ∑ i, F.rep i • x = ∑ i, F.rep i • x := by
  rw [Finset.smul_sum]
  exact Fintype.sum_equiv (MulAction.toPerm g) _ _ (fun i => F.step_act g i x hx)

lemma trace_one :
    ∃ a : Tilt p, (∀ k ∈ F.N, k • a = a) ∧ ∑ i, F.rep i • a = 1 := by
  have hb : ∃ b : Tilt p, (∀ k ∈ F.N, k • b = b) ∧ ∑ i, F.rep i • b ≠ 0 := by
    by_contra! hn
    refine one_ne_zero (F.independent (fun _ => 1) ?_ (↑(1 : K)))
    intro a ha
    simp only [one_mul]
    apply (show Function.Injective (algebraMap (TiltInt p) (Tilt p)) from Subtype.val_injective)
    rw [map_sum,map_zero]
    exact hn a.val (fun k hk => congrArg Subtype.val (ha k hk))
  obtain ⟨b,hb,hn⟩ := hb
  let c := ∑ i, F.rep i • b
  have hc : ∀ g : K, g • c = c := F.trace_fixed b hb
  have hdiv (k : K) : k • (b/c) = (k • b)/(k • c) :=
    map_div₀ (MulSemiringAction.toRingHom _ _ k) ..
  refine ⟨b/c, fun k hk => by rw [hdiv, hc, hb k hk], ?_⟩
  simp only [hdiv, hc, ← Finset.sum_div]
  exact div_self hn

lemma trace_near (b : ℝ) (hb : 1 < b) :
    ∃ a : Tilt p, (∀ k ∈ F.N, k • a = a) ∧ (∑ i, F.rep i • a) = 1 ∧ ‖a‖ ≤ b := by
  obtain ⟨c,hc,hs⟩ := F.trace_one
  have ht : Tendsto (fun n : ℕ => b^(p.val^n)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hb).comp
      (tendsto_pow_atTop_atTop_of_one_lt p.property.one_lt)
  obtain ⟨n,hn⟩ := (ht.eventually (eventually_ge_atTop ‖c‖)).exists
  obtain ⟨a,rfl⟩ := (iterateFrobeniusEquiv _ p n).surjective c
  rw [iterateFrobeniusEquiv_def] at hc hs hn
  refine ⟨a, fun k hk => (iterateFrobeniusEquiv _ p n).injective ?_,
    (iterateFrobeniusEquiv _ p n).injective ?_, ?_⟩
  · rw [iterateFrobeniusEquiv_def, iterateFrobeniusEquiv_def, ← smul_pow', hc k hk]
  · rw [iterateFrobeniusEquiv_def, sum_pow_char_pow, map_one]
    simpa only [smul_pow'] using hs
  · rw [norm_pow] at hn
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (zero_lt_one.trans hb).le
      (pow_ne_zero n p.property.ne_zero)).mp hn

end Grid

def Smooth (K : Subgroup (Gp p)) (a : Tilt p) := ∀ᶠ k : K in 𝓝 1, k • a = a

lemma eventually_H (h : K ≤ H' p) : ∀ᶠ k : K in 𝓝 1, cyc ℚ_[p] p k = 1 := by
  let S := (chiQp p '' (H' p : Set (Gp p))) \ {1}
  have ho : IsOpen Sᶜ := ((finite_H'_image p).sdiff).isClosed.isOpen_compl
  have hm : chiQp p (1 : K) ∈ Sᶜ := by simp [S]
  filter_upwards [(((continuous_chiQp p).comp (continuous_subtype_val (p:=fun g => g ∈ K))).tendsto
    1) (ho.mem_nhds hm)] with k hk
  have he : chiQp p k = 1 := by
    by_contra hn
    exact hk ⟨⟨_,h k.2,rfl⟩, hn⟩
  exact Units.ext (Subtype.ext he)

lemma smooth_dense (h : K ≤ H' p) : Dense {a | Smooth K a} := by
  have small (a : Tilt p) (ha : a ∈ P3.Cyc.sep (P3.Cyc.F p)) (h1 : ‖a‖ ≤ 1) :
      Smooth K a := by
    let b : TiltInt p := ⟨a, h1⟩
    have ct : Tendsto (fun k : K => (k : Gp p)) (𝓝 1) (𝓝 1) :=
      continuous_subtype_val.tendsto _
    filter_upwards [ct.eventually (P3.Cyc.eventually_stab (t:=b) ha), eventually_H h] with k hk he
    exact congrArg Subtype.val (hk he)
  refine (P3.Cyc.dense p).mono (fun a ha => ?_)
  rcases le_total ‖a‖ 1 with hl|hl
  · exact small a ha hl
  change Smooth K a
  filter_upwards [small a⁻¹ ((P3.Cyc.sep _).inv_mem ha) (by
    rw [norm_inv]; exact inv_le_one_of_one_le₀ hl)] with k hk
  have he : k • a⁻¹ = (k • a)⁻¹ :=
    map_inv₀ (MulSemiringAction.toRingHom _ _ k) _
  exact inv_injective (he.symm.trans hk)

private lemma moves (h : K ≤ H' p) (g : K) (hg : g ≠ 1) :
    ∃ a : Tilt p, Smooth K a ∧ g • a ≠ a := by
  by_contra! hn
  have hc : IsClosed {a : Tilt p | g.val • a = a} := isClosed_eq (by fun_prop) continuous_id
  have ht (a : Tilt p) : g.val • a = a :=
    closure_minimal (fun a ha => hn a ha) hc (smooth_dense h a)
  apply hg
  apply Subtype.ext
  apply DFunLike.ext
  intro x
  apply (algebraMap _ (Cp p)).injective
  obtain ⟨a,ha⟩ := Tilt.sharp_surjective (algebraMap _ (Cp p) x)
  rw [← Cp.smul_algebraMap]
  change _ = algebraMap _ _ x
  rw [← ha, ← Tilt.sharp_smul, ht]

lemma grid_small [CompactSpace K] (h : K ≤ H' p) {P : K → Prop}
    (hP : ∀ᶠ k in 𝓝 1, P k) :
    ∃ F : Grid K, ∀ k ∈ F.N, P k := by
  obtain ⟨U,hU,ho,h1⟩ := mem_nhds_iff.mp hP
  let V (a : {a // Smooth K a}) := {g : K | g • a.val ≠ a.val}
  have hv (a) : IsOpen (V a) := isOpen_ne_fun (by fun_prop) continuous_const
  have cover : Uᶜ ⊆ ⋃ a, V a := by
    intro g hg
    obtain ⟨a,ha,hn⟩ := moves h g (by rintro rfl; exact hg h1)
    exact Set.mem_iUnion.mpr ⟨⟨a,ha⟩,hn⟩
  obtain ⟨S,hS⟩ := ho.isClosed_compl.isCompact.elim_finite_subcover _ hv cover
  let N := ⨅ a : ↥S, MulAction.stabilizer K a.val.val
  have iff (k : K) : k ∈ N ↔ ∀ a : ↥S, k • a.val.val = a.val.val := Subgroup.mem_iInf
  have hopen : IsOpen (N : Set K) := by
    apply N.isOpen_of_mem_nhds (g:=1)
    change ∀ᶠ k in 𝓝 1, k ∈ N
    simp only [iff, eventually_all]
    exact fun a => a.val.property
  have := N.quotient_finite_of_isOpen hopen
  have sep : ∀ g ∉ N, ∃ a : Tilt p, (∀ k ∈ N, k • a = a) ∧ g • a ≠ a := by
    intro g hg
    obtain ⟨a,ha⟩ := not_forall.mp (mt (iff g).mpr hg)
    exact ⟨_, fun k hk => (iff k).mp hk a, ha⟩
  refine ⟨{ N, fin := Fintype.ofFinite _, separates := sep }, fun k hk => hU ?_⟩
  by_contra hn
  obtain ⟨a,ha,hv'⟩ := Set.mem_iUnion₂.mp (@hS k hn)
  exact hv' ((iff k).mp hk ⟨a,ha⟩)

end BSD.P6.LocalEps

namespace BSD.P6.LocalEps

open Common.Hodge

variable {p : Nat.Primes}

open Common Filter
open scoped Topology

variable {K : Subgroup (Gp p)}


namespace B
open IsUltrametricDist

variable {J : Band}

/-!
# Trace on the annulus

Lift small trace weights. Deduce that invariants are generated topologically
by invariant Teichmüller elements.
-/

lemma W_small (J : Band) (z : AInf p) (h : AInf.red z = 0) :
    ‖W J z‖ ≤ Stock.q p := by
  simpa [h] using norm_error J z

lemma gal_tilt_norm (g : K) (a : Tilt p) : ‖g • a‖ = ‖a‖ := by
  change ‖g.val • a‖ = _
  rw [← dist_zero_right, ← smul_zero g.val, dist_smul, dist_zero_right]

lemma carry_trace (J : Band) (F : Grid K) (a : Tilt p) (hs : ∑ i, F.rep i • a = 1) :
    ‖(∑ i, F.rep i • T J a) - 1‖ ≤ Stock.q p * ‖T J a‖ := by
  have hp : 1 ≤ ‖a‖ := by
    have h : ‖∑ i, F.rep i • a‖ ≤ ‖a‖ :=
      finite_le _ _ (norm_nonneg _) (fun _ _ => (gal_tilt_norm ..).le)
    rwa [hs, norm_one] at h
  have hn := zero_lt_one.trans_le hp
  have ha := norm_pos_iff.mp hn
  let b (i : F.Ix) : TiltInt p := ⟨(F.rep i • a)/a, show ‖(F.rep i • a)/a‖ ≤ 1 by
    rw [norm_div, gal_tilt_norm, div_self hn.ne']⟩
  have he (i) : T J (b i).val * T J a = F.rep i • T J a := by
    rw [← map_mul, show (b i).val * a = _ from div_mul_cancel₀ _ ha]
    exact (gal_T J (F.rep i) a).symm
  let d := ∑ i, b i
  have hd : d.val = 1/a := by
    change (algebraMap (TiltInt p) (Tilt p)) (∑ i, b i) = _
    rw [map_sum]
    change ∑ i, (F.rep i • a) / a = _
    rw [← Finset.sum_div, hs]
  let z := (∑ i, AInf.teich (b i)) - AInf.teich d
  have hz := W_small J z (by simp [z,d])
  have hh := (norm_mul_le (W J z) (T J a)).trans
    (mul_le_mul_of_nonneg_right hz (norm_nonneg _))
  simp only [z, map_sub, map_sum, W_teich, sub_mul, Finset.sum_mul, he, hd] at hh
  rwa [← map_mul, div_mul_cancel₀ _ ha, map_one] at hh

lemma inv_mem (V : Subalgebra ℚ_[p] (B p J)) (hv : IsClosed (V : Set (B p J)))
    {x} (hx : x ∈ V) (h : ‖x - 1‖ < 1) :
    ∃ y ∈ V, y * x = 1 := by
  let : CompleteSpace V := hv.completeSpace_coe
  let u : Vˣ := Units.ofNearby 1 ⟨x,hx⟩ (by
    rw [inv_one, Units.val_one]
    change ‖x-1‖ < ‖(1 : B p J)‖⁻¹
    rwa [norm_one, inv_one])
  exact ⟨_, (u⁻¹).val.property, congrArg Subtype.val u.inv_val⟩

lemma small_trace (F : Grid K) (J : Band) (η : ℝ) (hη : 1 < η) :
    ∃ a : Tilt p, (∀ k ∈ F.N, k • a = a) ∧ ‖T J a‖ ≤ η ∧
      ‖(∑ i, F.rep i • T J a) - 1‖ < 1 := by
  let f (b : ℝ) := max (b ^ J.lo.val) (b ^ J.hi.val)
  have hf : ContinuousAt f 1 :=
    (continuousAt_id.rpow continuousAt_const (.inr J.lo.2)).max
      (continuousAt_id.rpow continuousAt_const (.inr J.hi.2))
  obtain ⟨b,hb,hf₁,hf₂⟩ :
      ∃ b : ℝ, 1 < b ∧ f b < η ∧ Stock.q p * f b < 1 := by
    apply Filter.Eventually.exists (f:=𝓝[>] (1:ℝ))
    refine Filter.Eventually.and self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      ((hf.eventually (gt_mem_nhds ?_)).and
        ((hf.const_mul (Stock.q p)).eventually (gt_mem_nhds ?_))))
    · simpa [f]
    · simpa [f] using Stock.q_lt_one p
  obtain ⟨a,ha,hs,hb'⟩ := F.trace_near b hb
  have hh : ‖T J a‖ ≤ f b := by
    rw [norm_T]
    exact max_le_max (Real.rpow_le_rpow (norm_nonneg _) hb' J.lo.2.le)
      (Real.rpow_le_rpow (norm_nonneg _) hb' J.hi.2.le)
  exact ⟨a,ha,hh.trans hf₁.le, ((carry_trace J F a hs).trans
    (mul_le_mul_of_nonneg_left hh (Stock.q_pos p).le)).trans_lt hf₂⟩

lemma norm_mul_near (x z : B p J) (h : ‖z - 1‖ < 1) : ‖z*x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  apply same_norm
  rw [← sub_one_mul]
  exact (norm_mul_le ..).trans_lt (mul_lt_of_lt_one_left (norm_pos_iff.mpr hx) h)

lemma gal_T_sub (J : Band) (k : K) (a : Tilt p) :
    k • T J a = T J (k • a) := gal_T ..

/-- Exact bounded trace, also used for cohomological descent. -/
lemma trace_one (F : Grid K) (J : Band) (η : ℝ) (hη : 1 < η) :
    ∃ x : B p J, (∀ k ∈ F.N, k • x = x) ∧ ‖x‖ ≤ η ∧ ∑ i, F.rep i • x = 1 := by
  obtain ⟨a,ha,hh,he⟩ := small_trace F J η hη
  have hT : ∀ k ∈ F.N, k • T J a = T J a := fun k hk => by rw [gal_T_sub, ha k hk]
  let z := ∑ i, F.rep i • T J a
  obtain ⟨y,_,hy⟩ := inv_mem (x:=z) ⊤ (by simp) (by simp) he
  have hz : z * y = 1 := by rw [mul_comm, hy]
  have hg (k : K) : k • y = y := by
    have e : k • z = z := F.trace_fixed _ hT k
    apply (IsUnit.of_mul_eq_one y hz).mul_left_cancel
    rw [hz, ← e, ← smul_mul', hz, smul_one]
  refine ⟨y * T J a, fun k hk => by rw [smul_mul', hg, hT k hk], ?_, ?_⟩
  · rw [← norm_mul_near _ z he, ← mul_assoc, hz, one_mul]
    exact hh
  · simp only [smul_mul', hg, ← Finset.mul_sum]
    exact hy

variable (V : Subalgebra ℚ_[p] (B p J)) (hv : IsClosed (V : Set (B p J)))
  (hT : ∀ a : Tilt p, (∀ k : K, k • a = a) → T J a ∈ V)
include hv hT

lemma W_fixed (z : AInf p) (h : ∀ k : K, k • z = z) :
    W J z ∈ V := by
  rw [← center_witt]
  refine hv.mem_of_tendsto (Stock.digit_limit _ (center_bound J) z) ?_
  filter_upwards with n
  apply V.sum_mem
  intro i _hi
  clear _hi
  apply V.smul_mem
  rw [center_τ]
  apply hT
  intro k
  have hk : k.val • Stock.tail^[i] z = Stock.tail^[i] z := by
    induction i with
    | zero => exact h k
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      let w := Stock.tail^[i] z
      have he : k.val • (AInf.teich (AInf.red w) + p * Stock.tail w) = _ :=
        show _ = w from by rw [Stock.tail_spec]; exact ih
      rw [smul_add, ← AInf.teich_smul, ← AInf.red_smul,
        show k.val • w = w from ih, smul_mul',
        show k.val • (p : AInf p) = (p : AInf p) from
          map_natCast (MulSemiringAction.toRingHom _ _ k.val) _] at he
      exact (Stock.tail_join (AInf.red w) _).symm.trans (congrArg Stock.tail he)
  exact congrArg Subtype.val ((AInf.red_smul k.val _).symm.trans (congrArg _ hk))

variable (scale : ∀ a : Tilt p, ∃ b ≠ 0, (∀ k : K, k • b = b) ∧ ‖b*a‖ ≤ 1)
include scale

lemma trace_mem (F : Grid K) (a : Tilt p) (ha : ∀ k ∈ F.N, k • a = a) :
    (∑ i, F.rep i • T J a) ∈ V := by
  obtain ⟨b,hb,hf,h1⟩ := scale a
  let z := AInf.teich (⟨b*a,h1⟩ : TiltInt p)
  have hz (k : K) (hk : k ∈ F.N) : k • z = z := by
    change k.val • z = z
    unfold z
    rw [← AInf.teich_smul]
    apply congrArg AInf.teich
    apply Subtype.ext
    change k • (b*a) = b*a
    rw [smul_mul', hf, ha k hk]
  have hz' (k : K) : W J (k • z) = T J b * (k • T J a) := by
    rw [← show k • W J z = W J (k • z) from gal_W J k.val z]
    rw [show W J z = T J (b*a) from W_teich .., map_mul, smul_mul', gal_T_sub _ _ b, hf]
  have hm := W_fixed V hv hT _ (F.trace_fixed z hz)
  simp only [map_sum, hz', ← Finset.mul_sum] at hm
  have hi (k : K) : k • b⁻¹ = b⁻¹ :=
    (map_inv₀ (MulSemiringAction.toRingHom _ _ k) _).trans (congrArg Inv.inv (hf k))
  have := V.mul_mem (hT _ hi) hm
  rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hb, map_one, one_mul] at this

private def avg (F : Grid K) (a : Tilt p) (x : B p J) :=
  ∑ i, F.rep i • (T J a * x)

private lemma often_avg (y : B p J)
    (hy : y ∈ Submodule.span ℚ_[p] (T J '' {a | Smooth K a})) :
    ∃ S ∈ 𝓝 (1:K), ∀ (F : Grid K), (F.N : Set K) ⊆ S →
      ∀ a : Tilt p, (∀ k ∈ F.N, k • a = a) → avg F a y ∈ V := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨b,hb,rfl⟩ := hy
    refine ⟨{k | k • b = b}, hb, fun F hs a ha => ?_⟩
    simp only [avg, ← map_mul]
    exact trace_mem V hv hT scale F _ (fun k hk => by
      rw [smul_mul', ha k hk, show k • b = b from hs hk])
  | zero => exact ⟨_, Filter.univ_mem, by simp [avg]⟩
  | add _ _ _ _ ih ik =>
    obtain ⟨S,hS,ht⟩ := ih
    obtain ⟨S',hS',ht'⟩ := ik
    refine ⟨_, inter_mem hS hS', fun F hs a ha => ?_⟩
    simp only [avg, mul_add, smul_add, Finset.sum_add_distrib]
    exact V.add_mem (ht F (fun _ h => (hs h).1) a ha) (ht' F (fun _ h => (hs h).2) a ha)
  | smul c y _ ih =>
    obtain ⟨S,hS,ht⟩ := ih
    refine ⟨S,hS,fun F hs a ha => ?_⟩
    have hc (k : K) (z : B p J) : k • c • z = c • k • z := smul_comm k.val c z
    simp only [avg, mul_smul_comm, hc, ← Finset.smul_sum]
    exact V.smul_mem (ht F hs a ha) _

lemma fixed_generated [CompactSpace K] (h : K ≤ H' p)
    (x : B p J) (hx : ∀ k : K, k • x = x) : x ∈ V := by
  let S := Submodule.span ℚ_[p] (T J '' {a | Smooth K a})
  have hd : x ∈ closure (S : Set (B p J)) := by
    suffices Submodule.span ℚ_[p] (Set.range (T J)) ≤ S.topologicalClosure by
      exact closure_minimal (SetLike.coe_subset_coe.mpr this) S.isClosed_topologicalClosure (dense p J x)
    rw [Submodule.span_le]
    rintro _ ⟨a,rfl⟩
    exact closure_minimal (fun b hb => show T J b ∈ S.topologicalClosure from
      S.le_topologicalClosure (Submodule.subset_span ⟨b,hb,rfl⟩))
      (S.isClosed_topologicalClosure.preimage (continuous_T J)) (smooth_dense h a)
  apply hv.closure_subset
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨y,hy,hy'⟩ := Metric.mem_closure_iff.mp hd (ε/2) (by positivity)
  obtain ⟨U,hU,ht⟩ := often_avg V hv hT scale y hy
  obtain ⟨F,hF⟩ := grid_small h (P:=fun k => k ∈ U) hU
  obtain ⟨a,ha,ha',he⟩ := small_trace F J 2 (by norm_num)
  let z := ∑ i, F.rep i • T J a
  have hz : z ∈ V := trace_mem V hv hT scale F a ha
  obtain ⟨w,hw,hw'⟩ := inv_mem V hv hz he
  refine ⟨_, V.mul_mem hw (ht F (fun _ hk => hF _ hk) a ha), ?_⟩
  have he' : avg F a x = z * x := by
    simp only [avg, smul_mul', hx, ← Finset.sum_mul, z]
  rw [dist_eq_norm_sub, ← norm_mul_near _ z he, mul_sub, ← mul_assoc, mul_comm z w,
    hw', one_mul, ← he']
  simp only [avg, ← Finset.sum_sub_distrib, ← smul_sub, ← mul_sub]
  refine finite_lt _ _ hε (fun i _ => ?_)
  apply (gal_norm (F.rep i).val (T J a * (x-y))).trans_lt
  rw [dist_eq_norm_sub] at hy'
  exact ((norm_mul_le ..).trans (mul_le_mul_of_nonneg_right ha' (norm_nonneg _))).trans_lt
    ((lt_div_iff₀' (by norm_num : (0:ℝ) < 2)).mp hy')

end B
end BSD.P6.LocalEps

end OAI.NumberTheory.BirchSwinnertonDyer
