module
public import OAI.NumberTheory.BSD.RADCOM.C02.Panorama.Cone
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.BoxCopy
import OAI.NumberTheory.RankCircuits.DeskTheory.Gaussian

/-!
# The chamber copy test
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Rostrum.Bureau

open OAI.NumberTheory.RankCircuits DeskTheory Spectrum Sharp Real NumberField Fan
open Filter Topology
open scoped RealInnerProductSpace

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
variable {D : Deck} {A : Setup K D.S} {μ : Means D.S K} {P : Prizes D K μ}
variable {α β : Type} {σ : F →+* K} {b : OAI.NumberTheory.RankCircuits.Band} {m : ℕ}

open Dusk MeasureTheory Momentum

private lemma cap_of_gets [Finite α] [Nonempty α] {t : Package D K α} (ht : P.ok t)
    (v : FinPlace K) (R : ℝ)
    (h : Gets horizon (t.state v) (stamp D.S v.1 (D.S.core 1) t.read + cash (-R))) :
    t.e ≤ R := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have hl := (P.revenue ht).copy v (s := 1) zero_le_one
  simp_rw [one_mul] at hl
  rw [← sub_nonpos]
  refine ge_of_tendsto hl ?_
  filter_upwards [h ε hε] with j hj
  have hb := ((P.revenue ht).bounded v j zero_le_one).sub (Mean.Bounded.const t.e)
  apply (μ v).ge_const
  · simpa only [Mean.Bounded, abs_abs] using hb
  intro d
  apply le_trans _ (neg_le_abs _)
  rw [neg_sub, sub_le_sub_iff_left]
  let s := stamp D.S v.1 (D.S.core 1) t.read
  have hs : 0 ≤ s := by
    rw [← stamp_const D.S v.1 (D.S.core 1) ()]
    exact stamp_le _ _ _ (fun _ _ _ => rfl)
  have hlow := cost_mono d (le_add_of_nonneg_right (a := t.state v j) hs)
  rw [(P.ready ht).price] at hlow
  have hu : t.state v j + s ≤ t.state v j + cash (R + ε) := by
    have z := add_le_add_left hj (cash R)
    rw [add_assoc, add_assoc, ← map_add, neg_add_cancel, map_zero, add_zero,
      add_assoc, ← map_add, add_comm ε] at z
    exact z
  unfold Package.turn
  rw [sub_le_iff_le_add']
  have hh := cost_mono d hu
  rw [cost_cash, (P.ready ht).price, ← EReal.coe_add] at hh
  simpa only [pay, s, EReal.toReal_coe] using
    (EReal.toReal_le_toReal hh ((EReal.bot_lt_coe _).trans_le hlow).ne' (EReal.coe_ne_top _))

private lemma core_ne : core ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_core]; norm_num)

private def part (N : Finset Base) : Base → ℝ :=
  (Fan.chamber N).indicator (fun q => ⟪core,q⟫)

private lemma part_integral (N : Finset Base) {a c : ℝ} (ha : 0 < a) (hc : a ≤ c)
    {U} (hU : U = {q | |⟪core,q⟫| ∈ Set.Ioo a c}) :
    IntegrableOn (part N) U (Λ Base) ∧
    (∫ q in U, part N q ∂Λ Base) = log (c/a) * Fan.weight N := by
  have hm := (isOpen_chamber N).measurableSet
  rw [Fan.weight, ← integral_indicator hm]
  rw [show (WithLp.fst : Base → ℝ) = (fun q => ⟪core,q⟫) from funext fun q => (inner_core q).symm]
  apply shell_integral ha hc core_ne hU (Measurable.indicator (by fun_prop) hm)
    ((Proof.Gaussian.integ _).indicator hm)
  intro t ht q
  by_cases h : q ∈ Fan.chamber N
  · rw [Set.indicator_of_mem ((smul_mem_chamber ht _ _).mpr h), Set.indicator_of_mem h,
      real_inner_smul_right]
  · rw [Set.indicator_of_notMem (mt (smul_mem_chamber ht _ _).mp h),
      Set.indicator_of_notMem h, mul_zero]

/-- Entropy cap per lane. -/
def cap (F : Type) [Field F] [NumberField F] (m M : ℕ)
    (b : OAI.NumberTheory.RankCircuits.Band) (N : Finset Base) : ℝ :=
  Fan.weight N * (OAI.NumberTheory.HeckeWeil.absDeg F * log M - m * b.ell)

private lemma bill_exact (p : Nat.Primes) (F : Type) [Field F] [NumberField F]
    (m M : ℕ) (N : Finset Base) (hb : b.b ≤ p.val*b.a) :
    ∃ (Ω : Set Base) (g k : Base → ℝ),
      Shell p Ω ∧ Licit g ∧ Licit k ∧
      (∀ q, 0 < g q → q ∉ Fan.chamber N) ∧
      (∀ q, 0 < k q → q ∈ Fan.chamber N → q.fst ∈ b) ∧
      bill p F M m Ω core g k = cap F m M b N := by
  let Ω := {q | |⟪core,q⟫| ∈ Set.Ioo b.a (p.val*b.a)}
  let U := {q | |⟪core,q⟫| ∈ Set.Ioo b.a b.b}
  let g := (Fan.chamber N)ᶜ.indicator (arrow Ω core)
  let k := U.indicator (part N)
  have hΩ : Shell p Ω := ⟨_, core_ne, _, b.pos, rfl⟩
  have hU : MeasurableSet U := measurableSet_Ioo.preimage (by fun_prop)
  obtain ⟨iΩ,eΩ⟩ := part_integral N b.pos (b.lt.le.trans hb) (U := Ω) rfl
  obtain ⟨iU,eU⟩ := part_integral N b.pos b.lt.le (U := U) rfl
  have ik : Integrable k (Λ Base) := (integrable_indicator_iff hU).mpr iU
  refine ⟨Ω,g,k,hΩ,.of_int ((hΩ.arrow_int _).indicator
    (isOpen_chamber N).measurableSet.compl), .of_int ik, ?_, ?_, ?_⟩
  · exact fun q h hq => h.ne' (Set.indicator_of_notMem (show q ∉ (Fan.chamber N)ᶜ from fun h1 => h1 hq) _)
  · intro q h hq
    have hh : |⟪core,q⟫| ∈ Set.Ioo b.a b.b := by
      change q ∈ U
      by_contra hn
      exact h.ne' (Set.indicator_of_notMem hn _)
    rw [inner_core, abs_of_pos hq.1] at hh
    exact hh
  let c := Dusk.gamma p F M m
  unfold bill
  calc
    _ = ∫ q in Ω, (c + m) * part N q - m * k q ∂Λ Base := by
      refine setIntegral_congr_fun hΩ.meas ?_
      intro q hq
      dsimp only
      by_cases h : q ∈ Fan.chamber N
      · have eg : g q = 0 := Set.indicator_of_notMem (show q ∉ (Fan.chamber N)ᶜ from fun h1 => h1 h) _
        have ep : part N q = ⟪core,q⟫ := Set.indicator_of_mem h _
        have hp : 0 ≤ ⟪core,q⟫ := (inner_core q).symm ▸ h.1.le
        have hk : k q ∈ Set.Icc 0 ⟪core,q⟫ := by
          by_cases hq : q ∈ U
          · rw [show k q = part N q from Set.indicator_of_mem hq _, ep]
            exact ⟨hp, le_rfl⟩
          · rw [show k q = 0 from Set.indicator_of_notMem hq _]
            exact ⟨le_rfl,hp⟩
        rw [eg, ep, posPart_zero, sub_zero, max_eq_right hk.1, posPart_of_nonneg hp,
          posPart_of_nonneg hk.1, posPart_of_nonneg (sub_nonneg.mpr hk.2)]
        unfold c; ring
      · have eg : g q = ⟪core,q⟫ := (Set.indicator_of_mem (Set.mem_compl h) _).trans
          (Set.indicator_of_mem hq _)
        have ep : part N q = 0 := Set.indicator_of_notMem h _
        have ek : k q = 0 := Set.indicator_apply_eq_zero.mpr (fun _ => ep)
        rw [eg,ep,ek,posPart_eq_zero.mpr (sub_nonpos.mpr (le_posPart _)),
          posPart_eq_zero.mpr (sub_nonpos.mpr ((le_max_left ..).trans (le_posPart _)))]
        ring
    _ = _ := by
      rw [integral_sub (iΩ.const_mul _) (ik.integrableOn.const_mul _), integral_const_mul,
        integral_const_mul, eΩ, mul_div_cancel_right₀ _ b.pos.ne', setIntegral_indicator hU,
        Set.inter_eq_self_of_subset_right (show U ⊆ Ω from fun _ h => ⟨h.1,h.2.trans_le hb⟩), eU]
      rw [cap,OAI.NumberTheory.RankCircuits.Band.ell]
      unfold c Dusk.gamma OAI.NumberTheory.HeckeWeil.absDeg
      rw [sub_add_cancel, ← mul_assoc, div_mul_cancel₀ _ (W.log_pos p).ne']
      ring

private lemma ideal0 {R : Type*} [CommRing R] (I : Ideal R) (x) : x ∈ I ^ 0 := by simp

lemma powerTag_zero (σ : F →+* K) (b : OAI.NumberTheory.RankCircuits.Band) (x : Desk A α) (f : α → 𝓞 F) :
    PowerTag σ b 0 x f := fun _ _ _ _ => ideal0 _ _

variable [PrismAPI] [IsGalois ℚ F] [BoxCopyAPI]

lemma Quiet.gets (o : Office A P) {x : Desk A α} {f : α → 𝓞 F} {N : Finset Base}
    (hf : Quiet x (Fan.chamber N) f) (ht : PowerTag σ b m x f)
    {M} (hM : Fits M f) (v : FinPlace K)
    (hb : b.b ≤ v.1.val * b.a) (hd : v.1.val ^ m ∣ M) :
    Gets horizon ((o.toPkg x).state v)
      (stamp D.S v.1 (D.S.core 1) (f ∘ (o.toPkg x).read) + cash (- cap F m M b N)) := by
  have hp := hf.paid o v ht (convex_chamber _) {q | q.fst ∈ b} (fun _ _ h => h)
  obtain ⟨Ω,g,k,hΩ,ig,ik,hg,hk,he⟩ := bill_exact v.1 F m M N hb
  apply Gets.close
  intro ε hε
  obtain ⟨l,hl⟩ := boxCopy D.frm (v.2.comp σ) hd hΩ 0 core ig ik hε
  have h := hl _ (hM.comp (o.toPkg x).read)
  have he' : D.frm.site core = D.S.core 1 := D.frm.site_H
  rw [he', sub_zero, he] at h
  refine ⟨_, (hp.axes l ig (.of_forall hg)).add (hp.branch ik (.of_forall hk)), ?_⟩
  refine (add_le_add_left h _).trans ?_
  rw [add_assoc, ← map_add, add_right_comm _ ε, add_neg_cancel, zero_add]

variable {I : Type} [Fintype I]

lemma chamber_cap (o : Office A P) {x : Desk A α} {f : I → α → 𝓞 F}
    (hi : Function.Injective fun a i => f i a)
    {N : Finset Base} (hf : ∀ i, Quiet x (Fan.chamber N) (f i))
    (ht : ∀ i, PowerTag σ b m x (f i))
    {M} (hM : ∀ i, Fits M (f i)) (hb : b.b ≤ 2 * b.a)
    (p : Nat.Primes) (hd : p.val ^ m ∣ M) :
    x.e ≤ Fintype.card I * cap F m M b N := by
  have := x.finite
  have := x.nonempty
  let v : FinPlace K := ⟨p, Classical.choice (inferInstance : Nonempty (FinEmb K p))⟩
  rw [← o.e]
  apply cap_of_gets (o.ok x) v
  have hb' : b.b ≤ v.1.val * b.a :=
    hb.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast p.prop.two_le) b.pos.le)
  refine (Gets.sum (s := Finset.univ) fun i _ => (hf i).gets o (ht i) (hM i) v hb' hd).weaken ?_
  rw [Finset.sum_add_distrib, ← map_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_neg]
  exact add_le_add_left (stamp_le_sum _ _ _ (fun _ _ h => hi (funext h))) _

lemma quiet_cap (o : Office A P) (σ : F →+* K) {x : Desk A α} (f : I → α → 𝓞 F)
    (hi : Function.Injective fun a i => f i a)
    (hf : ∀ i, Quiet x ∅ (f i)) :
    x.e ≤ 0 := by
  have := x.finite
  obtain ⟨k,hk⟩ := (Set.finite_range fun t : I × α × α × OAI.NumberTheory.HeckeWeil.Tile.I F =>
    OAI.NumberTheory.HeckeWeil.Tile.coord F (f t.1 t.2.1) t.2.2.2 - OAI.NumberTheory.HeckeWeil.Tile.coord F (f t.1 t.2.2.1) t.2.2.2).bddAbove
  have hM : ∀ i, Fits (k.toNat+1) (f i) := fun i a b j =>
    lt_of_le_of_lt (hk ⟨(i,a,b,j),rfl⟩) (by omega)
  let b : OAI.NumberTheory.RankCircuits.Band := ⟨1,2,by norm_num, by norm_num⟩
  have ht : ∀ i, PowerTag σ b 0 x (f i) := fun _ => powerTag_zero _ _ _ _
  refine (chamber_cap o hi (N := {0}) (fun i => (hf i).mono (Set.empty_subset _)) ht hM
    (by norm_num [b]) ⟨2,Nat.prime_two⟩ (by simp)).trans ?_
  simp [cap, Fan.weight, Fan.chamber]

end OAI.NumberTheory.BSD.RADCOM.Rostrum.Bureau
