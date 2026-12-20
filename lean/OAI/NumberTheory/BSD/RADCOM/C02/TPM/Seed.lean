module

public import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Spine
public import OAI.NumberTheory.HeckeWeil.T.API
import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Lists
import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Basic
import OAI.NumberTheory.HeckeWeil.T.Width.Basic
import OAI.NumberTheory.HeckeWeil.T.Core.Fold
import OAI.NumberTheory.Transcendence.Arith.Place.Padic
import OAI.NumberTheory.HeckeWeil.T.Cloud.Support

/-!
# Arithmetic seed

Use HW.T big arithmetic prices in Euclidean space.
Extract list arithmetic on the cold price.
-/

noncomputable section

open OAI.NumberTheory.HeckeWeil.T
open OAI.NumberTheory.RankCircuits.Config (Flavor)
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith
open Filter Topology Finset
open scoped Classical OAI.NumberTheory.RankCircuits

namespace OAI.NumberTheory.BSD.RADCOM.TPM.Seed

variable {K : Type} [Field K]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {X : Type} [Finite X]

lemma crude {C : Tariff K} (P : Price E C) {s} (hs : Finset.Nonempty s) :
    Crude P.book s (width s + C.c + s.card * C.c) :=
  (P.direct_book.split hs).crude P.rules hs

/-- HW exact prices are frost. -/
def ice (H : ExactPrice E K) : Ice E K where
  val := H.val
  val_eq_bot := H.val_eq_bot
  val_tmul := H.val_tmul
  val_smul L a T := by
    rw [H.val_smul]
    congr 1
    by_cases h : a = 0
    · simp [h]
    · rw [Tariff.cold_scalar h, show OAI.NumberTheory.ExtendedRiemannHypothesis.trivAV K a = 1 from ite_eq_right h]
      simp
  mono_kernel := by
    intro X Y _ _ L M T U f hf _ h
    let A := Matrix.of fun y x => f (x,y)
    have sw : (M.prod L).Local (L.prod M) Prod.swap := fun _ _ _ g => ⟨g.2,g.1⟩
    have loc : IsLocal L M A := hf.pull sw
    rw [show U = mv A T from funext fun y => by simp [mv_apply, A, h, mul_comm]]
    exact (H.val_mv loc T).trans (add_le_of_nonpos_right (by
      rw [← Tariff.feeOp]; exact Tariff.cold_feeOp_nonpos _))
  binary s hs := by
    let c := (Tariff.cold K).c
    refine ⟨(width s + c + s.card * c) * Real.log (Nat.card Bool), fun L hL T U => ?_⟩
    let f : Bool → _ := fun b => if b then T else U
    rw [show T + U = ∑ b, f b by simp [f]]
    exact (crude H.toPrice hs).bound hL f (by
      rintro (_|_); exact le_max_right ..; exact le_max_left ..)

lemma ice_width (H : ExactPrice E K) (s : Finset E) (hs : s.Nonempty) :
    (ice H).width s = width s := by
  have g : OAI.NumberTheory.HeckeWeil.T.Split H.book s ((ice H).width s) :=
    ⟨fun hL _ hd => (ice H).direct hs hL hd⟩
  rw [← g.rate H.rules, (H.direct_book.split hs).rate H.rules,
    Tariff.c_nonarch _ not_false, add_zero]

def frost (H : ExactPrice E K) : Frost E K where
  ice := ice H
  exact_dist x y := by rw [OAI.NumberTheory.RankCircuits.QPrice.dist_eq, ice_width _ _ (by simp), Width.pair]
  hom L T r hr := by
    change (H.val _ _).unbotD 0 = r * (H.val L T).unbotD 0
    rw [H.hom _ _ hr]
    cases H.val L T
    · exact (mul_zero _).symm
    · rfl

variable [NumberField K]

open NumberField

/-- Use the same finite-place map in the flavor and in its fiber. -/
def primePlace (p : Nat.Primes) (σ : OAI.NumberTheory.RankCircuits.FinEmb K p) :
    PPlace K p.val :=
  PPlace.ofHom p.val σ

/-- Place of a flavor (cold sent to a dummy). -/
def place : Flavor K → Place K
  | .cold => .inf (InfinitePlace.mk (Classical.ofNonempty : OAI.NumberTheory.RankCircuits.Arch K))
  | .fin w => .fin (primePlace w.1 w.2).val
  | .arch σ => .inf (InfinitePlace.mk σ)

lemma norm_eq {F : Type} [NormedField F] (x : F) :
    ‖x‖ = NormedField.toAbsoluteValue _ x := rfl

lemma abv {v : Flavor K} (hv : v ≠ .cold) (σ₀ : OAI.NumberTheory.RankCircuits.Arch K) (x) :
    (place v).abv x = v.av (v.emb σ₀ x) := by
  cases v with
  | cold => contradiction
  | fin w =>
    have hav : (Flavor.fin w).av = OAI.NumberTheory.RankCircuits.cpAbsoluteValue w.1 := rfl
    have he : (Flavor.fin w).emb σ₀ = w.2 := rfl
    rw [hav, he, OAI.NumberTheory.RankCircuits.cpAbsoluteValue, ← norm_eq,
      place, primePlace, Place.abv_fin, PPlace.abv_ofHom]
  | arch σ =>
    rw [place, Place.abv_inf]
    rfl

lemma inf_iff {v : Flavor K} (hv : v ≠ .cold) : (place v).IsInf ↔ ¬ v.na := by
  cases v
  · contradiction
  · simp [place]
  · simp [place]

lemma fiber (w : Place K) :
    ∃ s : Finset (Flavor K), (∀ v, v ∈ s ↔ v ≠ .cold ∧ place v = w) ∧ s.card = w.deg := by
  cases w with
  | inf w =>
    refine ⟨image Flavor.arch {σ | InfinitePlace.mk σ = w}, ?_, ?_⟩
    · rintro (_|_|_) <;> simp [place]
    · rw [card_image_of_injective _ (fun _ _ => Flavor.arch.inj),
        InfinitePlace.card_filter_mk_eq, Place.deg_inf]
  | fin w =>
    let p := w.resPrime
    let u : PPlace K p.val := ⟨w, rfl⟩
    let A := {σ : OAI.NumberTheory.RankCircuits.FinEmb K p // primePlace p σ = u}
    let e : A ↪ Flavor K :=
      ⟨fun σ => .fin ⟨p,σ.val⟩, fun _ _ h =>
        Subtype.ext (eq_of_heq (Sigma.mk.inj (Flavor.fin.inj h)).2)⟩
    refine ⟨univ.map e, ?_, ?_⟩
    · intro v; constructor
      · intro h
        obtain ⟨σ,_,rfl⟩ := mem_map.mp h
        exact ⟨(by intro g; cases g), congrArg (Place.fin ∘ Subtype.val) σ.property⟩
      rintro ⟨hv,g⟩
      cases v with
      | cold => contradiction
      | arch => cases g
      | fin z =>
        obtain ⟨q,σ⟩ := z
        have h : (primePlace q σ).val = w := Place.fin.inj g
        have : p = q := Subtype.ext (by simpa [h] using (primePlace q σ).property)
        subst q
        exact mem_map.mpr ⟨⟨σ,Subtype.ext h⟩,mem_univ _,rfl⟩
    · rw [card_map, card_univ, ← Nat.card_eq_fintype_card]
      exact u.card_fiber _

lemma transfer (f : Place K → ℝ)
    (h : ∃ a : ℝ, 0 ≤ a ∧ HasSum (fun w => w.weight * f w) a)
    (s : Finset (Flavor K)) (hc : Flavor.cold ∉ s)
    (ho : ∀ v, v ≠ .cold → v ∉ s → f (place v) ≤ 0) :
    0 ≤ ∑ v ∈ s, f (place v) := by
  obtain ⟨a,ha,hs⟩ := h
  have hp : 0 < (Module.finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos
  have g := hs.mul_left (Module.finrank ℚ K : ℝ)
  apply (mul_nonneg hp.le ha).trans
  refine le_of_tendsto g ?_
  filter_upwards [eventually_ge_atTop (s.image place)] with t ht
  rw [← sum_fiberwise_of_maps_to (fun v hv => ht (mem_image_of_mem place hv))]
  refine sum_le_sum fun w _ => ?_
  obtain ⟨b, hb, e⟩ := fiber w
  rw [← mul_assoc, Place.weight, mul_div_cancel₀ _ hp.ne', ← e, ← nsmul_eq_mul,
    ← sum_const, sum_congr (s₁ := b) rfl (g := fun v => f (place v))
      (fun v hv => by rw [((hb v).mp hv).2])]
  have hi : {v ∈ s | place v = w} ⊆ b := by
    intro v hv
    rw [mem_filter] at hv
    exact (hb v).mpr ⟨ne_of_mem_of_not_mem hv.1 hc, hv.2⟩
  rw [← sum_sdiff hi]
  refine add_le_of_nonpos_left (sum_nonpos fun v hv => ?_)
  obtain ⟨hv₁,hv₂⟩ := mem_sdiff.mp hv
  obtain ⟨hne,rfl⟩ := (hb v).mp hv₁
  exact ho v hne (fun h => hv₂ (mem_filter.mpr ⟨h,rfl⟩))

variable {τ : ℝ} {v : Flavor K}

lemma mass_le (hp : 0 < τ) (hv : v ≠ .cold) (k : Coeff (place v))
    (σ₀ : OAI.NumberTheory.RankCircuits.Arch K) {T : X → K} (hT : T ≠ 0) :
    (k.tariff hp).charge ((k.tariff hp).F (k.emb ∘ T)) ≤
      ↑(τ * v.mass (v.emb σ₀ ∘ T)) := by
  have hf := (k.tariff hp).F_pos (lift_ne k.emb hT)
  rw [Tariff.charge, OAI.NumberTheory.ExtendedRiemannHypothesis.logBot_of_ne_zero hf.ne', OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_coe, WithBot.coe_le_coe]
  refine mul_le_mul_of_nonneg_left (Real.log_le_log hf ?_) hp.le
  let := Fintype.ofFinite X
  have ha (x : K) : (k.tariff hp).abv (k.emb x) = v.av (v.emb σ₀ x) :=
    (k.isom x).trans (abv hv σ₀ x)
  simp only [Tariff.F, Tariff.magnitude, Function.comp_apply, ha, finsum_eq_sum_of_fintype,
    show (k.tariff hp).arch ↔ ¬ v.na from inf_iff hv, ite_not]
  split
  · exact le_rfl
  · rw [Real.sqrt_le_iff, sq, sum_mul]
    refine ⟨sum_nonneg fun _ _ => v.av.nonneg _, sum_le_sum fun x hx => ?_⟩
    rw [sq]
    exact mul_le_mul_of_nonneg_left
      (single_le_sum (fun i _ => v.av.nonneg (v.emb σ₀ (T i))) hx) (v.av.nonneg _)

lemma price_val {F : Type} [Field F] {C : Tariff F}
    (P : Price E C) (L : Layout E X) {T} (hT : T ≠ 0) :
    P.val L T = ↑(P.real L T) := by
  unfold Price.real
  cases h : P.val L T
  · exact (hT (P.val_eq_bot.mp h)).elim
  · rfl

lemma pad_le (hp : 0 < τ) {w : Place K} (k : Coeff w) (s : Finset E) :
    width s + (k.tariff hp).c + s.card * (k.tariff hp).c ≤ postage (dist 0) s τ := by
  have hc : (k.tariff hp).c ≤ τ := by
    unfold Tariff.c
    split
    · exact half_le_self hp.le
    · exact hp.le
  unfold postage
  simp_rw [dist_zero_left]
  rw [add_mul, add_comm _ (2 * τ), ← add_assoc]
  exact add_le_add (add_le_add (Width.le_sum s) (by linarith))
    (mul_le_mul_of_nonneg_left hc (by positivity))

variable (H : ExactPrice E K)

lemma price_offer {s : Finset E} (hs : s.Nonempty)
    {L : Layout E X} (hL : L.supp ⊆ s)
    {T : X → K} (hT : T ≠ 0)
    (σ₀ : OAI.NumberTheory.RankCircuits.Arch K) (hp : 0 < τ)
    (hv : v ≠ .cold) (k : Coeff (place v))
    (P : Price E (k.tariff hp)) (hP : Compatible H k hp P)
    (D : Split T) (b : ℝ)
    (h : ∀ i, D.piece i ≠ 0 →
      H.real L (D.piece i) - H.real L T + τ * v.mass (v.emb σ₀ ∘ D.piece i)
        + postage (dist 0) s τ * Real.log (Nat.card D.I) ≤ b) :
    P.real L (k.emb ∘ T) ≤ H.real L T + b := by
  let a := H.real L T + b - postage (dist 0) s τ * Real.log (Nat.card D.I)
  have hp' (i : D.I) : P.val L (k.emb ∘ D.piece i) ≤ ↑a := by
    by_cases hi : D.piece i = 0
    · rw [hi, lift_zero, P.val_eq_bot.mpr rfl]
      exact bot_le
    refine (hP.upper L _).trans ((add_le_add (price_val H.toPrice L hi).le
      (mass_le hp hv k σ₀ hi)).trans ?_)
    rw [← WithBot.coe_add, WithBot.coe_le_coe]
    unfold a
    linarith only [h i hi]
  have sum : k.emb ∘ T = ∑ i, k.emb ∘ D.piece i := by
    ext x
    simp only [Function.comp_apply, Finset.sum_apply]
    rw [← map_sum, ← Finset.sum_apply, D.total]
  rw [← WithBot.coe_le_coe, ← price_val P L (lift_ne _ hT), sum]
  refine ((crude P hs).bound hL _ hp').trans ?_
  rw [← WithBot.coe_add, WithBot.coe_le_coe]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right (pad_le hp k s)
    (split_log_nonneg D))).trans_eq (sub_add_cancel _ _)

open MeasureTheory

lemma lists_of_thermal (k : (w : Place K) → Coeff w)
    (h : ∀ t : ℝ, ∀ ht : 0 < t, Nonempty (Thermal H k ht)) :
    Lists (dist 0) (ice H) := by
  intro X _ s hs L hL T hT hint τ hτ σ₀ u hu cap hc
  let Δ := fun U => H.real L U - H.real L T
  -- Perturb τ to positive preserving offers.
  have hz : Continuous (postage (dist (0:E)) s) := by unfold postage; fun_prop
  have g : ∀ᶠ t in 𝓝[>] τ, ∀ v ∈ u, Offer T Δ t (postage (dist 0) s t) σ₀ v (cap v) :=
    (eventually_all_finset u).mpr fun v hv =>
      (hc v hv).eventually (fun _ _ => tendsto_const_nhds) (hz.continuousWithinAt)
        (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
  obtain ⟨t,offer,ht'⟩ := (g.and (self_mem_nhdsWithin)).exists
  have hp : 0 < t := hτ.trans_lt ht'
  obtain ⟨θ⟩ := h t hp
  let f (w : Place K) :=
    (∫ P, P.real L ((k w).emb ∘ T) ∂(θ.μ w)) - H.real L T
  have est (v : Flavor K) (hv : v ≠ .cold) (D : Split T) (b : ℝ)
      (hb : ∀ i, D.piece i ≠ 0 →
        Δ (D.piece i) + t * v.mass (v.emb σ₀ ∘ D.piece i) +
          postage (dist 0) s t * Real.log (Nat.card D.I) ≤ b) :
      f (place v) ≤ b := by
    apply sub_le_iff_le_add'.mpr
    refine (integral_mono_ae (θ.integrable ..) (integrable_const (H.real L T + b))
      ?_).trans_eq (by simp)
    filter_upwards [support_ae (θ.μ (place v))] with P hP
    exact price_offer H hs hL hT σ₀ hp hv _ P (θ.compatible _ P hP) D b hb
  have ho : ∀ v, v ≠ .cold → v ∉ u → f (place v) ≤ 0 := by
    intro v hv hi
    apply est v hv (.triv T)
    intro i _
    cases v with
    | cold => contradiction
    | arch σ => exact (hi (hu.1 σ)).elim
    | fin w =>
      simpa [Split.triv, Δ] using mul_nonpos_of_nonneg_of_nonpos hp.le
        (Flavor.fin_mass_nonpos w hint)
  apply (transfer f (θ.arithmetic L hT) u hu.2 ho).trans
  refine sum_le_sum fun v hv => ?_
  obtain ⟨D,hD⟩ := offer v hv
  exact est v (ne_of_mem_of_not_mem hv hu.2) D _ fun i hi => (hD i hi).le

public theorem done [TargetAPI] : Seed := by
  intro K _ _ _ E _ _ _
  have h : Ready (Duet E ℂ) K := by
    have dim : 2 ≤ Module.finrank ℝ (Duet E ℂ) := by
      rw [(WithLp.linearEquiv 2 ℝ (E × ℂ)).finrank_eq,
        Module.finrank_prod, Complex.finrank_real_complex]
      omega
    obtain ⟨H,hH⟩ := TargetAPI.bigArithmeticPrices K _ dim
    exact ⟨frost H, lists_of_thermal H big hH⟩
  exact h.pull (.inl Charts.euclidean)

end OAI.NumberTheory.BSD.RADCOM.TPM.Seed
