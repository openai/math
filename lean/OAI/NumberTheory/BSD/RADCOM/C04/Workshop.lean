module
public import OAI.NumberTheory.HeckeWeil.AR.CutLaw
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Factory
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Seed
public import OAI.NumberTheory.BSD.RADCOM.C02.Enhanced
public import OAI.NumberTheory.BSD.RADCOM.C02.Witt.BoxAPI
public import OAI.NumberTheory.BSD.RADCOM.C02.Witt.DigitAPI
import OAI.NumberTheory.BSD.RADCOM.C04.Workshop.Seed
import OAI.NumberTheory.BSD.RADCOM.C04.First.FieldOK
import OAI.NumberTheory.RankCircuits.Place.Basic

/-!
# Factory: field transfer, fiber price and conclusion
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.First.Workshop

open OAI.NumberTheory.BSD.RADCOM Tape First OAI.NumberTheory.HeckeWeil AR Ent OAI.NumberTheory.RankCircuits NumberField Filter Function Module
open OAI.NumberTheory.BSD.RADCOM.Witt hiding len
open scoped Classical
variable {M : WeightPlan}

abbrev amplify (d : Dim M) (r : ℕ) : Dim M where
  idx i := Fin r × d.idx i
  bd := by
    obtain ⟨c,h⟩ := d.bd
    refine ⟨r*c, ?_⟩
    filter_upwards [h] with i hi
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, mul_div_assoc]
    gcongr

lemma amplify_ratio (d : Dim M) (r : ℕ) :
    (amplify d r).ratio = r * d.ratio :=
  tendsto_nhds_unique (amplify d r).tendsto_ratio (by
    simpa [amplify, mul_div_assoc] using d.tendsto_ratio.const_mul (r:ℝ))

section
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

lemma basis_int [Algebra L K] :
    ∃ b : Fin (finrank L K) → 𝓞 K,
      LinearIndependent L (fun i => (b i : K)) := by
  let b := finBasis L K
  choose n hn hint using fun i => integral_multiple (b i)
  let u (i) : Lˣ := Units.mk0 (n i : L) (by exact_mod_cast hn i)
  have hl : LinearIndependent L (fun i => (n i : K) * b i) := by
    convert b.linearIndependent.units_smul u using 1
    funext i
    change _ = (n i : L) • b i
    rw [Algebra.smul_def, map_intCast]
  exact ⟨fun i => ⟨_,hint i⟩, hl⟩

section BasisMix
variable [Algebra L K] (d : Dim M) {r : ℕ}
variable (b : Fin r → 𝓞 K)

local notation "f" => RingOfIntegers.mapRingHom (algebraMap L K)

def mix : Op L (amplify d r) K d := fun _ =>
  { toFun := fun x j => ∑ k, f (x (k,j)) * b k
    map_zero' := by ext; simp
    map_add' := by intros; ext; simp [add_mul, Finset.sum_add_distrib] }

omit [NumberField K] [NumberField L] in
lemma mix_coe (i) (x : Vec L (amplify d r) i) (j) :
    (mix d b i x j : K) = ∑ k, (x (k,j) : L) • (b k : K) := by
  change algebraMap (𝓞 K) K (∑ k, f (x (k,j)) * b k) = _
  simp only [map_sum, map_mul, Algebra.smul_def]
  rfl

omit [NumberField K] [NumberField L] in
lemma mix_smul (i) (a : 𝓞 L) (x : Vec L (amplify d r) i) :
    mix d b i (a • x) = f a • mix d b i x := by
  funext j
  change ∑ k, f (a * x (k,j)) * b k = f a * ∑ k, f (x (k,j)) * b k
  simp only [map_mul, mul_assoc, Finset.mul_sum]

omit [NumberField K] [NumberField L] in
lemma mix_injective (hb : LinearIndependent L (fun i => (b i : K))) (i) :
    Injective (mix (L := L) d b i) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  funext ⟨k,j⟩
  apply Subtype.ext
  exact Fintype.linearIndependent_iff.mp hb (fun k => (x (k,j) : L))
    (by rw [← mix_coe, hx]; rfl) k

lemma mix_bound : (mix (L := L) d b).Bound 0 := by
  let c (σ : Arch K) := ∑ k, ‖σ (b k)‖
  let t := ∑ σ, c σ
  have hc σ : 0 ≤ c σ := by unfold c; positivity
  refine Op.Bound.of_growth (Growth.const t) (.of_forall fun i x => ?_)
  apply (mag_le (mul_nonneg (Finset.sum_nonneg fun σ _ => hc σ) (mag_nonneg x))).mpr
  intro j σ
  have h : c σ ≤ t := Finset.single_le_sum (fun i _ => hc i) (Finset.mem_univ σ)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (mag_nonneg _))
  unfold c; rw [mix_coe, map_sum, Finset.sum_mul]
  apply (norm_sum_le ..).trans
  apply Finset.sum_le_sum
  intro k _
  rw [Algebra.smul_def, map_mul, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (norm_arch_le_mag x (k,j)
    (σ.comp (algebraMap L K))) (norm_nonneg _)

end BasisMix

lemma exists_mix [Algebra L K] {r : ℕ}
    (hr : finrank ℚ K = finrank ℚ L * r) (d : Dim M) :
    ∃ A : Op L (amplify d r) K d, A.Bound 0 ∧ (∀ i, Injective (A i)) ∧
      ∀ i (a : 𝓞 L) x,
        A i (a • x) = RingOfIntegers.mapRingHom (algebraMap L K) a • A i x := by
  have he : r = finrank L K :=
    Nat.eq_of_mul_eq_mul_left Module.finrank_pos (hr.symm.trans (finrank_mul_finrank ℚ L K).symm)
  subst r
  obtain ⟨b,hb⟩ := basis_int (L := L) (K := K)
  exact ⟨mix d b, mix_bound d b, mix_injective d b hb, mix_smul d b⟩
end

namespace Env
variable {F K L : NF}

variable [IntegralAPI] [RecognitionAPI.{1}] [Enhanced] [BoxAPI]
variable {S : Sys M.scale (Tape.weight F)} [S.FullEA] {C : ℝ} (E : Env S C K)

lemma cost_slot (hc : 0 < C) (d w B g) (hw : 0 ≤ w)
    (h : len (E.T.slot d w B g) = d.ratio * B.mass) :
    (E.T.arith d w).eht (E.T.slot d w B g) ≤ ENNReal.ofReal
      (d.ratio * B.mass * B.avgNu * (w + C * B.h * (fieldLog K + Real.log (2/B.ell)))) := by
  have hs := E.t.ht_cut (E.req d B g) (standard w) h
  rw [ws_pos hw] at hs
  have hb : B.vol = B.mass * B.avgNu := by
    unfold Box.vol Box.mass Band.avgNu; field_simp [B.ell_pos.ne']
  have hp : rdLog K ≤ fieldLog K :=
    le_add_of_nonneg_right (Real.log_nonneg (Nat.one_le_cast.mpr Module.finrank_pos))
  have hd := d.ratio_nonneg
  have hh : (E.T.arith d w).ht (E.T.slot d w B g) ≤ _ := hs
  have hz := (Arith.ht_nonneg ..).trans hh
  refine ((Arith.eht_le_ofReal _ _ (WithTop.coe_le_coe.mp hz)).mpr hh).trans
    (ENNReal.ofReal_le_ofReal ?_)
  change d.ratio * B.vol * (w + C * B.h * (rdLog K + Real.log (2/B.ell))) ≤ _
  rw [hb, ← mul_assoc d.ratio]
  gcongr

variable [IsGalois ℚ L] (hL : NF.imag ≤ L) (h : L ≤ K)

abbrev sub : Env S C L :=
  ⟨E.t, NF.fieldOK hL, h.trans E.le⟩

omit [Enhanced] [BoxAPI] [S.FullEA] in
lemma color_sub (v σ) :
    (E.sub hL h).color v (NF.restrictGal h σ) =
      (E.color v σ).comp (NF.incl h).toRingHom := by
  ext x
  change v.2 (NF.incl E.le (NF.incl h (NF.restrictGal h σ x))) = _
  rw [NF.incl_restrictGal]
  rfl

variable {d e : Dim M} {A : Op L e K d}

lemma loc_slot {w} (ha : A.Bound 0)
    (hl : ∀ i (a : 𝓞 L) x, A i (a • x) = RingOfIntegers.mapRingHom (NF.incl h).toRingHom a • A i x)
    (B σ v) {t} (ht : 0 ≤ t) :
    ((arr S A (standard w) (standard w)).loc v t).map (E.T.beta d w B σ v t) ≤
      (E.sub hL h).T.beta e w B (NF.restrictGal h σ) v t := by
  let := E.ok.gal
  obtain ⟨b,hb⟩ : ∃ b, Precise v.1 b B t := exists_gt _
  rw [← Win.val_le_val, E.arr_beta ha (by rw [add_zero]) _ _ ht hb,
    (E.sub hL h).beta_precise _ _ _ _ ht hb]
  apply E.monotone_project
  rw [node, E.color_sub]
  exact BoxAPI.pull_box_field (NF.incl h).toRingHom (E.color v σ) A hl _ _ _

variable [AngleAPI.{1,0}] [DigitAPI]

lemma map_slot (ha : A.Bound 0)
    (hl : ∀ i (a : 𝓞 L) x, A i (a • x) = RingOfIntegers.mapRingHom (NF.incl h).toRingHom a • A i x)
    (w) (B : Box) (σ) :
    (arr S A (standard w) (standard w)).map (E.T.slot d w B σ) ≤
      (E.sub hL h).T.slot e w B (NF.restrictGal h σ) := by
  obtain ⟨v,-⟩ := Tape.nonempty_over F ⟨2,Nat.prime_two⟩
  let u := max w (B.h * lg v.1)
  have hu : B.h * lg v.1 ≤ u := le_max_right ..
  have hw : w ≤ u := le_max_left ..
  have h' : (arr S A (standard u) (standard u)).map (E.T.slot d u B σ) ≤
      (E.sub hL h).T.slot e u B (NF.restrictGal h σ) := by
    apply Arrow.map_le_test _ v (Tape.weight_pos ..) (E.finite_slot' _ _ _ _)
      ((E.sub hL h).finite_slot' _ _ _ _)
    intro t ht
    refine le_trans (Pull.map_mono _ (E.red_slot d v hu _ _).le)
      (le_trans ?_ ((E.sub hL h).red_slot e v hu _ _).ge)
    exact E.loc_slot hL h ha hl B σ v ht.le
  have hs : (standard w).width ≤ (standard u).width := by rw [ws, ws]; gcongr
  have := ((E.sub hL h).T.drop e u w).map_mono h'
  rw [(E.sub hL h).drop_slot e hw, (E.sub hL h).drop,
    arr_comp S Op.id_bound ((add_zero _).trans_le hs)] at this
  rw [← E.drop_slot d hw, E.drop, arr_comp S ha (by rw [add_zero])]
  exact this

def join (g : Gal(L/ℚ)) (d : Dim M) (w : ℝ) (B : Box) :=
  ⨆ σ, ⨆ (_ : NF.restrictGal h σ = g), E.T.slot d w B σ

omit [AngleAPI.{1,0}] [DigitAPI] in
lemma len_join [E.T.Slots] (g : Gal(L/ℚ)) (d : Dim M)
    {w} {B : Box} (hw : B.mass ≤ w) :
    len (E.join h g d w B) =
      (Nat.card {σ // NF.restrictGal h σ = g} : ℝ) * (d.ratio * B.mass) := by
  let := E.ok.gal
  let I := {σ // NF.restrictGal h σ = g}
  have hn : Nat.card I ≤ finrank ℚ K := by
    rw [NF.card_restrictGal h g]
    exact Nat.le_mul_of_pos_left _ Module.finrank_pos
  have hm : (Nat.card I : ℝ) * B.mass ≤ absDeg K * w :=
    mul_le_mul (Nat.cast_le.mpr hn) hw B.mass_nonneg (Nat.cast_nonneg _)
  cases nonempty_fintype I
  have he : E.join h g d w B = ⨆ i : I, E.T.slot d w B i.1 := by rw [iSup_subtype]; rfl
  rw [he, Slots.len_slots (T := E.T) d (B.mass_nonneg.trans hw) (fun _ => B) (fun i : I => i.1)
    (fun _ _ hne hg => (hne (Subtype.ext hg)).elim),
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
    min_eq_right hm, mul_left_comm]

variable [CutAPI.{1}]

lemma price_join [E.T.Slots] (g : Gal(L/ℚ)) (d : Dim M) {w} {B : Box}
    (hw : B.mass ≤ w) (hc : 0 < C) (him : NF.imag ≤ L) :
    (E.T.arith d w).eht (E.join h g d w B) ≤ ENNReal.ofReal
      (len (E.join h g d w B) * B.avgNu * (w + C * B.h * (fieldLog L + Real.log (2/B.ell)))) := by
  let := E.ok.gal
  let := NF.incAlgebra h
  let r := Nat.card {σ // NF.restrictGal h σ = g}
  let e := amplify d r
  have hr : finrank ℚ K = finrank ℚ L * r := NF.card_restrictGal h g
  obtain ⟨A, ha, hi, hl⟩ := exists_mix hr d
  let F' := E.sub him h
  let y := F'.T.slot e w B g
  let x := E.join h g d w B
  let a : Arrow (E.T.arith d w) (F'.T.arith e w) :=
    arr S A (standard w) (standard w)
  have hm : a.Mono := by
    apply mono_arr S ha (.of_forall hi)
    unfold absDeg
    rw [amplify_ratio, hr, Nat.cast_mul]
    ring
  have hx : len x = e.ratio * B.mass := by
    unfold x e
    rw [E.len_join h g d hw, amplify_ratio, mul_assoc]
  have hy : len y ≤ e.ratio * B.mass := F'.len_slot_le ..
  have hxy : a.map x ≤ y := by
    unfold x join
    rw [Pull.map_iSup]
    refine iSup_le fun σ => ?_
    rw [Pull.map_iSup]
    refine iSup_le fun he => ?_
    unfold y
    rw [← he]
    exact E.map_slot him h ha hl w B σ
  have hlxy : len (a.map x) = e.ratio * B.mass := (hm.len_map x).trans hx
  have he : a.map x = y := eq_of_len hxy (hy.trans_eq hlxy.symm)
  rw [hx, ← a.cost_map hm (Arith.eht_top _) (Arith.eht_bot _) x, he]
  exact F'.cost_slot hc e w B g (B.mass_nonneg.trans hw) (show len y = _ by rw [← he, hlxy])

lemma fiber_price [E.T.Slots] (hc : 0 < C) : E.T.FiberPrice C :=
  fun him h' g d _ _ hw => E.price_join h' g d hw hc him

end Env

public theorem factory [IntegralAPI] [RecognitionAPI.{1}] [Enhanced]
    [BoxAPI] [DigitAPI] [CutAPI.{1}] [AngleAPI.{1,0}] [SeedThm] : Factory where
  get {F M C S} hc _ hs t {K} ok h := by
    let E : Env S C K := ⟨t, ok, h⟩
    have := E.seed hc
    have := SeedThm.valid E.T
    exact ⟨E.kit, this, SeedThm.price E.T hc (E.fiber_price hc)⟩

end OAI.NumberTheory.BSD.RADCOM.First.Workshop
