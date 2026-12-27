module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Fare
public import Mathlib.Analysis.Complex.Circle
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Amplification.Dilation


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2.Amplification

open Profile Filter
open scoped Topology

variable {F : Level} {P : Set Nat.Primes} {E : Profile → ℝ}
variable {p q r : Profile}

open Common P1
open scoped Matrix.Norms.Frobenius

/-! ### Spectral energy with phases -/

variable {ι : Type*} [Fintype ι]

def wave (F : Level) (f : ι → Profile) (r : Irr F.G) (y : ℝ) (z : ι → Circle) : ℝ :=
  mult r y * ‖∑ i, (z i : ℂ) • (f i).fourier F r y‖ ^ 2

theorem continuous_wave (F : Level) (f : ι → Profile) (r : Irr F.G) (y : ℝ) :
    Continuous (wave F f r y) := by unfold wave; fun_prop

variable {f : ι → Profile}

theorem wave_bound (hf : ∀ i, Good F (f i)) (r : Irr F.G) :
    ∃ u, Summable u ∧ ∀ y z, ‖wave F f r y z‖ ≤ u y := by
  refine ⟨_, (summable_sum (s := Finset.univ)
    (fun i _ ↦ (hf i).bv.fourier_summable F r)).mul_left (Fintype.card ι : ℝ), ?_⟩
  intro y z
  rw [wave, Real.norm_of_nonneg (by positivity), ← Finset.mul_sum,
    mul_left_comm (Fintype.card ι : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (pow_le_pow_left₀ (by positivity) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_smul, Circle.norm_coe, one_mul]
  simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ ↦ 1)
    (fun i ↦ ‖(f i).fourier F r y‖)

theorem energy_train (hf : ∀ i, Good F (f i)) (a : ι → ℝ) (t) :
    (train f a t).energy =
      (∑ r : Irr F.G, ∑' y, wave F f r y (fun i ↦ Circle.exp ((y*a i)*t))) / 2 := by
  rw [(good_train hf a t).level.energy_eq]
  simp [wave,train,fourier_sum,shift, fun i ↦ (hf i).level.fourier_U,
    Circle.coe_exp,mul_comm _ Complex.I,mul_assoc]

def phases (t y : ℝ) : Circle := Circle.exp (y*t)

def returns : Filter ℝ := atTop ⊓ comap phases (𝓝 1)

theorem returns_le : returns ≤ atTop := inf_le_left

instance : returns.NeBot := by
  obtain ⟨z,-,hz⟩ := isCompact_univ (f := map phases atTop) (by simp)
  change MapClusterPt z atTop phases at hz
  apply inf_neBot_iff.mpr
  rintro s hs u ⟨v,hv,hvu⟩
  have hv' : {p | p.1 / p.2 ∈ v} ∈ 𝓝 (z,z) := by
    have hd : ContinuousAt (fun p ↦ p.1 / p.2) (z,z) := by fun_prop
    exact hd.preimage_mem_nhds (by simpa)
  obtain ⟨A,hA,B,hB,h⟩ := mem_nhds_prod_iff.mp hv'
  obtain ⟨r,hr⟩ := (hz.frequently (eventually_mem_set.mpr hB)).exists
  obtain ⟨c,hc⟩ := mem_atTop_sets.mp hs
  obtain ⟨t,ht,htc⟩ := ((hz.frequently (eventually_mem_set.mpr hA)).and_eventually
    (eventually_ge_atTop (c+r))).exists
  refine ⟨t-r,hc _ (le_sub_iff_add_le.mpr htc),hvu ?_⟩
  change phases (t-r) ∈ v
  rw [show phases (t-r) = phases t / phases r by
    funext; simp [phases, mul_sub, Circle.exp_sub]]
  exact @h (phases t, phases r) ⟨ht,hr⟩

theorem energy_returns (hf : ∀ i, Good F (f i)) (a : ι → ℝ) :
    Tendsto (fun t ↦ (train f a t).energy) returns (𝓝 (∑ i, f i).energy) := by
  have ht : Tendsto phases returns (𝓝 1) :=
    map_le_iff_le_comap.mpr inf_le_right
  rw [show ∑ i, f i = train f a 0 by simp [train, zero_shift]]
  simp only [energy_train hf]
  refine (tendsto_finsetSum _ (fun r _ ↦ ?_)).div_const 2
  obtain ⟨u,hu,hw⟩ := wave_bound hf r
  have hc : Continuous (fun z : ℝ → Circle ↦ ∑' y, wave F f r y (fun i ↦ z (y*a i))) :=
    continuous_tsum (fun y ↦ (continuous_wave ..).comp
      (continuous_pi fun _ ↦ continuous_apply _)) hu (fun y _ ↦ hw y _)
  simpa [Function.comp_def, phases] using (hc.tendsto _).comp ht

theorem energy_returns_add (hp : Good F p) (hf : ∀ i, Good F (f i)) (a : ι → ℝ) :
    Tendsto (fun t ↦ (p + train f a t).energy) returns (𝓝 (p + ∑ i, f i).energy) := by
  have hg : ∀ i : Option ι, Good F (i.elim p f)
    | none => hp
    | some i => hf i
  simpa [train,Fintype.sum_option,zero_shift] using energy_returns hg (fun i ↦ i.elim 0 a)

/-! ### Return ticket -/

namespace Bounds

variable (h : Bounds F P E)
include h

theorem copied (hp : Good F p) {κ : Type} [Fintype κ] {g : κ → Profile} {a : κ → ℝ}
    (hg : ∀ i, Good F (g i)) (ha : Function.Injective a) (hne : ∀ i, 0 ≠ a i) :
    -(p + ∑ i, g i).energy ≤ D E p + ∑ i, fare F (long P p) E (g i) := by
  by_contra! hh
  obtain ⟨c,hc,hc'⟩ := exists_between hh
  obtain ⟨t,ht,ht'⟩ := (((energy_returns_add hp hg a).neg).eventually_const_lt hc' |>.and
    ((h.D_add_train hp hg ha (.inr hne) hc).filter_mono returns_le)).exists
  dsimp only [D] at ht'
  linarith [h.nonneg (hp.add (good_train hg a t))]

theorem dual (hp : Good F p) (hq : Good F q) :
    -(p+q).energy ≤ D E p := by
  rw [← add_zero (D E p)]
  refine ge_of_tendsto ((tendsto_const_div_atTop_nhds_zero_nat
    (fare F (long P p) E q)).const_add (D E p)) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  let a : Fin n → ℝ := fun i ↦ i.val + 1
  have ha : StrictMono a := by intro i j hij; unfold a; gcongr; exact hij
  have hne : ∀ i, 0 ≠ a i := by intro i; unfold a; exact ne_of_lt (by positivity)
  have hn' : 0 < (n:ℝ) := by positivity
  have hc : 0 ≤ (n:ℝ)⁻¹ := by positivity
  have := h.copied hp (fun _ ↦ hq.smul hc) ha.injective hne
  rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hn'.ne', one_smul,
    nsmul_eq_mul, h.fare_scale _ hq hc] at this
  exact this.trans_eq (by congr 1; field_simp)

theorem D_nonneg (hp : Good F p) : 0 ≤ D E p := by
  by_contra! hn
  obtain ⟨q,hq,hpq⟩ := cheap_complement hp (half_pos (neg_pos.mpr hn))
  linarith [h.dual hp hq]

theorem D_center {s t u : Set ℝ} (hp : Good F p) (hq : Good F q) (hr : Good F r)
    (hs : On p s) (ht : On q t) (hu : On r u)
    (hst : Disjoint s t) (hsu : Disjoint s u) (htu : Disjoint t u)
    (hf : ∀ d, Relevant d t u → DeckFree d (s ∪ t) ∧ DeckFree d (s ∪ u)) :
    D E p ≤ D E (p+q) + D E (p+r) + err F P {1,2} q r := by
  have hn := h.D_nonneg ((hp.add hq).add hr)
  unfold D at hn
  unfold D err
  rw [energy_add, hp.bv.cross_add_left hq.bv hr.bv] at hn
  rw [energy_add p r]
  linarith [h.mixed hp hq hr hs ht hu hst hsu htu (fun _ _ ↦ hf _)]

end Bounds
end BSD.P2.Amplification


namespace BSD.P2.Amplification

open Profile Filter
open scoped Topology

variable {F : Level} {P : Set Nat.Primes} {E : Profile → ℝ}
variable {p q r : Profile}

open Set

variable {S T : Submodule ℚ ℝ}

theorem band_sub {x y a b t R R' : ℝ} (hx : x ∈ band (a*t) R)
    (hy : y ∈ band (b*t) R') : x-y ∈ band ((a-b)*t) (R+R') := by
  rw [band, _root_.Set.mem_ofPred_eq, sub_mul, sub_sub_sub_comm]
  exact (abs_sub ..).trans (add_le_add hx hy)

theorem band_small (a R : ℝ) {u : Set ℝ} (hu : u ∈ 𝓝 a) :
    ∀ᶠ t in atTop, ∀ x ∈ band (a*t) R, x/t ∈ u := by
  obtain ⟨ε,hε,h⟩ := Metric.mem_nhds_iff.mp hu
  filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop (R/ε)] with t ht ht' x hx
  apply h
  rw [Metric.mem_ball, Real.dist_eq, div_sub' ht.ne', mul_comm t, abs_div, abs_of_pos ht]
  exact (div_lt_iff₀ ht).mpr (hx.trans_lt ((div_lt_iff₀' hε).mp ht'))

theorem no_resonance {a b : ℝ} (ha : a ∉ S) (hb : b ∈ S) (R R' : ℝ)
    (k : ℚ) (hk : 0 < k) :
    ∀ᶠ t in atTop, ∀ x ∈ band (a*t) R, ∀ y ∈ band (b*t) R',
      ∀ d, |x| = k*d → ∀ n : ℤ, y = n*d → y = 0 := by
  have hane : a ≠ 0 := by rintro rfl; exact ha (S.zero_mem)
  let Z : Set ℝ := Int.cast '' {n | n ≠ 0}
  have hZ : IsClosed Z := Int.isClosedEmbedding_coe_real.isClosedMap _ (isClosed_discrete _)
  have ht : k*b/|a| ∉ Z := by
    rintro ⟨n,hn,he⟩
    have hn' : (n:ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 from hn)
    have : |a| ∈ S := by
      rw [← S.smul_mem_iff hn', Rat.smul_def, Rat.cast_intCast,
        (eq_div_iff (abs_ne_zero.mpr hane)).mp he, ← Rat.smul_def]
      exact S.smul_mem k hb
    rcases abs_choice a with h|h
    · exact ha (h ▸ this)
    · exact ha (S.neg_mem_iff.mp (h ▸ this))
  have hc : ContinuousAt (fun z ↦ (k:ℝ)*z.2/|z.1|) (a,b) := by
    fun_prop (disch := exact abs_ne_zero.mpr hane)
  obtain ⟨u,hu,v,hv,h⟩ := mem_nhds_prod_iff.mp (hc.preimage_mem_nhds
    (hZ.isOpen_compl.mem_nhds ht))
  filter_upwards [band_small _ R hu, band_small _ R' hv, eventually_gt_atTop 0]
    with t hx' hy' ht' x hx y hy d hd n hn
  by_contra hy0
  have hd' : d ≠ 0 := by rintro rfl; exact hy0 (by rw [hn, mul_zero])
  have hn' : n ≠ 0 := by rintro rfl; exact hy0 (by rw [hn, Int.cast_zero, zero_mul])
  have hk' : (k:ℝ) ≠ 0 := by positivity
  refine @h (x/t,y/t) ⟨hx' x hx, hy' y hy⟩ ⟨n,hn',?_⟩
  dsimp only
  rw [hn,abs_div,abs_of_pos ht',hd]
  field_simp

variable {ι κ : Type*}

def lanes (a : ι → ℝ) (R t : ℝ) := ⋃ i, band (a i*t) R

theorem insert_band (a : ι → ℝ) (R t : ℝ) :
    band 0 R ∪ lanes a R t = lanes (fun i : Option ι ↦ i.elim 0 a) R t := by
  ext
  simp [lanes,Option.exists]

variable {a : ι → ℝ} {b : κ → ℝ}

theorem deck [Finite ι] [Finite κ] (ha : ∀ i, a i ∈ S) (hb : ∀ j, b j ∉ S) (R : ℝ) :
    ∀ᶠ t in atTop, ∀ d, Relevant d (lanes a R t) (lanes b R t) →
      DeckFree d (band 0 R ∪ lanes a R t) := by
  let v : Option ι → ℝ := fun i ↦ i.elim 0 a
  have hv : ∀ i, v i ∈ S
    | none => S.zero_mem
    | some i => ha i
  have hab i j : a i - b j ∉ S := fun h ↦ hb j (by simpa using S.sub_mem (ha i) h)
  have h (k : ℚ) (hk : 0 < k) :=
    eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦
      eventually_all.mpr fun p ↦ eventually_all.mpr fun q ↦
        no_resonance (hab i j) (S.sub_mem (hv p) (hv q)) (R+R) (R+R) k hk
  filter_upwards [h 1 zero_lt_one, h 2 (by norm_num)] with t h₁ h₂ d hd
  rw [insert_band]
  obtain ⟨x,hx,y,hy,he⟩ := hd
  intro z hz w hw n hn
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp hy
  obtain ⟨p,hp⟩ := mem_iUnion.mp hz
  obtain ⟨q,hq⟩ := mem_iUnion.mp hw
  rw [← sub_eq_zero]
  rcases he with h|h
  · exact h₁ i j p q _ (band_sub hi hj) _ (band_sub hp hq) d (by simpa) n hn
  · exact h₂ i j p q _ (band_sub hi hj) _ (band_sub hp hq) d (by simpa) n hn

theorem relevant_swap {s t d} (h : Relevant d s t) : Relevant d t s := by
  obtain ⟨x,hx,y,hy,h⟩ := h
  exact ⟨y,hy,x,hx,by rwa [abs_sub_comm]⟩

theorem lanes_apart [Finite ι] [Finite κ] (hab : ∀ i j, a i ≠ b j) (R : ℝ) :
    ∀ᶠ t in atTop, Disjoint (lanes a R t) (lanes b R t) := by
  simp only [lanes, disjoint_iUnion_left, disjoint_iUnion_right, eventually_all]
  exact fun j i ↦ bands_apart _ _ (hab i j)

theorem lanes_away [Finite ι] (ha : ∀ i, a i ≠ 0) (R : ℝ) :
    ∀ᶠ t in atTop, Disjoint (band 0 R) (lanes a R t) := by
  simp only [lanes, disjoint_iUnion_right, eventually_all]
  intro i
  simpa using bands_apart R R (Ne.symm (ha i))

variable [Fintype ι] [Fintype κ] {f : ι → Profile} {g : κ → Profile}

/-- Isolate a common central summand by the mixed saving, sending the scale
to infinity through values witnessing a given energy bound. -/
theorem Bounds.isolate (h : Bounds F P E)
    (hp : Good F p) (hf : ∀ i, Good F (f i)) (hg : ∀ j, Good F (g j))
    (hst : Disjoint S T)
    (ha : ∀ i, a i ∈ S ∧ a i ≠ 0) (hb : ∀ j, b j ∈ T ∧ b j ≠ 0)
    {C : ℝ} (hC : ∃ᶠ t in atTop, E (p + train f a t) + E (p + train g b t) ≤ C) :
    D E p ≤ C := by
  obtain ⟨X,hX⟩ := hp.compact
  obtain ⟨Y,hY⟩ := common_radius hf
  obtain ⟨Z,hZ⟩ := common_radius hg
  let R := max X (max Y Z)
  have hs : On p (band 0 R) := on_band (RadialSupp.mono hX (le_max_left ..))
  have hu (t) : On (train f a t) (lanes a R t) := on_train
    (fun i ↦ RadialSupp.mono (hY i) ((le_max_left ..).trans (le_max_right ..))) _ _
  have hv (t) : On (train g b t) (lanes b R t) := on_train
    (fun j ↦ RadialSupp.mono (hZ j) ((le_max_right ..).trans (le_max_right ..))) _ _
  have ha' i : a i ∉ T := fun hi ↦ (ha i).2
    (Submodule.disjoint_def.mp hst _ (ha i).1 hi)
  have hb' j : b j ∉ S := fun hj ↦ (hb j).2
    (Submodule.disjoint_def.mp hst _ hj (hb j).1)
  have hab i j : a i ≠ b j := fun he ↦ hb' j (he ▸ (ha i).1)
  have hm : ∀ᶠ t in atTop,
      D E p ≤ E (p + train f a t) + E (p + train g b t) +
        err F P {1,2} (train f a t) (train g b t) := by
    filter_upwards [deck (fun i ↦ (ha i).1) hb' R, deck (fun j ↦ (hb j).1) ha' R,
      lanes_apart hab R, lanes_away (fun i ↦ (ha i).2) R, lanes_away (fun j ↦ (hb j).2) R]
      with t hA hB huv hsu hsv
    have hc := h.D_center hp (good_train hf _ t) (good_train hg _ t) hs (hu t) (hv t)
      hsu hsv huv (fun d hd ↦ ⟨hA d hd, hB d (relevant_swap hd)⟩)
    have hD (q) : D E q ≤ E q := sub_le_self _ q.energy_nonneg
    exact hc.trans (by gcongr <;> exact hD _)
  rw [← add_zero C]
  apply ge_of_tendsto_of_frequently ((tendsto_err_train_cross h.cofinite
    Subset.rfl hf hg hab).const_add C)
  exact (hC.and_eventually hm).mono fun _ ht ↦ ht.2.trans (by gcongr; exact ht.1)

end BSD.P2.Amplification

end OAI.NumberTheory.BirchSwinnertonDyer
