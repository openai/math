module

public import OAI.NumberTheory.Langlands.BlochKato.TP.HaveEdgeCosts.TowerAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.WaveMore
import OAI.NumberTheory.Langlands.BlochKato.TP.EdgeCalc.Variation
import OAI.NumberTheory.Langlands.BlochKato.TP.EdgeCalc.Echo
import OAI.NumberTheory.Langlands.BlochKato.TP.EdgeCalc.Ribbon
import OAI.NumberTheory.Langlands.BlochKato.TP.EdgeCalc.Ridge
import OAI.NumberTheory.Langlands.BlochKato.TP.EdgeCalc.Tin
import OAI.NumberTheory.Langlands.Profile.ZoomBasic

/-!
# Roof assembly and existence of rates
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.EdgeCalc

open scoped NNReal

open _root_.MeasureTheory TimeGroup ArithmeticIntersections FundamentalCurve
open scoped ENNReal

open Real Filter _root_.Topology

section

-- Tin can supply a guard for any two disjoint profiles in the
-- same complexity budget. This is the most expensive item we need.
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

private lemma stock {p : LieQuotient K} (t : Tin p)
    {a h L : ℝ} (ha : 1 ≤ a) (hh : 0 ≤ h) (hl : 1 ≤ L) :
    ∃ Y : Pin, 0 ≤ Y ∧ (∀ D, Y.Through D) ∧
      Pin.width Y ≤ 2*a^13*t.C*h*L ∧
      ∀ A B, Bound p a h L A → Bound p a h L B → A ⊓ B = 0 → Seal A B Y := by
  have : 0 ≤ a := zero_le_one.trans ha
  have : 0 ≤ L := zero_le_one.trans hl
  let v := 2*a*h
  have hv : 0 ≤ v := by unfold v; positivity
  have hpos := t.arch_nn (a^2)
  refine ⟨v • t.pots (a^2) + (v * L * t.arch (a^2)) • Pin.H,
    add_nonneg (smul_nonneg hv (t.pots_nn _)) (smul_nonneg (by positivity) Pin.H_nonneg),
    fun _ ↦ ((t.through _ _).smul _).add ((Pin.through_base _ _).smul _), ?_, ?_⟩
  · rw [map_add,map_smul,map_smul,Pin.width_H,smul_eq_mul,smul_eq_mul,mul_one]
    calc
      _ ≤ v*L*(Pin.width (t.pots (a^2)) + t.arch (a^2)) := by
        rw [mul_add]
        gcongr
        · exact Pin.width_nonneg (t.pots_nn _)
        · exact le_mul_of_one_le_right hv hl
      _ ≤ v*L*(t.C*(a^2)^6) :=
        mul_le_mul_of_nonneg_left (t.bound (one_le_pow₀ ha)) (by positivity)
      _ = _ := by unfold v; ring
  · intro A B hA hB hd
    refine t.seals (one_le_pow₀ ha) hv hl (.of_shape (one_le_pow₀ ha)
      hA.dual.toEdgeShape hB.dual.toEdgeShape hd ?_)
    intro x z hx hz
    have i : |z.1.toAdd| ≤ |x.1.toAdd| + |(x*z).1.toAdd| := by
      simpa using abs_add_le (-x.1.toAdd) (x.1.toAdd+z.1.toAdd)
    rw [pow_two]
    exact (exp_le_exp.mpr i).trans (by
      rw [exp_add]
      exact mul_le_mul (hA.region _ hx) (hB.region _ hz) (exp_pos _).le (by positivity))

end

private def price (C K : ℝ) := 200000 * (exp 2)^13 * C * K

private lemma le_price {C K : ℝ} (hc : 1 ≤ C) (hk : 2 ≤ K) : C ≤ price C K :=
  (le_mul_of_one_le_left (zero_le_one.trans hc) (one_le_mul_of_one_le_of_one_le
    (show (1:ℝ) ≤ 200000 by norm_num)
    (one_le_pow₀ (one_le_exp (by norm_num : (0:ℝ) ≤ 2))))).trans
    (le_mul_of_one_le_right (by have : 0 ≤ C := zero_le_one.trans hc; positivity) (by linarith))

-- The one large inequality, also covers mass and moment bounds.
private lemma funds {C K A H L r : ℝ} (hc : 1 ≤ C) (hk : 2 ≤ K)
    (ha : 1 ≤ A) (hh : 0 ≤ H) (hl : 1 ≤ L)
    (hr : max 1 (price C K) * A^32 * H * L ≤ r) :
    2*(exp 2 * A)^13*C*(100*(K*A^4*H))*L ≤ r/1000 := by
  have : 0 ≤ H := hh
  have : 0 ≤ A := by linarith
  have : 0 ≤ C := by linarith
  have : 0 ≤ K := by linarith
  have : 0 ≤ L := by linarith
  have : 0 ≤ price C K := by unfold price; positivity
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 1000)]
  calc
    _ = price C K * A^17 * H * L := by unfold price; ring
    _ ≤ max 1 (price C K) * A^32 * H * L := by
      gcongr
      · exact le_max_right ..
      · norm_num
    _ ≤ _ := hr

variable [WaveTheory.{0}] [HavePureJump] [HaveTails]
variable [HaveWave] {B : Base} [B.Valid] (T : Tower B) [T.Valid]
variable [Stabilizers T.K] [HasContact T.K]

private def wallet (t : ∀ p : LieQuotient T.K, Tin p)
    (g : ∀ p : LieQuotient T.K, Ridge p) : Rates T.K where
  energy F := (light T F).toReal
  price p := price (t p).C (g p).K
  pots p := (t p).pots
  potsArch p := (t p).arch

variable (t : ∀ p : LieQuotient T.K, Tin p) (g : ∀ p : LieQuotient T.K, Ridge p)

private lemma roofs {q F r} (hq : (wallet T t g).RatedAt q F r) :
    Nonempty (Roof (wallet T t g) q F r) := by
  have rn := hq.nonneg
  obtain ⟨p,hpq,A,H,L,h,ht⟩ := hq
  have hh : 0 ≤ H := h.elim (·.height_nonneg) (·.height_nonneg)
  have hf : Bound p A (2*A*H) L F := by
    rcases h with h|h
    · exact h.mono le_rfl (le_mul_of_one_le_left hh (by linarith [h.one_le])) le_rfl
    · simpa using h.dual
  have ha := hf.one_le
  have hl := hf.one_le_lip
  let a := exp 2 * A
  let b := (g p).K*A^4*H
  have h180 := funds (t p).one_le (g p).big ha hh hl ht
  change 2*a^13*(t p).C*(100*b)*L ≤ r/1000 at h180
  have hk := (g p).big
  have hAa : A ≤ a := le_mul_of_one_le_left (by linarith) (one_le_exp (by norm_num))
  have ha' := ha.trans hAa
  have hb0 : 2*A*H ≤ b := by
    unfold b
    have : 0 ≤ A := by linarith
    gcongr
    exact le_self_pow₀ ha (by norm_num)
  have hb := hf.height_nonneg.trans hb0
  have : 0 ≤ a := zero_le_one.trans ha'
  have : 0 ≤ (t p).C := zero_le_one.trans (t p).one_le
  have hmoment : a*(2*a*(100*b)) ≤ r/1000 := by
    apply le_trans _ h180
    calc
      _ = 2*a^2*1*(100*b)*1 := by ring
      _ ≤ _ := by gcongr <;> [norm_num; exact (t p).one_le]
  have hmass : 2*a*(100*b) ≤ r/1000 := (le_mul_of_one_le_left (by positivity) ha').trans hmoment
  obtain ⟨N,hN,⟨l⟩,hn⟩ := (g p).cover A H ha hh
  obtain ⟨Y,yn,yt,yw,ys⟩ := stock (t p) ha' (by positivity : 0 ≤ 100*b) hl
  obtain ⟨c,cn,cv⟩ := light_variation T p a (100*b) L
  let S (X : Profile T.K) (n : ℕ) := Bound p a (n*b) L X
  have inc {X : Profile T.K} {m n : ℕ} (x : S X m) (h : m ≤ n) : S X n :=
    x.mono le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast h) hb) le_rfl
  have top {X : Profile T.K} {n : ℕ} (x : S X n) (h : n ≤ 100) : Bound p a (100*b) L X := by
    simpa [S] using inc x h
  refine ⟨{
    N := N
    Safe := S
    Y := Y
    C := c
    le := ?_
    self := by simpa [S] using hf.mono hAa hb0 le_rfl
    roof := by simpa [S,a,b] using hN.mono le_rfl le_rfl hl
    zero := Bound.zero _ ha' (by positivity) hl
    increase := inc
    sup := fun h i ↦ Bound.sup (inc h (le_max_left ..)) (inc i (le_max_right ..))
    inf := fun h i ↦ Bound.inf (inc h (le_max_left ..)) (inc i (le_max_right ..))
    add := fun h i ↦ by simpa [S,add_mul] using Bound.add h i
    sub := fun h i ↦ by simpa [S,add_mul] using Bound.sub h i
    smul := fun h hs ↦ Bound.smul_le_one h hs
    gentleAt := fun h ↦ (Bound.gentleAt h).mono hpq
    mass := fun h hi ↦ (bound_mass (top h hi)).trans hmass
    moment := fun h hi ↦ (bound_moment (top h hi)).trans hmoment
    Y_nonneg := yn
    Y_through := yt
    width := yw.trans (h180.trans (by linarith))
    seals := fun h hi j ji ↦ ys _ _ (top h hi) (top j ji)
    C_nonneg := cn
    variation := fun h hi j ji ↦ cv _ _ (top h hi) (top j ji)
    tiny := ?_ }⟩
  · intro x
    rcases (F.nonneg x).eq_or_lt with hx|hx
    · exact hx.ge.trans (N.nonneg x)
    exact (hf.height x).trans (hn x (hf.region _ hx))
  · intro s hs ε he
    have hv : s*b ≤ r/1000 :=
      (mul_le_of_le_one_left hb hs).trans (((le_mul_of_one_le_left hb
        (by norm_num : (1:ℝ) ≤ 100)).trans (le_mul_of_one_le_left (by positivity)
        (show 1 ≤ 2*a by linarith))).trans hmass)
    obtain ⟨m⟩ := l.shrink s hv
    have hm := m.cheap
    unfold Fleeting at hm
    obtain ⟨n,hn,hc⟩ := (m.overlap.and (hm.eventually
      (gt_mem_nhds (ENNReal.ofReal_pos.mpr he)))).exists
    have hv : (light T (m.U n)).toReal ≤ ε :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hc.le).trans_eq (ENNReal.toReal_ofReal he.le)
    have hu := (m.gentle n).mono hpq
    refine ⟨_,_,hn,⟨hu,m.mass n,m.moment n,hv⟩,
      hu.dual, by simpa using m.moment n, by simpa using m.mass n, ?_⟩
    simpa only [wallet, light_dual] using hv

private lemma valid_wallet : (wallet T t g).Valid where
  energy_nonneg _ := ENNReal.toReal_nonneg
  energy_dual _ := congrArg ENNReal.toReal (light_dual ..)
  energy_smul {F} _ s := by
    simp [wallet,light_smul]
  variation := light_variation T
  mass_le {F r} h := by
    obtain ⟨q,h⟩ := h
    obtain ⟨v⟩ := roofs T t g h
    exact (v.mass v.self (by norm_num)).trans (by linarith [h.nonneg])
  moment_le {F r} h := by
    obtain ⟨q,h⟩ := h
    obtain ⟨v⟩ := roofs T t g h
    exact (v.moment v.self (by norm_num)).trans (by linarith [h.nonneg])
  pots_nonneg q := (t q).pots_nn
  potsArch_nonneg q := (t q).arch_nn
  pots_through q := (t q).through
  pots_off q := (t q).off
  pots_bound q {_} h := ((t q).bound h).trans (mul_le_mul_of_nonneg_right
    (le_max_of_le_right (le_price (t q).one_le (g q).big)) (by positivity))
  pail_seal {q} := (t q).seals
  near_null {q F} hf b ε he := by
    obtain ⟨r,hr⟩ := hf.exists_ratedAt (wallet T t g)
    obtain ⟨v⟩ := roofs T t g hr
    obtain ⟨U,V,hm,⟨hu,_,_,hc⟩,_⟩ := v.tiny (s := 1) le_rfl (ε/2) (by positivity)
    rw [one_smul] at hm
    have hfu : F ≤ U := v.le.trans (hm ▸ inf_le_left)
    let G := U - F
    have hg : GentleAt q G := hu.sub hf
    have hfg : light T (F + G) < ENNReal.ofReal ε := by
      rw [show F + G = U by rw [add_comm]; exact tsub_add_cancel_of_le hfu,
        ← ENNReal.ofReal_toReal (light_finite T hu.gentle)]
      exact (ENNReal.ofReal_le_ofReal hc).trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff he).mpr (by linarith))
    obtain ⟨a,_,_,fa⟩ := id hf
    obtain ⟨d,_,_,gd⟩ := id hg
    have tend : Tendsto (fun n : ℕ ↦ exp (-((n:ℝ)/2)) * G.moment) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0:ℝ)<2))).mul_const G.moment
    obtain ⟨N,hN⟩ := eventually_atTop.1 ((tend.eventually (gt_mem_nhds he)).and
      (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (d - min b (-a)))))
    obtain ⟨n,hn,cost⟩ := echo_exists T F G (light_finite T hf.gentle)
      (light_finite T hg.gentle) hfg N
    obtain ⟨mn,xn⟩ := hN n hn
    have away (z) (hz : 0 < echo T G n z) : z.1.toAdd ≤ min b (-a) := by
      rw [echo,Profile.smul_apply,Profile.right_apply] at hz
      have eq := gd.region _ (pos_of_mul_pos_right hz (by positivity))
      simp at eq
      linarith [le_abs_self (z.1.toAdd + (n:ℝ)), add_one_le_exp |z.1.toAdd + (n:ℝ)|]
    refine ⟨echo T G n,(hg.right _).smul _,?_,
      fun z hz ↦ (away z hz).trans (min_le_left ..),?_,
      ENNReal.toReal_lt_of_lt_ofReal cost⟩
    · ext z
      apply le_antisymm _ ((F ⊓ echo T G n).nonneg z)
      by_contra! hp
      obtain ⟨hz,hp⟩ := lt_min_iff.mp hp
      linarith [(away z hp).trans (min_le_right ..),
        neg_le_abs z.1.toAdd, add_one_le_exp |z.1.toAdd|, fa.region z hz]
    · rw [echo, Profile.moment_smul, Profile.moment_right,
        Real.coe_toNNReal _ (by positivity), ← mul_assoc, ← exp_add]
      change exp ((n:ℝ)/2 + -n) * _ < _
      rwa [show (n:ℝ)/2 + -n = -(n/2) by ring]

private lemma costs_wallet : T.EdgeCosts (wallet T t g) where
  valid := valid_wallet T t g
  roof := roofs T t g
  spectral_energy h := (ENNReal.ofReal_toReal (light_finite T h)).symm
  mode_energy f h he :=
    (light_level T f he).symm.trans (ENNReal.ofReal_toReal (light_finite T h.gentle)).symm

public theorem valid : HaveEdgeCosts where
  costs T _ _ _ _ _ _ := by
    let t (p : LieQuotient T.K) := Classical.choice (tin p)
    let g (p : LieQuotient T.K) := Classical.choice (ridge p)
    exact T.edgeCosts_of_exists ⟨_,costs_wallet T t g⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.EdgeCalc
