module
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Stages
public import OAI.NumberTheory.BSD.RADCOM.C04.First.EngineThm
public import OAI.NumberTheory.BSD.RADCOM.ST.LogChebot
import OAI.NumberTheory.BSD.RADCOM.C04.First.Charge
import OAI.NumberTheory.BSD.RADCOM.ST.SectorChebot
import OAI.NumberTheory.RankCircuits.Place.API

/-!
# Maximal rank of first packets

Apply Engine, paying for crossings via charges.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.First

open Filter Topology Tape OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.RankCircuits C04.Engine
open scoped Classical

variable (T : First)

def enginePlaces : Places T.Place T.Color where
  P v := logPrime v.1
  price v := if Unram T.K v.1 then pWeight v.1 * tapeWeight T.big v else 0
  step v a := T.frob v * a

lemma windows [LogChebot] : Windows T.enginePlaces := by
  intro a b l u r h hr
  rw [T.card_color, ← mul_one_div] at hr
  have hden := LogChebot.expect_emb_comp (NF.incl T.le).toRingHom (b * a⁻¹)
  filter_upwards [(hden.tendsto_Icc h.le).eventually (le_mem_nhds hr),
    eventually_logWindow (s := Set.Icc l u) ⟨l, fun _ hx => hx.1⟩ (cofinite_unram T.K)]
    with x hx hu
  let s : Finset T.Place := (logWindow x (Set.Icc l u)).sigma fun p =>
    Finset.univ.filter fun v : FinEmb T.big p => T.frob ⟨p,v⟩ = b * a⁻¹
  refine ⟨s, ?_, hx.trans_eq ?_⟩
  · rintro ⟨p,v⟩ hv
    obtain ⟨hp,hv'⟩ := Finset.mem_sigma.mp hv
    have hlo : logPrime p - x ∈ Set.Icc l u :=
      (mem_logWindow ⟨u,fun _ hy => hy.2⟩).mp hp
    change T.frob ⟨p,v⟩ * a = b ∧ logPrime p ∈ _
    rw [(Finset.mem_filter.mp hv').2, inv_mul_cancel_right]
    exact ⟨rfl, by linarith [hlo.1], by linarith [hlo.2]⟩
  · unfold s
    rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.expect_eq_sum_div_card, Finset.card_univ, NumberField.Embeddings.card,
      div_eq_mul_inv, Finset.sum_mul, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v _
    rw [ite_mul, zero_mul]
    simp only [enginePlaces, hu p hp, ite_true]
    rfl

variable [AngleAPI.{1,0}] [T.Seed] (d : Dim T.M) {w : ℝ}
variable {ι : Type} [Fintype ι]

omit [AngleAPI.{1,0}] in
lemma total_eq (hw : 0 ≤ w) :
    total (T.L d w) = d.ratio * (Fintype.card T.Color * w) := by
  rw [T.total_L_of_nonneg d hw, T.card_color, factor, mul_assoc]

lemma periods (hw : 0 ≤ w) (r : ℝ) :
    ∃ P ≥ r, Period d.ratio w len (T.slot d w) P := by
  obtain ⟨p,hp,hpr⟩ := ((cofinite_unram T.K).and
    (tendsto_logPrime.eventually (eventually_ge_atTop r))).exists
  obtain ⟨e⟩ := (inferInstance : Nonempty (FinEmb T.big p))
  let v : T.Place := ⟨p,e⟩
  refine ⟨_, hpr, ?_⟩
  intro x j _ f hf
  have hP := logPrime_pos p
  have hX : Box.Period p (w / logPrime p) (fun i => (f i).box (w / logPrime p)) :=
    ⟨⟨x,hf⟩, fun i => (f i).h_box_of_nonneg (div_nonneg hw hP.le)⟩
  rw [Finset.sup_univ_eq_iSup, iSup_prod,
    T.slot_period_top d v hp hX (div_mul_cancel₀ w hP.ne'), len_top, T.total_eq d hw]

lemma cross_match (hw : 0 ≤ w) (v : T.Place) (hv : Unram T.K v.1)
    {A B : Box} {a b : T.Color} (hm : Match T.enginePlaces v A a B b)
    {t} (ht : t < A.nuLo * ((B.h - A.h) * pWeight v.1)) :
    T.beta d w A a v t ≤ (T.arith d w).red v t (T.slot d w B b) := by
  have hb : A.band.translate ((-(1:ℤ):ℝ) * lg v.1) ≤ B.band := by simpa using! hm.1
  have hc : T.frob v ^ (1:ℤ) * a = b := by rw [zpow_one]; exact hm.2.2
  rw [← hc]
  refine le_trans (T.beta_cross d v hv hw 1 hb hm.2.1 a ?_) (T.beta_le d hw B _ v hv t)
  rw [zpow_one, min_eq_right (div_le_self A.nuLo_pos.le
    (by exact_mod_cast v.1.prop.one_lt.le))]
  exact ht.trans_eq (by unfold pWeight; change _ = _ * logPrime _ * _; ring)

omit [Fintype ι] in
lemma cross_bound (hw : 0 ≤ w) (B : ι → Box) (b : ι → T.Color) (A : Box) (a : T.Color)
    (hl : len (T.slot d w A a) = d.ratio * A.mass)
    {C : ℝ} (hc : T.Charged C)
    (X : T.L d w) (hx : ∀ i, T.slot d w (B i) (b i) ≤ X)
    {K : ℝ} (hk : (T.arith d w).ht X ≤ ↑K)
    {r : ℝ} (hr : ↑r ≤ (T.arith d w).ht (T.slot d w A a ⊓ X))
    (s : Finset T.Place) (H : T.Place → ℝ)
    (hm : ∀ v ∈ s, ∃ i, Match T.enginePlaces v A a (B i) (b i) ∧ H v = (B i).h) :
    r + gap (T.slot d w A a) X * A.nuLo * ∑ v ∈ s, (H v - A.h) * T.enginePlaces.price v ≤
      d.ratio * A.vol * (w + C * A.h * (rdLog T.K + Real.log (2 / A.ell))) + K := by
  let u := s.filter (fun v => Unram T.K v.1)
  let t := fun v : T.Place => A.nuLo * ((H v - A.h) * pWeight v.1)
  have tp : ∀ v ∈ s, 0 < t v := by
    intro v hv
    obtain ⟨_, m, e⟩ := hm v hv
    exact mul_pos A.nuLo_pos (mul_pos (sub_pos.mpr (e.symm ▸ m.2.1)) (pWeight_pos _))
  have ht : A.nuLo * ∑ v ∈ s, (H v - A.h) * T.enginePlaces.price v =
      ∑ v ∈ u, t v * tapeWeight T.big v := by
    unfold u
    rw [Finset.mul_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v _
    simp only [enginePlaces, t]
    split <;> ring
  let f (q : ℝ) := r + gap (T.slot d w A a) X * ∑ v ∈ u, q * t v * tapeWeight T.big v
  rw [mul_assoc, ht]
  have ef : f 1 = r + gap (T.slot d w A a) X * ∑ v ∈ u, t v * tapeWeight T.big v := by
    simp [f]
  rw [← ef]
  have hf : Tendsto f (𝓝[<] 1) (𝓝 (f 1)) :=
    (show Continuous f by unfold f; fun_prop).continuousWithinAt
  apply le_of_tendsto hf
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with q hq
  have ht0 : ∀ v ∈ u, 0 ≤ q * t v := fun v hv =>
    mul_nonneg hq.1.le (tp v (Finset.mem_filter.mp hv).1).le
  have hu : ∀ v ∈ u, Unram T.K v.1 := fun _ hv => (Finset.mem_filter.mp hv).2
  refine Charge.cross ht0 (T.charged_charge d hc hw A a hl hu ht0) hk ?_ hr
  intro v hv
  have vs := (Finset.mem_filter.mp hv).1
  obtain ⟨i, m, e⟩ := hm v vs
  refine (T.cross_match d hw v (hu v hv) m ?_).trans (Arith.red_mono _ _ _ (hx i))
  rw [← e]
  exact mul_lt_of_lt_one_left (tp v vs) hq.2

omit [AngleAPI.{1,0}] in
lemma numerical (hw : 0 ≤ w) (A : Box) {C ρ P D I : ℝ}
    (hc : 0 ≤ C) (hρ : 0 ≤ ρ) (hp : 0 ≤ P) (hd : 0 ≤ D) (hi : I ≤ ρ * A.mass) :
    ρ * A.vol * (w + C * A.h * (D + Real.log (2 / A.ell))) -
        (w - 2 * A.h * P) * A.nuLo * I ≤
      A.nuLo * (w * (ρ * A.mass - I) +
        (ρ * (2*w + 2*C*(D+1) + 2*P)) * A.mass * (A.ell + A.h * Real.log (2 / A.ell))) := by
  let L := Real.log (2 / A.ell)
  let E := A.ell + A.h * L
  have h1 : 1 ≤ L := A.one_lt_log.le
  have hL : 0 ≤ L := zero_le_one.trans h1
  have hvw : A.vol ≤ A.nuLo * (1 + 2 * E) * A.mass := by
    have he : A.ell ≤ E := le_add_of_nonneg_right (by positivity)
    apply A.vol_le.trans
    gcongr
    apply A.nuHi_lt.le.trans
    gcongr
  have hhl : A.h * L ≤ E := le_add_of_nonneg_left A.ell_pos.le
  have he : A.h ≤ E := (le_mul_of_one_le_right A.h_nonneg h1).trans hhl
  have h₂ : A.vol * A.h * (D + L) ≤ (2 * A.nuLo * A.mass) * (D+1) * E := by
    rw [mul_assoc, mul_assoc (_ * A.mass)]
    apply mul_le_mul A.vol_le_two_mul _ (by positivity) (by positivity)
    linear_combination D * he + hhl
  have h₃ : A.h * I ≤ E * (ρ * A.mass) :=
    (mul_le_mul_of_nonneg_left hi A.h_nonneg).trans (mul_le_mul_of_nonneg_right he (by positivity))
  unfold E L at *
  linear_combination ρ * w * hvw + ρ * C * h₂ + 2 * A.nuLo * P * h₃

lemma pays (hw : 0 < w) (B : ι → Box) (b : ι → T.Color) :
    Pays T.enginePlaces w len (T.slot d w) B b := by
  obtain ⟨p,hp⟩ := (cofinite_unram T.K).exists
  have hp0 := lg_pos p
  obtain ⟨C,hc,hc'⟩ := Seed.charged (T := T)
  obtain ⟨K,hk⟩ := WithTop.ne_top_iff_exists.mp (T.ht_sup_slot_ne_top d hw.le Finset.univ B b)
  refine ⟨w/(2 * lg p), by positivity,
    d.ratio * (2*w + 2*C*(rdLog T.K+1) + 2*lg p), K, ?_⟩
  intro A a h s H hm X
  dsimp only
  have hw' : 2 * A.h * lg p ≤ w := by
    linarith [(lt_div_iff₀ (by positivity : 0 < 2 * lg p)).mp h]
  have hl := T.len_slot_active d p hp (by linarith : A.h * lg p ≤ w) a
  have hr := T.ht_lower_active d p hp hw' a (x := T.slot d w A a ⊓ X) inf_le_left
  have hx : ∀ i, T.slot d w (B i) (b i) ≤ X := fun i =>
    Finset.le_sup (f := fun j => T.slot d w (B j) (b j)) (Finset.mem_univ i)
  have hb := T.cross_bound d hw.le B b A a hl hc' X hx hk.ge hr s H hm
  have hi : len (T.slot d w A a ⊓ X) ≤ d.ratio * A.mass := (len_mono inf_le_left).trans_eq hl
  have hn := numerical hw.le A hc.le d.ratio_nonneg hp0.le (rdLog_nonneg T.K) hi
  rw [← hl, ← gap_eq] at hn
  rw [← gap_eq_sup]
  exact (le_sub_iff_add_le'.mpr hb).trans
    (by rw [add_comm _ K, add_sub_assoc]; exact add_le_add le_rfl hn)

lemma paid (hw : 0 < w) : C04.Engine.Paid T.enginePlaces d.ratio w len (T.slot d w) where
  rho_nonneg := d.ratio_nonneg
  width_pos := hw
  bot := len_bot
  mono := len_mono
  diminishing x y z h := by
    rw [← gap_eq_sup, ← gap_eq_sup]
    exact gap_anti_right z h
  bound x := (len_mono le_top).trans_eq (len_top.trans (T.total_eq d hw.le))
  packet_le := Seed.len_slot_le d hw.le
  periods := T.periods d hw.le
  pays := T.pays d hw

variable [EngineThm.{1,0}] [LogChebot]

lemma max_rank (hw : 0 ≤ w)
    (B : ι → Box) (g : ι → T.Color)
    (h : Pairwise (fun i j => g i = g j → (B i).band.Disj (B j).band)) :
    len (⨆ i, T.slot d w (B i) (g i)) =
      d.ratio * min (OAI.NumberTheory.HeckeWeil.absDeg T.K * w) (∑ i, (B i).mass) := by
  rcases hw.eq_or_lt with hw' | hw'
  · subst w
    rw [mul_zero, min_eq_left (by positivity), mul_zero]
    refine le_antisymm ((len_mono le_top).trans_eq ?_) (len_nonneg _)
    rw [len_top, T.total_eq d hw, mul_zero, mul_zero]
  · rw [← T.card_color, ← Finset.sup_univ_eq_iSup]
    exact EngineThm.full T.windows (T.paid d hw') B g h

omit [EngineThm.{1,0}] [LogChebot] [AngleAPI.{1,0}] [T.Seed] in
lemma usable_le {B : Box} (hw : B.mass ≤ w) : B.mass ≤ OAI.NumberTheory.HeckeWeil.absDeg T.K * w := by
  rw [← T.card_color]
  exact hw.trans (le_mul_of_one_le_left (B.mass_nonneg.trans hw)
    (Nat.one_le_cast.mpr Fintype.card_pos))

lemma slots_seed : T.Slots := by
  obtain ⟨p,hp⟩ := (cofinite_unram T.K).exists
  refine ⟨fun d _ hw _ _ h => T.slot_mono_seed d p hp hw h, ?_,
    fun d _ hw _ _ => T.max_rank d hw, ?_⟩
  · intro d w B hw g
    simpa [T.usable_le hw] using T.max_rank d (B.mass_nonneg.trans hw)
      (fun _ : Unit => B) (fun _ => g) (fun _ _ h => (h (Subsingleton.elim ..)).elim)
  · intro d w B hw g j _ f hs
    cases nonempty_fintype j
    have h0 := B.mass_nonneg.trans hw
    apply eq_of_len (iSup_le fun i =>
      T.slot_mono_seed d p hp h0 (B.withBand_le (hs.le i)) g)
    rw [T.max_rank d h0 _ _ (fun _ _ h _ => hs.disj h), hs.sum_withBand_mass,
      min_eq_right (T.usable_le hw)]
    exact Seed.len_slot_le d h0 B g

public theorem slotStage : SlotStage where
  slots T _ := T.slots_seed
  localData T _ _ := T.local_of_seed

end OAI.NumberTheory.BSD.RADCOM.First
