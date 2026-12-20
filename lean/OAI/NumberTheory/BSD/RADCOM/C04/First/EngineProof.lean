module
public import OAI.NumberTheory.BSD.RADCOM.C04.First.EngineThm
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.BoxPartition
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C04.Engine

open Filter Topology Real

universe u v

variable {V : Type v} {Color : Type} [Fintype Color] [Nonempty Color]
  {pl : Places V Color}
  {ι : Type} [Fintype ι]

local notation "d" => (Fintype.card Color : ℝ)

def score (B : Box) (h : ℝ) : ℝ :=
  max (B.h - h) 0 * max (B.ell - 2 * h) 0

lemma score_zero (B : Box) : score B 0 = B.mass := by
  simp [score, Box.mass, B.ell_pos.le]

lemma continuous_score (B : Box) : Continuous (score B) := by
  unfold score; fun_prop

lemma score_bound (hw : Windows pl) (B : Box) (a b : Color) {h : ℝ} (hh : 0 < h) :
    ∀ᶠ x : ℝ in atTop,
      ∀ (T : Box), T.h = h → T.ell ≤ h → T.lo = x →
      ∃ s : Finset V, (∀ v ∈ s, Match pl v T a B b) ∧
        score B h / d ≤ ∑ v ∈ s, (B.h - T.h) * pl.price v := by
  rcases le_or_gt B.h h with bh | bh
  · exact Eventually.of_forall fun x T _ _ _ =>
      ⟨∅, by simp, by simp [score, bh]⟩
  rcases le_or_gt B.ell (2 * h) with be | be
  · exact Eventually.of_forall fun x T _ _ _ =>
      ⟨∅, by simp, by simp [score, be]⟩
  have hd : 0 < d := by positivity
  filter_upwards [hw a b (h - B.hi) (-B.lo) ((B.ell - 2 * h) / d)
    (by linarith [B.lo_add_ell])
    ((div_lt_div_iff_of_pos_right hd).mpr (by linarith [B.lo_add_ell]))] with x hx T th te tx
  obtain ⟨s, hs, hs'⟩ := hx
  refine ⟨s, fun v hv => ?_, ?_⟩
  · obtain ⟨hst, vl, vr⟩ := hs v hv
    refine ⟨?_, th ▸ bh, hst⟩
    rw [Band.le_def, Band.lo_translate, Band.hi_translate]
    constructor <;> linarith [T.lo_add_ell]
  · rw [score, max_eq_left (sub_nonneg.mpr bh.le), max_eq_left (sub_nonneg.mpr be.le),
      ← Finset.mul_sum, th, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hs' (sub_nonneg.mpr bh.le)

variable {B : ι → Box} {b : ι → Color}

lemma total_score_bound (hw : Windows pl)
    (hdis : Pairwise (fun i j => b i = b j → (B i).band.Disj (B j).band))
    {h : ℝ} (hh : 0 < h) :
    ∀ᶠ x : ℝ in atTop,
      ∀ (T : Box), T.h = h → T.ell ≤ h → T.lo = x → ∀ (a : Color),
      ∃ (s : Finset V) (H : V → ℝ),
        (∀ v ∈ s, ∃ i, Match pl v T a (B i) (b i) ∧ H v = (B i).h) ∧
        ∑ i, score (B i) h / d ≤ ∑ v ∈ s, (H v - T.h) * pl.price v := by
  classical
  filter_upwards [eventually_all.mpr fun a => eventually_all.mpr fun i =>
    score_bound hw (B i) a (b i) hh] with x hx T th te tx a
  choose s hs hs' using fun i => hx a i T th te tx
  have uniq {v i j} (hi : v ∈ s i) (hj : v ∈ s j) : i = j := by
    by_contra h
    have pi := hs _ _ hi
    have pj := hs _ _ hj
    exact Band.not_disj_self _ ((hdis h (pi.2.2.symm.trans pj.2.2)).mono pi.1 pj.1)
  let H (v : V) := if h : ∃ i, v ∈ s i then (B h.choose).h else 0
  have hH {i v} (hi : v ∈ s i) : H v = (B i).h := by
    have h : ∃ i, v ∈ s i := ⟨_, hi⟩
    unfold H; rw [dite_eq_left h, uniq h.choose_spec hi]
  refine ⟨Finset.univ.biUnion s, H, ?_, ?_⟩
  · intro v hv
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hv
    exact ⟨i, hs _ _ hi, hH hi⟩
  · rw [Finset.sum_biUnion fun _ _ _ _ h => Finset.disjoint_left.mpr fun _ hi hj => h (uniq hi hj)]
    exact Finset.sum_le_sum fun i _ => (hs' i).trans_eq
      (Finset.sum_congr rfl fun v hv => by rw [hH hv])

def err (C h : ℝ) : ℝ :=
  h + |C| * (h + h * log (4 / h))

lemma err_zero (C : ℝ) : err C 0 = 0 := by simp [err]

lemma continuous_err (C : ℝ) : Continuous (err C) := by
  have : err C = fun h => h + |C| * (h + (h * log 4 - h * log h)) := by
    ext h
    by_cases hh : h = 0
    · simp [hh, err]
    rw [err, log_div (by norm_num) hh, mul_sub]
  rw [this]
  exact continuous_id.add (continuous_const.mul (continuous_id.add
    ((continuous_id.mul continuous_const).sub continuous_mul_log)))

lemma err_bound (C : ℝ) (T : Box) (hh : 0 < T.h)
    (le : T.ell ≤ T.h) (ge : T.h / 2 ≤ T.ell) :
    C * (T.ell + T.h * log (2 / T.ell)) ≤ err C T.h - T.h := by
  have el := T.ell_pos
  have log_nonneg : 0 ≤ log (2 / T.ell) :=
    Real.log_nonneg ((le_div_iff₀ el).mpr (by linarith [T.ell_lt_one]))
  rw [err, add_sub_cancel_left]
  gcongr ?_ * (?_ + _ * log ?_)
  · exact le_abs_self _
  · exact (div_le_div_iff₀ el hh).mpr (by linarith)

variable {L : Type u} [SemilatticeSup L] [OrderBot L]
  {ρ w : ℝ} {len : L → ℝ} {packet : Box → Color → L}

lemma Paid.gain_bound (hp : Paid pl ρ w len packet)
    (hw : Windows pl) (hdis : Pairwise (fun i j => b i = b j → (B i).band.Disj (B j).band)) :
    ∃ C h₀ : ℝ, 0 < h₀ ∧ ∀ h, 0 < h → h < h₀ →
      ∀ᶠ x : ℝ in atTop,
        ∀ (T : Box), T.h = h → T.ell ≤ h → h / 2 ≤ T.ell → T.lo = x → ∀ (a : Color),
        let X := Finset.univ.sup fun i => packet (B i) (b i)
        (len (packet T a ⊔ X) - len X) * ((∑ i, score (B i) h / d) - w)
          ≤ T.mass * err C h := by
  obtain ⟨h₀, hh₀, C, K, hpays⟩ := hp.pays B b
  refine ⟨C, h₀, hh₀, fun h hh hh' => ?_⟩
  filter_upwards [total_score_bound hw hdis hh,
    tendsto_exp_atTop.eventually (eventually_ge_atTop (K / (h * (h * (h / 2)))))]
    with x hx hx' T th le ge tx a X
  obtain ⟨s, H, hm, hsum⟩ := hx T th le tx a
  subst x h
  let R := len (packet T a ⊔ X) - len X
  have hR : 0 ≤ R := sub_nonneg.mpr (hp.mono le_sup_right)
  have hK : K ≤ T.nuLo * (T.h * T.mass) := (div_le_iff₀ (by positivity) |>.mp hx').trans (by
    unfold Box.mass Band.nuLo; gcongr)
  change R * _ ≤ _
  apply (mul_le_mul_iff_right₀ T.nuLo_pos).mp
  have H₁ := hpays T a hh' s H hm
  change R * _ * _ ≤ _ + T.nuLo * (w * R + _) at H₁
  have H₂ := mul_le_mul_of_nonneg_left hsum (mul_nonneg hR T.nuLo_pos.le)
  have H₃ := mul_le_mul_of_nonneg_left (err_bound C T hh le ge)
    (mul_nonneg T.nuLo_pos.le T.mass_nonneg)
  linear_combination H₁ + H₂ + H₃ + hK

omit [Fintype ι] [Nonempty Color] in
lemma Paid.gain_sup (hp : Paid pl ρ w len packet) (X : L) (z : ι → L) (s : Finset ι) :
    len (s.sup z ⊔ X) - len X ≤ ∑ i ∈ s, (len (z i ⊔ X) - len X) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sup_insert, sup_assoc, Finset.sum_insert hi]
    linarith [hp.diminishing X (s.sup z ⊔ X) (z i) le_sup_right]

lemma Paid.saturate (hp : Paid pl ρ w len packet) (hw : Windows pl)
    (hdis : Pairwise (fun i j => b i = b j → (B i).band.Disj (B j).band))
    (hmass : d * w < ∑ i, (B i).mass) :
    len (Finset.univ.sup fun i => packet (B i) (b i)) = ρ * (d * w) := by
  let X := Finset.univ.sup fun i => packet (B i) (b i)
  refine (hp.bound X).antisymm ?_
  by_contra! hx
  let R := ρ * (d * w) - len X
  have hR : 0 < R := sub_pos.mpr hx
  obtain ⟨C, h₀, hh₀, hg⟩ := hp.gain_bound hw hdis
  let rate := fun h => (∑ i, score (B i) h / d) - w
  have hr : 0 < rate 0 := by
    simpa [rate, score_zero, div_eq_mul_inv, ← Finset.sum_mul] using (lt_div_iff₀' (by positivity : 0 < d)).mpr hmass
  have cr : Continuous rate :=
    (continuous_finsetSum _ fun _ _ => (continuous_score _).div_const _).sub continuous_const
  have hf : ∀ᶠ h in 𝓝 (0 : ℝ), h < h₀ ∧ h ≤ 0.54 ∧ 0 < rate h ∧
      d * w * err C h < R * rate h :=
    (gt_mem_nhds hh₀).and ((ge_mem_nhds (by norm_num)).and
      ((cr.continuousAt.eventually (lt_mem_nhds hr)).and (Tendsto.eventually_lt
        (continuous_const.mul (continuous_err C)).continuousAt
        (continuous_const.mul cr).continuousAt
        (by simpa [err_zero] using mul_pos hR hr))))
  obtain ⟨P₀, hP₀⟩ := eventually_atTop.1
    ((eventually_ge_atTop (1 : ℝ)).and ((tendsto_const_nhds (x := w)).div_atTop tendsto_id |>.eventually hf))
  obtain ⟨P, hP, per⟩ := hp.periods P₀
  let h := w / P
  obtain ⟨P1, hh', hh'', hr', hr''⟩ := hP₀ P hP
  have P0 := zero_lt_one.trans_le P1
  have hh : 0 < h := div_pos hp.width_pos P0
  obtain ⟨x, hg'⟩ := eventually_atTop.1 (hg h hh hh')
  have hd : h ≤ x + P - x := hh''.trans (by linarith)
  obtain ⟨n, f, e, part, e₁, e₂, fe⟩ := Band.exists_partition_uniform hd hh hh''
  let z : Fin n × Color → L := fun p => packet ((f p.1).box h) p.2
  apply hr''.not_ge
  have hR' : R ≤ ∑ p, (len (z p ⊔ X) - len X) :=
    le_trans (sub_le_sub ((per x f part).ge.trans (hp.mono le_sup_left)) le_rfl) (hp.gain_sup X z _)
  calc
    _ ≤ (∑ p, (len (z p ⊔ X) - len X)) * rate h := mul_le_mul_of_nonneg_right hR' hr'.le
    _ ≤ (∑ p : Fin n × Color, ((f p.1).box h).mass) * err C h := by
      rw [Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_le_sum
      rintro ⟨i, a⟩ -
      exact hg' _ (part.lo_ge i) _ ((f i).h_box_of_nonneg hh.le) ((fe i).trans_le e₂)
        (e₁.le.trans_eq (fe i).symm) rfl a
    _ = _ := by
      simp only [Fintype.sum_prod_type, Box.mass, Band.h_box_of_nonneg _ hh.le,
        Band.band_box, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
      rw [part.sum_ell (by linarith), add_sub_cancel_left,
        mul_left_comm h, show h * P = w from div_mul_cancel₀ w P0.ne']
      rfl

lemma filler (B : ι → Box) {m : ℝ} (hm : 0 ≤ m) :
    ∃ T : Box, (∀ i, (B i).band.Disj T.band) ∧ T.mass = m := by
  obtain ⟨x, hx⟩ := (Set.finite_range (fun i => (B i).hi)).bddAbove
  let I := Band.ofEll x 0.54 (by norm_num) le_rfl
  exact ⟨⟨I, m / I.ell, by positivity⟩,
    fun i => .inl (hx ⟨i, rfl⟩), div_mul_cancel₀ _ I.ell_pos.ne'⟩

lemma Paid.full (hp : Paid pl ρ w len packet) (hw : Windows pl) :
    Full ρ w len packet := by
  intro ι _ B b hdis
  let m := ∑ i, (B i).mass
  rcases lt_or_ge (d * w) m with hm | hm
  · rw [min_eq_left hm.le]
    exact hp.saturate hw hdis hm
  rw [min_eq_right hm]
  let z := fun i => packet (B i) (b i)
  let X := Finset.univ.sup z
  apply le_antisymm
  · have := hp.gain_sup ⊥ z Finset.univ
    simp only [hp.bot, sup_bot_eq, sub_zero] at this
    rw [Finset.mul_sum]
    exact this.trans (Finset.sum_le_sum fun _ _ => hp.packet_le ..)
  apply le_of_tendsto (show Tendsto (fun e => ρ * (m - e)) (𝓝[>] 0) (𝓝 (ρ * m)) from by
    have he : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using ((tendsto_const_nhds (x := m)).sub he).const_mul ρ)
  filter_upwards [self_mem_nhdsWithin] with e (he : 0 < e)
  obtain ⟨T, disT, massT⟩ := filler B (show 0 ≤ d * w - m + e by linarith)
  obtain ⟨a⟩ := ‹Nonempty Color›
  let B' := fun i : Option ι => i.elim T B
  let b' := fun i : Option ι => i.elim a b
  have hdis' : Pairwise (fun i j => b' i = b' j → (B' i).band.Disj (B' j).band) := by
    rintro (_|i) (_|j) h g
    · contradiction
    · exact (disT j).symm
    · exact disT i
    · exact hdis (fun e => h (congrArg some e)) g
  have hm' : d * w < ∑ i, (B' i).mass := by
    rw [Fintype.sum_option]
    change _ < T.mass + m
    linarith
  have fill : ρ * (d * w) ≤ len (packet T a ⊔ X) := by
    rw [← hp.saturate hw hdis' hm']
    apply hp.mono
    apply Finset.sup_le
    rintro (_|i) -
    · exact le_sup_left
    · exact (Finset.le_sup (f := z) (Finset.mem_univ i)).trans le_sup_right
  have last := hp.diminishing ⊥ X (packet T a) bot_le
  rw [sup_bot_eq, hp.bot, sub_zero] at last
  have gain := last.trans (hp.packet_le ..)
  rw [massT] at gain
  change ρ * (m - e) ≤ len X
  linear_combination gain + fill

public theorem engineThm : EngineThm.{u,v} where
  full hw hp := hp.full hw

end OAI.NumberTheory.BSD.RADCOM.C04.Engine
