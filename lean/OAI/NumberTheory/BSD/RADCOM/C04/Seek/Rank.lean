module
public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Offers
public import OAI.NumberTheory.BSD.RADCOM.C04.Search.Required

/-! # Saturating the rank -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find.Expedition
open Filter Topology Real OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

variable {E : Curve} {g : ℕ}

/-- The initial search weight at z (the expedition weight is always at zero). -/
def wtAt (e : Expedition E g) (z : ℝ) (i : SeekIdx g) : ℝ :=
  Search.weight i.2 i.1 ((e.play i).price z)

namespace Ok

variable {e : Expedition E g} (h : e.Ok) [Bins]
include h

lemma wtAt_ratio (z : ℝ) :
    Tendsto (fun i => e.wtAt z i / e.weight i) (seekFilter g) (𝓝 (exp (-z))) := by
  refine tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm' ?_
    ((tendsto_const_nhds (x := 1)).div_atTop nLarge))
  filter_upwards [h.ready, win z] with i hi hz
  have nz : (∏ t, K i.2 i.1 t) ≠ 0 :=
    (Finset.prod_pos (fun _ _ => K_pos hi.pos _ _)).ne'
  have hp : (i.2:ℝ) ≠ 0 := by exact_mod_cast hi.pos.ne'
  have eq : e.wtAt z i / e.weight i = (e.play i).price z / (e.play i).price 0 := by
    rw [wtAt, Search.weight]
    change _ / (_ * _ * (∏ t, K i.2 i.1 t)) = _
    rw [mul_div_mul_right _ _ nz, mul_div_mul_left _ _ hp]
  rw [Real.norm_eq_abs, eq]
  exact (Bins.bounds _ hi).ratio hz

lemma wtAt_pos (z : ℝ) :
    ∀ᶠ i in seekFilter g, 0 < e.wtAt z i := by
  filter_upwards [(h.wtAt_ratio z).eventually (lt_mem_nhds (exp_pos _)), h.wt_pos]
    with i hi hp
  exact (div_pos_iff_of_pos_right hp).mp hi

variable [Search.Required]

lemma search (z : ℝ) (x y : (e.trial z).Test) {a t b : ℝ}
    (hx : (e.trial z).bounds x a b) (hy : (e.trial z).bounds y a b)
    (ha : a ≤ t) (hb : t ≤ b) :
    (fun i => b - len (x i.2 ⊔ y i.2)) ≤ᵃ[seekFilter g]
      (fun i => Search.integrated ((e.trial z).G i.2) ((e.trial z).scale i)
        (e.U z i) (x i.2) (y i.2) a t b / e.wtAt z i) := by
  intro ε hε
  have lower := Search.Required.holds (fun n => (e.plan n).atlas)
    (fun n => canonLift (e.p n).G) z (fun i => (e.play i).price z) (e.U z)
    ((h.starts.and (win z)).mono fun _ hi => hi.1.search hi.2) x y ha hb hx hy ε hε
  filter_upwards [lower, h.wtAt_pos z] with i hi hp
  exact sub_le_iff_le_add.mp ((le_div_iff₀' hp).mpr hi)

omit h [Bins] [Search.Required] in
private lemma gap_le {L : Type 1} [RankLat L] (U : L) (f : F L) :
    (∫ t in 0..1, gap U (cut f t)) ≤ len U := by
  have m : Monotone (fun t => gap U (cut f t)) :=
    fun _ _ ht => gap_mono le_rfl (antitone_cut _ ht)
  have : (∫ t in 0..1, gap U (cut f t)) ≤ ∫ _ in (0:ℝ)..1, len U :=
    intervalIntegral.integral_mono zero_le_one m.intervalIntegrable
      intervalIntegrable_const fun _ => (gap_mono le_rfl bot_le).trans
        (by simp [gap_eq])
  simpa using this

lemma rank_lower (z : ℝ) :
    (fun _ => exp (-z) * 1) ≤ᵃ[seekFilter g] (fun i => e.rank i z) := by
  have lower : (fun _ => 1) ≤ᵃ[seekFilter g]
      (fun i => len (e.U z i) / e.wtAt z i) := by
    let x : (e.trial z).Test := fun _ => 0
    have hx : (e.trial z).bounds x 0 1 :=
      Eventually.of_forall fun _ => by
        constructor
        · rw [anchor_zero]
        · exact anchor_nonneg zero_le_one
    have hs := h.search z x x hx hx le_rfl zero_le_one
    simp only [x, sup_idem, len_zero, sub_zero, Search.integrated,
      intervalIntegral.integral_same, zero_add] at hs
    refine hs.trans (ALE.of_eventually ?_)
    filter_upwards [h.wtAt_pos z] with i hp
    refine div_le_div_of_nonneg_right ?_ hp.le
    exact gap_le _ _
  have rat := h.wtAt_ratio z
  have scaled := lower.mul_of_bdd
    (rat.eventually (le_mem_nhds (exp_pos _))) rat.isBoundedUnder_le
  refine (rat.ge_ale.mul_const zero_le_one).trans (scaled.trans (ALE.of_eventually ?_))
  filter_upwards [h.wtAt_pos z] with i hp
  exact le_of_eq (by unfold rank; field_simp)

variable [Navigate] [Advance]

lemma rank_limit (z : ℝ) :
    Tendsto (fun i => e.rank i z) (seekFilter g) (𝓝 (exp (-z))) := by
  simpa only [mul_one] using h.rank_offer.saturate (z := z) h.rank_lower h.rank_anti

lemma len_pos (z : ℝ) :
    ∀ᶠ i in seekFilter g, 0 < len (e.U z i) := by
  filter_upwards [(h.rank_limit z).eventually (lt_mem_nhds (exp_pos _)), h.wt_pos]
    with i hi hp
  exact (div_pos_iff_of_pos_right hp).mp hi

lemma wtAt_len (z : ℝ) :
    Tendsto (fun i => e.wtAt z i / len (e.U z i)) (seekFilter g) (𝓝 1) := by
  have t := (h.wtAt_ratio z).div (h.rank_limit z) (exp_pos _).ne'
  rw [div_self (exp_pos _).ne'] at t
  refine t.congr' ?_
  filter_upwards [h.wt_pos] with i hp
  exact div_div_div_cancel_right₀ hp.ne' _ _

omit [Bins] [Search.Required] [Navigate] [Advance] in
lemma mass (z : ℝ) :
    ∀ᶠ i in seekFilter g, total ((e.trial z).L i.2) = 1 :=
  h.ready.mono fun _ hi => hi.link.gauss.one

lemma search_len (z : ℝ) (x y : (e.trial z).Test) {a t b : ℝ}
    (hx : (e.trial z).bounds x a b) (hy : (e.trial z).bounds y a b)
    (ha : a ≤ t) (hb : t ≤ b) :
    (fun i => b - len (x i.2 ⊔ y i.2)) ≤ᵃ[seekFilter g]
      (fun i => Search.integrated ((e.trial z).G i.2) ((e.trial z).scale i)
        (e.U z i) (x i.2) (y i.2) a t b / len (e.U z i)) := by
  let r i := e.wtAt z i / len (e.U z i)
  let f (i : SeekIdx g) := b - len (x i.2 ⊔ y i.2)
  have band : ∀ᶠ i in seekFilter g, f i ∈ Set.Icc 0 (b-a) := by
    filter_upwards [hx, hy, h.mass z] with i hx' hy' hm
    have hc := hx'.sup hy'
    constructor
    · exact sub_nonneg.mpr (by
        simpa only [len_anchor, rate_F, hm, one_mul] using len_mono hc.2)
    · exact sub_le_sub le_rfl (by
        simpa only [len_anchor, rate_F, hm, one_mul] using len_mono hc.1)
  have rat : Tendsto r (seekFilter g) (𝓝 1) := h.wtAt_len z
  have one : f ≤ᵃ[seekFilter g] (fun i => r i * f i) := by
    have hh := rat.ge_ale.mul_of_bdd (band.mono fun _ hi => hi.1)
      ⟨b-a, eventually_map.mpr (band.mono fun _ hi => hi.2)⟩
    simpa only [mul_one, mul_comm (f _) (r _)] using hh
  have scaled := (h.search z x y hx hy ha hb).mul_of_bdd
    (rat.eventually (le_mem_nhds zero_lt_one)) rat.isBoundedUnder_le
  refine one.trans (scaled.trans (ALE.of_eventually ?_))
  filter_upwards [h.wtAt_pos z] with i hp
  exact le_of_eq (by dsimp [r]; field_simp)

end Ok
end OAI.NumberTheory.BSD.RADCOM.Find.Expedition
