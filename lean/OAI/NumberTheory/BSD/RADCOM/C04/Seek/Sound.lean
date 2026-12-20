module
public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Rank

/-! # The trial for each threshold -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find

open Filter Topology Real OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness C04.Join MeasureTheory

lemma gap_clip_restr {L : Type*} [RankLat L] (U : L) (f : F L) {a b : ℝ} (h : a ≤ b) :
    (∫ t in a..b, gap U (cut f t)) = len U * b - len (clip (restr U f) a b) := by
  have hi : gap (anchor b) (clip (restr U f) a b) = _ :=
    gap_of_ge (clip_le_anchor _ h)
  rw [len_anchor, rate_F] at hi
  change _ = len U * _ - _ at hi
  rw [← hi, ← integral_gap_cut,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc a b), intervalIntegral.integral_of_le h]
  · refine setIntegral_congr_fun measurableSet_Ioc ?_
    intro t ht
    dsimp only
    rw [cut_anchor, ite_eq_left ht.2, cut_clip, ite_eq_right ht.1.not_ge, ite_eq_left ht.2, cut_restr,
      gap_of_ge le_top, gap_eq]
    rfl
  · intro t ht
    rw [cut_anchor, cut_clip]
    rcases le_or_gt t a with he | he
    · rw [ite_eq_left he, ite_eq_left (he.trans h), gap_self]
    · rw [ite_eq_right (fun hh => ht ⟨he, hh⟩), gap_of_le bot_le]

lemma gap_strike {L : Type*} [RankLat L] (U : L) (f : F L) {u : ℝ} (hu : 0 ≤ u) :
    (∫ t in u..u+1, gap U (cut f t)) =
      len U - gap (clip (restr U f) 0 (u+1)) (anchor u) := by
  rw [gap_clip_restr _ _ (by simp), gap_eq_sup, clip_sup_anchor _ hu, len_anchor, rate_F]
  rw [show total (Set.Iic U) = len U from rfl]
  ring

lemma integrated_eq {ι κ : Type} {l : Filter ι} {k : ι → κ} (T : Trial l k)
    (i) (x y : T.Test) {a t b : ℝ} (ha : a ≤ t) (hb : t ≤ b) (hp : 0 < len (T.C i)) :
    Search.integrated (T.G (k i)) (T.scale i) (T.C i) (x (k i)) (y (k i)) a t b /
      len (T.C i) =
    b - (len (T.roll x a b i ⊓ anchor t) + gap (T.roll y a b i) (anchor t)) /
      len (T.C i) := by
  unfold Search.integrated Trial.roll Trial.raw
  rw [gap_clip_restr _ _ ha, gap_clip_restr _ _ hb, clip_inf_anchor _ ha hb,
    gap_eq_sup, clip_sup_anchor _ ha, len_anchor, rate_F]
  change _ = _ - (_ + (_ - len (T.C i) * t)) / _
  field_simp
  ring

lemma cap_canonical {X : Type*} [Flags X] {x : X} {a b : ℝ} :
    InCap a b (canonical x) ↔ InCap a b x := by
  simp only [InCap, ← canonical_anchor (X := X), canonical_le_canonical]

namespace Expedition

variable {E : Curve} {g : ℕ} (e : Expedition E g)

abbrev test (z : ℝ) (f : Target E g) : (e.trial z).Test := e.gen f

/-- Lift before restriction. -/
lemma match_gen (z : ℝ) (f : Target E g) (i : SeekIdx g) :
    dil ((e.trial z).scale i)⁻¹ ((e.trial z).G i.2 (e.gen f i.2)) =
      (e.play i).H (e.panel f i).test :=
  congrArg (dil _) (canonLift_canonical (e.p i.2).G _)

lemma match_raw (z : ℝ) (x : (e.trial z).Test) (i : SeekIdx g)
    (f : (e.play i).A.X) (hx : canonical f = x i.2) :
    (e.trial z).raw x i = restr (e.U z i) ((e.play i).H f) := by
  unfold Trial.raw
  rw [← hx]
  exact congrArg (fun u => restr (e.U z i) (dil _ u))
    (canonLift_canonical (e.p i.2).G _)

namespace Ok
variable {e} (h : e.Ok)
include h
variable [Navigate] [Advance] [Bins] [Search.Required]

private lemma vanish (z : ℝ) {f : SeekIdx g → ℝ} (hn : ∀ i, 0 ≤ f i)
    (hb : ∀ᶠ i in seekFilter g, f i ≤ e.weight i / N i.2) :
    Tendsto (fun i => f i / len (e.U z i)) (seekFilter g) (𝓝 0) := by
  have zero : Tendsto (fun i => (e.rank i z)⁻¹ / N i.2) (seekFilter g) (𝓝 0) :=
    ((h.rank_limit z).inv₀ (exp_pos _).ne').div_atTop nLarge
  refine squeeze_zero' ?_ ?_ zero
  · exact (h.len_pos z).mono fun i hi => div_nonneg (hn i) hi.le
  · filter_upwards [h.len_pos z, hb] with i hi hbi
    rw [rank, inv_div, div_right_comm (e.weight i)]
    exact div_le_div_of_nonneg_right hbi hi.le

omit [Navigate] [Advance] [Bins] [Search.Required] in
private lemma ord [Orders] (z a b : ℝ) :
    ∀ᶠ i in seekFilter g, -(i.2:ℝ) ≤ a ∧ b ≤ i.2 ∧
      (e.play i).HitOrders Finset.univ (e.deck i) z := by
  filter_upwards [h.ready, h.starts, win z, high.eventually (eventually_ge_atTop (-a)),
    high.eventually (eventually_ge_atTop b)] with i hi hs hz ha hb
  exact ⟨neg_le.mpr ha, hb, Orders.hits _ hi hs.ok hz⟩

variable [Orders]

lemma trial_sound (z : ℝ) : (e.trial z).Sound where
  mass := h.mass z
  rank := h.len_pos z
  pos := h.ready.mono fun _ hi => lam_pos hi.pos _
  lift := h.ready.mono fun _ hi => ⟨Isometry.of_dist_eq hi.link.gauss.map_dist, hi.link.gauss.zero⟩
  tail {x a b} hx := by
    refine h.vanish z (fun _ => gap_nonneg _ _) ?_
    filter_upwards [hx, h.ord z a b] with i hx ⟨ha,hb,ho⟩
    obtain ⟨f, hf⟩ := canonical_surjective (X := (e.play i).A.X) (x i.2)
    rw [e.match_raw _ _ _ _ hf]
    rw [← hf] at hx
    exact ho.tail f ha ((cap_canonical.mp hx).mono le_rfl hb)
  two {x y a t b} hx hy ha hb := by
    have lo : (fun i => b - len (x i.2 ⊔ y i.2)) ≤ᵃ[seekFilter g]
        (fun i => Search.integrated ((e.trial z).G i.2) ((e.trial z).scale i)
          ((e.trial z).C i) (x i.2) (y i.2) a t b / len ((e.trial z).C i)) :=
      h.search_len z _ _ hx hy ha hb
    intro ε hε
    filter_upwards [lo ε hε, h.len_pos z] with i hi hp
    rw [integrated_eq _ i x y ha hb hp, sub_add_eq_add_sub, le_sub_iff_add_le,
      sub_add_eq_add_sub, sub_le_iff_le_add, add_assoc, add_le_add_iff_left] at hi
    rwa [add_comm _ ε]

lemma gen_order {f : Target E g} (hf : f.Allowed e.W) (z : ℝ) {x : (e.trial z).Test} {a b : ℝ}
    (hf' : (e.trial z).bounds (e.gen f) a b) (hx : (e.trial z).bounds x a b)
    (le : ∀ᶠ i in seekFilter g, e.test z f i.2 ≤ x i.2) :
    (fun i => gap ((e.trial z).roll (e.gen f) a b i) ((e.trial z).roll x a b i) /
        len ((e.trial z).C i)) ≤ᵃ[seekFilter g] (fun _ => 0) := by
  apply Tendsto.ale
  refine h.vanish z (fun _ => gap_nonneg _ _) ?_
  filter_upwards [hx, hf', le, h.sound hf, h.ord z a b] with i hx hf' le snd ⟨ha,hb,ho⟩
  obtain ⟨y, hy⟩ := canonical_surjective (X := (e.play i).A.X) (x i.2)
  rw [← hy] at hx le
  refine (gap_clip_le ..).trans ?_
  rw [e.match_raw _ _ _ _ hy, e.match_raw z (e.gen f) i (e.panel f i).test rfl]
  exact ho.order _ _ ((cap_canonical.mp hf').mono ha hb) ((cap_canonical.mp hx).mono ha hb)
    snd.split (canonical_le_canonical.mp le)

end Ok
end Expedition
end OAI.NumberTheory.BSD.RADCOM.Find
