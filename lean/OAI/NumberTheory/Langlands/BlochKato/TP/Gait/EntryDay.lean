module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.APIDay
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Sheets

/-!
# Hyper fee geometry for AV sun pairs
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait

variable {epochIndex : Unit} [epoch : Epoch epochIndex]

open Filter Scale Studio

lemma reachN_qp : QP' (fun n => (reachN n : ℝ)) := by
  simp only [reachN, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  growth

lemma reachN_tendsto : Tendsto (fun n => (reachN n : ℝ)) uf.f atTop :=
  tendsto_natCast_atTop_atTop.comp <| (tendsto_atTop_mono
    (fun n => (Nat.le_succ n).trans (le_self_pow₀ (Nat.succ_pos n) (by decide)))
    tendsto_id).mono_left uf_le

lemma reachN_ge (t : ℝ) : ∀ᶠ n in uf.f, t ≤ (reachN n : ℝ) :=
  reachN_tendsto.eventually (eventually_ge_atTop t)

section
variable (I : Batch)

lemma reach_draw : Draw (reach I) (fun n _ => (reachN n : ℝ)) :=
  hrate_draw I reachN_qp

lemma le_reach (t : ℝ) : HB.const I t ≤ reach I :=
  ((HB.draw_const t).le (reach_draw I)).mpr ((reachN_ge t).mono fun _ h _ => h)

lemma reach_nonneg : 0 ≤ reach I := by simpa using le_reach I 0

end

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

open scoped Classical
local notation "∞ₚ" => Place.infinite (K := ℚ) default

section
variable (K) {I : Batch} {u v : HB I}

lemma draw_Glow {f : RowSeq I ℝ} (a : Draw u f) :
    Draw (Glow K u) (fun n i => glow K (f n i)) :=
  a.tag _

lemma Glow_nonneg (hu : 0 ≤ u) : 0 ≤ Glow K u :=
  HP.tag_nonneg _ hu

lemma Glow_mono (hu : u ≤ v) : Glow K u ≤ Glow K v :=
  HP.tag_mono _ hu

variable (I) in
lemma Glow_const (t : ℝ) :
    Glow K (HB.const I t) = HP.const I (glow K t) :=
  ((draw_Glow K (HB.draw_const t)).eq (HP.draw_const _)).mpr
    (.of_forall fun _ _ => rfl)

lemma Glow_window (S : Finset (Place ℚ)) (g : ∞ₚ ∈ S) (u : HB I) :
    Glow K u + HP.stamp (window S) u = HP.stamp S u :=
  (((draw_Glow K (draw u)).add ((draw u).stamp _)).eq ((draw u).stamp _)).mpr
    (.of_forall fun _ _ => glow_window K S g _)

end

lemma high_grow_mark {P : Packets K} {I : ℕ → Type} {b : ℕ → ℝ}
    {a : HD I K} {q : HP I K} (ha : (P.hbar I b).High a) (x : ℕ) (hq : 0 ≤ HP.width q) :
    (P.hbar I b).High (a + mark x q) := by
  constructor
  · simpa only [Bar.Null, Prod.snd_add, mark_snd, add_zero] using ha.1
  intro i
  rw [Bed.w_add, Bed.shift_mark]
  exact add_nonneg (ha.2 i) ((Finsupp.single_nonneg.mpr hq : 0 ≤ Finsupp.single x _) i)

namespace Desk

variable (d : Desk K) {I : Batch} {u : HB I} {f : RowSeq I ℝ} {k : ℕ → ℕ}

/-! ### Valley -/

lemma valley_le_hill (x : ℕ) (hu : 0 ≤ u) : d.Valley x u ≤ d.Hill I x :=
  sub_le_self _ (mark_nonneg.mpr (Glow_nonneg K hu))

lemma valley_fee (x : ℕ) (u : HB I) :
    d.Hill I x - d.Valley x u = mark x (Glow K u) :=
  sub_sub_cancel _ _

variable (I) in
lemma valley_reach (g : ∞ₚ ∈ d.S) (x : ℕ) :
    d.Valley x (reach I) = d.base I - mark x (HP.stamp d.S (reach I)) := by
  rw [Valley, Hill, ← Glow_window K d.S g, add_comm (Glow _ _), map_add, sub_add_eq_sub_sub]

theorem Valid.bill_le_valley {d : Desk K} (h : d.Valid) (g : ∞ₚ ∈ d.S)
    (x : ℕ) (hk : swift k) (hk' : isDeep k) (lu : u ≤ reach I) :
    d.bill I x k ≤ d.Valley x u := by
  have c : HP.stamp d.S (reach I) ≤ d.stripe I k :=
    (((reach_draw I).stamp _).le (d.draw_stripe I hk)).mpr
      (hk'.mono fun _ b _ => banner_mono _ b)
  have a : d.start I x ≤ d.base I := sub_le_self _ <| mark_nonneg.mpr <| by
    exact (map_zero (HP.const I)).ge.trans (REC.hpc_mono (h.header_nonneg x))
  calc
    _ ≤ d.Valley x (reach I) := by
      rw [d.valley_reach I g]
      exact sub_le_sub a (mark_le_mark.mpr c)
    _ ≤ _ := sub_le_sub_left (mark_le_mark.mpr (Glow_mono K lu)) _

/-! ### Hill -/

section
variable (I)

/-- Hyper flush increment at reach. -/
def Mist (x : ℕ) : HP I K :=
  HP.stamp (window d.S) (reach I) - HP.const I (d.header x)

lemma draw_mist (x : ℕ) :
    Draw (d.Mist I x) (fun n _ => d.flush x (reachN n)) :=
  ((reach_draw I).stamp _).sub (HP.draw_const _)

lemma leaf_mist (x : ℕ) :
    d.leaf x (d.Mist I x) = d.Hill I x := by
  rw [leaf, start, head, Mist, Hill, map_sub, sub_sub_sub_cancel_right]

lemma draw_hill (x : ℕ) :
    Draw (d.Hill I x)
      (fun n _ => rect (d.v - Finsupp.single x (banner (window d.S) (reachN n)))) := by
  simp only [map_sub, rect_single]
  exact (d.draw_base I).sub (((reach_draw I).stamp _).mark x)

variable {d}

namespace Valid

lemma mist_cutout (h : d.Valid) (x : ℕ) :
    d.Cutout (d.Mist I x) (fun n => d.flush x (reachN n)) := by
  refine ⟨⟨(draw_zero.le (d.draw_mist I x)).mpr ?_, reach I, ?_⟩, d.draw_mist I x⟩
  · exact (reachN_ge _).mono fun _ b _ => (h.nice_flush b).1
  · exact ((d.draw_mist I x).le ((reach_draw I).stamp d.S)).mpr
      (.of_forall fun _ _ => h.flush_upper x (Nat.cast_nonneg _))

lemma mist_le_stripe (h : d.Valid) (x : ℕ) (hk : swift k) (hk' : isDeep k) :
    d.Mist I x ≤ d.stripe I k :=
  ((d.draw_mist I x).le (d.draw_stripe I hk)).mpr (hk'.mono fun _ b _ => h.flush_le x b)

lemma hill_le_start (h : d.Valid) (x : ℕ) :
    d.Hill I x ≤ d.start I x := by
  rw [← leaf_mist]
  exact d.leaf_le_start x (h.mist_cutout I x).neat.1

end Valid
end

/-! ### Sky -/

lemma start_le_sky (x : ℕ) (hu : 0 ≤ u) : d.start I x ≤ d.Sky x u :=
  le_add_of_nonneg_right (mark_nonneg.mpr (HP.tag_nonneg _ hu))

theorem Valid.hill_le_sky {d : Desk K} (h : d.Valid) (x : ℕ) (hu : 0 ≤ u) :
    d.Hill I x ≤ d.Sky x u :=
  (h.hill_le_start I x).trans (d.start_le_sky x hu)

lemma sky_fee (x : ℕ) (u : HB I) :
    d.Sky x u - d.start I x = mark x (d.Gleam u) :=
  add_sub_cancel_left _ _

lemma sky_rect (x : ℕ) (u : HB I) : (d.Sky x u).2 = 0 := by
  simp [Sky, start_rect]

lemma sky_width (P : Packets K) (x : ℕ) (u : HB I) (i : ℕ) :
    (P.hbed I d.b).w (d.Sky x u) i =
      if i = x then u else HB.const I (d.width i) := by
  rw [Sky, Bed.w_add, start_width, Bed.shift_mark]
  by_cases h : i = x <;> simp [h, Gleam]

lemma draw_Gleam (a : Draw u f) :
    Draw (d.Gleam u) (fun n i => d.gleam (f n i)) :=
  a.tag _

lemma draw_sky (x : ℕ) (a : Draw u f) :
    Draw (d.Sky x u) (fun n i => rect (d.sun x (f n i))) := by
  simp only [sun_gleam, map_add, rect_single]
  exact (d.draw_start I x).add ((d.draw_Gleam a).mark x)

variable (I) in
lemma sky_const (x : ℕ) (t : ℝ) :
    d.Sky x (HB.const I t) = REC.charge I (d.sun x t) := by
  rw [charge_eq_const]
  exact ((d.draw_sky x (HB.draw_const _)).eq (HD.draw_const _)).mpr
    (.of_forall fun _ _ => rfl)

namespace Valid

variable {d}

lemma sky_high (h : d.Valid) (P : Packets K) (x : ℕ) (hu : 0 ≤ u) :
    (P.hbar I d.b).High (d.Sky x u) :=
  high_grow_mark (h.start_high I P x) x (by rwa [Gleam, HP.width_tag])

theorem tableau_sky (h : d.Valid) {A : Aura K} (e : A.b = d.b)
    (x : ℕ) (hu : 0 ≤ u) (a : Draw u f) :
    A.Tableau (d.Sky x u) (fun n i => rect (d.sun x (f n i))) :=
  ⟨d.sky_rect .., by rw [Aura.hbar, e]; exact h.sky_high A.P x hu, d.draw_sky x a⟩

end Valid

/-! ### Suffixes -/

namespace Suffix

variable {d} {d' : Desk K} {x : ℕ} {j : ℝ} (s : d.Suffix x j d')
include s
variable (I)

lemma sky (t : ℝ) :
    d'.Sky x (HB.const I (t+j)) =
      d.Sky x (HB.const I t) + mark x (Glow K (HB.const I j)) := by
  rw [sky_const, sky_const, s.sun, map_add, REC.charge_single, Glow_const]

lemma hill :
    d'.Hill I x = d.Hill I x + mark x (Glow K (HB.const I j)) := by
  rw [Hill, Hill, s.pins, base, s.eqn, map_add, REC.charge_single, Glow_const,
    add_sub_right_comm, base]

lemma valley (t : ℝ) :
    d'.Valley x (HB.const I (t+j)) = d.Valley x (HB.const I t) := by
  rw [Valley, Valley, s.hill]
  simp only [Glow, map_add, HP.tag_add, add_sub_add_right_eq_sub]

private lemma glow_j : (0 : HD I K) ≤ mark x (Glow K (HB.const I j)) :=
  mark_nonneg.mpr (Glow_nonneg K <| (draw_zero.le (HB.draw_const j)).mpr
    (.of_forall fun _ _ => s.nn))

lemma sky_le (t : ℝ) :
    d.Sky x (HB.const I t) ≤ d'.Sky x (HB.const I (t+j)) := by
  rw [s.sky]
  exact le_add_of_nonneg_right (s.glow_j I)

lemma hill_le : d.Hill I x ≤ d'.Hill I x := by
  rw [s.hill]
  exact le_add_of_nonneg_right (s.glow_j I)

end Suffix

end Desk

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait
