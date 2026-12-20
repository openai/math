module

public import OAI.NumberTheory.BSD.C07.Profile.Law
public import OAI.NumberTheory.BSD.C07.Trial.Probability

/-!
# Coloring phase and gluing box laws

Before knowing the empirical phase is unit-valued, we are free to view
the phase space through any measurable test with values in the unit
quaternions (Mosaic and calibration-readout formulas will apply anyway).
`Stain` is a choice of such a test.

* `Stain.finish`: final choice.
* `Stain.exists_mark`: test an arbitrary measurable predicate.
* `Reading.test`: test identity for the stained box law.
* `Reading.pool_eq_of_scale`: tensor scaling.
* `Reading.glue`: glue laws given subbox identities for test lengths.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Trial

open Set MeasureTheory HeckeWeil.AR
open scoped Quaternion

structure Stain where
  color : ℝ × ℍ → ↥(⊤ : PhaseGroup)
  meas : Measurable color

namespace Stain

def paint (p : Stain) (z : ℝ × ℍ) : Z ⊤ := .mk z.1 (p.color z)

@[fun_prop] lemma measurable_paint (p : Stain) : Measurable p.paint :=
  Z.measurable_mk measurable_fst p.meas

def finish : Stain := ⟨fun z => observe z.2, measurable_observe.comp measurable_snd⟩

/-- Every phase test can be observed after a suitable coloring. -/
lemma exists_mark {s : Set (ℝ × ℍ)} (hs : MeasurableSet s) :
    ∃ (p : Stain) (F : Set (Z ⊤)), MeasurableSet F ∧ p.paint ⁻¹' F = s := by
  classical
  let m : ↥(⊤ : PhaseGroup) := observe (-1)
  have hne : m ≠ 1 := fun h =>
    have hm : (m : ℍ) = -1 := observe_coe (by simp)
    (by intro g; have := congrArg (fun z : ℍ => z.re) g; norm_num at this : (-1 : ℍ) ≠ 1) (hm.symm.trans (by rw [h]; rfl))
  refine ⟨⟨fun z => if z ∈ s then 1 else m, measurable_const.ite hs measurable_const⟩,
    Z.g ⁻¹' {1}, Z.continuous_g.measurable (measurableSet_singleton _), ?_⟩
  ext z
  change (if z ∈ s then 1 else m) = 1 ↔ _
  by_cases z ∈ s <;> simp [*]

end Stain

namespace Reading

variable {B : Box} {L : Type 1} [RankLat L]
variable {C : Ctx B L} (O : Reading C) (p : Stain)

def film (a : O.D.Ω) : Z ⊤ × ℝ := (p.paint (O.phase a), O.u a)

@[fun_prop] lemma measurable_film : Measurable (O.film p) :=
  (p.measurable_paint.comp O.measurable_phase).prodMk O.measurable_u

def pool : Measure (Z ⊤ × ℝ) := O.D.mass.map (O.film p)

instance : IsFiniteMeasure (O.pool p) := by unfold pool; infer_instance

/-- Painted phase mask. -/
def pick (F : Set (Z ⊤)) : L := O.mask (p.paint ⁻¹' F)

lemma pool_base :
    (O.pool p).map Z.base = ENNReal.ofReal (total L / B.m) • B.vol :=
  (Measure.map_map Z.measurable_base (O.measurable_film p)).trans O.law

private lemma open_ae (b : Box) :
    (b.band.Ioo ×ˢ Ioo 0 b.h) =ᵐ[volume] b.Ioc := by
  refine ae_eq_of_subset_of_measure_ge
    (prod_mono Ioo_subset_Ioc_self Ioo_subset_Ioc_self) ?_
    (measurableSet_Ioo.prod measurableSet_Ioo).nullMeasurableSet
    (by rw [b.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
  rw [Measure.volume_eq_prod, Box.Ioc, Measure.prod_prod, Measure.prod_prod, Band.Ioc, Band.Ioo,
    Real.volume_Ioc, Real.volume_Ioc, Real.volume_Ioo, Real.volume_Ioo]

lemma rep_region {b : Box} (hb : b ≤ B) :
    O.D.Represents (C.slot b) (O.film p ⁻¹' b.region ⊤) := by
  refine (O.rep_base hb).congr ?_
  refine ae_of_ae_map O.measurable_base.aemeasurable
    (p := fun z => b.Ioc z = (b.band.Ioo ×ˢ Ioo 0 b.h) z) ?_
  rw [O.law, ae_iff, Measure.smul_apply]
  erw [Box.vol, ae_iff.mp (ae_restrict_of_ae (s := B.Ioc) (open_ae b).symm), smul_zero]

lemma pool_region : (O.pool p).restrict (B.region ⊤) = O.pool p := by
  have h := (O.rep_region p le_rfl).ae.le
  rw [O.ok.slot.self, O.D.truth_top] at h
  exact Measure.restrict_eq_self_of_ae_mem <|
    (ae_map_iff (O.measurable_film p).aemeasurable (B.measurableSet_region ⊤)).mpr
      (h.mono fun _ h => h trivial)

variable [Probability]

lemma rep_pick {F : Set (Z ⊤)} (hF : MeasurableSet F) :
    O.D.Represents (O.pick p F) ((p.paint ∘ O.phase) ⁻¹' F) :=
  (Probability.obs O).rep (p.measurable_paint hF)

lemma test {b : Box} (hb : b ≤ B) {F : Set (Z ⊤)} (hF : MeasurableSet F) :
    ((O.pool p).restrict (b.region ⊤)).map Prod.fst F =
      ENNReal.ofReal (len (O.pick p F ⊓ C.slot b)) := by
  rw [pool, Measure.map_apply measurable_fst hF,
    Measure.restrict_apply (measurable_fst hF),
    Measure.map_apply (O.measurable_film p)
      ((measurable_fst hF).inter (b.measurableSet_region ⊤)),
    ((O.rep_pick p hF).inf (O.rep_region p hb)).len_eq,
    Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rfl

lemma marginal {F : Set (Z ⊤)} (hF : MeasurableSet F) :
    (O.pool p).map Prod.fst F = ENNReal.ofReal (len (O.pick p F)) := by
  simpa only [pool_region, O.ok.slot.self, inf_top_eq] using O.test p le_rfl hF

lemma pool_eq_of_scale {B' : Box} (hb : B ≤ B')
    {L' : Type 1} [RankLat L'] {C' : Ctx B' L'} (O' : Reading C')
    {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ {b}, b ≤ B → ∀ {F}, MeasurableSet F →
      len (O.pick p F ⊓ C.slot b) = r * len (O'.pick p F ⊓ C'.slot b)) :
    O.pool p = ENNReal.ofReal r • (O'.pool p).restrict (B.region ⊤) := by
  rw [← Measure.restrict_smul, ← O.pool_region]
  refine LayerLaw.ext_restrict_region B (fun b h' _ => ?_)
  ext F hF
  rw [Measure.restrict_smul, Measure.map_smul, Measure.smul_apply, O.test p h' hF,
    O'.test p (h'.trans hb) hF, h h' hF, ENNReal.ofReal_mul hr, smul_eq_mul]; fun_prop

lemma pool_eq {B' : Box} (hb : B ≤ B')
    {L' : Type 1} [RankLat L'] {C' : Ctx B' L'} (O' : Reading C')
    (h : ∀ {b}, b ≤ B → ∀ {F}, MeasurableSet F →
      len (O.pick p F ⊓ C.slot b) = len (O'.pick p F ⊓ C'.slot b)) :
    O.pool p = (O'.pool p).restrict (B.region ⊤) := by
  rw [O.pool_eq_of_scale p hb O' zero_le_one
      (fun h' _ hF => (h h' hF).trans (one_mul _).symm), ENNReal.ofReal_one, one_smul]


/-- Glue one reading per box into a global law. -/
lemma glue {L : Box → Type 1} [∀ B, RankLat (L B)] {C : ∀ B, Ctx B (L B)}
    (O : ∀ B, Reading (C B))
    {ρ : ℝ} (hρ : 0 < ρ) (htot : ∀ B, total (L B) = ρ * B.m)
    (h : ∀ {b B : Box}, b ≤ B → ∀ {F}, MeasurableSet F →
      len ((O B).pick p F ⊓ (C B).slot b) = len ((O b).pick p F)) :
    ∃ L : LayerLaw ⊤, ∀ B, (O B).pool p = ENNReal.ofReal ρ • L.slice (B.profile ⊤) := by
  have e := ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hρ).ne'
    ENNReal.ofReal_lt_top.ne
  obtain ⟨Q,hQ⟩ := LayerLaw.glue
    (fun B => (ENNReal.ofReal ρ)⁻¹ • (O B).pool p)
    (fun B => by
      rw [Measure.map_smul, pool_base, htot, mul_div_cancel_right₀ _ B.m_pos.ne',
        smul_smul, e, one_smul, Measure.restrict_congr_set (open_ae B)]
      rfl
      fun_prop)
    (fun B D hb => by
      rw [Measure.restrict_smul, (O B).pool_eq p hb (O D)
        (fun hb' _ hF => (h hb' hF).trans (h (hb'.trans hb) hF).symm)])
  refine ⟨Q, fun B => ?_⟩
  rw [LayerLaw.slice_box, hQ, smul_smul, mul_comm, e, one_smul]


end Reading

/-! ## Synchronization tools -/

variable {L M : Type 1} [RankLat L] [RankLat M] {B B' : Box}

/-- A closed bounded lattice relation. -/
structure Clasp (R : L → M → Prop) : Prop where
  closed : IsClosed {p : L × M | R p.1 p.2}
  bot : R ⊥ ⊥
  top : R ⊤ ⊤
  inf {x x' y y'} : R x x' → R y y' → R (x ⊓ y) (x' ⊓ y')
  sup {x x' y y'} : R x x' → R y y' → R (x ⊔ y) (x' ⊔ y')

namespace Reading

variable {C : Ctx B L} {C' : Ctx B' M} (O : Reading C) (O' : Reading C')
  (p : Stain) (R : L → M → Prop)

private lemma trim (I : Band) (a : ℝ) (s : Set ℝ) (hs : s = Iic a ∨ s = Ioi a) :
    I.Ioc ∩ s = ∅ ∨ ∃ J : Band, I.Ioc ∩ s = J.Ioc := by
  rw [Band.Ioc]
  rcases hs with rfl|rfl
  · rw [Ioc_inter_Iic]
    rcases le_or_gt (min I.hi a) I.lo with h|h
    · exact .inl (Ioc_eq_empty_of_le h)
    · exact .inr ⟨⟨_,_, h, (sub_le_sub_right (min_le_left ..) _).trans I.short⟩, rfl⟩
  · rw [Ioc_inter_Ioi]
    rcases le_or_gt I.hi (max I.lo a) with h|h
    · exact .inl (Ioc_eq_empty_of_le h)
    · exact .inr ⟨⟨_,_, h, (sub_le_sub_left (le_max_left ..) _).trans I.short⟩, rfl⟩

private lemma rep_empty {s : Set ℝ} (h : B.band.Ioc ∩ s = ∅) :
    O.D.Represents ⊥ (O.t ⁻¹' s) := by
  apply O.D.represents_bot.congr
  filter_upwards [O.ae_base] with x hx
  exact propext ⟨False.elim, fun hs =>
    show O.t x ∈ (∅ : Set ℝ) from h ▸ ⟨hx.1, hs⟩⟩

private lemma sub {s : Set ℝ} {I J : Band} (h : I.Ioc ∩ s = J.Ioc) :
    J ≤ I := Band.Ioc_subset.mp (h ▸ inter_subset_left)

private lemma rep_trim {s : Set ℝ} {I : Band} (h : B.band.Ioc ∩ s = I.Ioc) :
    O.D.Represents (C.slot {B with band := I}) (O.t ⁻¹' s) := by
  apply (O.rep_base (b := {B with band := I}) ⟨sub h, le_rfl⟩).congr
  filter_upwards [O.ae_base] with x hx
  change (O.base x ∈ I.Ioc ×ˢ Ioc 0 B.h) = _
  rw [← h]
  exact propext ⟨fun h => h.1.2, fun hs => ⟨⟨hx.1,hs⟩, hx.2⟩⟩

def Freq : Prop :=
  ∀ (a : ℝ) (s : Set ℝ), s = Iic a ∨ s = Ioi a →
    ∃ x x', O.D.Represents x (O.t ⁻¹' s) ∧ O'.D.Represents x' (O'.t ⁻¹' s) ∧ R x x'

lemma freq_of_band_eq {R : L → M → Prop} (he : B.band = B'.band) (hbot : R ⊥ ⊥)
    (hband : ∀ I : Band, I ≤ B.band → I ≤ B'.band →
      R (C.slot {B with band := I}) (C'.slot {B' with band := I})) :
    O.Freq O' R := by
  intro a s hs
  rcases trim B.band a s hs with ht|⟨I,ht⟩
  · exact ⟨_,_, O.rep_empty ht, O'.rep_empty (he ▸ ht), hbot⟩
  · exact ⟨_,_, O.rep_trim ht, O'.rep_trim (he ▸ ht), hband I (sub ht) (he ▸ sub ht)⟩

lemma freq_of_box_le {R : L → M → Prop} (he : B ≤ B')
    (hbot : ∀ y, R ⊥ y)
    (hband : ∀ b, b ≤ B → ∀ y, C'.slot b ≤ y → R (C.slot b) y) :
    O.Freq O' R := by
  intro a s hs
  have hsub : B.band.Ioc ∩ s ⊆ B'.band.Ioc ∩ s :=
    inter_subset_inter_left _ (Band.Ioc_subset.mpr he.1)
  rcases trim B'.band a s hs with ht|⟨I,ht⟩
  · rw [ht] at hsub
    exact ⟨_,_, O.rep_empty (subset_empty_iff.mp hsub), O'.rep_empty ht, hbot _⟩
  · rcases trim B.band a s hs with h|⟨J,h⟩
    · exact ⟨_,_, O.rep_empty h, O'.rep_trim ht, hbot _⟩
    · rw [ht, h] at hsub
      exact ⟨_,_, O.rep_trim h, O'.rep_trim ht, hband {B with band := J} ⟨sub h, le_rfl⟩ _
        (O'.ok.slot.mono (b := {B with band := J}) (b' := {B' with band := I})
           ⟨Band.Ioc_subset.mp hsub, he.2⟩ ⟨sub ht, le_rfl⟩)⟩

variable [Probability] {R}

lemma sync_except (hc : Clasp R) (hf : O.Freq O' R)
    {exc : Set Index} (he : exc.Finite)
    (hh : ∀ (i : Index), i ∉ exc → ∀ e, i.1.1.Good B e → i.1.1.Good B' e →
      ∀ k, R (C.hit (C.batch i) e k) (C'.hit (C'.batch i) e k))
    {F : Set (Z ⊤)} (hF : MeasurableSet F) :
    R (O.pick p F) (O'.pick p F) := by
  have sy : O.Sync O' R exc (fun _ => 0) B :=
    ⟨hc.closed, hc.bot, hc.top, hc.inf, hc.sup, hf, he, by
      intro i hi e e' heq
      rw [heq, add_zero]
      exact fun h h' _ => hh i hi e h h'⟩
  exact Probability.sync sy (p.measurable_paint hF)

lemma sync_all (hc : Clasp R) (hf : O.Freq O' R)
    (hh : ∀ (i : Index) e, i.1.1.Good B e → i.1.1.Good B' e →
      ∀ k, R (C.hit (C.batch i) e k) (C'.hit (C'.batch i) e k))
    {F : Set (Z ⊤)} (hF : MeasurableSet F) :
    R (O.pick p F) (O'.pick p F) :=
  O.sync_except O' p hc hf finite_empty (fun i _ => hh i) hF

lemma ind (P : L → Prop) (hc : IsClosed {x | P x}) (hbot : P ⊥) (htop : P ⊤)
    (hi : ∀ x y, P x → P y → P (x ⊓ y))
    (hs : ∀ x y, P x → P y → P (x ⊔ y))
    (hb : ∀ b, b ≤ B → P (C.slot b))
    {exc : Set Index} (he : exc.Finite)
    (hh : ∀ (i : Index), i ∉ exc → ∀ e, i.1.1.Good B e →
      ∀ k, P (C.hit (C.batch i) e k))
    {F : Set (Z ⊤)} (hF : MeasurableSet F) :
    P (O.pick p F) :=
  O.sync_except O p (R := fun x _ => P x)
    ⟨hc.preimage continuous_fst, hbot, htop, hi _ _, hs _ _⟩
    (O.freq_of_band_eq O rfl hbot (fun I hi _ => hb {B with band := I} ⟨hi,le_rfl⟩))
    he (fun i hi e hg _ => hh i hi e hg) hF

/-! ## Augmented context -/

section Augment

variable {f : L → M} {d : Dial} {hit : ℝ → Sig → M}
  (T : Reading (C.augment f d hit)) {r : ℝ} (hr : 0 ≤ r) (hs : Scales f r)
  (hi : ∀ x y, f (x ⊓ y) = f x ⊓ f y)
include hr hs hi

lemma pick_augment {F : Set (Z ⊤)} (hF : MeasurableSet F) :
    T.pick p F = f (O.pick p F) := by
  have hl : LipschitzWith ⟨r,hr⟩ f := by
    refine LipschitzWith.of_dist_le_mul fun x y => le_of_eq ?_
    change _ = r * dist x y
    simp only [dist_eq_d1, d1_eq, gap_eq, ← hi, hs.len_eq]
    ring
  have hc : Clasp (fun x y => y = f x) := by
    refine ⟨isClosed_eq continuous_snd (hl.continuous.comp continuous_fst), hs.bot.symm,
      hs.top.symm, ?_, ?_⟩
    · rintro x _ y _ rfl rfl; exact (hi x y).symm
    · rintro x _ y _ rfl rfl; exact ((hs.pair x y).mp (hi x y)).symm
  exact O.sync_all T p hc
    (O.freq_of_band_eq T rfl hc.bot (fun _ _ _ => rfl)) (fun _ _ _ _ _ => rfl) hF

lemma pool_augment :
    T.pool p = ENNReal.ofReal r • O.pool p := by
  rw [← O.pool_region]
  refine T.pool_eq_of_scale p le_rfl O hr ?_
  intro b _ F hF
  rw [O.pick_augment p T hr hs hi hF, ← hs.len_eq, hi]
  rfl

end Augment
end Reading

end OAI.NumberTheory.BSD.C07.Trial
