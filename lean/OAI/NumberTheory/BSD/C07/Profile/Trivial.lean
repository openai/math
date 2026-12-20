module

public import OAI.NumberTheory.BSD.C07.Profile.API
public import OAI.NumberTheory.BSD.C04.Slot.API
import OAI.NumberTheory.BSD.C04.Slot.Extra
import OAI.NumberTheory.BSD.C03.Place.Spec
import OAI.NumberTheory.BSD.C03.LabelSpec
import OAI.NumberTheory.BSD.Prob.ThresholdAPI

/-!
# Trivial-phase masks

At each log-frequency threshold, split the slot at that threshold by
band restrictions. This gives a label; keep phase trivial. The same
splitting occurs on reductions, compatible with shift at crossings.
No fullness needed.
-/

noncomputable section

open MeasureTheory Set Filter OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR
open scoped Topology ENNReal

namespace OAI.NumberTheory.BSD.Masks.Trivial
open AC

variable {A : AC} {pr : Set Nat.Primes} (x : RDiag A pr)


/-- The cut vanishing on every sub-box whose band has property P. -/
def cut (B : Box) (w : ℝ) (P : Band → Prop) : (x.slot B w).Cut :=
  ⨅ (D : Box) (h : D ≤ B) (_ : P D.band), (x.res h w).fiber.ker

def low (t : ℝ) (I : Band) : Prop := I.hi ≤ t
def high (t : ℝ) (I : Band) : Prop := t ≤ I.lo

variable {B C : Box} {t : ℝ} {P : Band → Prop}

lemma cut_le (w : ℝ) (h : C ≤ B) (hp : P C.band) :
    cut x B w P ≤ (x.res h w).fiber.ker :=
  iInf_le_of_le C (iInf_le_of_le h (iInf_le _ hp))

lemma cut_anti (B : Box) (w : ℝ) :
    Antitone (cut x B w) := by
  intro P Q h
  refine le_iInf fun D => le_iInf fun hD => le_iInf fun hp => ?_
  exact cut_le x w hD (h _ hp)

variable [A.Tensor] {x} {V : PlaceEnv A pr} (hx : x.Pre V)
include hx

lemma map_cut_res (w : ℝ) (h : C ≤ B) (P : Band → Prop) :
    (x.res h w).fiber.map (cut x B w P) ≤ cut x C w P := by
  refine le_iInf fun D => le_iInf fun hD => le_iInf fun hp => ?_
  rw [Hom.gc, ← Hom.ker_comp, ← Bundle.Hom.comp_fiber, hx.res_comp]
  exact cut_le x w _ hp

lemma map_cut_srad (B : Box) (p : pr) {a b : ℝ} (h : a ≤ b) (P : Band → Prop) :
    (x.srad B p h).fiber.map (cut x B a P) ≤ cut x B b P := by
  refine le_iInf fun D => le_iInf fun hD => le_iInf fun hp => ?_
  rw [Hom.gc, ← Hom.ker_comp, ← Bundle.Hom.comp_fiber, hx.res_rad,
    Bundle.Hom.comp_fiber, Hom.ker_comp]
  exact (cut_le x a hD hp).trans ((x.res hD a).fiber.comap_mono bot_le)

/-! ## Splitting -/

variable [SlotAPI]

abbrev spec (x : RDiag A pr) (V : PlaceEnv A pr) (B : Box) (w : ℝ) (P : Band → Prop)
    (p : pr) (d : ℝ) :=
  (V.place p).spec d (x.slot B w) (cut x B w P)

lemma spec_le (w : ℝ) (hp : P C.band) (h : C ≤ B) (p : pr) (d : ℝ) :
    spec x V B w P p d ≤ ((x.res h w).red (V.place p) d).ker := by
  refine ((V.place p).spec_mono d _ (cut_le x w h hp)).trans ?_
  rw [← Hom.comap_bot, (V.place p).spec_comap_of_surjective d _
    (hx.res_fiber_surjective h w) (hx.res_red_surjective p h w d), Place.spec_bot]
  exact le_rfl

/-- Converse criterion at P. -/
def Detect (x : RDiag A pr) (V : PlaceEnv A pr) (B : Box) (w : ℝ) (P : Band → Prop) : Prop :=
  ∀ (p : pr) (d : ℝ) X,
    (∀ (D : Box) (_ : P D.band) (h : D ≤ B),
      X ≤ ((x.res h w).red (V.place p) d).ker) →
    X ≤ spec x V B w P p d

omit hx [SlotAPI] in
lemma vanishes_nowhere (x : RDiag A pr) (V : PlaceEnv A pr) (w : ℝ)
    (h : ∀ D : Box, D ≤ B → ¬P D.band) :
    cut x B w P = ⊤ ∧ Detect x V B w P := by
  have eq : cut x B w P = ⊤ :=
    top_unique (le_iInf fun D => le_iInf fun hD => le_iInf fun hp => (h D hD hp).elim)
  simp [eq, Detect, spec]

lemma vanishes_max (w : ℝ) (h : C ≤ B) (hp : P C.band)
    (hg : ∀ D : Box, D ≤ B → P D.band → D ≤ C) :
    cut x B w P = (x.res h w).fiber.ker ∧ Detect x V B w P := by
  have eq : cut x B w P = _ := (cut_le x w h hp).antisymm (by
    refine le_iInf fun D => le_iInf fun hD => le_iInf fun h' => ?_
    rw [← hx.res_comp (hg D hD h') h, Bundle.Hom.comp_fiber, Hom.ker_comp]
    exact (x.res h w).fiber.comap_mono bot_le)
  refine ⟨eq, fun p d X hX => ?_⟩
  unfold spec
  rw [eq, ← Hom.comap_bot, (V.place p).spec_comap_of_surjective d _
    (hx.res_fiber_surjective h w) (hx.res_red_surjective p h w d), Place.spec_bot]
  exact hX C hp h

lemma vanishes_self (w : ℝ) (hp : P B.band) :
    cut x B w P = ⊥ ∧ Detect x V B w P := by
  simpa [hx.res_id] using vanishes_max hx w le_rfl hp (fun _ h _ => h)

omit hx [SlotAPI] in
lemma ker_inf {S : Stage} {X Y Z : S.Obj} {f : X ⟶ₒ Y} {g : X ⟶ₒ Z}
    (hf : Function.Injective (f.prod g)) : f.ker ⊓ g.ker = ⊥ := by
  rw [← Hom.ker_eq_bot.mpr hf]
  ext a
  simp [Hom.mem_ker]
  symm
  exact Prod.mk.injEq _ _ _ _ ▸ Iff.rfl

lemma len_ker_res (w : ℝ) (h : C ≤ B) :
    len (x.res h w).fiber.ker = x.rho * (B.m - C.m) := by
  rw [mul_sub, ← hx.slot_rank B w, ← hx.slot_rank C w, eq_sub_iff_add_eq, add_comm, ← eq_sub_iff_add_eq]
  change len ⊤ = len ⊤ - _
  rw [← gap_of_ge le_top, ← Hom.comap_bot, ← Hom.gap_map, Hom.map_top,
    Hom.range_eq_top.mpr (hx.res_fiber_surjective h w), gap_of_ge bot_le, len_bot, sub_zero]

structure Split (x : RDiag A pr) (V : PlaceEnv A pr) (B : Box) (w t : ℝ) : Prop where
  inf : cut x B w (low t) ⊓ cut x B w (high t) = ⊥
  sup : cut x B w (low t) ⊔ cut x B w (high t) = ⊤
  length : len (cut x B w (low t)) =
    x.rho * (B.h * max (B.band.hi - max t B.band.lo) 0)
  spec_inf (p : pr) (d : ℝ) : spec x V B w (low t) p d ⊓ spec x V B w (high t) p d = ⊥
  lo : Detect x V B w (low t)
  hi : Detect x V B w (high t)

lemma splitAt (B : Box) (w t : ℝ) : Split x V B w t := by
  rcases le_or_gt t B.band.lo with h|h
  · obtain ⟨hl, dl⟩ := vanishes_nowhere (B := B) (P := low t) x V w fun D hD =>
      ((h.trans hD.1.1).trans_lt D.band.lt).not_ge
    obtain ⟨hr, dr⟩ := vanishes_self hx w (show high t B.band from h)
    refine ⟨by simp [hl, hr], by simp [hl, hr], ?_, by simp [spec, hr], dl, dr⟩
    rw [hl, max_eq_right h, max_eq_left (sub_nonneg.mpr B.band.lt.le)]
    exact hx.slot_rank B w
  rcases le_or_gt B.band.hi t with g|g
  · obtain ⟨hl, dl⟩ := vanishes_self hx w (show low t B.band from g)
    obtain ⟨hr, dr⟩ := vanishes_nowhere (B := B) (P := high t) x V w fun D hD =>
      (D.band.lt.trans_le (hD.1.2.trans g)).not_ge
    refine ⟨by simp [hl, hr], by simp [hl, hr], ?_, by simp [spec, hl], dl, dr⟩
    rw [hl, len_bot, max_eq_left h.le, max_eq_right (sub_nonpos.mpr g), mul_zero, mul_zero]
  let L : Box := ⟨⟨_, _, h, (sub_le_sub_right g.le _).trans B.band.short⟩, B.h, B.pos⟩
  let R : Box := ⟨⟨_, _, g, (sub_le_sub_left h.le _).trans B.band.short⟩, B.h, B.pos⟩
  have l : L ≤ B := ⟨⟨le_rfl, g.le⟩, le_rfl⟩
  have r : R ≤ B := ⟨⟨h.le, le_rfl⟩, le_rfl⟩
  have lp : low t L.band := le_rfl
  have rp : high t R.band := le_rfl
  obtain ⟨hl, dl⟩ := vanishes_max hx w l lp fun _ hD hp => ⟨⟨hD.1.1, hp⟩, hD.2⟩
  obtain ⟨hr, dr⟩ := vanishes_max hx w r rp fun _ hD hp => ⟨⟨hp, hD.1.2⟩, hD.2⟩
  have ha : L.Apart R := Or.inl le_rfl
  have hm : L.m + R.m = B.m := by simp only [Box.m, L, R, Band.ell]; ring
  have hb : cut x B w (low t) ⊓ cut x B w (high t) = ⊥ := by
    rw [hl, hr]
    exact ker_inf (hx.res_prod_fiber_bijective l r ha hm w).1
  refine ⟨hb, ?_, ?_, ?_, dl, dr⟩
  · apply len_eq_total.mp
    have he := len_val (cut x B w (low t)) (cut x B w (high t))
    rw [hb, len_bot, zero_add] at he
    apply Eq.trans _ (hx.slot_rank B w).symm
    rw [he, hl, hr, len_ker_res hx, len_ker_res hx, ← hm]; ring
  · rw [hl, max_eq_left h.le, max_eq_left (sub_nonneg.mpr g.le), len_ker_res hx,
      ← hm, add_sub_cancel_left]
    rfl
  · intro p d
    exact bot_unique ((inf_le_inf (spec_le hx w lp l p d) (spec_le hx w rp r p d)).trans_eq
      (ker_inf (hx.res_prod_red_bijective l r ha hm p w d).1))

/-! ## Crossing -/

lemma cross_le {p : pr} {i : ℤ} {d : ℝ} (hc : CrossAt p i d B C)
    {Q : Band → Prop} (hpq : ∀ I, Q I → P (I.shift (-(i * logp p))))
    (w : ℝ) (hd : Detect x V C w Q) :
    (x.cross (V.place p) d B C w).map (spec x V B w P p d) ≤ spec x V C w Q p d := by
  refine hd p d _ fun D hq hDC => ?_
  let E : Box := ⟨D.band.shift (-(i * logp p)), B.h, B.pos⟩
  have hEB : E ≤ B := by
    refine ⟨?_, le_rfl⟩
    rw [← Band.shift_le_shift (t := (i * logp p)), ← hc.band]
    simpa [E] using hDC.1
  have hc' : CrossAt p i d E D := by
    refine ⟨by simp [E], hDC.2.trans_lt hc.lt, hc.le.trans ?_⟩
    refine mul_le_mul ?_ (sub_le_sub_left hDC.2 E.h)
      (sub_nonneg.mpr hc.lt.le) (mul_nonneg (logp_pos p).le
        (le_min E.band.lower_pos.le D.band.lower_pos.le))
    exact mul_le_mul_of_nonneg_left
      (min_le_min (Band.lower_anti hEB.1) (Band.lower_anti hDC.1)) (logp_pos p).le
  rw [Hom.gc, ← Hom.ker_comp, hx.cross_res_sq hEB hDC (hx.hasCross p hc.spec)
    (hx.hasCross p hc'.spec), Hom.ker_comp]
  exact (spec_le hx w (hpq _ hq) hEB p d).trans ((x.res hEB w).red _ _ |>.comap_mono bot_le)

/-! ## Threshold label -/

def pair (hx : x.Pre V) (B : Box) (w t : ℝ) : Cell (x.slot B w).Cut :=
  ⟨_, _, (splitAt hx B w t).inf, (splitAt hx B w t).sup⟩

def lab (hx : x.Pre V) (B : Box) (w : ℝ) : Label (x.slot B w).Cut ℝ :=
  Label.ofThreshold (pair hx B w)

lemma cell_lab (B : Box) (w t : ℝ) :
    (lab hx B w).cell (Ioi t) = pair hx B w t := by
  have eq : ∀ s, len (pair hx B w s).yes = _ :=
    fun s => (splitAt hx B w s).length
  refine Label.ofThreshold_cell_Ioi ?_ ?_ ?_ t ?_
  · exact fun a b h => ⟨cut_anti x B w fun _ hp => le_trans hp h,
      cut_anti x B w fun _ hp => h.trans hp⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_le_atBot B.band.lo] with s hs
    rw [eq, max_eq_right hs, max_eq_left (sub_nonneg.mpr B.band.lt.le)]
    exact hx.slot_rank B w
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop B.band.hi] with s hs
    rw [eq, max_eq_right (sub_nonpos.mpr (hs.trans (le_max_left _ _))), mul_zero, mul_zero]
  · simp_rw [eq]
    apply Continuous.continuousWithinAt
    fun_prop

lemma res (h : C ≤ B) (w : ℝ) :
    (lab hx B w).Intertwines (x.res h w).fiber (lab hx C w) := by
  apply Label.intertwines_of_generateFrom (borel_eq_generateFrom_Ioi ℝ)
  rintro _ ⟨t, rfl⟩
  rw [cell_lab, cell_lab]
  exact ⟨map_cut_res hx w h _, map_cut_res hx w h _⟩

lemma srad (B : Box) (p : pr) {a b : ℝ} (h : a ≤ b) :
    (lab hx B a).Intertwines (x.srad B p h).fiber (lab hx B b) := by
  apply Label.intertwines_of_generateFrom (borel_eq_generateFrom_Ioi ℝ)
  rintro _ ⟨t, rfl⟩
  rw [cell_lab, cell_lab]
  exact ⟨map_cut_srad hx B p h _, map_cut_srad hx B p h _⟩

lemma specializes (p : pr) (B : Box) (w : ℝ) :
    (lab hx B w).Specializes (V.place p) (x.slot B w) := by
  apply Label.specializes_of_generateFrom (borel_eq_generateFrom_Ioi ℝ)
  rintro _ ⟨t, rfl⟩
  rw [Label.proj, cell_lab, Place.regular_proj_iff]
  exact (splitAt hx B w t).spec_inf p

lemma lab_cross [A.TorsionComplete] {p : pr} {i : ℤ} {d : ℝ}
    (hc : CrossAt p i d B C) (w : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    (x.cross (V.place p) d B C w).map
      ((V.place p).spec _ _ ((lab hx B w).cell ((· + i * logp p) ⁻¹' s)).no) ≤
    (V.place p).spec _ _ ((lab hx C w).cell s).no := by
  have hm : Measurable (· + i * logp p) := measurable_id'.add_const _
  have hp := (specializes hx p B w).push d
  have hq := (specializes hx p C w).push d
  suffices h :
      (((lab hx B w).spec (V.place p) d _).map (· + i * logp p)).Intertwines
        ((V.place p).wrapRHom _ _ _ _ (x.cross (V.place p) d B C w))
        ((lab hx C w).spec (V.place p) d _) by
    have he := (h.cell s).2
    rw [Label.cell_map _ hm hs, hp.no, hq.no] at he
    exact he
  apply Label.intertwines_of_generateFrom (borel_eq_generateFrom_Ioi ℝ)
  rintro _ ⟨t, rfl⟩
  rw [Label.cell_map _ hm measurableSet_Ioi,
    show (· + i * logp p) ⁻¹' (Ioi t) = Ioi (t - i * logp p) by ext; simp [sub_lt_iff_lt_add]]
  constructor
  · rw [← Label.ev, ← Label.ev, hp.ev, hq.ev, Label.ev, Label.ev, cell_lab, cell_lab]
    exact cross_le hx hc (P := low (t - i * logp p))
      (by simp [low, sub_eq_add_neg]) w (splitAt hx C w t).lo
  · rw [hp.no, hq.no, cell_lab, cell_lab]
    exact cross_le hx hc (P := high (t - i * logp p))
      (by simp [high, sub_eq_add_neg]) w (splitAt hx C w t).hi

lemma mass_lab (B : Box) (w : ℝ) :
    (lab hx B w).mass = ENNReal.ofReal x.rho •
      (((LayerLaw.haar ⊥).project (B.profile ⊥)).map Z.t) := by
  refine Measure.ext_of_generateFrom_of_iUnion _ (fun n => Ioi (-(n : ℝ)))
    (borel_eq_generateFrom_Ioi ℝ) isPiSystem_Ioi ?_ (fun _ => ⟨_, rfl⟩)
    (fun _ => measure_ne_top _ _) ?_
  · exact eq_univ_of_forall fun t => mem_iUnion.mpr <| (exists_nat_gt (-t)).imp
      fun _ h => mem_Ioi.mpr (by simpa using neg_lt_neg h)
  · rintro _ ⟨t, rfl⟩
    rw [← ofReal_measureReal, ← Label.len_ev, Label.ev, cell_lab, pair,
      (splitAt hx B w t).length, ENNReal.ofReal_mul x.rho_nonneg, ENNReal.ofReal_mul B.pos.le,
      LayerLaw.map_t_project_box, Measure.smul_apply, Measure.smul_apply,
      Measure.restrict_apply measurableSet_Ioi, Band.Ioo, Ioi_inter_Ioo, Real.volume_Ioo]
    simp [ENNReal.ofReal_max, smul_eq_mul]

/-! ## Masks -/

def masks (hx : x.Pre V) : Masks x ⊥ where
  law := LayerLaw.haar ⊥
  label B w := (lab hx B w).map Z.e

lemma raw [A.TorsionComplete] : (masks hx).Raw (Rot.trivial V) where
  pre := hx
  res h w := (res hx h w).map Z.continuous_e.measurable
  srad B p _ _ h := (srad hx B p h).map Z.continuous_e.measurable
  len_part B w F hF := by
    have he : Z.t ⁻¹' (Z.e ⁻¹' F) = F := by
      ext z
      rw [mem_preimage, mem_preimage, show Z.e z.t = z by exact Z.ext rfl (Subsingleton.elim ..)]
    rw [part, masks, Label.ev_map _ Z.continuous_e.measurable hF, Label.len_ev,
      Measure.real, mass_lab, Measure.smul_apply, Measure.map_apply Z.continuous_t.measurable
      (Z.continuous_e.measurable hF), he, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal x.rho_nonneg]
    rfl
  split_spec p B w d F hF := (specializes hx p B w).map Z.continuous_e.measurable d F hF
  align p i d B C hc w e F hF := by
    let z := (Rot.trivial V).α p e ^ i
    have he : Z.e ⁻¹' ((· * z) ⁻¹' F) = (· + i * logp p) ⁻¹' (Z.e ⁻¹' F) := by
      ext t
      simp only [mem_preimage]
      rw [show Z.e t * z = Z.e (t + i * logp p) from Z.ext (by simp [z]) (Subsingleton.elim ..)]
    have hs : MeasurableSet ((· * z) ⁻¹' F) := (measurable_id'.mul_const z) hF
    apply e.slice.gap_of_le
    simp only [specMask, mask, masks]
    rw [Label.cell_map _ Z.continuous_e.measurable hs, Label.cell_map _ Z.continuous_e.measurable hF,
      he]
    exact lab_cross hx hc w (Z.continuous_e.measurable hF)

end OAI.NumberTheory.BSD.Masks.Trivial

namespace OAI.NumberTheory.BSD.Masks

lemma sep_bot [GenericAPI] {A : AC} [A.Tensor] {pr} {V : PlaceEnv A pr} {x : RDiag A pr}
    {M : Masks x ⊥} (h : M.Base V) :
    M.Sep := by
  intro F U _ _ hFU I
  rcases F.eq_empty_or_nonempty with rfl | ⟨g, hg⟩
  · refine ⟨0, fun B _ => ⟨0, ?_, fun z => Profile.nonneg _ _, Profile.lsc_zero,
      h.cost.slotGood_zero _, by simp [h.cost.slotCost_zero]⟩⟩
    intro z
    simp [Profile.cut_apply]
  have hU : U = univ := eq_univ_of_forall fun g' => Subsingleton.elim g g' ▸ hFU hg
  obtain ⟨K, hK⟩ := h.pre.degree_bound
  refine ⟨(Real.exp I.ell - 1) * (I.ell + K * Real.log (2 / I.ell)), fun B hell =>
    ⟨_, Profile.cut_le _ _, ?_, B.profile_lsc _, h.cost.slotGood_box B, ?_⟩⟩
  · intro z
    simp [hU, Profile.cut_apply]
  · rw [h.cost.slotCost_box, ← hell]
    refine (hK B _).trans_eq ?_
    rw [Box.budget, Box.M, Box.m, ← (eq_div_iff B.band.lower_pos.ne').mp B.band.exp_ell]
    ring

public theorem trivialAPI [SlotAPI] [GenericAPI] [EqDistBot] : TrivialAPI where
  exists_masks hx := by
    have h := Trivial.raw hx
    exact ⟨_, ⟨⟨h, sep_bot h.toBase⟩, Rot.trivial_eqDist _⟩⟩

end OAI.NumberTheory.BSD.Masks
