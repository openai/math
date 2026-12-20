module
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Semilocal
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Period
import OAI.NumberTheory.HeckeWeil.AR.Generation

/-!
# Calibration of radial jet generators
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Jet

open Tape First OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR Set MeasureTheory

/-- Sufficiently large width for calibration at a place and duration. -/
structure Wide (r : Nat.Primes) (t w : ℝ) (B : Box) : Prop where
  nonneg : 0 ≤ t
  gt : B.h * logPrime r + t / B.nuLo < w

variable {w t : ℝ} {A B : Box}

lemma wide (r) (ht : 0 ≤ t) (B) :
    ∀ᶠ w in Filter.atTop, Wide r t w B :=
  (Filter.eventually_gt_atTop _).mono fun _ h => ⟨ht,h⟩

namespace Wide
variable {r} (h : Wide r t w B)
include h

lemma active : B.h * logPrime r ≤ w :=
  (le_add_of_nonneg_right (div_nonneg h.nonneg B.nuLo_pos.le)).trans h.gt.le

lemma fit : B.mass ≤ w := (B.mass_le_period r).trans h.active

lemma sub (s : A ≤ B) : Wide r t w A := by
  refine ⟨h.nonneg, LT.lt.trans_le' h.gt ?_⟩
  have := (logPrime_pos r).le
  have := h.nonneg
  gcongr

lemma shrink {a} (ha : a ≤ B.h) : Wide r t w (B.band.box a) :=
  h.sub ⟨le_rfl, max_le ha B.h_nonneg⟩

end Wide

private lemma saturate {L : Type*} [RankLat L] {s x y a b : L}
    (hx : x ≤ a) (hy : y ≤ b) (hs : s ≤ x ⊔ y) (len_le : len a + len b ≤ len s) :
    x = a ∧ Disjoint x y ∧ x ⊔ y = s := by
  have h := len_mono hs
  have hx' := len_mono hx
  have hy' := len_mono hy
  have e := len_val x y
  have o := len_nonneg (x ⊓ y)
  rw [disjoint_iff, ← len_eq_zero]
  exact ⟨eq_of_len hx (by linarith), by linarith, (eq_of_len hs (by linarith)).symm⟩

namespace Page

variable {T : First} {E : Curve} {ι : Type} [Fintype ι] [DecidableEq ι]
  {p : Page T E ι} {v : T.Place}

structure Germ (p : Page T E ι) (v : T.Place) : Prop extends valid : Page.Valid p where
  good : E.Good v.1
  unram : Unram T.K v.1

/-- Calibration images in a window. -/
def ray (p : Page T E ι) (w B g) (v : T.Place) (t I P S) :=
  (T.radial (p.slice (some v.1) I P S) w v t).map (T.beta p.dim w B g v t)

lemma slice_add (p : Page T E ι) (q I P S) :
    p.slice q I P S + p.slice q I P Sᶜ = p.frame q I P :=
  funext fun _ => mask_compl ..


lemma slice_ratio_add (p : Page T E ι) (q I P S) :
    (p.slice q I P S).row.ratio + (p.slice q I P Sᶜ).row.ratio = p.dim.ratio := by
  rw [← Row.ratio_sup_add_inf]
  have r (k) := p.frame_unit q I P k
  have sup : (p.slice q I P S).row ⊔ (p.slice q I P Sᶜ).row = ⊤ := by
    funext k
    rw [Pi.sup_apply, slice_row, slice_row, Pi.compl_apply, ← rs_union, union_compl_self, rs_top (r k)]
    rfl
  have inf : (p.slice q I P S).row ⊓ (p.slice q I P Sᶜ).row = ⊥ := by
    funext k
    rw [Pi.inf_apply, slice_row, slice_row, Pi.compl_apply, ← rs_inter (r k), inter_compl_self, rs_empty]
    rfl
  rw [sup,inf, Row.ratio_top, Row.ratio_bot, add_zero]

namespace Germ

variable [T.Valid] (h : p.Germ v)
include h

lemma beta_le_pair (hw : Wide v.1 t w B) (g I P S) :
    T.beta p.dim w B g v t ≤ p.ray w B g v t I P S ⊔ p.ray w B g v t I P Sᶜ := by
  apply le_trans _ (T.radial_add v (p.slice_int ..) (p.slice_int ..) w t _)
  rw [slice_add]
  apply le_trans _ ((T.radial _ w v t).map_mono
    (T.radial_beta v h.unram hw.gt (p.unframe_int h.good I P) g))
  rw [← T.radial_mul v (p.unframe_int h.good ..) (p.frame_int ..), unframe_mul, T.radial_one]


variable [AngleAPI.{1,0}]

lemma beta_mono (hw : B.h * logPrime v.1 ≤ w) (s : A ≤ B) (g t) :
    T.beta p.dim w A g v t ≤ T.beta p.dim w B g v t := by
  have f := (B.mass_nonneg.trans (B.mass_le_period v.1)).trans hw
  rw [← T.red_slot _ v h.unram hw]
  exact (T.beta_le _ f _ _ v h.unram _).trans
    ((p.A w).red_mono v t (T.slot_mono _ f s _))

lemma ray_mono (hw : Wide v.1 t w B) (s : A ≤ B) (g I P S) :
    p.ray w A g v t I P S ≤ p.ray w B g v t I P S :=
  (T.radial ..).map_mono (h.beta_mono hw.active s g t)

lemma radial_le_red (hw : Wide v.1 t w B) (g) {M : IMat p.dim p.dim} {d}
    (hM : M.Small T.K d) :
    (T.radial M w v t).map (T.beta p.dim w B g v t) ≤
      (p.A w).red v t (T.cyl w B g M.row) := by
  let u := max w (d+w)
  have hm : M.Small T.K (u-w) := hM.mono (le_sub_iff_add_le.mpr (le_max_right ..))
  have hu : w ≤ u := le_max_left ..
  rw [T.radial_mat v h.unram hw.gt hu hm, ← T.red_slot _ v h.unram (hw.active.trans hu),
    ← T.map_slot hm hw.fit hu g]
  exact (T.mat M u w).loc_red ..


variable [JetRowThm] {P : ι → E.Point KB}

lemma calibrate (hw : Wide v.1 t w B) (g I) (hP : ∀ i, P i ∈ E.rational T.K) (S) :
    p.ray w B g v t I P S = (p.A w).red v t (T.cyl w B g (p.slice v.1 I P S).row) ∧
    Disjoint (p.ray w B g v t I P S) (p.ray w B g v t I P Sᶜ) ∧
    p.ray w B g v t I P S ⊔ p.ray w B g v t I P Sᶜ = T.beta p.dim w B g v t := by
  have f := h.small_full v.1 I hP
  apply saturate (h.radial_le_red hw g (f S)) (h.radial_le_red hw g (f Sᶜ))
    (h.beta_le_pair hw g I P S)
  rw [← T.red_slot _ v h.unram hw.active]
  simp only [Arith.len_red']
  rw [T.len_slot _ hw.fit, T.len_cyl hw.fit g (f S).good, T.len_cyl hw.fit g (f Sᶜ).good,
    ← mul_add, ← add_mul, slice_ratio_add]

lemma ray_inf_beta (hw : Wide v.1 t w B) (s : A ≤ B) (g I)
    (hP : ∀ i, P i ∈ E.rational T.K) (S) :
    p.ray w B g v t I P S ⊓ T.beta p.dim w A g v t = p.ray w A g v t I P S := by
  have d := (h.calibrate hw g I hP S).2.1.mono_right (h.ray_mono hw s ..)
  rw [← (h.calibrate (hw.sub s) g I hP S).2.2, inf_comm, sup_inf_assoc_of_le _ (h.ray_mono hw s ..),
    d.symm.eq_bot, sup_bot_eq]


variable {I : Finset ι} {U : Event ι}

lemma ray_pick (hw : Wide v.1 t w B) (g) (hP : ∀ i, P i ∈ E.rational T.K)
    (hU : IsLowerSet U) (hi : ReadsOnly U I) (a) :
    p.ray w B g v t I P (p.pick U a) =
      (p.A w).red v t (T.cyl w B g (p.rows P U a)) := by
  rw [(h.calibrate hw g I hP _).1, h.slice_pick _ hU hi hP]

lemma len_ray (hw : Wide v.1 t w B) (g) (hP : ∀ i, P i ∈ E.rational T.K)
    (hU : IsLowerSet U) (hi : ReadsOnly U I) (a) :
    len (p.ray w B g v t I P (p.pick U a)) = t * ((p.rows P U a).ratio * B.mass) := by
  rw [h.ray_pick hw g hP hU hi, Arith.len_red _ _ _ hw.nonneg,
    T.len_cyl hw.fit g (h.rows_good hP ..)]


omit h [AngleAPI] [JetRowThm] in
private lemma support {L : Type*} [RankLat L] (f : ℝ → ℝ) (x y : ℝ → L) {d : ℝ}
    (hf : Antitone f) (hd : 0 ≤ d) (hy : MonotoneOn y (Icc 0 d))
    (hx : ∀ b ∈ Ioc 0 d, x b ≤ y b)
    (inc : ∀ a b, 0 ≤ a → a < b → b ≤ d → (b-a) * f b ≤ gap (x b) (y a)) :
    (∫ b in 0..d, f b) ≤ len (⨆ b ∈ Ioc 0 d, x b) := by
  let z := ⨆ b ∈ Ioc 0 d, x b
  apply (right_bound f (fun a => len (z ⊓ y a)) hf hd _).trans
  · exact (sub_le_self _ (len_nonneg _)).trans (len_mono inf_le_left)
  intro a b ha hab hb
  rcases hab.eq_or_lt with rfl|h
  · simp
  have hm : b ∈ Ioc 0 d := ⟨ha.trans_lt h, hb⟩
  have e : x b ≤ z := le_iSup₂_of_le b hm le_rfl
  refine (inc a b ha h hb).trans ((gap_mono_left (le_inf e (hx b hm)) _).trans ?_)
  rw [gap_eq, inf_assoc, inf_eq_right.mpr (hy ⟨ha,hab.trans hb⟩ ⟨ha.trans hab,hb⟩ hab)]


lemma red_paint (hw : Wide v.1 t w B) (g) (hP : ∀ i, P i ∈ E.rational T.K)
    (hU : IsLowerSet U) (hi : ReadsOnly U I) :
    (p.A w).red v t (T.paint w B g (p.rows P U)) =
      ⨆ a ∈ Ioc 0 B.h, p.ray w (B.band.box a) g v t I P (p.pick U a) := by
  symm
  apply eq_of_len
  · refine iSup₂_le fun a ha => ?_
    rw [h.ray_pick (hw.shrink ha.2) g hP hU hi]
    exact (p.A w).red_mono v t (le_iSup₂_of_le a ha le_rfl)
  rw [Arith.len_red _ _ _ hw.nonneg, T.len_paint hw.fit g (h.portrait hP (desc hU) _),
    ← intervalIntegral.integral_of_le B.h_nonneg, ← mul_assoc,
    ← intervalIntegral.integral_const_mul]
  apply support _ _ (fun a => T.beta p.dim w (B.band.box a) g v t) _ B.h_nonneg
  · intro a _ b hb hab
    exact h.beta_mono (A := B.band.box a) (hw.shrink hb.2).active ⟨le_rfl,max_le_max hab le_rfl⟩ g t
  · intro b hb
    exact T.radial_beta v h.unram (hw.shrink hb.2).gt (p.slice_int ..) g
  · intro a b ha hab hb
    rw [gap_eq, h.ray_inf_beta (A := B.band.box a) (hw.shrink hb)
      ⟨le_rfl,max_le_max hab.le le_rfl⟩ g I hP,
      h.len_ray (hw.shrink hb) g hP hU hi,
      h.len_ray (hw.shrink (hab.le.trans hb)) g hP hU hi]
    rw [Box.mass, Box.mass, Band.h_box, Band.h_box, max_eq_left (ha.trans hab.le), max_eq_left ha,
      Band.band_box, Band.band_box]
    apply le_of_eq
    ring
  · intro a b hab
    exact mul_le_mul_of_nonneg_left
      (Row.ratio_mono (.of_forall (h.rows_le P fun _ _ => desc hU hab)))
      (mul_nonneg hw.nonneg B.ell_pos.le)

lemma red_event (hw : B.h * logPrime v.1 ≤ w) (C) {P : Labels T E ι}
    (hP : Named T P) (hU : IsLowerSet U) (t) :
    (p.A w).red v t (p.event w B C P U) =
      ⨆ g ∈ C, (p.A w).red v t (T.paint w B g (p.rows (P g) U)) := by
  let x (g : C) := T.paint w B g (p.rows (P g) U)
  have hi : iSupIndep (fun g => (p.A w).red v t (x g)) :=
    ((T.indep_red_slot p.dim v h.unram hw t).comp Subtype.val_injective).mono fun g =>
      (p.A w).red_mono v t (T.paint_le ((B.mass_le_period v.1).trans hw) g
        (h.portrait (hP g) (desc hU) _))
  simpa only [iSup_subtype, x, event] using (p.A w).red_iSup v hi

lemma red_rays (hw : Wide v.1 t w B) (C) {P : Labels T E ι}
    (hP : Named T P) (hU : IsLowerSet U) (hi : ReadsOnly U I) :
    (p.A w).red v t (p.event w B C P U) =
      ⨆ g ∈ C, ⨆ a ∈ Ioc 0 B.h, p.ray w (B.band.box a) g v t I (P g) (p.pick U a) := by
  rw [h.red_event hw.active C hP hU]
  exact iSup_congr fun g => iSup_congr fun _ => h.red_paint hw g (hP g) hU hi


end Germ

variable [T.Valid] {u : ℝ} {U : Event ι} {P : Labels T E ι}

/-- Width drop without loss on full packet at active primes; at inactive primes
the same calculation measures the loss by the joint beta deficit. -/
lemma drop_red_full [AngleAPI.{1,0}] (p : Page T E ι) (hv : Unram T.K v.1)
    (hu : 0 ≤ u) (huw : u ≤ w) (hw : B.h * logPrime v.1 ≤ w) (t) :
    ((T.drop p.dim w u).loc v t).map ((p.A w).red v t (⨆ g, T.slot p.dim w B g)) =
      ⨆ g, T.beta p.dim u B g v t := by
  rw [T.red_iSup_slot p.dim v hv hw, Pull.map_iSup]
  simp_rw [T.red_slot p.dim v hv hw, T.map_beta_drop p.dim v hv hu huw]

lemma len_drop_full [AngleAPI.{1,0}] (p : Page T E ι) (hv : Unram T.K v.1)
    (hu : B.h * logPrime v.1 ≤ u) (hw : u ≤ w) (t) :
    let x := (p.A w).red v t (⨆ g, T.slot p.dim w B g)
    len (((T.drop p.dim w u).loc v t).map x) = len x := by
  have f := (B.mass_le_period v.1).trans hu
  dsimp only
  rw [p.drop_red_full hv (B.mass_nonneg.trans f) hw (hu.trans hw)]
  simp_rw [← T.red_slot p.dim v hv hu]
  rw [← T.red_iSup_slot p.dim v hv hu, Arith.len_red', Arith.len_red',
    T.len_iSup_slot _ f, T.len_iSup_slot _ (f.trans hw)]


variable [JetRowThm]

lemma Valid.event_le_full (h : p.Valid) (hw : B.mass ≤ w) (C) (hP : Named T P) (hU : Desc U) :
    p.event w B C P U ≤ ⨆ g, T.slot p.dim w B g :=
  iSup₂_le fun g _ => le_iSup_of_le g (T.paint_le hw g (h.portrait (hP g) hU _))

lemma Valid.drop_event (h : p.Valid) (hu : B.mass ≤ u) (hw : u ≤ w)
    (C) (hP : Named T P) (hU : Desc U) :
    (T.drop p.dim w u).map (p.event w B C P U) = p.event u B C P U := by
  unfold event
  simp only [Pull.map_iSup, T.drop_paint hu hw _ (h.portrait (hP _) hU _)]

variable [AngleAPI.{1,0}]

lemma Germ.drop_red_event (h : p.Germ v) (hu : B.h * logPrime v.1 ≤ u) (hw : u ≤ w)
    (C) (hP : Named T P) (hU : Desc U) (t) :
    ((T.drop p.dim w u).loc v t).map ((p.A w).red v t (p.event w B C P U)) =
      (p.A u).red v t (p.event u B C P U) := by
  have f := (B.mass_le_period v.1).trans hu
  rw [← h.drop_event f hw C hP hU]
  apply eq_of_len ((T.drop ..).loc_red ..)
  rw [Pull.len_map_eq_of_le _ ((p.A w).red_mono v t (h.event_le_full (f.trans hw) C hP hU))
    (p.len_drop_full h.unram hu hw t), Arith.len_red', Arith.len_red']
  exact mul_le_mul_of_nonneg_left ((T.drop ..).len_map_le _) (le_max_right ..)

end Page

end OAI.NumberTheory.BSD.RADCOM.Jet
