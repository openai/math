module

public import OAI.NumberTheory.BSD.C07.Profile.API
public import OAI.NumberTheory.BSD.C04.Slot.API
import OAI.NumberTheory.BSD.C03.LabelSpec
import OAI.NumberTheory.BSD.C03.Place.Spec
import OAI.NumberTheory.BSD.C03.Place.SpecShift
import OAI.NumberTheory.BSD.C07.Profile.Tape
import OAI.NumberTheory.BSD.Cat.LinkCut
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Actual kernels
-/

noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.Masks
open AC

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes}
    {x : RDiag A pr} {V : PlaceEnv A pr} {G : PhaseGroup}
    {M : Masks x G}

namespace Special

variable (h : M.Special V) (p : pr)
include h

/-! ## Specialization and profile lattice -/

variable [GenericAPI]

private theorem anti (d : ℝ) (B : Box) (w : ℝ) :
    Antitone (M.specKer (V.place p) d B w) :=
  fun _ _ hle => (V.place p).spec_mono _ _ (h.slot.slotKer_anti _ _ hle)

variable [A.TorsionComplete]

section

variable (d : ℝ) (B : Box) (w : ℝ)

private theorem split (P : Profile G) (F : Set (Z G)) :
    (M.specKer (V.place p) d B w P ⊓ M.specPart (V.place p) d B w F) ⊔
      (M.specKer (V.place p) d B w P ⊓ M.specMask (V.place p) d B w F) =
        M.specKer (V.place p) d B w P := by
  have hs : (M.label B w).Specializes (V.place p) (x.slot B w) := h.split_spec p B w
  have hs' := hs.adapted d F
  have hh := hs'.preserves ((V.place p).specL_grade d _) (h.slot.preserves_slotKer B w P F)
  rw [Cell.Preserves, hs'.yes, hs'.no] at hh
  apply ((V.place p).wrapR d (x.slot B w)).injective
  rw [map_sup, map_inf, map_inf]
  exact hh

private theorem inf_part (P : Profile G) (F : Set (Z G)) :
    M.specKer (V.place p) d B w P ⊓ M.specPart (V.place p) d B w F =
      (V.place p).spec d _ (M.slotKer B w P ⊓ M.part B w F) := by
  have hs : (M.label B w).Specializes (V.place p) (x.slot B w) := h.split_spec p B w
  apply ((V.place p).wrapR d (x.slot B w)).injective
  rw [map_inf]
  exact ((hs.adapted d F).inf_yes ((V.place p).specL_grade d _)
    (h.slot.preserves_slotKer B w P F)).symm

private theorem sp_inf (P Q : Profile G) :
    M.specKer (V.place p) d B w (P ⊓ Q) =
      M.specKer (V.place p) d B w P ⊔ M.specKer (V.place p) d B w Q := by
  refine le_antisymm ?_
    (sup_le (h.anti p d B w inf_le_left) (h.anti p d B w inf_le_right))
  let F := {z | P z ≤ Q z}
  have hF : MeasurableSet F := measurableSet_le P.measurable Q.measurable
  rw [← h.split p d B w (P ⊓ Q) F]
  apply sup_le_sup
  · rw [h.inf_part p]
    apply (V.place p).spec_mono
    apply h.slot.local_slotKer B w hF
    exact fun _ hz => le_inf le_rfl hz
  · rw [show M.specMask (V.place p) d B w F = M.specPart (V.place p) d B w Fᶜ by
      rw [specMask, mask, Label.no_cell _ hF],
      h.inf_part p]
    apply (V.place p).spec_mono
    apply h.slot.local_slotKer B w hF.compl
    exact fun _ hz => le_inf (le_of_not_ge hz) le_rfl

private theorem sp_sup (P Q : Profile G) :
    M.specKer (V.place p) d B w (P ⊔ Q) =
      M.specKer (V.place p) d B w P ⊓ M.specKer (V.place p) d B w Q := by
  have f := congrArg ((V.place p).wrapR d (x.slot B w)) (h.sp_inf p d B w P Q)
  rw [map_sup] at f
  unfold specKer at f ⊢
  rw [h.slot.slotKer_inf] at f
  rw [h.slot.slotKer_sup]
  apply ((V.place p).wrapR d (x.slot B w)).injective
  rw [map_inf]
  exact ((V.place p).specL_grade d (x.slot B w)).inf_iff_sup.mpr f

end

omit [A.TorsionComplete] in
private theorem sp_zero (d : ℝ) (B : Box) (w : ℝ) : M.specKer (V.place p) d B w 0 = ⊤ := by
  rw [specKer, h.slot.slotKer_zero, (V.place p).spec_top]

omit [A.TorsionComplete] in
private theorem sp_box (d : ℝ) (B : Box) (w : ℝ) :
    M.specKer (V.place p) d B w (B.profile G) = ⊥ := by
  rw [specKer, h.slot.slotKer_box, (V.place p).spec_bot]

variable [SlotAPI]

omit [A.TorsionComplete] in
private theorem comap_res {B C : Box} (hle : C ≤ B) (d w : ℝ) (P : Profile G) :
    ((x.res hle w).red (V.place p) d).comap (M.specKer (V.place p) d C w P) =
      M.specKer (V.place p) d B w (P ⊓ C.profile G) := by
  unfold specKer
  rw [← h.slot.comap_res hle]
  exact ((V.place p).spec_comap_of_surjective d _ (h.pre.res_fiber_surjective hle w)
    (h.pre.res_red_surjective p hle w d) _).symm

private theorem map_res {B C : Box} (hle : C ≤ B) (d w : ℝ) (P : Profile G) :
    ((x.res hle w).red (V.place p) d).map (M.specKer (V.place p) d B w P) =
      M.specKer (V.place p) d C w P := by
  have sur := Hom.map_comap_of_surjective (h.pre.res_red_surjective p hle w d)
  have he := h.comap_res p hle d w (C.profile G)
  rw [h.sp_box, inf_idem] at he
  rw [← sur (M.specKer (V.place p) d C w P), h.comap_res, h.sp_inf, ← he,
    Hom.map_sup, sur, sup_bot_eq]

omit [A.TorsionComplete] in
private theorem comap_srad (B : Box) {q : pr} (hne : q ≠ p) {a b : ℝ} (hle : a ≤ b) (d : ℝ)
    (P : Profile G) :
    ((x.srad B q hle).red (V.place p) d).comap (M.specKer (V.place p) d B b P) =
      M.specKer (V.place p) d B a P := by
  unfold specKer
  rw [← h.slot.comap_srad B q hle]
  exact ((V.place p).spec_comap_of_surjective d _ (h.pre.sharp B q hle).bijective.2
    (h.pre.srad_red_bijective B hne hle d).2 _).symm

/-! ## Actual kernels -/

omit h [GenericAPI] [SlotAPI] in
private theorem le_actual (M : Masks x G) (v : A.Place) (d w : ℝ) (P : Profile G)
    (X : (v.R d (x.tape w)).Cut) :
    X ≤ M.actualKer v d w P ↔ M.IsActual v d w P X := by
  let k (B : Box) := ((x.eval B w).red v d).comap (M.specKer v d B w P)
  let φ := v.wrapR d (x.tape w)
  have hg : IsGreatest {Y | M.IsActual v d w P Y} (M.actualKer v d w P) := by
    apply Classical.epsilon_spec
    let Z := ⨅ B, φ (k B)
    exact ⟨φ.symm Z, fun B => φ.symm_apply_le.mpr (iInf_le _ B),
      fun _ a => φ.le_symm_apply.mpr (le_iInf fun B => φ.monotone (a B))⟩
  exact ⟨fun hx B => hx.trans (hg.1 B), fun a => hg.2 a⟩

omit [SlotAPI] in
private theorem actual_sup (d w : ℝ) (P Q : Profile G) :
    M.actualKer (V.place p) d w (P ⊔ Q) =
      M.actualKer (V.place p) d w P ⊓ M.actualKer (V.place p) d w Q := by
  refine eq_of_forall_le_iff fun X => ?_
  rw [le_inf_iff, le_actual, le_actual, le_actual, IsActual, IsActual, IsActual, ← forall_and]
  refine forall_congr' fun B => ?_
  rw [← le_inf_iff, ← Hom.comap_inf]
  have e := h.sp_sup p d B w P Q
  unfold specKer at e
  rw [e]

omit [SlotAPI] in
private theorem actual_anti (d w : ℝ) : Antitone (M.actualKer (V.place p) d w) :=
  fun P Q hPQ => inf_eq_right.mp ((h.actual_sup p d w P Q).symm.trans
    (congrArg _ (sup_eq_right.mpr hPQ)))

private theorem actual_single (d w : ℝ) {B : Box} {P : Profile G}
    (hP : P ≤ B.profile G) :
    M.actualKer (V.place p) d w P =
      ((x.eval B w).red (V.place p) d).comap (M.specKer (V.place p) d B w P) := by
  refine le_antisymm ((le_actual M ..).mp le_rfl B) ((le_actual M ..).mpr fun C => ?_)
  refine one_box (fun D Q => ((x.eval D w).red (V.place p) d).comap
    (M.specKer (V.place p) d D w Q))
    (fun D => (Hom.comap_mono _).comp_antitone (h.anti p d D w)) ?_ ?_ hP C
  · intro D
    rw [h.sp_zero, Hom.comap_top]
  · intro D E he Q
    rw [← h.pre.res_eval he w, Bundle.Hom.red_comp, Hom.comp_comap, h.comap_res]

private theorem actual_zero (d w : ℝ) : M.actualKer (V.place p) d w 0 = ⊤ := by
  have hz : 0 ≤ (default : Box).profile G := Profile.nonneg _
  rw [h.actual_single p d w hz, h.sp_zero, Hom.comap_top]

private theorem comap_trad {q : pr} (hne : q ≠ p) {a b : ℝ} (hle : a ≤ b) (d : ℝ)
    (P : Profile G) :
    ((x.trad q hle).red (V.place p) d).comap (M.actualKer (V.place p) d b P) =
      M.actualKer (V.place p) d a P := by
  induction P using Profile.induction_one_box with
  | hs ih₁ ih₂ => rw [h.actual_sup, h.actual_sup, Hom.comap_inf, ih₁, ih₂]
  | hb B P hP =>
    rw [h.actual_single p d _ hP, h.actual_single p d _ hP, ← Hom.comp_comap,
      ← Bundle.Hom.red_comp, h.pre.eval_rad, Bundle.Hom.red_comp, Hom.comp_comap,
      h.comap_srad p B hne]

omit h [GenericAPI] [SlotAPI] in
private theorem shorter (M : Masks x G) (v : A.Place)
    {a b : ℝ} (hle : a ≤ b) (w : ℝ) (P : Profile G) :
    (v.shorter hle (x.tape w).obj).map (M.actualKer v b w P) ≤ M.actualKer v a w P := by
  rw [le_actual]
  intro B
  have hb := (Hom.gc _ _ _).mpr ((le_actual M v b w P _).mp le_rfl B)
  rw [← Hom.gc, ← Hom.comp_map, ← v.shorter_spec hle]
  have sq : ((x.eval B w).red v a).comp (v.shorter hle _) =
      (v.shorter hle _).comp ((x.eval B w).red v b) :=
    (v.shorter_natural hle _).symm
  rw [sq, Hom.comp_map]
  exact Hom.map_mono _ hb

private theorem earlier
    {s r t : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) (ht : t = s + r)
    (w : ℝ) (P : Profile G) :
    ((V.place p).earlier hs hr ht (x.tape w).obj).comap (M.actualKer (V.place p) t w P) =
      ((V.place p).SH (-s)).cut (M.actualKer (V.place p) r w P) := by
  induction P using Profile.induction_one_box with
  | hs ih₁ ih₂ => rw [h.actual_sup, h.actual_sup, Hom.comap_inf, ih₁, ih₂, AddFun.cut_inf]
  | hb B P hP =>
    have sq : ((x.eval B w).red (V.place p) t).comp ((V.place p).earlier hs hr ht _) =
        ((V.place p).earlier hs hr ht _).comp
          (((V.place p).SH (-s)).map ((x.eval B w).red (V.place p) r)) :=
      ((V.place p).earlier_natural hs hr ht _).symm
    rw [h.actual_single p _ _ hP, h.actual_single p _ _ hP,
      ← Hom.comp_comap, sq, Hom.comp_comap, specKer, (V.place p).earlier_comap_spec, AddFun.cut_comap]

/-! ## Increment and wide formulas -/

private theorem incr (e : (V.place p).Eval) (d w : ℝ) {P Q : Profile G} (hle : P ≤ Q) :
    e.slice.len (M.actualKer (V.place p) d w P) - e.slice.len (M.actualKer (V.place p) d w Q) ≤
      max d 0 * x.rho * (M.law.mass Q - M.law.mass P) := by
  have ht := (V.place p).isLocal_R d (x.tape w)
  refine incr_all M.law _ (fun S => e.slice.len (M.actualKer (V.place p) d w S)) ?_ ?_ hle
  · intro R S
    rw [h.actual_sup, ← e.slice.len_val ht]
    exact add_le_add le_rfl (e.slice.len_mono ht (sup_le
      (h.actual_anti p d w inf_le_left)
      (h.actual_anti p d w inf_le_right)))
  · intro B R S hrs hS
    have hR := hrs.trans hS
    rw [← e.slice.gap_of_ge (h.actual_anti p d w hrs),
      h.actual_single p d w hR, h.actual_single p d w hS]
    refine (e.slice.gap_comap_le ht ((V.place p).isLocal_R d (x.slot B w)) _ _ _).trans ?_
    rw [e.slice.gap_of_ge (h.anti p d B w hrs), specKer, specKer,
      (V.place p).eval_len_spec, (V.place p).eval_len_spec,
      mul_assoc, mul_sub x.rho, ← h.slot.colen_slotKer w hS, ← h.slot.colen_slotKer w hR,
      sub_sub_sub_cancel_left, mul_sub]

omit h [GenericAPI] [A.TorsionComplete] [SlotAPI] in
private theorem wide_m {B : Box} {w : ℝ} (hw : B.h * logp p ≤ w) : B.m ≤ w :=
  (mul_le_mul_of_nonneg_left (B.band.ell_le_logp p) B.pos.le).trans hw

private theorem wide (d : ℝ) {B : Box} {w : ℝ} (hw : B.h * logp p ≤ w)
    {P : Profile G} (hP : P ≤ B.profile G) :
    M.actualKer (V.place p) d w P = (V.place p).spec d (x.tape w) (M.tapeKer w P) := by
  rw [h.actual_single p d w hP, h.tape.tapeKer_one_box w hP]
  exact ((V.place p).spec_comap_of_surjective d _
    (h.pre.eval_fiber_surjective (wide_m p hw))
    (h.pre.eval_red_surjective p hw d) _).symm

/-! ## Assembly -/

private theorem actualResults :
    M.ActualResults p (V.place p) where
  specKer_anti := h.anti p
  specKer_sup := h.sp_sup p
  specKer_inf := h.sp_inf p
  split_specKer := h.split p
  comap_res := h.comap_res p
  map_res := h.map_res p
  comap_srad := h.comap_srad p
  le_actualKer := le_actual M _
  map_eval_le _ _ _ B := (Hom.gc _ _ _).mpr ((le_actual M ..).mp le_rfl B)
  spec_le_actualKer _ _ _ := (le_actual M ..).mpr (M.isActual_spec _ _ _ _)
  actualKer_zero := h.actual_zero p
  actualKer_sup := h.actual_sup p
  actualKer_anti := h.actual_anti p
  actualKer_one_box := h.actual_single p
  actualKer_mask d w B F hF := by
    rw [h.actual_single p d w ((B.profile G).cut_le F), specKer, h.slot.slotKer_mask B w hF]
  actualKer_box d w _ := by rw [h.actual_single p d w le_rfl, h.sp_box, Hom.comap_bot]
  comap_trad := h.comap_trad p
  map_shorter_le := shorter M _
  comap_earlier := h.earlier p
  incr_actualKer_le e d w _ _ hle := by
    rw [← mul_assoc]
    exact h.incr p e d w hle
  d1_actualKer_le e d w P Q := by
    rw [← mul_assoc]
    refine le_trans ?_ (incr_dist M.law _
      (fun S => e.slice.len (M.actualKer (V.place p) d w S)) (h.incr p e d w) P Q)
    rw [e.slice.d1_eq, e.slice.gap_eq, e.slice.gap_eq, inf_comm, h.actual_sup, inf_comm]
    cash only
  colen_actualKer e d _ w hw _ hP := by
    rw [h.wide p d hw hP, ← e.slice.len_top ((V.place p).isLocal_R d (x.tape w)),
      ← (V.place p).spec_top d (x.tape w),
      (V.place p).eval_len_spec, (V.place p).eval_len_spec,
      ← mul_sub, ← h.tape.colen_tapeKer (wide_m p hw) hP]
    rfl
  map_shorter hle _ _ hw _ hP := by
    rw [h.wide p _ hw hP, h.wide p _ hw hP, (V.place p).shorter_spec]

end Special

public theorem actualAPI [GenericAPI] [SlotAPI] : ActualAPI where
  actual h p := h.actualResults p

end OAI.NumberTheory.BSD.Masks
