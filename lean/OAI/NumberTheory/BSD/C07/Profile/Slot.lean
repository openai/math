module

public import OAI.NumberTheory.BSD.C07.Profile.Generic
public import OAI.NumberTheory.BSD.C04.Slot.API
import OAI.NumberTheory.BSD.C07.Profile.Tape
import OAI.NumberTheory.BSD.Prob.Label.Proj
import OAI.NumberTheory.RankCircuits.Cash

noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR MeasureTheory Filter Topology

namespace OAI.NumberTheory.BSD
open AC

variable {G : PhaseGroup}

namespace Profile

private theorem sup_all_cut (H : Profile G → Prop)
    (hs : ∀ {P Q}, P ⊓ Q = 0 → H P → H Q → H (P ⊔ Q)) {P Q : Profile G}
    (hP : ∀ {F}, MeasurableSet F → H (P.cut F))
    (hQ : ∀ {F}, MeasurableSet F → H (Q.cut F)) {F} (hF : MeasurableSet F) :
    H ((P ⊔ Q).cut F) := by
  let U := {z | Q z ≤ P z}
  have hu : MeasurableSet U := measurableSet_le Q.measurable P.measurable
  have e : (P ⊔ Q).cut F = P.cut (F ∩ U) ⊔ Q.cut (F ∩ Uᶜ) := by
    ext z
    rw [cut_apply _ _ hF, sup_apply, cut_apply _ _ (hF.inter hu), cut_apply _ _ (hF.inter hu.compl)]
    by_cases hz : z ∈ F
    · by_cases hl : Q z ≤ P z
      · simp [hz, U, hl]
      · simp [hz, U, hl, max_eq_right (le_of_not_ge hl)]
    · simp [hz]
  rw [e]
  refine hs ?_ (hP (hF.inter hu)) (hQ (hF.inter hu.compl))
  apply subgraph_injective
  rw [subgraph_inf, subgraph_cut _ (hF.inter hu), subgraph_cut _ (hF.inter hu.compl), subgraph_zero]
  exact Set.eq_empty_iff_forall_notMem.mpr fun _ hx => hx.2.2.2 hx.1.2.2

/-- Approximation by rectangles. Given a property of band rectangles closed
under disjoint sup, any profile in a box of this band is an increasing pointwise
sup of profiles with that property. -/
public theorem approx_rect {P : Profile G} {B : Box} (hP : P ≤ B.profile G)
    (H : Profile G → Prop) (hz : H 0)
    (hs : ∀ {P Q}, P ⊓ Q = 0 → H P → H Q → H (P ⊔ Q))
    (hr : ∀ C : Box, C.band = B.band → C.h ≤ B.h →
      ∀ {F}, MeasurableSet F → H ((C.profile G).cut F)) :
    ∃ R : ℕ → Profile G, Monotone R ∧ (∀ n, H (R n)) ∧
      P.subgraph = ⋃ n, (R n).subgraph := by
  let I := {q : ℚ // 0 < (q : ℝ) ∧ (q : ℝ) < B.h}
  have : Nonempty I := by
    obtain ⟨q, h⟩ := exists_rat_btwn B.pos
    exact ⟨⟨q, h⟩⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat I
  let C (n) : Box := ⟨B.band, (f n).val, (f n).property.1⟩
  let U (n) := {z | (C n).h < P z}
  have hu (n) : MeasurableSet (U n) := measurableSet_lt measurable_const P.measurable
  let Q (n) := ((C n).profile G).cut (U n)
  let R (n) := (Finset.range n).sup Q
  have hQ (n) : Q n ≤ P := by
    intro z
    rw [cut_apply _ _ (hu n)]
    exact Set.indicator_le' (fun _ ha => ((C n).profile_apply_le _).trans (le_of_lt ha))
      (fun _ _ => P.nonneg _) z
  have hR (n) : ∀ {F}, MeasurableSet F → H ((R n).cut F) := by
    induction n with
    | zero =>
      intro F hF
      have e : R 0 = ⊥ := by simp [R]
      have e' : (R 0).cut F = 0 := le_antisymm ((cut_le _ _).trans_eq e) bot_le
      exact e' ▸ hz
    | succ n ih =>
      have e : R (n+1) = Q n ⊔ R n := by simp [R, Finset.range_add_one]
      rw [e]
      intro _
      refine sup_all_cut H hs ?_ ih
      intro F hF
      have e' : (Q n).cut F = ((C n).profile G).cut (U n ∩ F) := by
        apply subgraph_injective
        rw [subgraph_cut _ hF, subgraph_cut _ (hu n), subgraph_cut _ ((hu n).inter hF),
          Set.inter_assoc, Set.preimage_inter]
      rw [e']
      exact hr (C n) rfl (f n).property.2.le ((hu n).inter hF)
  refine ⟨R, fun _ _ h => Finset.sup_mono (Finset.range_mono h), fun n => ?_, ?_⟩
  · have e : (R n).cut Set.univ = R n := by
      ext z; simp [cut_apply _ _ MeasurableSet.univ]
    exact e ▸ hR n MeasurableSet.univ
  · refine Set.Subset.antisymm ?_ (Set.iUnion_subset fun n =>
      subgraph_mono (Finset.sup_le fun m _ => hQ m))
    rintro ⟨z, u⟩ ⟨hu0, huz⟩
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (show u < P z from huz)
    obtain ⟨n, hn⟩ := hf ⟨q, hu0.trans hq, hq'.trans_le ((hP z).trans (B.profile_apply_le z))⟩
    refine Set.mem_iUnion.mpr ⟨n+1, subgraph_mono
      (show Q n ≤ R (n+1) from Finset.le_sup (by simp)) ⟨hu0, ?_⟩⟩
    have he : (C n).h = q := by simp [C, hn]
    have hU : z ∈ U n := he.trans_lt hq'
    have hz : z ∈ (C n).band.zone G := by
      by_contra hz
      exact lt_irrefl _ (((hu0.trans huz).trans_le (hP z)).trans_eq (B.profile_of_notMem hz))
    change u < ((C n).profile G).cut _ z
    rw [cut_apply _ _ (hu n), Set.indicator_of_mem hU, (C n).profile_of_mem hz, he]
    exact hq

end Profile

public theorem LayerLaw.tendsto_mass_of_mono (L : LayerLaw G) {R : ℕ → Profile G}
    (hR : Monotone R) {P : Profile G} (h : P.subgraph = ⋃ n, (R n).subgraph) :
    Tendsto (fun n => L.mass (R n)) atTop (𝓝 (L.mass P)) := by
  have he : Tendsto (fun n => L.μ (R n).subgraph) atTop (𝓝 (L.μ P.subgraph)) := by
    rw [h]
    exact tendsto_measure_iUnion_atTop (fun _ _ hle => Profile.subgraph_mono (hR hle))
  exact (ENNReal.tendsto_toReal (L.subgraph_lt_top P).ne).comp he

namespace Masks

variable {A : AC} {pr : Set Nat.Primes} {x : RDiag A pr} (M : Masks x G)

public theorem slotKer_anti (B : Box) (w : ℝ) : Antitone (M.slotKer B w) := by
  intro _ _ h
  refine iInf_mono fun C => iInf_mono fun hle => iInf_mono fun _ =>
    (x.res hle w).fiber.comap_mono (((M.label C w).cell_mono ?_).2)
  exact fun z hz => ⟨hz.1, lt_of_lt_of_le hz.2 (h z)⟩

public theorem slotKer_iUnion (B : Box) (w : ℝ) {ι : Type*} [Countable ι] (Q : ι → Profile G)
    {P : Profile G} (h : P.subgraph = ⋃ i, (Q i).subgraph) :
    M.slotKer B w P = ⨅ i, M.slotKer B w (Q i) := by
  refine le_antisymm (le_iInf fun i => M.slotKer_anti B w
    (Profile.subgraph_subset.mp (h ▸ Set.subset_iUnion (fun i => (Q i).subgraph) i))) ?_
  rw [M.le_slotKer]
  intro C hle hh
  have ht : testSet C P = ⋃ i, testSet C (Q i) := by
    have eq (P : Profile G) :
        testSet C P = C.band.zone G ∩ ((fun z => (z, C.h)) ⁻¹' P.subgraph) := by
      ext z
      simp [testSet, Profile.mem_subgraph, C.pos]
    simp only [eq, h, Set.preimage_iUnion, Set.inter_iUnion]
  rw [mask, ht, Label.no_cell_iUnion, Hom.comap_iInf]
  exact iInf_mono fun _ => (M.le_slotKer ..).mp le_rfl C hle hh

public theorem slotKer_zero (B : Box) (w : ℝ) : M.slotKer B w 0 = ⊤ := by
  rw [M.slotKer_iUnion B w (ι := Empty) (fun _ => 0) (by simp)]
  exact iInf_of_empty _

public theorem slotKer_sup (B : Box) (w : ℝ) (P Q : Profile G) :
    M.slotKer B w (P ⊔ Q) = M.slotKer B w P ⊓ M.slotKer B w Q := by
  rw [M.slotKer_iUnion B w (fun b => bif b then P else Q)]
  · rw [iInf_bool_eq]; rfl
  · rw [Profile.subgraph_sup, Set.union_eq_iUnion]
    exact Set.iUnion_congr fun b => by cases b <;> rfl

public theorem tendsto_slotKer (B : Box) (w : ℝ) {Q : ℕ → Profile G} (hQ : Monotone Q)
    {P : Profile G} (h : P.subgraph = ⋃ n, (Q n).subgraph) :
    Tendsto (fun n => M.slotKer B w (Q n)) atTop (𝓝 (M.slotKer B w P)) := by
  rw [M.slotKer_iUnion B w Q h]
  exact tendsto_atTop_iInf fun _ _ hle => M.slotKer_anti B w (hQ hle)

namespace Base

variable [A.Tensor] {M} {V : PlaceEnv A pr} (h : M.Base V)
include h

private theorem label_mass (B : Box) (w : ℝ) :
    (M.label B w).mass = ENNReal.ofReal x.rho • M.law.project (B.profile G) := by
  refine Measure.ext fun F hF => ?_
  rw [Measure.smul_apply, ← Label.ofReal_len_ev, ← part, h.len_part B w F hF,
    ENNReal.ofReal_mul x.rho_nonneg, ofReal_measureReal, smul_eq_mul]

private theorem part_zone (B : Box) (w : ℝ) :
    M.part B w (B.band.zone G) = ⊤ := by
  rw [part, Label.ev_eq_top _ (B.band.measurableSet_zone G), h.label_mass, ae_iff,
    Measure.smul_apply, ae_iff.mp (M.law.ae_project_box B), smul_zero]

private theorem mask_zone (B : Box) (w : ℝ) :
    M.mask B w (B.band.zone G) = ⊥ := by
  have he : (M.label B w).cell (B.band.zone G) = ⊤ :=
    Cell.yes_eq_top.mp (h.part_zone B w)
  rw [mask, he]
  rfl

private theorem comap_res_mask {B C : Box} (hle : C ≤ B) (w : ℝ) (F : Set (Z G)) :
    (x.res hle w).fiber.comap (M.mask C w F) = M.mask B w F ⊔ (x.res hle w).fiber.ker := by
  rw [sup_comm]
  exact ((h.res hle w).cell F).compl.comap_yes

private theorem preserves_slotKer (B : Box) (w : ℝ) (P : Profile G) :
    (M.label B w).Preserves (M.slotKer B w P) := by
  intro F
  rw [Cell.preserves_iff_image, M.le_slotKer]
  intro C hle hh
  have hm := (h.res hle w).preserves_comap
    (show (M.label C w).Preserves (M.mask C w (testSet C P)) from
      fun _ => (Label.cell_comm ..).preserves_no)
  exact (Cell.image_mono _ ((M.le_slotKer ..).mp le_rfl C hle hh)).trans (hm F).image_le

private theorem local_slotKer (B : Box) (w : ℝ) {F : Set (Z G)} (hF : MeasurableSet F)
    {P Q : Profile G} (hPQ : ∀ z ∈ F, P z ≤ Q z) :
    M.slotKer B w Q ⊓ M.part B w F ≤ M.slotKer B w P := by
  rw [M.le_slotKer]
  intro C hle hh
  rw [← Hom.gc]
  refine le_trans (b := M.mask C w (testSet C Q) ⊓ M.part C w F) (le_inf ?_ ?_) ?_
  · rw [Hom.gc]
    exact inf_le_left.trans ((M.le_slotKer ..).mp le_rfl C hle hh)
  · exact ((x.res hle w).fiber.map_mono inf_le_right).trans (h.res hle w F hF)
  · rw [mask, mask, Label.no_cell _ (measurableSet_testSet C Q),
        Label.no_cell _ (measurableSet_testSet C P), part, ← Label.ev_inter _ hF]
    exact Label.ev_mono _ fun z hz hp =>
      hz.1 ⟨hp.1, lt_of_lt_of_le hp.2 (hPQ z hz.2)⟩

private theorem split_le (B : Box) (w : ℝ) (P : Profile G) (F : Set (Z G))
    {X : (x.slot B w).Cut}
    (hl : M.slotKer B w P ⊓ M.part B w F ≤ X)
    (hr : M.slotKer B w P ⊓ M.mask B w F ≤ X) :
    M.slotKer B w P ≤ X :=
  (Eq.symm (h.preserves_slotKer B w P F)).trans_le (sup_le hl hr)

private theorem slotKer_inf (B : Box) (w : ℝ) (P Q : Profile G) :
    M.slotKer B w (P ⊓ Q) = M.slotKer B w P ⊔ M.slotKer B w Q := by
  apply le_antisymm _ (sup_le (M.slotKer_anti _ _ inf_le_left) (M.slotKer_anti _ _ inf_le_right))
  let F := {z | P z ≤ Q z}
  have hF : MeasurableSet F := measurableSet_le P.measurable Q.measurable
  refine h.split_le B w _ F
    ((h.local_slotKer B w hF (fun _ hz => le_min le_rfl hz)).trans le_sup_left) ?_
  rw [mask, Label.no_cell _ hF]
  exact (h.local_slotKer B w hF.compl
    (fun z hz => le_min (le_of_not_ge (show ¬ P z ≤ Q z from hz)) le_rfl)).trans le_sup_right

private theorem slotKer_cut (B : Box) (w : ℝ) (P : Profile G) {F : Set (Z G)}
    (hF : MeasurableSet F) :
    M.slotKer B w (P.cut F) = M.slotKer B w P ⊔ M.mask B w F := by
  apply le_antisymm
  · refine h.split_le B w _ F ((h.local_slotKer B w hF ?_).trans le_sup_left)
      (inf_le_right.trans le_sup_right)
    intro z hz
    rw [Profile.cut_apply _ _ hF, Set.indicator_of_mem hz]
  · apply sup_le (M.slotKer_anti B w (P.cut_le F))
    rw [mask, Label.no_cell _ hF, ← top_inf_eq (a := (M.label B w).ev _), ← M.slotKer_zero B w]
    apply h.local_slotKer B w hF.compl
    intro z hz
    rw [Profile.cut_apply _ _ hF, Set.indicator_of_notMem hz, Profile.zero_apply]

private theorem map_res_le {B C : Box} (hle : C ≤ B) (w : ℝ) (P : Profile G) :
    (x.res hle w).fiber.map (M.slotKer B w P) ≤ M.slotKer C w P := by
  rw [M.le_slotKer]
  intro D hD hh
  rw [Hom.gc, ← Hom.comp_comap, ← Bundle.Hom.comp_fiber, h.pre.res_comp]
  exact (M.le_slotKer ..).mp le_rfl D _ (hh.trans_le hle.2)

variable [SlotAPI]

/-! ### Full box and rectangles -/

private theorem slotKer_box (B : Box) (w : ℝ) : M.slotKer B w (B.profile G) = ⊥ := by
  have ht : Tendsto (fun t => x.rho * (t * B.band.ell)) (𝓝[<] B.h) (𝓝 (x.slot B w).rank) := by
    rw [h.pre.slot_rank]
    exact tendsto_const_nhds.mul ((tendsto_id.mono_left nhdsWithin_le_nhds).mul tendsto_const_nhds)
  suffices (x.slot B w).rank ≤ (x.slot B w).rank - len (M.slotKer B w (B.profile G)) from
    len_eq_zero.mp (le_antisymm (by cash only [this]) (HeckeWeil.AR.len_nonneg _))
  refine le_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsLT B.pos] with t ht
  let C : Box := ⟨B.band, t, ht.1⟩
  have hle : C ≤ B := ⟨le_rfl, ht.2.le⟩
  have hz := (M.le_slotKer B w (B.profile G)).mp le_rfl C hle ht.2
  have he : testSet C (B.profile G) = C.band.zone G := Set.inter_eq_self_of_subset_left
    (fun _ hz => ht.2.trans_eq (B.profile_of_mem hz).symm)
  rw [he, h.mask_zone] at hz
  change x.rho * C.m ≤ _
  rw [← h.pre.slot_rank C w]
  have hc := colen_comap (h.pre.res_fiber_surjective hle w) ⊥
  rw [len_bot, sub_zero] at hc
  exact hc.symm.trans_le (sub_le_sub le_rfl (strictMono_len.monotone hz))

private theorem slotKer_sameBand {B C : Box} (hle : C ≤ B) (he : C.band = B.band) (w : ℝ) :
    M.slotKer B w (C.profile G) = (x.res hle w).fiber.ker := by
  apply le_antisymm
  · rw [← Hom.comap_bot, ← Hom.gc, ← h.slotKer_box C w]
    exact h.map_res_le hle w _
  · rw [M.le_slotKer]
    intro D hD _
    by_cases hd : D.h ≤ C.h
    · have hdc : D ≤ C := ⟨hD.1.trans_eq he.symm, hd⟩
      rw [← h.pre.res_comp hdc hle, Bundle.Hom.comp_fiber, Hom.comp_comap]
      exact Hom.ker_le_comap _ _
    · have hz : testSet D (C.profile G) = ∅ := Set.eq_empty_iff_forall_notMem.mpr
        fun z h => hd (h.2.le.trans (C.profile_apply_le z))
      rw [hz, mask, Label.no_cell _ MeasurableSet.empty, Set.compl_empty,
        Label.ev_univ, Hom.comap_top]
      exact le_top

private theorem slotKer_mask (B : Box) (w : ℝ) {F : Set (Z G)} (hF : MeasurableSet F) :
    M.slotKer B w ((B.profile G).cut F) = M.mask B w F := by
  rw [h.slotKer_cut B w _ hF, h.slotKer_box, bot_sup_eq]

omit h [SlotAPI] [A.Tensor] in
private theorem colen_mask (B : Box) (w : ℝ) (F : Set (Z G)) :
    (x.slot B w).rank - len (M.mask B w F) = len (M.part B w F) := by
  rw [sub_eq_iff_eq_add]
  change len ⊤ = len ((M.label B w).cell F).yes + len ((M.label B w).cell F).no
  rw [← len_val, Cell.inf_eq_bot, Cell.sup_eq_top, len_bot, zero_add]

private theorem colen_rect {B C : Box} (hle : C ≤ B) (he : C.band = B.band) (w : ℝ)
    {F : Set (Z G)} (hF : MeasurableSet F) :
    (x.slot B w).rank - len (M.slotKer B w ((C.profile G).cut F)) =
      x.rho * M.law.mass ((C.profile G).cut F) := by
  rw [h.slotKer_cut B w _ hF, h.slotKer_sameBand hle he, sup_comm, ← h.comap_res_mask,
      LayerLaw.mass_cut _ _ hF, ← h.len_part C w F hF, ← colen_mask]
  exact colen_comap (h.pre.res_fiber_surjective hle w) _

/-! ### The colength formula -/

private theorem colen_slotKer {B : Box} (w : ℝ) {P : Profile G} (hP : P ≤ B.profile G) :
    (x.slot B w).rank - len (M.slotKer B w P) = x.rho * M.law.mass P := by
  let H (Q) := (x.slot B w).rank - len (M.slotKer B w Q) = x.rho * M.law.mass Q
  have hz : H 0 := by
    unfold H
    rw [M.slotKer_zero, LayerLaw.mass_zero, mul_zero, sub_eq_zero]; rfl
  have hs {Q R} (hd : Q ⊓ R = 0) (hq : H Q) (hr : H R) : H (Q ⊔ R) := by
    have hl := len_val (M.slotKer B w Q) (M.slotKer B w R)
    rw [← M.slotKer_sup, ← h.slotKer_inf] at hl
    have hd' : H (Q ⊓ R) := hd ▸ hz
    cash only [M.law.mass_sup_add_mass_inf Q R, hl, hd', hq, hr] unfold [H]
  obtain ⟨Q, hmono, hlen, hu⟩ := Profile.approx_rect hP H hz hs
    (fun C he hc _ hF => h.colen_rect ⟨he.le, hc⟩ he w hF)
  exact tendsto_nhds_unique_of_eventuallyEq
    (tendsto_const_nhds.sub ((continuous_len.tendsto _).comp (M.tendsto_slotKer B w hmono hu)))
    (tendsto_const_nhds.mul (M.law.tendsto_mass_of_mono hmono hu))
    (Eventually.of_forall hlen)

private theorem colen_slotKer_part {B : Box} (w : ℝ) {P : Profile G} (hP : P ≤ B.profile G)
    {F : Set (Z G)} (hF : MeasurableSet F) :
    len (M.part B w F) - len (M.slotKer B w P ⊓ M.part B w F) =
      x.rho * (M.law.project P).real F := by
  rw [← LayerLaw.mass_cut _ _ hF, ← h.colen_slotKer w ((P.cut_le F).trans hP),
    h.slotKer_cut B w _ hF, ← colen_mask]
  have hp := (h.preserves_slotKer B w P F).len_eq
  change _ = len (_ ⊓ M.part B w F) + len (_ ⊓ M.mask B w F) at hp
  cash only [hp, len_val (M.slotKer B w P) (M.mask B w F)]

private theorem dist_slotKer {B : Box} (w : ℝ) {P Q : Profile G}
    (hP : P ≤ B.profile G) (hQ : Q ≤ B.profile G) :
    dist (M.slotKer B w P) (M.slotKer B w Q) =
      x.rho * (M.law.mass (P ⊔ Q) - M.law.mass (P ⊓ Q)) := by
  rw [dist_eq_d1, d1_eq_sub, ← M.slotKer_sup, ← h.slotKer_inf, mul_sub,
    ← h.colen_slotKer w (sup_le hP hQ), ← h.colen_slotKer w (inf_le_left.trans hP),
    sub_sub_sub_cancel_left]

/-! ### Restriction and width -/

private theorem comap_res {B C : Box} (hle : C ≤ B) (w : ℝ) (P : Profile G) :
    (x.res hle w).fiber.comap (M.slotKer C w P) = M.slotKer B w (P ⊓ C.profile G) := by
  rw [← M.slotKer_clip C w]
  symm
  refine eq_of_len_eq ((Hom.gc _ _ _).mp (h.map_res_le hle w _))
    ((sub_right_inj (a := (x.slot B w).rank)).mp ?_)
  rw [h.colen_slotKer w (inf_le_right.trans (Box.profile_mono hle)),
    ← h.colen_slotKer w inf_le_right]
  exact (colen_comap (h.pre.res_fiber_surjective hle w) _).symm

private theorem slotKer_res {B C : Box} (hle : C ≤ B) (w : ℝ) :
    M.slotKer B w (C.profile G) = (x.res hle w).fiber.ker := by
  rw [← Hom.comap_bot, ← h.slotKer_box C w, h.comap_res, inf_idem]

private theorem map_res {B C : Box} (hle : C ≤ B) (w : ℝ) (P : Profile G) :
    (x.res hle w).fiber.map (M.slotKer B w P) = M.slotKer C w P := by
  have sur := Hom.map_comap_of_surjective (h.pre.res_fiber_surjective hle w)
  rw [← sur (M.slotKer C w P), h.comap_res, h.slotKer_inf, h.slotKer_res hle,
    Hom.map_sup, ← Hom.comap_bot, sur, sup_bot_eq]

private theorem ker_res_zone {B C : Box} (hle : C ≤ B) (he : C.h = B.h) (w : ℝ) :
    (x.res hle w).fiber.ker = M.mask B w (C.band.zone G) := by
  have eq : (B.profile G).cut (C.band.zone G) = C.profile G := by
    rw [Box.cut_profile_of_subset (C.band.measurableSet_zone G) (Band.zone_mono hle.1), ← he]
    rfl
  rw [← h.slotKer_res hle, ← eq, h.slotKer_mask B w (C.band.measurableSet_zone G)]

private theorem len_map_res_zone {B C : Box} (hle : C ≤ B) (he : C.h = B.h) {w : ℝ}
    {U : (x.slot B w).Cut} (hU : (M.label B w).Preserves U) :
    len ((x.res hle w).fiber.map U) = len (U ⊓ M.part B w (C.band.zone G)) := by
  rw [Hom.len_map, h.ker_res_zone hle he, gap_eq, sub_eq_iff_eq_add]
  exact (hU _).len_eq

omit [SlotAPI] in
private theorem comap_srad_mask (B : Box) (p : pr) {a b : ℝ} (hab : a ≤ b) (F : Set (Z G)) :
    (x.srad B p hab).fiber.comap (M.mask B b F) = M.mask B a F := by
  have eq := ((h.srad B p hab).cell F).compl.comap_yes
  rw [Hom.ker_eq_bot.mpr (h.pre.sharp B p hab).bijective.1, bot_sup_eq] at eq
  exact eq

omit [SlotAPI] in
private theorem comap_srad (B : Box) (p : pr) {a b : ℝ} (hab : a ≤ b) (P : Profile G) :
    (x.srad B p hab).fiber.comap (M.slotKer B b P) = M.slotKer B a P := by
  simp only [slotKer, Hom.comap_iInf]
  refine iInf_congr fun _ => iInf_congr fun _ => iInf_congr fun _ => ?_
  rw [← Hom.comp_comap, ← Bundle.Hom.comp_fiber, h.pre.res_rad, Bundle.Hom.comp_fiber,
    Hom.comp_comap, h.comap_srad_mask]

omit [SlotAPI] in
private theorem map_srad (B : Box) (p : pr) {a b : ℝ} (hab : a ≤ b) (P : Profile G) :
    (x.srad B p hab).fiber.map (M.slotKer B a P) = M.slotKer B b P := by
  rw [← h.comap_srad B p hab]
  exact Hom.map_comap_of_surjective (h.pre.sharp B p hab).bijective.2 _

/-! ### Assembly -/

private theorem slotResults : M.SlotResults where
  label_mass := h.label_mass
  part_zone := h.part_zone
  mask_zone := h.mask_zone
  comap_res_mask := h.comap_res_mask
  slotKer_anti := M.slotKer_anti
  slotKer_zero := M.slotKer_zero
  slotKer_sup := M.slotKer_sup
  slotKer_inf := h.slotKer_inf
  preserves_slotKer := h.preserves_slotKer
  slotKer_box := h.slotKer_box
  slotKer_mask := h.slotKer_mask
  slotKer_cut := h.slotKer_cut
  local_slotKer := h.local_slotKer
  colen_slotKer := h.colen_slotKer
  colen_slotKer_part := h.colen_slotKer_part
  dist_slotKer := h.dist_slotKer
  comap_res := h.comap_res
  map_res := h.map_res
  ker_res_zone := h.ker_res_zone
  len_map_res_zone := h.len_map_res_zone
  comap_srad := h.comap_srad
  map_srad := h.map_srad

end Base

public theorem genericAPI [SlotAPI] : GenericAPI where
  slot h := h.slotResults
  tape h := tapeResults h h.slotResults
  cost h := costResults h h.slotResults (tapeResults h h.slotResults)

end Masks
end OAI.NumberTheory.BSD
