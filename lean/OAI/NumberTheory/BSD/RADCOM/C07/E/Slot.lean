module

public import OAI.NumberTheory.BSD.RADCOM.C07.E.Kernel
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Theory
public import OAI.NumberTheory.BSD.RADCOM.C07.D.Masks
import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Basic
import OAI.NumberTheory.BSD.RADCOM.C07.E.Cover
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.BoxBasic
import OAI.NumberTheory.BSD.RADCOM.C07.E.Rectangle
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.ImageAdd
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Wt

/-!
# Laws of slot kernels

The slot kernel vanishes under the test at each height.
Test-mask calculus gives the basic piece equivalence; the kernel
exchanges lattice operations using mask splitting.

The length is computed by restriction on rectangular steps, then
by modularity and limits via the stairs approximation.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.PhaseRF

open Sheet OAI.NumberTheory.HeckeWeil.AR Set Sheet.Ob Sheet.Arr

variable {W : Coh} [W.Here] {S : GoodSet} {G : QGroup}

variable (F : PhaseRF W S G)

/-- Assumptions from weak-RF slot theory needed here. -/
structure Basis : Prop extends F.Valid, F.fam.MaxEval where
  iso_rad (B : Box) {q} (hq : q ∈ S) {u v} (hu : u ≤ v) :
    (W.η.arr ((F.fam.slot B).rad q u v)).Iso
  epi_res {B A : Box} (h : A ≤ B) (w : ℝ) :
    (W.η.arr (F.fam.res B A w)).Epi
  local_epi_res {p} (hp : p ∈ S) {d} (hd : 0 ≤ d)
      {B A : Box} (h : A ≤ B) (w : ℝ) :
    ((W.place p).redArr d (F.fam.res B A w)).Epi

variable {F}

/-! Typing aids (local to kernel proofs). -/

namespace Valid

variable (h : F.Valid)
include h

theorem typing :
    ((∀ B w, W.Bundle (F.fam.S B w)) ∧
     (∀ w, W.Bundle (F.fam.T w)) ∧
     (∀ B w, F.fam.eval B w :ₒ F.fam.T w ⟶ F.fam.S B w)) ∧
    (∀ B A w, F.fam.res B A w :ₒ F.fam.S B w ⟶ F.fam.S A w) ∧
    (∀ B p u v, (F.fam.slot B).rad p u v :ₒ F.fam.S B u ⟶ F.fam.S B v) ∧
    (∀ p u v, F.fam.tape.rad p u v :ₒ F.fam.T u ⟶ F.fam.T v) :=
  ⟨⟨h.rf.bundle_S, h.rf.bundle_T, h.rf.valid.eval⟩, h.rf.valid.res,
    fun B => (h.rf.valid.slot B).rad, h.rf.valid.tape.rad⟩

attribute [local wt_fwd] typing
variable (B : Box) (w : ℝ) (P Q : Profile G)

omit h in
theorem le_check {s} (hs : s ∈ Icc 0 B.h) :
    F.slotKer B w P ≤ (F.check B w P s).ker :=
  ciInf_le (OrderBot.bddBelow _) (⟨s, hs⟩ : Icc 0 B.h)

theorem slotKer_le :
    F.slotKer B w P ≤ (W.η.ob (F.fam.S B w)).full :=
  (le_check B w P (left_mem_Icc.mpr B.h_nonneg)).trans (by unfold check; wt)

attribute [local wt] slotKer_le

theorem test {s} (hs : s ∈ Icc 0 B.h) :
    (W.η.arr (F.fam.res B (B.box s) w)).map (F.slotKer B w P) ≤
      (F.proj (B.box s) w (B.zone P s)).ker := by
  rwₒ [map_le_iff_le_comap, ← ker_comp]
  exact le_check B w P hs

variable {B w P} in
theorem into_slotKer {X : W.G.Cut} (hx : X ≤ (W.η.ob (F.fam.S B w)).full)
    (hx' : ∀ {s}, 0 < s → s ≤ B.h →
      (W.η.arr (F.fam.res B (B.box s) w)).map X ≤ (F.proj (B.box s) w (B.zone P s)).ker) :
    X ≤ F.slotKer B w P := by
  have : Nonempty (Icc 0 B.h) := ⟨0, le_rfl, B.h_nonneg⟩
  refine le_ciInf ?_
  rintro ⟨s, hs₀, hs⟩
  rwₒ [check, ker_comp, ← map_le_iff_le_comap]
  rcases hs₀.lt_or_eq with hs₀|rfl
  · exact hx' hs₀ hs
  have e : (W.η.ob (F.fam.S (B.box 0) w)).full = ⊥ :=
    rk_eq_zero.mp (by simp [h.rk_slot, Box.mass])
  exact le_trans (by wt) (e.le.trans bot_le)

theorem slotKer_zero :
    F.slotKer B w 0 = (W.η.ob (F.fam.S B w)).full := by
  refine (h.slotKer_le ..).antisymm (h.into_slotKer le_rfl ?_)
  intro s hs _
  have hz : B.zone (0 : Profile G) s = ∅ := by ext; simp [Box.zone, hs.not_ge]
  rw [hz, (h.masks ..).empty, ker_zero]
  wt

omit h [W.Here] in
theorem slotKer_clip :
    F.slotKer B w (P ⊓ B.profile) = F.slotKer B w P := by
  unfold slotKer check
  refine iInf_congr fun s => ?_
  rw [B.zone_clip P s.2.2]

end Valid

/-- Kernel laws on pieces imply both lattice laws. -/
structure SplitLaw {C : Sheet} (X : C.Ob) (f : Set (Z G) → C.Arr)
    (k : Profile G → C.Cut) : Prop where
  masks : Masks X f
  le (P) : k P ≤ X.full
  zero : k 0 = X.full
  map {P Q E} (hE : MeasurableSet E) (h : ∀ z ∈ E, Q z ≤ P z) :
    (f E).map (k P) ≤ k Q

namespace SplitLaw

variable {C : Sheet} {X : C.Ob} {f : Set (Z G) → C.Arr} {k : Profile G → C.Cut}
  (h : SplitLaw X f k) (P Q : Profile G)

include h

private theorem split {E} (hE : MeasurableSet E) {a : C.Cut} (ha : a ≤ X.full) :
    a ≤ (f E).map a ⊔ (f Eᶜ).map a := by
  apply le_trans _ (map_add_le ..)
  rw [← h.masks.union_disjoint hE hE.compl disjoint_compl_right, union_compl_self,
    h.masks.univ, map_id, inf_eq_left.mpr ha]

theorem anti : Antitone k := by
  intro P Q hp
  have := h.map (P := Q) (Q := P) .univ (fun z _ => hp z)
  rwa [h.masks.univ, map_id, inf_eq_left.mpr (h.le _)] at this

theorem piece {E} (hE : MeasurableSet E) : k (P.piece E) = (f E).comap (k P) := by
  have := h.masks.on E
  have := h.le
  apply le_antisymm
  · rwₒ [← map_le_iff_le_comap]
    exact h.map hE (fun _ hz => (P.piece_apply_of_mem hE hz).ge)
  refine (h.split hE (by wt)).trans (sup_le ?_ ?_)
  · rw [map_comap]
    exact le_trans inf_le_right (h.anti P.piece_le)
  · refine le_trans (map_mono _ (show _ ≤ k 0 by rw [h.zero]; wt)) ?_
    exact h.map hE.compl fun _ hz => (P.piece_apply_of_notMem hz).le

theorem inf : k (P ⊓ Q) = k P ⊔ k Q := by
  have he := measurableSet_le P.measurable Q.measurable
  refine le_antisymm ?_ (sup_le (h.anti inf_le_left) (h.anti inf_le_right))
  exact (h.split he (h.le _)).trans (sup_le_sup
    (h.map he (fun _ hz => le_min le_rfl hz))
    (h.map he.compl (fun _ hz => le_min (le_of_not_ge hz) le_rfl)))

theorem sup : k (P ⊔ Q) = k P ⊓ k Q := by
  have he := measurableSet_le P.measurable Q.measurable
  refine (le_inf (h.anti le_sup_left) (h.anti le_sup_right)).antisymm ?_
  exact (h.split he (inf_le_left.trans (h.le _))).trans (sup_le
    ((map_mono _ inf_le_right).trans (h.map he (fun _ hz => max_le hz le_rfl)))
    ((map_mono _ inf_le_left).trans (h.map he.compl (fun _ hz => max_le le_rfl (le_of_not_ge hz)))))

end SplitLaw

attribute [local wt_fwd] Valid.typing Basis.toValid
attribute [local wt] Valid.slotKer_le

namespace Valid

variable (h : F.Valid) (B : Box) (w : ℝ)
include h

theorem slotSplit :
    SplitLaw (W.η.ob (F.fam.S B w)) (F.proj B w) (F.slotKer B w) where
  masks := h.masks B w
  le := h.slotKer_le B w
  zero := h.slotKer_zero B w
  map {P Q E} he hp := by
    refine h.into_slotKer (by wt) ?_
    intro s hs hs'
    rwₒ [← map_comp, ← h.proj_res _ _ _ he, map_comp, map_le_iff_le_comap, ← ker_comp,
      ← h.proj_inter _ _ (B.measurableSet_zone ..) he]
    refine (h.test B w P ⟨hs.le, hs'⟩).trans ((h.masks ..).ker_anti
      ((B.measurableSet_zone ..).inter he) (B.measurableSet_zone ..) ?_)
    exact fun z hz => ⟨hz.1.1, hz.1.2.trans (hp z hz.2)⟩

private theorem resComp {A D : Box} (ha : A ≤ B) (hd : D ≤ A) :
    W.η.arr (F.fam.res A D w) ⊚ W.η.arr (F.fam.res B A w) =
      W.η.arr (F.fam.res B D w) := by
  rwₒ [← W.η.arr_compT, h.rf.res_comp ha hd]

private theorem slotKer_band {x} (hx : x ∈ Icc 0 B.h) :
    F.slotKer B w (B.box x).profile = (W.η.arr (F.fam.res B (B.box x) w)).ker := by
  have ex := (Band.h_box B.band x).trans (max_eq_left hx.1)
  apply le_antisymm
  · have hz : B.zone ((B.box x).profile : Profile G) x = (B.box x).strip := by
      refine inter_eq_self_of_subset_left ?_
      intro z hz
      exact ((B.box x).profile_of_mem hz |>.trans ex).ge
    have := le_check (F := F) B w (B.box x).profile hx
    rwa [check, hz, h.proj_strip, id_comp (by wt)] at this
  · refine h.into_slotKer (by wt) fun {s} _ _ => ?_
    rcases le_or_gt s x with hs|hs
    · rw [← h.resComp B w (Box.band_box_le hx.2) (Box.box_le_box le_rfl hs),
        map_comp, map_ker, map_bot]
      exact bot_le
    · have hz : B.zone ((B.box x).profile : Profile G) s = ∅ :=
        eq_empty_iff_forall_notMem.mpr (fun z hz =>
          hs.not_ge (hz.2.trans ((B.box x).profile_le z |>.trans ex.le)))
      rw [hz, (h.masks ..).empty, ker_zero]
      wt

theorem slotKer_box : F.slotKer B w B.profile = ⊥ := by
  have := h.slotKer_band B w (right_mem_Icc.mpr B.h_nonneg)
  rwa [B.box_h, h.rf.res_self, W.η.arr_idT, ker_id] at this

omit h in
private theorem step_eq (M : Set (Z G)) (hm : MeasurableSet M) (hb : M ⊆ B.strip)
    (x : ℝ) (hx : 0 ≤ x) :
    Profile.step M x = (B.box x).profile.piece M := by
  ext z
  by_cases hz : z ∈ M
  · rw [Profile.step_apply_of_mem hm (B.isBounded_strip.subset hb) hx hz,
      Profile.piece_apply_of_mem _ hm hz, (B.box x).profile_of_mem (hb hz),
      Band.h_box, max_eq_left hx]
  · rw [Profile.step_apply_of_notMem hz, Profile.piece_apply_of_notMem _ hz]

private theorem slotKer_step {M : Set (Z G)} (hm : MeasurableSet M) (hb : M ⊆ B.strip)
    {x} (hx : x ∈ Icc 0 B.h) :
    F.slotKer B w (Profile.step M x) =
      (F.proj (B.box x) w M ⊚ W.η.arr (F.fam.res B (B.box x) w)).ker := by
  rwₒ [step_eq B M hm hb x hx.1, (h.slotSplit B w).piece _ hm, h.slotKer_band B w hx,
    ← ker_comp, h.proj_res _ _ _ hm]

open Filter Topology in
private theorem tendsto_slotKer (P : Profile G) :
    Tendsto (fun s => F.slotKer B w (B.stairs P s)) atTop (𝓝 (F.slotKer B w P)) := by
  have : Nonempty (Icc 0 B.h) := ⟨0, le_rfl, B.h_nonneg⟩
  have anti := (h.slotSplit B w).anti
  refine tendsto_atTop_isGLB (anti.comp_monotone (B.stairs_mono P)) ⟨?_, ?_⟩
  · rintro _ ⟨s, rfl⟩; exact anti (B.stairs_le P s)
  · intro X hx
    refine le_ciInf fun x => (hx (mem_range_self {x})).trans ?_
    apply le_trans (anti (B.layer_le_stairs P (Finset.mem_singleton_self x)))
    rw [Box.layer, h.slotKer_step B w (B.measurableSet_zone ..)
      (B.zone_subset_strip ..) x.2, check]

end Valid

namespace Basis

variable (h : F.Basis) (B : Box) (w : ℝ)
include h

private theorem len_stairs (P : Profile G) (s) :
    len (F.slotKer B w (B.stairs P s)) =
      F.fam.ρ * (B.mass - F.intensity.m (B.stairs P s)) := by
  refine B.induction_stairs P (C := fun X =>
    len (F.slotKer B w X) = F.fam.ρ * (B.mass - F.intensity.m X)) ?_ ?_ s
  · intro x M hx hx' hm hb _
    rw [h.slotKer_step B w hm hb ⟨hx, hx'⟩, Valid.step_eq B M hm hb x hx, mul_sub,
      ← h.len_proj _ w hm, ← (h.epi_res (Box.band_box_le hx') w).len_comp (by wt),
      eq_sub_iff_add_eq', len_add_ker, ← h.rk_slot B w]
    congr 1; wt
  · intro X Y _ _ hd ix iy
    have e := len_val (F.slotKer B w X) (F.slotKer B w Y)
    rw [← (h.slotSplit B w).sup, ← (h.slotSplit B w).inf, hd.eq_bot, bot_eq_zero,
      h.slotKer_zero, len_full, h.rk_slot, ix, iy] at e
    have m := F.intensity.m_sup_add_m_inf X Y
    rw [hd.eq_bot, bot_eq_zero, Intensity.m_zero, add_zero] at m
    rw [m]
    linear_combination e

open Filter Topology in
theorem len_slotKer (P : Profile G) :
    len (F.slotKer B w P) = F.fam.ρ * (B.mass - F.intensity.m (P ⊓ B.profile)) := by
  rw [← Valid.slotKer_clip]
  refine tendsto_nhds_unique ((continuous_len.tendsto _).comp (h.tendsto_slotKer ..)) ?_
  simp only [Function.comp_def, h.len_stairs]
  exact tendsto_const_nhds.mul (tendsto_const_nhds.sub
    (F.intensity.tendsto_m_stairs B inf_le_right))

theorem dist_slotKer (P Q : Profile G) :
    dist (F.slotKer B w P) (F.slotKer B w Q) =
      F.fam.ρ * F.intensity.δ (P ⊓ B.profile) (Q ⊓ B.profile) := by
  have e : P ⊓ B.profile ⊓ (Q ⊓ B.profile) = P ⊓ Q ⊓ B.profile := by
    rw [inf_inf_inf_comm, inf_idem]
  rw [Cut.dist_eq, d1_eq_sub, ← (h.slotSplit B w).inf, ← (h.slotSplit B w).sup,
    h.len_slotKer, h.len_slotKer, Intensity.δ_eq, e, inf_sup_right, ← mul_sub,
    sub_sub_sub_cancel_left]

theorem slotKer_congr {P Q} (hδ : F.intensity.δ P Q = 0) :
    F.slotKer B w P = F.slotKer B w Q := by
  refine dist_eq_zero.mp (le_antisymm ?_ dist_nonneg)
  rw [h.dist_slotKer]
  exact mul_nonpos_of_nonneg_of_nonpos h.ρ_pos.le ((F.intensity.δ_inf_right ..).trans hδ.le)

variable {B w}

private theorem map_slotKer {F' : PhaseRF W S G} (h' : F'.Valid)
    {A : Box} (ha : A ≤ B) {u v} {f}
    (hf : f :ₒ F.fam.S B u ⟶ F'.fam.S A v)
    (g : ℝ → W.C.Arr)
    (hg : ∀ s, g s :ₒ F.fam.S (B.box s) u ⟶ F'.fam.S (A.box s) v)
    (res : ∀ s, s ≤ A.h → g s ⊚ F.fam.res B (B.box s) u =
                           F'.fam.res A (A.box s) v ⊚ f)
    (proj : ∀ s {E}, MeasurableSet E →
      F'.proj (A.box s) v E ⊚ W.η.arr (g s) =
        W.η.arr (g s) ⊚ F.proj (B.box s) u E)
    (P : Profile G) :
    (W.η.arr f).map (F.slotKer B u P) ≤ F'.slotKer A v P := by
  refine h'.into_slotKer (by wt) fun {s} hs hs' => ?_
  have hm := A.measurableSet_zone P s
  rwₒ [← map_comp, ← W.η.arr_compT, ← res s hs', W.η.arr_compT, map_comp,
    map_le_iff_le_comap, ← ker_comp, proj _ hm]
  exact (h.test B u P ⟨hs.le, hs'.trans ha.2⟩).trans (((h.masks ..).ker_anti
    hm (B.measurableSet_zone ..)
    (fun _ hz => ⟨Band.strip_mono ha.1 hz.1, hz.2⟩)).trans (ker_le_ker_comp ..))

theorem slotKer_hom {F' : PhaseRF W S G} (h' : F'.Valid)
    {f} (hf : F.IsHom F' f) (B w P) :
    (W.η.arr (f (.slot B w))).map (F.slotKer B w P) ≤ F'.slotKer B w P :=
  h.map_slotKer h' le_rfl (hf.fam.on _) (fun s => f (.slot (B.box s) w))
    (fun _ => hf.fam.on _) (fun _ _ => hf.fam.res ..) (fun _ => hf.proj _ _) P

theorem map_slotKer_rad (B) {q} (hq : q ∈ S) {u v} (hu : u ≤ v) (P) :
    (W.η.arr ((F.fam.slot B).rad q u v)).map (F.slotKer B u P) =
      F.slotKer B v P := by
  apply eq_of_len_eq
  · exact h.map_slotKer h.toValid le_rfl (by wt) (fun s => (F.fam.slot (B.box s)).rad q u v)
      (by wt) (fun _ _ => ((h.rf.res_hom ..).rad ..).symm) (fun _ => h.proj_rad _ _ _ _) P
  · rwₒ [(h.iso_rad B hq hu).mono.len_map, h.len_slotKer, h.len_slotKer]

theorem comap_slotKer_rad (B) {q} (hq : q ∈ S) {u v} (hu : u ≤ v) (P) :
    (W.η.arr ((F.fam.slot B).rad q u v)).comap (F.slotKer B v P) =
      F.slotKer B u P := by
  rwₒ [← h.map_slotKer_rad B hq hu, (h.iso_rad B hq hu).mono.comap_map]

omit h in
theorem len_comap_epi {C : Sheet} [C.Length] {f : C.Arr} {X Y U}
    (on : f :ₒ X ⟶ Y) (e : f.Epi) (h : U ≤ Y.full) :
    len (f.comap U) = X.rk - Y.rk + len U := by
  rw [len_comap, e.im, on.tgt, inf_eq_right.mpr h]
  rw [← on.src, ← on.tgt, ← len_add_ker, e.len_eq, add_sub_cancel_left, add_comm]

theorem slotKer_res {A : Box} (ha : A ≤ B) (w P) :
    (W.η.arr (F.fam.res B A w)).comap (F.slotKer A w P) =
      F.slotKer B w (P ⊓ A.profile) := by
  symm
  apply eq_of_len_eq
  · rwₒ [← map_le_iff_le_comap, ← Valid.slotKer_clip A w P]
    refine h.map_slotKer h.toValid ha (by wt)
      (fun s => F.fam.res (B.box s) (A.box s) w) (by wt) ?_
      (fun _ => h.proj_res _ _ _) _
    intro s hs
    rw [h.rf.res_comp ha (Box.band_box_le hs),
      h.rf.res_comp (Box.band_box_le (hs.trans ha.2)) (Box.box_le_box ha.1 le_rfl)]
  · rw [len_comap_epi (X := W.η.ob (F.fam.S B w)) (by wt) (h.epi_res ha w) (h.slotKer_le ..),
      h.len_slotKer, h.len_slotKer, inf_assoc, inf_eq_left.mpr (Box.profile_mono ha),
      h.rk_slot, h.rk_slot]
    ring

theorem map_slotKer_res {A : Box} (ha : A ≤ B) (w P) :
    (W.η.arr (F.fam.res B A w)).map (F.slotKer B w P) =
      F.slotKer A w P := by
  have ke := h.slotKer_res ha w A.profile
  rw [h.slotKer_box, comap_bot, inf_idem] at ke
  symm
  rwₒ [← (h.epi_res ha w).map_comap (U := F.slotKer A w P), h.slotKer_res ha, (h.slotSplit B w).inf,
    map_sup, ← ke, map_ker, sup_bot_eq]

theorem slotLaw : F.SlotLaw where
  host_slotKer B w P := ⟨h.rf.bundle_S B w, h.slotKer_le B w P⟩
  slotKer_zero := h.slotKer_zero
  slotKer_box := h.slotKer_box
  slotKer_clip := Valid.slotKer_clip
  slotKer_anti B w := (h.slotSplit B w).anti
  slotKer_sup B w := (h.slotSplit B w).sup
  slotKer_inf B w := (h.slotSplit B w).inf
  slotKer_piece B w := (h.slotSplit B w).piece
  len_slotKer := h.len_slotKer
  dist_slotKer := h.dist_slotKer
  slotKer_congr := h.slotKer_congr
  slotKer_res := h.slotKer_res
  map_slotKer_res := h.map_slotKer_res
  map_slotKer_rad := h.map_slotKer_rad
  slotKer_hom := h.slotKer_hom

end Basis
end OAI.NumberTheory.BSD.RADCOM.PhaseRF
