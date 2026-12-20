module

public import OAI.NumberTheory.BSD.RADCOM.C07.E.Kernel
public import OAI.NumberTheory.BSD.RADCOM.C07.D.Local
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Theory
public import OAI.NumberTheory.BSD.RADCOM.C07.E.Collision
public import OAI.NumberTheory.BSD.RADCOM.C07.PrSlot.Task
import OAI.NumberTheory.BSD.RADCOM.ST.SepTheory
import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Savings
import OAI.NumberTheory.BSD.RADCOM.C07.E.Three
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Loss.Sum
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Saturation
import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Mass

/-!
# Collision savings bounded by degree loss
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.PhaseRF.Prefull

open C09.Energy MeasureTheory

variable {G : QGroup}


lemma overlap_pair (I : Band) (x : Z G) {A : Box}
    (high : A.band = I.translate (2 * x.t))
    (P : Profile G) {Q : Profile G} (hq : Q ≤ A.profile) (c : ℝ) :
    c * (overlap P Q x + overlap P Q (x^2)) =
      ∫ z in I.strip, z.R * (c * (P z + x.R * P (z*x)) * Q (z*x^2)) ∂kappa G := by
  let f z := Z.R z * P z * Q (z*x)
  have e : overlap P Q x = ∫ z, f (z*x) ∂kappa G :=
    (integral_mul_right_eq_self f x).symm
  have hf : Integrable (fun z => f (z*x)) (kappa G) :=
    (measurePreserving_mul_right _ x).integrable_comp_of_integrable (overlap_integrable P Q x)
  rw [e, overlap, ← integral_add hf (overlap_integrable ..), ← integral_const_mul,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  · apply integral_congr_ae
    filter_upwards with z
    dsimp [f]
    rw [Z.R_mul, sq, mul_assoc z]
    ring
  · intro z hz
    have hz' : z * x^2 ∉ A.strip := by
      rw [high, show 2 * x.t = (x^2).t by simp [sq, two_mul],
        Band.mem_strip_translate, mul_inv_cancel_right]
      exact hz
    rw [show Q (z * x^2) = 0 from le_antisymm
        ((hq _).trans (A.profile_of_notMem hz').le) (Q.nonneg _),
      mul_zero, mul_zero]

open Sheet OAI.NumberTheory.HeckeWeil.AR

variable [EvalTheory] [KernelTheory]
variable {W : Coh} [W.Here] {S : GoodSet}
  {F : PhaseRF W S G} {R : Rotation (W.evalBase S) G} (h : F.Prefull R)
  {P Q : Profile G} {A : Box} {w : ℝ}

include h

lemma gap_eval_map (hq : Q ≤ A.profile) (hd : P ⊓ Q = 0)
    (hw : P.mass + Q.mass ≤ w) :
    gap ((W.η.arr (F.fam.eval A w)).map (F.ker w P)) (F.slotKer A w Q) =
      F.fam.ρ * Q.mass := by
  have m := P.mass_sup_add_mass_inf Q
  rw [hd, Profile.mass_zero, add_zero] at m
  rw [Arr.gap_map, ← h.toValid.k.ker_of_le_box hq, gap, ← h.toValid.k.ker_sup,
    h.interpolates, h.interpolates, m, max_eq_left (sub_nonneg.mpr hw),
    max_eq_left (sub_nonneg.mpr ((le_add_of_nonneg_right Q.mass_nonneg).trans hw))]
  · ring
  · rw [W.η.src_arr, (h.rf.valid.eval ..).1]
    exact (h.toValid.k.host_ker ..).le

lemma span (hq : Q ≤ A.profile) (hd : P ⊓ Q = 0)
    (hw : P.mass + Q.mass ≤ w) :
    (W.η.arr (F.fam.eval A w)).map (F.ker w P) ⊔ F.slotKer A w Q =
      (W.η.ob (F.fam.S A w)).full := by
  apply eq_of_len_eq
  · refine sup_le ((Arr.map_le_full _ _).trans ?_) (h.toValid.k.host_slotKer ..).le
    rw [W.η.tgt_arr, (h.rf.valid.eval ..).2]
  · have g := h.gap_eval_map hq hd hw
    rw [gap_eq_sup, h.toValid.k.len_slotKer, inf_eq_left.mpr hq,
      show F.intensity = _ from h.haar, Intensity.m_haar] at g
    change _ = W.r _
    rw [h.rf.rank_S]
    linear_combination g

lemma integral_stain (hq : Q ≤ A.profile) (hd : P ⊓ Q = 0)
    (hw : P.mass + Q.mass ≤ w)
    (p : S) {D} (hD : 0 ≤ D) :
    let f ω := F.stain p ω w D (F.specKer p w D P) A Q
    Integrable f ((W.evalBase S).μ p) ∧
    ∫ ω, f ω ∂(W.evalBase S).μ p =
      (W.place p.val).cutDefect D (F.fam.eval A w) (F.ker w P) (F.slotKer A w Q) := by
  let v := W.place p.val
  have weight : v.weight = 1 := W.place_weight _
  let C := (F.eva p w D A).map (F.specKer p w D P)
  let S' := F.locSlotKer p D A w Q
  rw [v.cutDefect_eq D (h.rf.valid.eval ..), weight, one_mul, h.gap_eval_map hq hd hw]
  simp only [h.stain_eq _ _ hD _ hq, LocLen.gap]
  have i (X) : Integrable (fun ω => ω.len X) v.law :=
    (v.continuous_len X).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨(integrable_const _).sub ((i C).sub (i (C ⊓ S'))), ?_⟩
  have hx := v.local_red hD (F.fam.S A w)
  have hc : C ≤ _ := h.toValid.eva_le w D A _

  change ∫ ω, D * (F.fam.ρ * Q.mass) - (ω.len C - ω.len (C ⊓ S')) ∂v.law =
    _ - W.charge.gap C S'
  rw [integral_sub (integrable_const _) ((i C).sub' (i (C ⊓ S'))),
    integral_const, probReal_univ, one_smul, integral_sub (i C) (i (C ⊓ S')),
    v.integral_len hx hc, v.integral_len hx (inf_le_left.trans hc),
    weight, div_one, div_one]
  rfl

variable [LocalTheory] [SlotTheory] [W.TorComplete]

lemma exists_savings_le (hq : Q ≤ A.profile) (hd : P ⊓ Q = 0)
    (hw : P.mass + Q.mass ≤ w)
    (p : S) :
    ∃ D, 0 ≤ D ∧ F.fam.ρ * savings R P Q p ≤
      (W.place p.val).cutDefect D (F.fam.eval A w) (F.ker w P) (F.slotKer A w Q) := by
  let I := A.band.translate (-(2 * logPrime p))
  have high : A.band = I.translate (2 * logPrime p) :=
    by simp [I, Band.translate_translate]
  let D := max 0 ((P.height + P.height + A.h) *
    (logPrime p * (I.translate (logPrime p)).nuHi))
  have hD : 0 ≤ D := le_max_left ..
  refine ⟨D, hD, ?_⟩
  obtain ⟨hi,e⟩ := h.integral_stain hq hd hw p hD
  have i1 := integrable_overlap R P Q p 1
  have i2 := integrable_overlap R P Q p 2
  rw [← e, savings, show Finset.Icc 1 (2 : ℕ) = {1,2} by decide,
    Finset.sum_insert (by decide), Finset.sum_singleton, ← integral_add i1 i2,
    ← mul_assoc, mul_comm F.fam.ρ, ← integral_const_mul]
  apply integral_mono ((i1.add i2).const_mul _) hi
  intro ω
  let x := R.α ⟨p,ω⟩
  change logPrime p * F.fam.ρ * (overlap P Q (x^1) + overlap P Q (x^2)) ≤ _
  rw [pow_one, overlap_pair I x high P hq, show x.R = _ from exp_logPrime p]
  exact h.integral_le_stain ω w I high P hq hD (le_max_right ..)

/-- Collision bound. No fullness or lsc needed. -/
public theorem collision_le (hq : Q ≤ A.profile) (hd : P ⊓ Q = 0)
    (hw : P.mass + Q.mass ≤ w)
    (s : Finset S) :
    F.h w (P ⊔ Q) ≤
      F.h w P + F.charge A w Q - ↑(∑ p ∈ s, savings R P Q p) := by
  by_cases t : F.h w P = ⊤
  · rw [t, EReal.top_add_of_ne_bot (F.charge_ne_bot _ _ _), EReal.top_sub_coe]
    exact le_top
  by_cases t' : F.charge A w Q = ⊤
  · rw [t', EReal.add_top_of_ne_bot (F.h_ne_bot _ _), EReal.top_sub_coe]
    exact le_top
  have hp := F.h_ne_top.mp t
  have hq' := F.charge_ne_top.mp t'
  have k := h.toValid.k
  have hf := h.rf.valid.eval A w
  have hr : W.Reg (F.fam.T w) (F.ker w (P ⊔ Q)) := by
    rw [k.ker_sup, k.ker_of_le_box hq]
    exact hp.inf (hq'.comap hp.bundle hf)
  choose D hD le using h.exists_savings_le hq hd hw
  have loss : F.fam.ρ * ∑ p ∈ s, savings R P Q p ≤
      W.cutLoss (F.fam.eval A w) (F.ker w P) (F.slotKer A w Q) := by
    rw [Finset.mul_sum]
    apply le_trans _ (Coh.sum_cutDefect_le s (fun p => W.place p.val) D
      (fun _ _ _ _ hn => W.coprime (fun e => hn (Subtype.ext (Option.some.inj e))))
      (fun p _ => hD p) hf hp hq')
    exact Finset.sum_le_sum fun p _ => le p

  rw [W.cutLoss_eq hf, h.span hq hd hw, W.deg_full, ← k.ker_of_le_box hq, ← k.ker_sup] at loss
  rw [k.h_eq hr, k.h_eq hp, F.charge_of_reg hq', ← EReal.coe_add,
    ← EReal.coe_sub, EReal.coe_le_coe_iff, ← add_div, le_sub_comm, ← sub_div,
    le_div_iff₀' h.ρ_pos]
  linear_combination loss

end OAI.NumberTheory.BSD.RADCOM.PhaseRF.Prefull

namespace OAI.NumberTheory.BSD.RADCOM.PhaseRF

open Filter Topology C09.Energy

variable [EvalTheory] {W : Coh} [W.Here] {S : GoodSet} {G : QGroup}
  {F : PhaseRF W S G} {R : Rotation (W.evalBase S) G}

lemma Seeded.bump (h : F.Seeded R) {U : Set (Z G)} (hU : U ∈ 𝓝 (1 : Z G)) :
    ∃ P : Profile G, P.Lsc ∧ P.support ⊆ U ∧ 0 < P 1 ∧
      ∃ A : Box, P ≤ A.profile ∧ F.charge A 0 P ≠ ⊤ := by
  obtain ⟨p, hp, ha, _, C, _, hc⟩ :=
    ST.small_patch h.separates hU (ok := fun _ => True) (by simp)
  let A : Box := ⟨p.I, 1, zero_le_one⟩
  obtain ⟨P, L, l, u, le⟩ := hc A rfl
  refine ⟨P, L, ?_, ?_, A, u.trans (A.sector_le_profile _),
    (le.trans_lt (EReal.coe_lt_top _)).ne⟩
  · intro z hz
    apply ha
    by_contra hn
    have pos := (P.mem_support.mp hz).trans_le (u z)
    change z ∉ A.strip ∩ Z.g ⁻¹' p.U at hn
    rw [A.sector_apply p.isOpen.measurableSet, Set.indicator_of_notMem hn] at pos
    exact lt_irrefl _ pos
  · apply lt_of_lt_of_le _ (l 1)
    have hn : 1 ∈ A.strip ∩ Z.g ⁻¹' p.F := ⟨hp.1, show Z.g 1 ∈ p.F from interior_subset hp.2⟩
    rw [A.sector_apply p.compact.measurableSet, Set.indicator_of_mem hn]
    exact zero_lt_one

lemma Ready.collision_aux [W.TorComplete]
    [KernelTheory] [PrSlotTheory] [LocalTheory] [SlotTheory] (h : F.Ready R) :
    CollisionLaw R F.h (fun B => F.charge B 0) where
  ae {P Q} heq {w} _ := by
    have e : F.intensity.δ P Q = 0 := by
      rw [show F.intensity = _ from h.haar, Intensity.δ_haar, Profile.dist_eq_zero_iff]
      exact heq
    rw [PhaseRF.h, PhaseRF.h, h.toValid.k.ker_congr w e]
  zero _ := h.toValid.k.h_zero _
  limit _ _ ha := by
    simpa only [sub_zero, show F.intensity = _ from h.haar, Intensity.M_haar] using
      h.toValid.ps.recover h.isRF ha 0
  lsc A := by
    have lip : LipschitzWith ⟨F.fam.ρ, h.ρ_pos.le⟩ (F.slotKer A 0) := by
      refine LipschitzWith.of_dist_le_mul fun P Q => ?_
      rw [h.toValid.k.dist_slotKer, show F.intensity = _ from h.haar, Intensity.δ_haar]
      exact mul_le_mul_of_nonneg_left (P.dist_inf_right_le ..) h.ρ_pos.le
    exact (h.toValid.k.cutCost_lsc (h.rf.bundle_S A 0)).comp lip.continuous
  lattice A := h.toValid.k.charge_submod A 0
  box A := (h.toValid.k.regular_box A).charge_ne_top _ _
  bump := h.toSeeded.bump
  collision {P Q} _ _ hd {A} ha _ {w} hw _ s := by
    have c := h.toValid.ps.charge_add A Q 0 w
    rw [zero_add, inf_eq_left.mpr ha, show F.intensity = _ from h.haar,
      Intensity.M_haar] at c

    have pq : P + Q = P ⊔ Q := by
      ext z
      rw [Profile.add_apply, Profile.sup_apply, ← min_add_max, ← Profile.inf_apply, hd]
      exact zero_add _
    rw [Profile.mass_add] at hw
    rw [pq, add_assoc, add_comm _ (F.charge A 0 Q), ← c]
    exact h.toPrefull.collision_le ha hd hw.le s

public theorem collisionThm [KernelTheory] [PrSlotTheory] [LocalTheory] [SlotTheory] :
    CollisionThm where
  collision := Ready.collision_aux

end OAI.NumberTheory.BSD.RADCOM.PhaseRF
