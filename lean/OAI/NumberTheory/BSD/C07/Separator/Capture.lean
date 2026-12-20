module

public import OAI.NumberTheory.BSD.C07.Profile.Generic
public import OAI.NumberTheory.BSD.C07.Separator.Invoice
public import OAI.NumberTheory.BSD.C07.Trial.Reading
import OAI.NumberTheory.BSD.C07.Trial.Stain
import OAI.NumberTheory.BSD.C07.Separator.Charge
import OAI.NumberTheory.BSD.C07.Separator.Shape
import OAI.NumberTheory.BSD.C07.Separator.Prices
import OAI.NumberTheory.BSD.C14.Dual.Sat

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter OrderDual Set
open scoped Quaternion RealInnerProductSpace ENNReal Topology OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.BSD.C07.Separator
open Trial

variable {A : AC} {pr : Set Nat.Primes} {x : RDiag A pr}
  {G : PhaseGroup}

/-- Trial rate inputs. Also requires an observable phase with the following
property: any unit-ball covector on that phase pulls back to a variable
unit-ball covector on the reading; any event of this latter covector has
access with cost bounded by total slot mass. -/
@[expose]
public def Receives (M : Masks x G) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ B : Box,
    ∃ (C : Ctx B (x.slot B B.m).DCut) (O : Reading C)
      (g : O.D.Ω → G),
      (∀ {b : Box} (hb : b ≤ B), C.slot b = toDual (x.res hb B.m).fiber.ker) ∧
      (∀ s, MeasurableSet s →
        O.D.Represents (toDual (M.mask B B.m s)) {p | Z.mk (O.t p) (g p) ∈ s}) ∧
      (∀ i : Index, Billed K B (x.slot B B.m) i.1.1 (C.hit (C.batch i))) ∧
      ∀ v : ℍ, ‖v‖ ≤ 1 →
        ∃ u : O.D.Ω → ℍ, Measurable u ∧ (∀ p, ‖u p‖ ≤ 1) ∧
          (∀ᵐ p ∂O.D.mass, ⟪u p, O.γ p⟫ = ⟪v, (g p : ℍ)⟫) ∧
          ∀ s, MeasurableSet s →
            ∃ X, O.D.Represents X (u ⁻¹' s) ∧ (x.slot B B.m).cost X ≤ (x.slot B B.m).mass

variable {M : Masks x G}

section rep

variable {B : Box} {C : Ctx B (x.slot B B.m).DCut} (O : Reading C)
  (g : O.D.Ω → G)

private theorem ae_box :
    ∀ᵐ p ∂O.D.mass, (Z.mk (O.t p) (g p), O.u p) ∈ B.region G := by
  have h := (O.rep_region .finish le_rfl).ae.le
  rw [O.ok.slot.self, O.D.truth_top] at h
  exact h.mono (fun _ h => h trivial)

private theorem rep_ker (M : Masks x G) (hm : M.SlotResults)
    (hb : ∀ {b : Box} (h : b ≤ B), C.slot b = toDual (x.res h B.m).fiber.ker)
    (hs : ∀ s, MeasurableSet s →
      O.D.Represents (toDual (M.mask B B.m s)) {p | Z.mk (O.t p) (g p) ∈ s})
    (P : Profile G) :
    O.D.Represents (toDual (M.slotKer B B.m P)) {p | O.u p < P (Z.mk (O.t p) (g p))} := by
  let z p := Z.mk (O.t p) (g p)
  let X (b : Box) (h : b ≤ B) :=
    toDual ((x.res h B.m).fiber.comap (M.mask b B.m (Masks.testSet b P)))
  have hX (b : Box) (h : b ≤ B) :
      O.D.Represents (X b h) ({p | z p ∈ Masks.testSet b P} ∩
        {p | (z p, O.u p) ∈ b.region G}) := by
    unfold X
    rw [hm.comap_res_mask, toDual_sup, ← hb h]
    exact (hs _ (Masks.measurableSet_testSet _ _)).inf (O.rep_region .finish h)
  let I := {q : ℚ // (q : ℝ) ∈ Ioo 0 B.h}
  let b (i : I) : Box := ⟨B.band, i.val, i.property.1⟩
  have le i : b i ≤ B := ⟨le_rfl, i.property.2.le⟩
  have hY : O.D.Represents (⨆ i, X (b i) (le i)) {p | O.u p < P (z p)} := by
    refine (Stone.Represents.iSup (fun i => hX _ (le i)) O.closed).congr ?_
    filter_upwards [ae_box O g] with p hp
    refine propext ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨_,⟨_,h₁⟩,_,_,h₂⟩ := mem_iUnion.mp h
      exact h₂.trans h₁
    · change O.u p < P (z p) at h
      obtain ⟨q,hl,hu⟩ := exists_rat_btwn (lt_min h hp.2.2)
      exact mem_iUnion.mpr ⟨⟨q,hp.2.1.trans hl, lt_of_lt_of_le hu (min_le_right ..)⟩,
        ⟨hp.1,lt_of_lt_of_le hu (min_le_left ..)⟩,hp.1,hp.2.1,hl⟩
  have he : toDual (M.slotKer B B.m P) = ⨆ i, X (b i) (le i) := by
    simp_rw [Masks.slotKer, toDual_iInf]
    apply le_antisymm
    · refine iSup_le fun c => iSup_le fun hc => iSup_le fun _ =>
        (hX c hc).mono hY (fun p h => h.2.2.2.trans h.1.2)
    · exact iSup_le fun i => le_iSup_of_le (b i) (le_iSup_of_le (le i)
        (le_iSup_of_le i.property.2 le_rfl))
  exact he.symm ▸ hY

end rep

private def Separates (M : Masks x G) (F U : Set G) : Prop :=
  ∃ C : ℝ, ∀ B : Box, ∃ P : Profile G,
    (∀ z, z.g ∈ F → P z = B.profile G z) ∧
    (∀ z, z.g ∈ U → P z = 0) ∧
    P ≤ B.profile G ∧ P.Lsc ∧ M.SlotGood B P ∧
    M.slotCost B B.m P ≤ x.rho * (C * B.band.lower * B.h^2)

variable [A.Tensor] {V : PlaceEnv A pr}

private theorem slot_bill (hx : x.Pre V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B : Box,
      (x.slot B B.m).mass ≤ x.rho * (C * B.band.lower * B.h^2) := by
  obtain ⟨k,hk⟩ := hx.degree_bound
  exact ⟨_, by positivity, fun B => (hk.mono (le_max_left k 0) B B.m).trans
    (mul_le_mul_of_nonneg_left (budget_at_m B (le_max_right ..)) x.rho_nonneg)⟩

omit [A.Tensor] in
private theorem lsc_cost (S : A.Bundle) :
    LowerSemicontinuous (fun X => (S.cost X).toENNReal) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro z
  rcases eq_or_ne z ∞ with rfl|hz
  · simp
  · rw [← ENNReal.ofReal_toReal hz]
    change IsClosed {X | (S.cost X).toENNReal ≤ _}
    simpa [WithTop.toENNReal_le_ofReal ENNReal.toReal_nonneg] using S.cost_closed z.toReal

variable [Masks.GenericAPI]

private theorem separates [SlotAPI] (hm : M.Base V) (hr : 0 < x.rho) (hf : Receives M)
    (v : ℍ) (hv : ‖v‖ ≤ 1) (m : ℝ) (hten : 10 ≤ m) :
    Separates M {g | 100000000 < m * ⟪v, (g : ℍ)⟫} {g | m * ⟪v, (g : ℍ)⟫ < -100000000} := by
  obtain ⟨K,hK,hf⟩ := hf
  obtain ⟨R,hR,hw⟩ := slot_bill hm.pre
  refine ⟨32 / gap m * (K * growth m + R), fun B => ?_⟩
  obtain ⟨C,O,g,hb,hs,hi,hv'⟩ := hf B
  obtain ⟨u,um,hu,hug,hus⟩ := hv' v hv
  obtain ⟨d,hd⟩ := tuned_exists m B hten
  let S := x.slot B B.m
  let q := x.rho * K * (growth m * B.band.lower * B.h^2)
  let w := x.rho * (R * B.band.lower * B.h^2)
  let c X := (S.cost X).toENNReal
  have := B.band.lower_pos
  have := B.pos
  have hq : 0 < q := by unfold q; have := growth_pos hten; positivity
  have hw0 : 0 ≤ w := by unfold w; positivity
  have hz : c ⊥ = 0 := by simp [c]
  have hsub X Y : c (X ⊔ Y) + c (X ⊓ Y) ≤ c X + c Y := by
    have hnn : ∀ X, 0 ≤ S.cost X := hm.pre.slot_cost_nonneg le_rfl
    unfold c
    rw [← WithTop.toENNReal_add (hnn _) (hnn _), add_comm]
    exact (WithTop.toENNReal_mono (S.cost_submod ..)).trans WithTop.toENNReal_add_le
  have hw' (k : Sig) (t : ℝ) :
      ∃ X, O.D.Represents X {p | t ≤ weight k (u p)} ∧ c X ≤ ENNReal.ofReal w := by
    obtain ⟨X,hX,hXc⟩ := hus (weight k ⁻¹' Ici t) (measurableSet_Ici.preimage (by fun_prop))
    exact ⟨X,hX,WithTop.toENNReal_mono (hXc.trans (WithTop.coe_le_coe.mpr (hw B)))⟩
  have hbill i k :
      BSD.Separator.Bill (volume.restrict (Ioo (low m B) (2 * low m B)))
        (fun e => c (C.hit (C.batch (index d hd.rat i)) e k)) (ENNReal.ofReal (low m B * q)) := by
    have hle : low m B ≤ 2 * low m B := by linarith [hd.low_pos]
    have h := hi (index d hd.rat i) (hd.good ⟨hle, le_rfl⟩) hd.low_pos hle k
    rw [two_mul, add_sub_cancel_right, ← two_mul] at h
    refine h.relax (ENNReal.ofReal_le_ofReal ?_)
    rw [hm.pre.slot_rank]
    unfold q
    exact le_trans (le_of_eq (by ac_rfl))
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd.m_mul_singleFee
        (mul_nonneg hr.le hK.le)) hd.low_pos.le)
  obtain ⟨e,he,r,hr',hcost⟩ :=
    charged_signal O c hz hsub (lsc_cost S) u um hu hw0 hw' hd hq hbill
  obtain ⟨P,hl,hb',hp,hn,hlev⟩ := shape G hv hd he.1 hr'
  have hc : S.cost (toDual (M.slotKer B B.m P)) ≤ (32 / gap m * (q+w) : ℝ) := by
    refine (WithTop.toENNReal_le_ofReal (by have := gap_pos hten; positivity)).mp
      (hcost _ ((rep_ker O g M hm.slot hb hs P).congr ?_))
    filter_upwards [ae_box O g,hug] with p hp he
    rw [he]
    exact propext (hlev _ _ hp)
  obtain ⟨hgc,hc'⟩ := AC.Bundle.cost_le_coe.mp hc
  refine ⟨P, fun z h => hp z (le_of_lt h), fun z h => hn z (le_of_lt h),
    hb',hl,(hm.cost.slotGood_iff B B.m P).mpr hgc,hc'.trans_eq ?_⟩
  unfold q w; ring

namespace Separates

variable {F F' U U' : Set G}

omit [A.Tensor] [Masks.GenericAPI] in
private theorem mono (h : Separates M F U) (hF : F' ⊆ F) (hU : U' ⊆ U) :
    Separates M F' U' := by
  obtain ⟨C,h⟩ := h
  refine ⟨C, fun B => ?_⟩
  obtain ⟨P,hp,hn,h⟩ := h B
  exact ⟨P, fun z hz => hp z (hF hz),fun z hz => hn z (hU hz),h⟩

private theorem top (hm : M.Base V) (F) : Separates M F ∅ := by
  obtain ⟨C,_,hc⟩ := slot_bill hm.pre
  exact ⟨C, fun B => ⟨_, fun _ _ => rfl, fun _ => False.elim, le_rfl,
    B.profile_lsc G, hm.cost.slotGood_box B, (hm.cost.slotCost_box ..).trans_le (hc B)⟩⟩

private theorem bot (hm : M.Base V) (U) : Separates M ∅ U :=
  ⟨0, fun B => ⟨0, fun _ => False.elim, fun _ _ => rfl, (B.profile G).nonneg,
    Profile.lsc_zero, hm.cost.slotGood_zero B, by simp [hm.cost.slotCost_zero]⟩⟩

private theorem grid (hm : M.Base V) (h : Separates M F U) (h' : Separates M F' U') :
    Separates M (F ∪ F') (U ∩ U') ∧ Separates M (F ∩ F') (U ∪ U') := by
  obtain ⟨C,h⟩ := h
  obtain ⟨D,h'⟩ := h'
  refine And.imp (fun h => ⟨C+D,h⟩) (fun h => ⟨C+D,h⟩) ?_
  rw [← forall_and]
  intro B
  obtain ⟨P,hp,hn,hb,hl,hg,hc⟩ := h B
  obtain ⟨Q,hp',hn',hb',hl',hg',hc'⟩ := h' B
  have gs := hm.cost.slotGood_sup hg hg'
  have gi := hm.cost.slotGood_inf hg hg'
  have hcost := (hm.cost.slotCost_submod _ hg hg').trans (add_le_add hc hc')
  rw [← mul_add, ← add_mul, ← add_mul] at hcost
  refine ⟨⟨P ⊔ Q, ?_, ?_, sup_le hb hb', hl.sup hl', gs,
      (le_add_of_nonneg_right (hm.cost.slotCost_nonneg le_rfl gi)).trans hcost⟩,
    ⟨P ⊓ Q, ?_, ?_, inf_le_left.trans hb, hl.inf hl', gi,
      (le_add_of_nonneg_left (hm.cost.slotCost_nonneg le_rfl gs)).trans hcost⟩⟩
  · rintro z (hz|hz)
    · rw [Profile.sup_apply, hp z hz, max_eq_left (hb' z)]
    · rw [Profile.sup_apply, hp' z hz, max_eq_right (hb z)]
  · rintro z ⟨hz,hz'⟩
    rw [Profile.sup_apply, hn z hz, hn' z hz', max_self]
  · rintro z ⟨hz,hz'⟩
    rw [Profile.inf_apply, hp z hz, hp' z hz', min_self]
  · rintro z (hz|hz)
    · rw [Profile.inf_apply, hn z hz, min_eq_left (Q.nonneg z)]
    · rw [Profile.inf_apply, hn' z hz, min_eq_right (P.nonneg z)]

end Separates

/-- Cheap separation from the trial condition. -/
public theorem Receives.sep [SlotAPI] (hf : Receives M) (hm : M.Base V) (hr : 0 < x.rho) :
    M.Sep := by
  intro F U hF hU hsub _
  have hs : Separates M F Uᶜ := by
    refine hF.induction_on (Separates.bot hm _)
      (fun _ _ h hs => hs.mono h Subset.rfl)
      (fun _ _ hs ht => by simpa using (hs.grid hm ht).1)
      (fun a ha => ?_)
    refine hU.isClosed_compl.isCompact.induction_on
      ⟨_, univ_mem, Separates.top hm _⟩
      (fun _ _ h ⟨_,hu,hs⟩ => ⟨_,hu,hs.mono Subset.rfl h⟩)
      (fun _ _ ⟨_,hu,hs⟩ ⟨_,hv,ht⟩ => ⟨_, inter_mem hu hv, (hs.grid hm ht).2⟩)
      (fun b hb => ?_)
    have hab : (a : ℍ) ≠ b := fun e => hb ((Subtype.ext (Subtype.ext e) : a = b) ▸ hsub ha)
    obtain ⟨v,hv,m,hten,ha,hb⟩ := margin hab (by simp) (by simp)
    have hc : Continuous (fun g : G => m * ⟪v,(g : ℍ)⟫) := by fun_prop
    exact ⟨_, mem_nhdsWithin_of_mem_nhds ((isOpen_lt hc continuous_const).mem_nhds hb),
      _, mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const hc).mem_nhds ha),
      separates hm hr hf v hv m hten⟩
  obtain ⟨C,hC⟩ := hs
  refine ⟨C, fun B _ => ?_⟩
  obtain ⟨P,hp,hn,hb,h⟩ := hC B
  refine ⟨P, fun z => ?_, fun z => ?_, h⟩
  · rw [Profile.cut_apply _ _ (hF.measurableSet.preimage Z.continuous_g.measurable)]
    exact indicator_apply_le' (fun hz => (hp z hz).ge) (fun _ => P.nonneg _)
  · rw [Profile.cut_apply _ _ (hU.measurableSet.preimage Z.continuous_g.measurable)]
    exact le_indicator_apply (fun _ => hb z) (fun hz => (hn z hz).le)

end OAI.NumberTheory.BSD.C07.Separator
