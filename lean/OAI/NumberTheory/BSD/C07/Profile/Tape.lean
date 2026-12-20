module

public import OAI.NumberTheory.BSD.C07.Profile.Generic
public import OAI.NumberTheory.BSD.C04.Slot.API
import OAI.NumberTheory.BSD.C07.Profile.Rigidity
import OAI.NumberTheory.BSD.C03.Strict
import OAI.NumberTheory.RankCircuits.Cash

noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.Masks
open AC

variable {G : PhaseGroup}

/-! ## Auxiliary lemmas for gluing and increments -/

/-- Clip a profile in `B` to `C`: either it becomes zero, or the clipping
can be done by a common subbox. -/
private theorem clip_cases {B C : Box} {P : Profile G} (hP : P ≤ B.profile G) :
    P ⊓ C.profile G = 0 ∨
      ∃ D ≤ B, D ≤ C ∧ P ⊓ C.profile G = P ⊓ D.profile G := by
  have h : P ⊓ C.profile G = P ⊓ (B.profile G ⊓ C.profile G) := by
    rw [← inf_assoc, inf_eq_left.mpr hP]
  rw [h]
  rcases B.inf_profile_cases C G with hz | ⟨D, hB, hC, hBC⟩
  · rw [hz]
    exact .inl (inf_eq_right.mpr P.nonneg)
  · exact .inr ⟨D, hB, hC, by rw [hBC]⟩

public theorem one_box {α : Type*} [Preorder α] [OrderTop α]
    (k : Box → Profile G → α)
    (hmono : ∀ B, Antitone (k B)) (hzero : ∀ B, k B 0 = ⊤)
    (hres : ∀ {B C}, C ≤ B → ∀ P, k C P = k B (P ⊓ C.profile G))
    {B : Box} {P : Profile G} (hP : P ≤ B.profile G) (C : Box) :
    k B P ≤ k C P := by
  rw [hres (le_refl C)]
  rcases clip_cases (C := C) hP with h | ⟨D, hB, hC, h⟩
  · rw [h, hzero]
    exact le_top
  · rw [h, ← hres hC, hres hB]
    exact hmono B inf_le_left

public theorem incr_all (L : LayerLaw G) (r : ℝ) (c : Profile G → ℝ)
    (hs : ∀ P Q, c P + c Q ≤ c (P ⊔ Q) + c (P ⊓ Q))
    (hbox : ∀ (B : Box) {P Q}, P ≤ Q → Q ≤ B.profile G →
      c P - c Q ≤ r * (L.mass Q - L.mass P))
    {P Q} (h : P ≤ Q) :
    c P - c Q ≤ r * (L.mass Q - L.mass P) := by
  suffices ∀ R, c R - c (R ⊔ Q) ≤ r * (L.mass (R ⊔ Q) - L.mass R) from
    sup_eq_right.mpr h ▸ this P
  clear h
  refine Q.induction_one_box
    (Φ := fun Q => ∀ R, c R - c (R ⊔ Q) ≤ r * (L.mass (R ⊔ Q) - L.mass R))
    (fun {S T} hS hT R => ?_) (fun B S hS R => ?_)
  · rw [← sup_assoc]
    cash only [hT (R ⊔ S), hS R]
  · cash only [hs R S, L.mass_sup_add_mass_inf R S,
      hbox B (inf_le_right (a := R)) hS]

public theorem incr_dist (L : LayerLaw G) (r : ℝ) (c : Profile G → ℝ)
    (h : ∀ {P Q}, P ≤ Q → c P - c Q ≤ r * (L.mass Q - L.mass P)) (P Q : Profile G) :
    c P + c Q - 2 * c (P ⊔ Q) ≤ r * (L.mass (P ⊔ Q) - L.mass (P ⊓ Q)) := by
  cash only [L.mass_sup_add_mass_inf P Q, h (le_sup_left (a := P) (b := Q)),
    h (le_sup_right (a := P) (b := Q))]

section
variable {C : Stage} {X Y : C.Obj}

public theorem colen_comap {f : X ⟶ₒ Y} (hf : Function.Surjective f) (U : Y.Cut) :
    X.vol - len (f.comap U) = Y.vol - len U := by
  change len ⊤ - _ = len ⊤ - _
  rw [← gap_of_ge le_top, ← gap_of_ge le_top, ← f.gap_map,
    Hom.map_top, Hom.range_eq_top.mpr hf]

private theorem incr_comap (f : X ⟶ₒ Y) {U V : Y.Cut} (h : V ≤ U) :
    len (f.comap U) - len (f.comap V) ≤ len U - len V := by
  rw [← gap_of_ge h, ← gap_of_ge (f.comap_mono h)]
  exact f.gap_comap_le_comap U V

end

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes} {x : RDiag A pr}
    {M : Masks x G} {V : PlaceEnv A pr}

/-! ## Generic tape kernels -/

public theorem tapeResults [SlotAPI] (h : M.Base V) (s : M.SlotResults) :
    M.TapeResults := by
  have mono (w) : Antitone (M.tapeKer w) := fun _ _ hle =>
    iInf_mono fun B => (x.eval B w).fiber.comap_mono (s.slotKer_anti B w hle)
  have zero (w) : M.tapeKer w 0 = ⊤ := by simp [tapeKer, s.slotKer_zero]
  have sup (w P Q) : M.tapeKer w (P ⊔ Q) = M.tapeKer w P ⊓ M.tapeKer w Q := by
    simp only [tapeKer, s.slotKer_sup, Hom.comap_inf, iInf_inf_eq]
  have one {B : Box} (w) {P} (hP : P ≤ B.profile G) :
      M.tapeKer w P = (x.eval B w).fiber.comap (M.slotKer B w P) := by
    refine le_antisymm (M.tapeKer_le w P B) ((M.le_tapeKer w P).mpr fun C => ?_)
    refine one_box (fun D Q => (x.eval D w).fiber.comap (M.slotKer D w Q))
      (fun D => (x.eval D w).fiber.comap_mono.comp_antitone (s.slotKer_anti D w))
      ?_ ?_ hP C
    · simp [s.slotKer_zero]
    · intro D E he Q
      rw [← h.pre.res_eval he w, Bundle.Hom.comp_fiber, Hom.comp_comap, s.comap_res]
  have trad (p : pr) {a b} (hab : a ≤ b) (P) :
      (x.trad p hab).fiber.comap (M.tapeKer b P) = M.tapeKer a P := by
    unfold tapeKer
    rw [Hom.comap_iInf]
    refine iInf_congr fun B => ?_
    rw [← Hom.comp_comap, ← Bundle.Hom.comp_fiber, h.pre.eval_rad,
      Bundle.Hom.comp_fiber, Hom.comp_comap, s.comap_srad]
  have incr (w) {P Q} (hle : P ≤ Q) :
      len (M.tapeKer w P) - len (M.tapeKer w Q) ≤ x.rho * (M.law.mass Q - M.law.mass P) := by
    refine incr_all M.law x.rho (fun R => len (M.tapeKer w R)) ?_ ?_ hle
    · intro R S
      rw [sup, ← len_val]
      refine add_le_add le_rfl (strictMono_len.monotone ?_)
      exact sup_le (mono w inf_le_left) (mono w inf_le_right)
    · intro B R S hrs hS
      have hR := hrs.trans hS
      rw [one w hR, one w hS, mul_sub, ← s.colen_slotKer w hR, ← s.colen_slotKer w hS,
        sub_sub_sub_cancel_left]
      exact incr_comap _ (s.slotKer_anti B w hrs)
  have upper (w P) :
      (x.tape w).rank - len (M.tapeKer w P) ≤ x.rho * M.law.mass P := by
    have hi := incr w (show 0 ≤ P from P.nonneg)
    rw [zero, LayerLaw.mass_zero, sub_zero] at hi
    exact hi
  exact
   { tapeKer_anti := mono
     tapeKer_zero := zero
     tapeKer_sup := sup
     tapeKer_one_box := one
     tapeKer_box B w := by rw [one w le_rfl, s.slotKer_box, Hom.comap_bot]
     map_eval hw _ hP := by
       rw [one _ hP]
       exact Hom.map_comap_of_surjective (h.pre.eval_fiber_surjective hw) _
     comap_trad := trad
     colen_tapeKer hw _ hP := by
       rw [one _ hP]
       exact (colen_comap (h.pre.eval_fiber_surjective hw) _).trans (s.colen_slotKer _ hP)
     incr_tapeKer_le := incr
     colen_tapeKer_le := upper
     dist_tapeKer_le w P Q := by
       refine le_trans ?_ (incr_dist M.law x.rho (fun R => len (M.tapeKer w R)) (incr w) P Q)
       rw [dist_eq_d1, d1_eq_sub, sup, ← len_val]
       cash only
     incr_tapeKer_width hab _ _ hle := by
       obtain ⟨p⟩ := V.exists_prime
       rw [← trad p hab, ← trad p hab]
       exact incr_comap _ (mono _ hle)
     le_mass_of_tl hr w P hz := by
       refine M.law.le_mass_of_tl fun g => (le_max_left w 0).trans ?_
       have hu := upper w (P.tl (Z.mk 0 g))
       rw [hz, len_bot, sub_zero, h.pre.tape_rank] at hu
       exact le_of_mul_le_mul_left hu hr }

/-! ## Costs -/

omit [A.Tensor] in
private theorem eval_price {T S : A.Bundle} (f : T ⟶ᵦ S) (ht : T.Neutral)
    (hf : Function.Surjective f.fiber) {X : S.Cut} (hX : S.Good X) :
    -T.price (f.fiber.comap X) ≤ S.mass - S.price X := by
  have h := (S.proj X hX ∘ᵦ f).mass_le_price
  have hs : Function.Surjective (S.proj X hX ∘ᵦ f).fiber :=
    (Cut.proj_surjective X).comp hf
  rw [Hom.range_eq_top.mpr hs, Bundle.price_top, Bundle.mass_quot, ht.1, zero_mul,
      Bundle.Hom.comp_fiber, Bundle.proj_fiber, Hom.ker_comp, Cut.ker_proj] at h
  cash only [h]

private theorem sep_of_zero (h : M.Base V) (hr : x.rho = 0) : M.Sep := by
  intro F U hF hU hFU I
  refine ⟨0, fun B _ => ?_⟩
  let P := (B.profile G).cut (Z.g ⁻¹' U)
  have hu := hU.preimage (Z.continuous_g (G := G))
  refine ⟨P, ?_, le_rfl, (B.profile_lsc G).cut hu, ?_⟩
  · intro z
    unfold P
    rw [Profile.cut_apply _ _ (Z.continuous_g.measurable hF.measurableSet),
      Profile.cut_apply _ _ hu.measurableSet]
    exact Set.indicator_le_indicator_of_subset (Set.preimage_mono hFU) (B.profile G).nonneg z
  · have hz (w) : M.slotKer B w P = ⊤ := by
      have ht : (⊤ : (x.slot B w).Cut) = ⊥ :=
        len_eq_zero.mp ((h.pre.slot_rank B w).trans (by rw [hr, zero_mul]))
      exact le_antisymm le_top (ht.trans_le bot_le)
    exact ⟨fun w => by rw [hz]; exact Bundle.good_top _, by simp [slotCost, hz]⟩

public theorem costResults [SlotAPI] (h : M.Base V) (s : M.SlotResults) (t : M.TapeResults) :
    M.CostResults := by
  have good (B w P) (hg : (x.slot B w).Good (M.slotKer B w P)) : M.SlotGood B P := by
    intro a
    obtain ⟨p⟩ := V.exists_prime
    rcases le_total a w with hle | hle
    · rw [← s.comap_srad B p hle]; exact hg.comap _
    · rw [← s.map_srad B p hle]; exact hg.map _
  have tape {B : Box} (w) {P} (hP : P ≤ B.profile G) (hg : M.SlotGood B P) :
      (x.tape w).Good (M.tapeKer w P) := by
    rw [t.tapeKer_one_box w hP]; exact (hg w).comap _
  exact
   { slotGood_zero B w := by rw [s.slotKer_zero]; exact Bundle.good_top _
     slotGood_box B w := by rw [s.slotKer_box]; exact Bundle.good_bot _
     slotGood_sup hP hQ w := by rw [s.slotKer_sup]; exact (hP w).inf (hQ w)
     slotGood_inf hP hQ w := by rw [s.slotKer_inf]; exact (hP w).sup (hQ w)
     slotGood_iff B w P := ⟨fun hg => hg w, good B w P⟩
     slotGood_all hP hg C w := by
       rw [← M.slotKer_clip]
       rcases clip_cases (C := C) hP with hz | ⟨D, hB, hC, he⟩
       · rw [hz, s.slotKer_zero]
         exact Bundle.good_top _
       · rw [he, ← s.comap_res hC, ← s.map_res hB]
         exact ((hg w).map _).comap _
     good_tapeKer := tape
     good_tapeKer_iff {B w} hw {P} hP := by
       refine ⟨fun hg => good B w P ?_, tape w hP⟩
       rw [← t.map_eval hw hP]
       exact hg.map _
     slotCost_zero B w := by simp [slotCost, s.slotKer_zero]
     slotCost_box B w := by simp [slotCost, s.slotKer_box]
     slotCost_submod w _ _ hP hQ := by
       unfold slotCost
       rw [s.slotKer_sup, s.slotKer_inf]
       cash only [Bundle.price_super _ (hP w) (hQ w)]
     mass_minus_price_nonneg hw _ hX := sub_nonneg.mpr (h.pre.slot_price_le_mass hw hX)
     slotCost_nonneg hw _ hg := sub_nonneg.mpr (h.pre.slot_price_le_mass hw (hg _))
     neg_price_le_slotCost hw _ hP hg := by
       rw [t.tapeKer_one_box _ hP]
       exact eval_price _ (h.pre.tape_neutral _) (h.pre.eval_fiber_surjective hw) (hg _)
     loss_le {B w} hw {P} hP hg := by
       have hl := (x.eval B w).price_le _ (tape w hP hg)
       have hk : (x.eval B w).fiber.ker ≤ M.tapeKer w P := by
         rw [t.tapeKer_one_box w hP]; exact Hom.ker_le_comap _ _
       rw [inf_eq_right.mpr hk, t.map_eval hw hP, Bundle.Hom.price_ker] at hl
       change _ ≤ x.kerMass B w + _ at hl
       unfold slotCost BDiag.evalLoss
       cash only [hl]
     sep_of_zero := sep_of_zero h }

end OAI.NumberTheory.BSD.Masks
