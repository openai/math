module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Drops
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Flake

/-!
# Ink preparation: clamp finite places with sign control
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Studio

open _root_.NumberField

variable {F : GField}

def spill (p : Pin) (a : F) : Pin := flake (F.emb a) - p

lemma spill_eq (p) (a : F) (x : PinPoint) :
    spill p a x = Real.log ((x.place F).abv a) - p x := by
  rw [spill, Voice.sub_apply, flake_eq, PinPoint.abv_place]

lemma spill_mul {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (p) (x : PinPoint) :
    spill p (a*b) x = spill p a x + Real.log ((x.place F).abv b) := by
  rw [spill_eq, spill_eq, map_mul,
    Real.log_mul ((x.place F).abv.pos ha).ne' ((x.place F).abv.pos hb).ne']
  ring

def Clamped (p : Pin) (C : ℝ) (a : F) : Prop :=
  a ≠ 0 ∧ ∀ x : PinPoint, x.rational ≠ noon →
    0 ≤ spill p a x ∧ spill p a x ≤ C * speck x ∧
    (p x ≤ 0 → spill p a x ≤ -p x)

private lemma patch (v : FinPlace F) :
    ∃ B : ℝ, ∀ r : ℝ, ∃ a : F, a ≠ 0 ∧
      Real.log (v.toPlace.abv a) - r ∈ Set.Icc 0 B ∧
      (r ≤ 0 → Real.log (v.toPlace.abv a) ≤ 0) ∧
      (∀ w : FinPlace F, w ≠ v → w.toPlace.abv a = 1) := by
  obtain ⟨a,ha,hab,haw⟩ := drop_finite v
  let L := Real.log (v.toPlace.abv a)
  have hL : L < 0 := Real.log_neg (v.toPlace.abv.pos ha) hab
  refine ⟨-L, fun r => ⟨a ^ ⌊r/L⌋, zpow_ne_zero _ ha, ?_, ?_, ?_⟩⟩
  · rw [map_zpow₀, Real.log_zpow]
    exact ⟨sub_nonneg.mpr ((le_div_iff_of_neg hL).mp (Int.floor_le _)), by
      change (⌊r/L⌋:ℝ) * L - r ≤ -L
      linarith [(div_lt_iff_of_neg hL).mp (Int.lt_floor_add_one (r/L))]⟩
  · rw [map_zpow₀, Real.log_zpow]
    intro hr
    exact mul_nonpos_of_nonneg_of_nonpos
      (Int.cast_nonneg (Int.floor_nonneg.mpr
        (div_nonneg_of_nonpos hr hL.le))) hL.le
  · intro w h
    rw [map_zpow₀, haw w h, one_zpow]

private def base (v : FinPlace F) := v.toPlace.restrict (algebraMap ℚ F)

private lemma finite_block (F : GField) (s : Finset (Place ℚ)) :
    ∃ t : Finset (FinPlace F), ∀ v, base v ∈ s → v ∈ t := by
  have hf : ((fun w : Place F => w.restrict (algebraMap ℚ F)) ⁻¹' (s : Set _)).Finite :=
    s.finite_toSet.preimage' fun _ _ => Place.finite_fiber _ _
  have hi : Function.Injective (@Place.finite F _ _) := fun _ _ h => Place.finite.inj h
  have ht := hf.preimage hi.injOn
  exact ⟨ht.toFinset, fun v hv => ht.mem_toFinset.mpr hv⟩

lemma clamp (F : GField) (s : Finset (Place ℚ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : Pin), p.Through F →
      (∀ x : PinPoint, x.rational ∉ s → p x = 0) → ∃ a : F, Clamped p C a := by
  classical
  obtain ⟨t,ht⟩ := finite_block F s
  choose B hB using @patch F
  obtain ⟨C,hC⟩ := (t.finite_toSet.image (fun v => B v / dust (base v))).bddAbove
  refine ⟨max 0 C,le_max_left .., fun p hp hs => ?_⟩
  choose z hz hfit hsg hoth using fun v => hB v (p.down F v.toPlace)
  refine ⟨∏ v ∈ t, z v, Finset.prod_ne_zero_iff.mpr (fun _ _ => hz _),fun x hx => ?_⟩
  obtain ⟨v,hv⟩ := finite_restrict_of_ne hx F
  change x.place F = v.toPlace at hv
  have hb : base v = x.rational := by rw [base, ← hv, PinPoint.rational_place]
  rw [spill_eq,hv,map_prod]
  by_cases h : v ∈ t
  · rw [Finset.prod_eq_single_of_mem v h (fun _ _ ne => hoth _ _ (Ne.symm ne)),
      ← hp.down x,hv]
    refine ⟨(hfit v).1,(hfit v).2.trans ?_,fun hr => by linarith [hsg v hr]⟩
    rw [speck, ← hb]
    exact (div_le_iff₀ (dust_pos (base v))).mp ((hC ⟨_,h,rfl⟩).trans (le_max_right ..))
  · rw [Finset.prod_eq_one (fun w hw => hoth w v (fun e => h (e ▸ hw))),
      Real.log_one, hs x (by rw [← hb]; exact fun e => h (ht v e)), sub_zero, neg_zero]
    exact ⟨le_rfl,mul_nonneg (le_max_left ..) (speck_pos x).le,fun _ => le_rfl⟩

end Studio
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
