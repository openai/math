module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Thin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Biproduct
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Stretched
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Grading
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic


set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open scoped ENNReal
open BSD.Bound

variable {I : Type*} {u n : I → ℝ}

namespace BSD.Depth

variable {C : Type*} {r : C → ℝ≥0∞}
  {X : I → DSeq C}

lemma ThinSeq.stretched (hx : ThinSeq r u n X) :
    Stretched (fun p : I × ℝ => |u p.1| + ell p.2) (fun p => |n p.1|)
      (fun p => radiusRank r (X p.1) p.2) := by
  obtain ⟨Q, hQ⟩ := hx.tiny
  refine ⟨Q.comp (Growth.id + Growth.id) + 1, ?_⟩
  rintro ⟨i, h⟩ t ht hu hn
  rw [Growth.add_apply, Growth.one_apply, Growth.comp_apply, Growth.add_apply, Growth.id_apply,
    max_eq_right (zero_le_one.trans ht)] at hn
  refine (radiusRank_mono _ _ (le_abs_self h)).trans
    (hQ i |h| t (abs_nonneg _) (zero_le_one.trans ht)
      ((Q.mono ?_).trans_lt ((lt_add_one _).trans_le hn)))
  simpa using (le_abs_self _).trans hu

lemma thinSeq_of_stretched
    (hs : PolyRank r (fun i => |u i| + |n i|) X)
    (ht : Stretched (fun p : I × ℝ => |u p.1| + ell p.2) (fun p => |n p.1|)
      (fun p => radiusRank r (X p.1) p.2)) :
    ThinSeq r u n X := by
  obtain ⟨Q, hQ⟩ := ht
  refine ThinSeq.of_small_add hs ⟨Q.comp (Growth.id + 1), fun i h t _ ht hn => ?_⟩
  rw [Growth.comp_apply, Growth.add_apply, Growth.one_apply, Growth.id_apply,
    max_eq_right (by positivity)] at hn
  refine (hQ (i, h) _ (le_add_of_nonneg_left (by positivity)) ?_ hn.le).trans ?_
  · rw [abs_of_nonneg (by positivity)]
    linarith
  gcongr
  linarith [abs_nonneg (u i), ell_nonneg h]

lemma ThinSeq.stretched_entry (hx : ThinSeq r u n X) :
    Stretched (fun p : Σ i, (X i).ι => |u p.1| + ell ((X p.1).d p.2))
      (fun p => |n p.1|) (fun p => r ((X p.1).obj p.2)) := by
  have h := hx.stretched.reindex fun p : Σ i, (X i).ι => (p.1, |((X p.1).d p.2 : ℝ)|)
  simp only [ell_abs] at h
  exact h.of_le fun p => le_radiusRank _ _ _ _ le_rfl


end BSD.Depth

namespace BSD.Bound

/-- Stretched-exponential decay in the integer lane number. -/
abbrev LaneDecay (f : ℤ → ℝ≥0∞) :=
  Stretched (fun _ => 0) (fun i : ℤ => |(i : ℝ)|) f

lemma LaneDecay.exists_bound {f : ℤ → ℝ≥0∞} (hf : LaneDecay f) (hn : ∀ i, f i ≠ ⊤) :
    ∃ c : ℝ, ∀ i, f i ≤ ENNReal.ofReal c := by
  obtain ⟨Q, hQ⟩ := hf
  obtain ⟨c, hc⟩ := ((Set.finite_Icc (-⌈Q 1⌉) ⌈Q 1⌉).image (fun i => (f i).toReal)).bddAbove
  refine ⟨max c (Real.exp (-1)), fun i => ?_⟩
  rcases le_total |(i : ℝ)| (Q 1) with hi | hi
  · have hi' : |i| ≤ ⌈Q 1⌉ := by exact_mod_cast hi.trans (Int.le_ceil _)
    rw [← ENNReal.ofReal_toReal (hn i)]
    exact ENNReal.ofReal_le_ofReal (le_max_of_le_left (hc ⟨i, abs_le.mp hi', rfl⟩))
  · exact (hQ i 1 le_rfl (by norm_num) hi).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))

end BSD.Bound

namespace BSD.Depth

variable {C : Type*} {r : C → ℝ≥0∞}

lemma ThinLanes.laneDecay {V : ℤ → C}
    (hx : ThinLanes r (fun i => DSeq.single 0 (V i))) :
    LaneDecay (fun i => r (V i)) :=
  (hx.stretched_entry.reindex fun i => ⟨i, ()⟩).mono (Poly.const _ (|0| + ell ((0:ℤ):ℝ)))

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.LaneDecay.thin {V : ℤ → C} (h : LaneDecay (fun i => r (V i)))
    (hn : ∀ i, r (V i) ≠ ⊤) :
    ThinLanes r (fun i => DSeq.single 0 (V i)) := by
  refine thinSeq_of_stretched ?_ ?_
  · obtain ⟨c, hc⟩ := h.exists_bound hn
    refine ⟨Growth.const c, fun i a ha => ?_⟩
    simpa [ha] using (hc i).trans (ENNReal.ofReal_le_ofReal (le_abs_self c))
  · refine ((h.reindex Prod.fst).mono (Poly.const _ _)).of_le fun p => ?_
    rw [radiusRank_single]
    split <;> simp

/-! ### Sigma Bool -/

lemma radiusRank_sigma {J : Type} [Finite J] (X : J → DSeq C) (b : ℝ) :
    radiusRank r (DSeq.sigma X) b = ∑' j, radiusRank r (X j) b :=
  ENNReal.tsum_sigma fun j k => if |((X j).d k : ℝ)| ≤ b then r ((X j).obj k) else 0

lemma ThinSeq.sigmaBool {X : I → Bool → DSeq C}
    (hf : ThinSeq r u n (fun i => X i false)) (ht : ThinSeq r u n (fun i => X i true)) :
    ThinSeq r u n (fun i => DSeq.sigma (X i)) :=
  (ht.sum hf).of_le fun _ _ _ => by
    rw [radiusRank_sum, radiusRank_sigma, tsum_fintype, Fintype.sum_bool]

end BSD.Depth

namespace BSD.Bound.Stretched

variable {w : I → ℝ} {J : I → Type*}

lemma sum_fiber [∀ i, Finite (J i)] {f : Sigma J → ℝ≥0∞}
    (hf : Stretched (fun p => u p.1) (fun p => w p.1) f)
    (hc : Moderate (fun i => |u i| + ell (w i)) (fun i => Nat.card (J i))) :
    Stretched u w (fun i => ∑' j, f ⟨i, j⟩) := by
  have hs : Stretched u w (fun i => ⨆ j, f ⟨i, j⟩) := by
    obtain ⟨Q, hQ⟩ := hf
    exact ⟨Q, fun i t ht hu hw => iSup_le fun j => hQ ⟨i, j⟩ t ht hu hw⟩
  refine (hs.mul_moderate hc).of_le fun i => ?_
  let := Fintype.ofFinite (J i)
  calc
    _ ≤ ∑' _ : J i, ⨆ j, f ⟨i, j⟩ := ENNReal.tsum_le_tsum fun j => le_iSup _ j
    _ = _ := by rw [mul_comm]; simp [Nat.card_eq_fintype_card]

lemma tsum_grading (G : Grading u J) {f : Sigma J → ℝ≥0∞}
    (hf : Stretched (fun p => u p.1) (fun p => max (w p.1) (G.deg p.1 p.2)) f) :
    Stretched u w (fun i => ∑' j, f ⟨i, j⟩) := by
  let K (p : I × ℕ) := {j // G.deg p.1 j = p.2}
  let r (a : Sigma K) : Sigma J := ⟨a.1.1, a.2⟩
  let sub (p : I × ℕ) : K p ↪ {j // G.deg p.1 j ≤ p.2} :=
    ⟨fun j => ⟨j, j.property.le⟩, fun _ _ h => by
      have e := congrArg Subtype.val h
      exact Subtype.ext e⟩
  have := G.finite
  have : ∀ p, Finite (K p) :=
    fun p => Finite.of_injective _ (sub p).injective
  have hg : Stretched (fun p => u p.1) (fun p => max (w p.1) (p.2:ℝ))
      (fun p : I × ℕ => ∑' j : K p, f (r ⟨p, j⟩)) := by
    refine sum_fiber (f := fun p => f (r p)) ((hf.reindex r).lower ?_) ?_
    · intro a
      change _ ≤ max (w a.1.1) (G.deg a.1.1 a.2)
      rw [a.2.property]
    · apply (G.moderate.of_le' ?_).mono
      · apply (Poly.refl _).of_le'
        intro p
        rw [abs_of_nonneg (by positivity)]
        gcongr
        rw [ell_le_iff, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        exact le_max_right ..
      intro p
      rw [Nat.abs_cast]
      exact_mod_cast Nat.card_le_card_of_injective _ (sub p).injective
  refine hg.tsum_nat.of_le fun i => ?_
  exact (ENNReal.tsum_fiberwise (fun j => f ⟨i, j⟩) (G.deg i)).ge

lemma tail_grading (G : Grading u J) {f : Sigma J → ℝ≥0∞}
    (hf : Stretched (fun p => u p.1) (fun p => G.deg p.1 p.2) f) :
    Stretched (fun p : I × ℝ => u p.1) Prod.snd
      (fun p => ∑' j, if p.2 < (G.deg p.1 j : ℝ) then f ⟨p.1, j⟩ else 0) := by
  refine tsum_grading (G.reindex Prod.fst)
    (f := fun p => if p.1.2 < (G.deg p.1.1 p.2 : ℝ) then f ⟨p.1.1, p.2⟩ else 0) ?_
  obtain ⟨Q, hQ⟩ := hf
  refine ⟨Q, fun p t ht hu hw => ?_⟩
  dsimp only
  split
  · rename_i h
    exact hQ _ t ht hu (hw.trans (max_le h.le le_rfl))
  · exact bot_le

end BSD.Bound.Stretched

namespace BSD.Depth

variable {C : Type*} {r : C → ℝ≥0∞}

lemma ThinLanes.stretched_total {X : ℤ → DSeq C} (hx : ThinLanes r X)
    (hfmt : Format (fun i : ℤ => (i : ℝ)) (fun i => (X i).toShape))
    {f : (Σ i, (X i).ι) → ℝ≥0∞} (hf : Stretched (fun p => (p.1 : ℤ))
      (fun p => ((X p.1).d p.2).natAbs) f)
    (hle : ∀ p, f p ≤ r ((X p.1).obj p.2)) :
    LaneDecay (fun i => ∑' x, f ⟨i, x⟩) := by
  obtain ⟨Q, hQ⟩ := hf.tail_grading
    (G := ⟨fun i x => ((X i).d x).natAbs, fun i => (X i).finite, hfmt⟩)
  have hhead : LaneDecay (fun i => radiusRank r (X i) (Q |(i:ℝ)|)) := by
    refine Stretched.unpad (((hx.stretched).reindex (fun i => (i, Q |(i:ℝ)|))).mono ?_)
    simp only [abs_zero, zero_add, ell_abs]
    growth_bound
  refine (hhead.add (Stretched.exp _ _)).of_le_of_large 1 ?_
  intro i hi
  rw [Growth.one_apply] at hi
  have e := hQ (i, Q |(i:ℝ)|) _ hi le_rfl le_rfl
  refine le_trans ?_ (add_le_add le_rfl e)
  rw [radiusRank, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun x => ?_
  simp only [Nat.cast_natAbs, Int.cast_abs]
  split
  · exact (hle _).trans le_self_add
  · rename_i h
    rw [_root_.ite_eq_left (not_le.mp h), zero_add]

end BSD.Depth

end OAI.NumberTheory.BirchSwinnertonDyer
