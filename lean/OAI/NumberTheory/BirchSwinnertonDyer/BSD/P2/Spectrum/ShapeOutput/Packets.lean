module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum.Output
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Entropy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Roof

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

/-!
# Packet subobjects

Preservation of binary intersections, union, disjointness across a hyperplane,
continuity from above.
-/

open _root_.CategoryTheory CategoryTheory Subobject Probe RAb SharedCat

namespace ShapeOutput

variable {d : Type} [Fintype d] {P : Shifts d} {Q : Probe.{0}} (s : ShapeOutput P Q)
  {a b c : Band d}

lemma isGroup (b) : (s.packet b).IsGroup where
  add _ _ _ := s.packet_add
  neg _ _ h := by simpa only [s.act_algebraMap, neg_one_smul] using s.packet_rat (-1) h

def region (b : Band d) : Subobject s.X := (s.isGroup b).subobject

theorem part_region (b) : (s.region b).part = s.packet b := Part.IsGroup.part_subobject _

theorem region_mono : Monotone s.region := by
  intro b c h
  rw [← part_le_iff,s.part_region,s.part_region]
  exact s.mono h

theorem region_inf (a b) : s.region (a ⊓ b) = s.region a ⊓ s.region b := by
  apply part_injective
  rw [part_inf,s.part_region,s.part_region,s.part_region,s.meet]

theorem esize_region (b) : esize (s.region b) = ENNReal.ofReal b.mass := by
  rw [esize_eq,s.part_region]; exact s.mass _

theorem size_region (b) : rsize (s.region b) = b.mass := by
  rw [rsize,s.esize_region,ENNReal.toReal_ofReal b.mass_nonneg]

open scoped ENNReal in
theorem fin_region (b) : esize (s.region b) ≠ ∞ := by simp [s.esize_region]

theorem region_union (h : a.pts = b.pts ∪ c.pts) :
    s.region a = s.region b ⊔ s.region c := by
  have l : b ≤ a := show _ ⊆ a.pts from h.symm ▸ Set.subset_union_left
  have r : c ≤ a := show _ ⊆ a.pts from h.symm ▸ Set.subset_union_right
  symm
  refine (sup_le (s.region_mono l) (s.region_mono r)).eq_or_lt.resolve_right
    (fun lt => (rsize_lt lt (s.fin_region _)).ne ?_)
  have e := rsize_modular (s.fin_region b) (s.fin_region c)
  rw [← s.region_inf,s.size_region,s.size_region,s.size_region] at e
  rw [s.size_region]
  linarith [Band.mass_union h]

theorem region_separate {φ : PacketSpace d →L[ℝ] ℝ} (h : φ ≠ 0)
    {r : ℝ} (ha : ∀ x ∈ a.pts, φ x ≤ r) (hb : ∀ x ∈ b.pts, r ≤ φ x) :
    s.region a ⊓ s.region b = ⊥ := by
  rw [← s.region_inf]
  symm
  refine bot_le.eq_or_lt.resolve_right (fun lt => (rsize_lt lt (s.fin_region _)).ne ?_)
  rw [rsize_bot,s.size_region,Band.mass_zero (Band.null_inf h ha hb)]

theorem region_iInter {b : ℕ → Band d}
    (h : a.pts = ⋂ n, (b n).pts) (hb : Antitone b) :
    s.region a = ⨅ n, s.region (b n) := by
  have le (n) : a ≤ b n := show a.pts ⊆ _ from h.symm ▸ Set.iInter_subset _ n
  have fin := roof_down (iInf_le (fun n => s.region (b n)) 0) (s.fin_region _)
  refine (le_iInf fun n => s.region_mono (le n)).eq_or_lt.resolve_right
    (fun lt => (rsize_lt lt fin).not_ge ?_)
  rw [s.size_region]
  apply ge_of_tendsto (Band.mass_iInter h hb)
  exact .of_forall fun n => (rsize_mono (iInf_le _ n) (s.fin_region _)).trans (s.size_region _).le

theorem region_separate_rad {r : ℝ} (ha : ∀ x ∈ a.pts, x.1 ≤ r) (hb : ∀ x ∈ b.pts, r ≤ x.1) :
    s.region a ⊓ s.region b = ⊥ :=
  s.region_separate (φ := .fst ..)
    (fun h => one_ne_zero (α := ℝ) (DFunLike.congr_fun h (1,0))) ha hb

theorem region_separate_space (i : d) {r : ℝ}
    (ha : ∀ x ∈ a.pts, x.2 i ≤ r) (hb : ∀ x ∈ b.pts, r ≤ x.2 i) :
    s.region a ⊓ s.region b = ⊥ :=
  s.region_separate (φ := (ContinuousLinearMap.proj i).comp (.snd ..))
    (fun h => one_ne_zero (α := ℝ) (DFunLike.congr_fun h (0,fun _ => 1))) ha hb

end ShapeOutput
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum
