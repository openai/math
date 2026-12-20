module

public import OAI.NumberTheory.BSD.RADCOM.C07.C.Support.Defs
public import OAI.NumberTheory.BSD.RADCOM.C07.D.Local
public import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Arrows
import OAI.NumberTheory.BSD.RADCOM.C07.C.Support.Rect
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Cross
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Wt
import OAI.NumberTheory.BSD.RADCOM.Cat.Arr

/-!
# Rectangular components of a preferred crossing

Verify rank hypotheses of the rectangle lemma, obtain witnesses in
the two strips and in any rectangle of positive rank. Witnesses at
a shorter duration persist at longer durations, using a square of
crossings.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.PhaseRF.Support

open Sheet Arr Set

theorem whisker {C : Sheet} {f g k : C.Arr} (h : f ⊚ g = k) (r : C.Arr) :
    f ⊚ g ⊚ r = k ⊚ r := by rw [← comp_assoc, h]

variable [EvalTheory] {W : Coh} [W.Here] {P : GoodSet} {G : QGroup}
  {p : Nat.Primes} {d : ℝ}

section

variable (F : PhaseRF W P G)

public theorem local_mask (hd : 0 ≤ d) (ω : (W.place p).Ev) (B w m) :
    ω.len.Local (F.loc p d B w m).im := by
  apply LocLen.Local.of_tgt
  rw [tgt_loc]
  exact ω.local_full ((W.place p).local_red hd _)

public theorem local_component (hd : 0 ≤ d) (ω : (W.place p).Ev) (B w m n) :
    ω.len.Local (F.component p d B w m n).im :=
  (local_mask F hd ω B w m).comp_right _

public theorem continuous_rank (p : Nat.Primes) (d B w m n) :
    Continuous (fun ω : (W.place p).Ev ↦ ω.len.arr (F.component p d B w m n)) :=
  (W.place p).continuous_len _

end

variable [LocalTheory] {F : PhaseRF W P G} (hF : F.Valid) (hp : p ∈ P)
include hF hp

section Rectangle

variable (hd : 0 < d) (ω : (W.place p).Ev) (B : Box) (w : ℝ)
include hd

theorem left (n) : Half (fun m ↦ ω.len.arr (F.component p d B w m n)) := by
  have l := hF.local hp hd.le
  have t := l.masks B w
  have lc := fun m ↦ local_component F hd.le ω B w m n
  constructor
  · intro m m' hm hm' s
    have eq : F.component p d B w m n =
        F.loc p d B w m ⊚ F.component p d B w m' n := by
      unfold component
      conv => rhs; rw [← comp_assoc, ← t.inter hm hm', inter_eq_self_of_subset_left s]
    rw [eq]
    exact ω.len.arr_comp_le_right _ (lc _)
  · intro m m' hm hm' dis
    unfold component
    rwₒ [t.union_disjoint hm hm' dis, add_comp]
    exact ω.len.arr_add_le (lc m) (lc m')
  · refine ⟨F.intensity,B.profile,d * F.fam.ρ,mul_pos hd hF.ρ_pos,?_⟩
    intro m hm
    rw [mul_assoc, ← hF.len_proj B w hm, ← l.len_eval ω B w hm]
    exact ω.len.arr_comp_le_left (local_mask F hd.le ω B w m) _

theorem right (m) : Half (fun n ↦ ω.len.arr (F.component p d B w m n)) := by
  let C := B.mid p d
  have l := hF.local hp hd.le
  have t := l.masks C w
  have lc := fun n ↦ local_component F hd.le ω B w m n
  constructor
  · intro n n' hn hn' s
    have eq : F.component p d B w m n =
        F.component p d B w m n' ⊚ F.loc p d C w n := by
      unfold component
      rw [comp_assoc, comp_assoc, ← t.inter hn' hn, inter_eq_self_of_subset_right s]
    rw [eq]
    exact ω.len.arr_comp_le_left (lc _) _
  · intro n n' hn hn' dis
    unfold component
    rwₒ [t.union_disjoint hn hn' dis, comp_add, comp_add]
    exact ω.len.arr_add_le (lc n) (lc n')
  · refine ⟨F.intensity,C.profile,d * F.fam.ρ,mul_pos hd hF.ρ_pos,?_⟩
    intro n hn
    rw [mul_assoc, ← hF.len_proj C w hn, ← l.len_eval ω C w hn]
    unfold component
    rw [← comp_assoc]
    exact ω.len.arr_comp_le_right _ (local_mask F hd.le ω C w n)

public theorem witness_of_pos {m n} (hm : MeasurableSet m) (hn : MeasurableSet n)
    (hr : 0 < ω.len.arr (F.component p d B w m n)) :
    ∃ a ∈ m, ∃ b ∈ n, F.Witness ω d B w a b := by
  obtain ⟨a,ha,b,hb,h⟩ := rectangle _ (left hF hp hd ω B w) (right hF hp hd ω B w) hm hn hr
  exact ⟨a,ha,b,hb,fun _ _ ↦ h _ _⟩

public theorem witness_strip (hb : 0 < B.h) :
    ∃ a ∈ B.strip, ∃ b ∈ (B.mid p d).strip, F.Witness ω d B w a b := by
  have l := hF.local hp hd.le
  apply witness_of_pos hF hp hd ω B w B.measurableSet_strip (B.mid p d).measurableSet_strip
  have he := hF.rf.epi_cross hp hd.le (B.cross_mid p d) w
  unfold component
  rwₒ [l.strip (B.mid p d) w, comp_id, ω.len.arr_comp_epi _ he,
    l.strip B w, ← (l.masks B w).univ, l.len_eval ω B w MeasurableSet.univ,
    hF.proj_univ B w, Ob.len_id, hF.rk_slot]
  exact mul_pos hd (mul_pos hF.ρ_pos (B.mass_pos.mpr hb))

end Rectangle

omit [EvalTheory] in
public theorem mask_cross_of_le (hd : 0 ≤ d) {A B} (hab : A ≤ B) (w)
    {m} (hm : MeasurableSet m) :
    F.loc p d A w m ⊚ F.fam.cross p d B A w =
      F.fam.cross p d B A w ⊚ F.loc p d B w m := by
  rw [hF.rf.cross_of_le hp hd hab]
  exact (hF.local hp hd).res B A w hm

section Longer

variable {D : ℝ} (hd : 0 ≤ d) (hle : d ≤ D) {ω : (W.place p).Ev} {B : Box} {w : ℝ}
include hd hle

omit [EvalTheory] in
theorem comp_square {m n} (hm : MeasurableSet m) (hn : MeasurableSet n) :
    F.component p d B w m n ⊚ (F.fam.cross p d (B.mid p D) (B.mid p d) w ⊚
      (W.place p).down D d (F.fam.S (B.mid p D) w)) =
    (W.place p).down D d (F.fam.S B w) ⊚ F.component p D B w m n := by
  have le : B.mid p d ≤ B.mid p D := Box.mid_mono le_rfl hle
  have l := hF.local hp (hd.trans hle)
  have res := mask_cross_of_le hF hp hd le w hn
  have comp := hF.rf.cross_comp hp hd (B.cross_mid p d) (.of_le le) w
  have down := hF.rf.down_cross hp (B.cross_mid p D) hd hle w
  unfold component
  rw [comp_assoc, comp_assoc, whisker res, comp_assoc, whisker comp,
    l.down hd hle _ _ hn, whisker down.symm, comp_assoc,
    whisker (l.down hd hle B w hm), comp_assoc]

theorem rank_mono {m n} (hm : MeasurableSet m) (hn : MeasurableSet n) :
    ω.len.arr (F.component p d B w m n) ≤ ω.len.arr (F.component p D B w m n) := by
  have le : B.mid p d ≤ B.mid p D := Box.mid_mono le_rfl hle
  have er := hF.rf.epi_cross hp hd (.of_le le) w
  have ed := (W.place p).epi_down D d (F.fam.S (B.mid p D) w)
  have ce := er.comp ed (by wt)
  have src : (F.component p d B w m n).src = (W.place p).red d (F.fam.S (B.mid p d) w) := by
    unfold component; wt
  rwₒ [← ω.len.arr_comp_epi _ ce, comp_square hF hp hd hle hm hn]
  exact ω.len.arr_comp_le_right _ (local_component F (hd.trans hle) ω B w m n)

public theorem longer {a b} (h : F.Witness ω d B w a b) : F.Witness ω D B w a b := by
  intro m n hm hn ha hb
  exact (h hm hn ha hb).trans_le (rank_mono hF hp hd hle hm.measurableSet hn.measurableSet)

end Longer

end OAI.NumberTheory.BSD.RADCOM.PhaseRF.Support
