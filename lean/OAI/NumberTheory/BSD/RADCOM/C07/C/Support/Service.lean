module

public import OAI.NumberTheory.BSD.RADCOM.C07.C.Support.Task
public import OAI.NumberTheory.BSD.RADCOM.C07.D.Local
import OAI.NumberTheory.BSD.RADCOM.C07.C.Support.Select
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Cross
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Wt
import OAI.NumberTheory.BSD.RADCOM.Cat.ArrSub

/-!
# Transport

Positive-rank rectangles contain witnesses. Hence off-displacement
components of a preferred crossing vanish. This gives compatibility
modulo zero rank with displaced masks. Propagate it to arbitrary
crossings by comparing two paths of preferred steps with a common
thickening.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.PhaseRF.Support

open Sheet Arr Set

variable [EvalTheory] {W : Coh} [W.Here] {P : GoodSet} {G : QGroup}
  {p : Nat.Primes} {d : ℝ}

def shift (m : Set (Z G)) (z : Z G) : Set (Z G) :=
  (· * z⁻¹) ⁻¹' m

omit [EvalTheory] in
theorem shift_one (m : Set (Z G)) : shift m 1 = m := by
  ext; simp [shift]

omit [EvalTheory] in
theorem shift_mul (m : Set (Z G)) (z y) : shift m (z*y) = shift (shift m z) y := by
  ext; simp [shift, mul_assoc]

omit [EvalTheory] in
theorem shift_meas {m : Set (Z G)} (hm : MeasurableSet m) (z) :
    MeasurableSet (shift m z) :=
  hm.preimage (continuous_id'.mul continuous_const).measurable

/-- Path A to B, displacement z. -/
structure Path (F : PhaseRF W P G) (ω : (W.place p).Ev) (d w : ℝ)
    (A B : Box) (z : Z G) : Prop where
  cross : Box.Cross p d B A
  congr {m} (hm : MeasurableSet m) : ω.len.Congr
    (F.loc p d A w m ⊚ F.fam.cross p d B A w)
    (F.fam.cross p d B A w ⊚ F.loc p d B w (shift m z))

variable {F : PhaseRF W P G} (hF : F.Valid) (hp : p ∈ P) (hd : 0 ≤ d)
include hF hp hd

section

variable {ω : (W.place p).Ev} {w : ℝ} {A B C : Box} {z y : Z G}

theorem join (a : Path F ω d w A B z) (b : Path F ω d w B C y) :
    Path F ω d w A C (z*y) := by
  refine ⟨b.cross.trans a.cross, ?_⟩
  intro m hm
  rw [shift_mul, ← hF.rf.cross_comp hp hd a.cross b.cross, ← comp_assoc]
  apply ((a.congr hm).comp_right _).trans
  rw [comp_assoc, comp_assoc]
  exact (b.congr (shift_meas hm z)).comp_left _

theorem cancel_path (xc : Box.Cross p d B A) (b : Path F ω d w B C y)
    (c : Path F ω d w A C (z*y)) : Path F ω d w A B z := by
  refine ⟨xc, ?_⟩
  intro m hm
  refine LocLen.Congr.of_comp_epi ?_ (by wt) (by wt) (hF.rf.epi_cross hp hd b.cross w)
  have hc := c.congr hm
  rw [shift_mul, ← hF.rf.cross_comp hp hd xc b.cross, comp_assoc] at hc
  rw [comp_assoc, comp_assoc]
  exact hc.trans ((b.congr (shift_meas hm z)).symm.comp_left _)

theorem enlarge [LocalTheory] (hab : A ≤ B) : Path F ω d w A B 1 := by
  refine ⟨.of_le hab, ?_⟩
  intro m hm
  rw [shift_one, mask_cross_of_le hF hp hd hab w hm]

theorem enlarge_end [LocalTheory] (a : Path F ω d w A B z) (hbc : B ≤ C) :
    Path F ω d w A C z := by
  simpa only [mul_one] using join hF hp hd a (enlarge hF hp hd hbc)

end

variable [LocalTheory] {R : Rotation (W.evalBase P) G}
  (cr : Carries F R) (ω : (W.place p).Ev) (w : ℝ)
include cr

local notation "delta" => R.α (Sigma.mk (Subtype.mk p hp) ω)

theorem off (A) {m n} (hm : MeasurableSet m) (hn : MeasurableSet n)
    (dis : Disjoint (shift m delta) n) :
    ω.len.ArrNull (F.component p d A w m n) := by
  apply LocLen.ArrNull.of_le _ (local_component F hd ω A w m n)
  rcases hd.eq_or_lt with hd0 | hd'
  · have h := ω.len.arr_comp_le_left (local_mask F hd ω A w m)
      (F.fam.cross p d (A.mid p d) A w ⊚ F.loc p d (A.mid p d) w n)
    rw [(hF.local hp hd).len_eval ω A w hm] at h
    subst d
    simpa only [component, zero_mul] using h
  by_contra! pos
  obtain ⟨a,ha,b,hb,v⟩ := witness_of_pos hF hp hd' ω A w hm hn pos
  refine disjoint_right.mp dis hb ?_
  change b * delta⁻¹ ∈ m
  rwa [← cr.move hp hd' v, mul_inv_rev, inv_inv, mul_inv_cancel_left]

theorem step (A) : Path F ω d w A (A.mid p d) delta := by
  refine ⟨A.cross_mid p d, ?_⟩
  intro m hm
  have hn := shift_meas hm delta
  have masks := (hF.local hp hd).masks
  let k := F.component p d A w m (shift m delta)
  have h₁ : ω.len.Congr (F.loc p d A w m ⊚ F.fam.cross p d (A.mid p d) A w) k := by
    unfold k component
    refine ⟨by wt, ?_⟩
    have h := off hF hp hd cr ω w A hm hn.compl disjoint_compl_right
    unfold component at h
    rwₒ [(masks _ _).compl hn, comp_sub, comp_id, comp_sub] at h
    exact h
  apply h₁.trans
  apply LocLen.Congr.symm
  unfold k component
  refine ⟨by wt, ?_⟩
  have dis : Disjoint (shift mᶜ delta) (shift m delta) :=
    show Disjoint (shift m delta)ᶜ _ from disjoint_compl_left
  have h := off hF hp hd cr ω w A hm.compl hn dis
  unfold component at h
  rwₒ [(masks _ _).compl hm, sub_comp, id_comp] at h
  exact h

theorem chain (A : Box) (n : ℕ) :
    ∃ B, Path F ω d w A B (delta ^ (n : ℤ)) ∧
      B.band = A.band.translate ((n : ℝ) * logPrime p) := by
  induction n with
  | zero =>
    refine ⟨A, ?_, by simp⟩
    rw [Nat.cast_zero,zpow_zero]
    exact enlarge hF hp hd le_rfl
  | succ n ih =>
    obtain ⟨B,a,h⟩ := ih
    rw [Nat.cast_succ, zpow_add, zpow_one]
    refine ⟨_,join hF hp hd a (step hF hp hd cr ω w B),?_⟩
    rw [Box.band_mid, h, Band.translate_translate, Nat.cast_succ, add_mul, one_mul]

theorem bridge {A B : Box} {n : ℤ} (xc : Box.Cross p d B A)
    (hn : A.translate (n * logPrime p) ≤ B) :
    Path F ω d w A B (delta ^ n) := by
  obtain ⟨i,j,hij⟩ : ∃ i j : ℕ, (i : ℤ) = n + j := ⟨n.toNat, (-n).toNat, by omega⟩
  have hij' : (i : ℝ) = n + (j : ℝ) := by exact_mod_cast hij
  obtain ⟨X,a,hX⟩ := chain hF hp hd cr ω w A i
  obtain ⟨Y,b,hY⟩ := chain hF hp hd cr ω w B j
  have h : X.band ≤ Y.band := by
    rw [hX, hY, hij', add_mul, ← Band.translate_translate]
    exact Band.translate_le_translate hn.1 _
  let C : Box := ⟨Y.band, max X.h Y.h, X.h_nonneg.trans (le_max_left ..)⟩
  have xc' : X ≤ C := ⟨h,le_max_left ..⟩
  have yc' : Y ≤ C := ⟨le_rfl,le_max_right ..⟩
  rw [hij,zpow_add] at a
  exact cancel_path hF hp hd xc (enlarge_end hF hp hd b yc') (enlarge_end hF hp hd a xc')

omit hp hd in
theorem transport : F.Transport R where
  loc_cross hp hd ω _ _ xc _ hn w _ hm :=
    ((bridge hF hp hd cr ω w xc hn).congr hm).len

end OAI.NumberTheory.BSD.RADCOM.PhaseRF.Support

namespace OAI.NumberTheory.BSD.RADCOM.PhaseRF

public theorem support_service [EvalTheory] [LocalTheory] : SupportTheory where
  rotations t := by
    obtain ⟨R,h,b⟩ := Support.select t
    exact ⟨R,h,fun f ↦ Support.transport (t.valid f) (b f)⟩

end OAI.NumberTheory.BSD.RADCOM.PhaseRF
