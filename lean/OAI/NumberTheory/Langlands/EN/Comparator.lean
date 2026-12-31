module

public import OAI.NumberTheory.Langlands.FlagTransfer
public import OAI.NumberTheory.Langlands.ALab.Flag.Difference
import OAI.NumberTheory.Langlands.EN.DefectCalc
import OAI.NumberTheory.Langlands.CAT0RadialCalculus

/-!
# Comparator via difference grading

P7, wave-measurements, `Wv:gates:comparator`. The kernel and quotient grades of
the difference flag act as a sorting operation, even on states that are not
emitters. We make explicit the defect and displacement inequalities, including
signs for possibly non-even inputs.

For emitter inputs these states are lattice join and meet (`Em.Lattice`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.EN.Comparator

open Lab ALab ALab.Flag

variable {K : LabelKit} {G : Geo K}

abbrev hi (A : ALab K) (x y : State G A.lab) : State G A.lab :=
  (diff A).ker (x ⊗ₑ y)

abbrev lo (A : ALab K) (x y : State G A.lab) : State G A.lab :=
  (diff A).quot (x ⊗ₑ y)

variable {A B : ALab K} {x y : State G A.lab}

theorem lon_lo (A : ALab K) (x y : State G A.lab) :
    lon (lo A x y) = lon y - gapD A y x := by
  rw [lo, lon_quot, gapD, defect_eq,
    (Carries.refl _).entropy_eq _ (diffPiece A (.id _)) (by intro a b; simp)]
  ring

theorem lon_hi (A : ALab K) (x y : State G A.lab) :
    lon (hi A x y) = lon x + gapD A y x := by
  unfold hi
  have h := (diff A).lon_grades (x ⊗ₑ y)
  rw [lon_tens, lon_lo] at h
  linarith

private theorem coord_shear (A : ALab K) :
    (diff A).coord = (shear A (.id _)).symm.trans (.swap ..) :=
  Gate.ext fun _ => by rw [diff_coord_apply, Gate.trans_apply, shear_symm_apply]; rfl

theorem of_emits (h : Emits A x y) :
    hi A x y = x ∧ lo A x y = y := by
  have k := (diff A).grade_coord (x ⊗ₑ y)
  rw [coord_shear, push_trans, h.carries.symm.eq, push_swap, grade_tens, Prod.mk.injEq] at k
  exact ⟨k.2.symm, k.1.symm⟩

/-- `Wv:gates:pair`, comparison against generic testers. -/
theorem pair [IsCone G] (A : ALab K) (x y v w : State G A.lab) :
    pairing x v + pairing y w ≤
      pairing (hi A x y) v + pairing (lo A x y) w +
        disp A (.id _) v w * dist (x ⊗ₑ y) 0 := by
  rw [← pairing_tens, ← sub_le_iff_le_add]
  refine le_trans ?_ (b := pairing (x ⊗ₑ y) (push (shear A (.id _)) (v ⊗ₑ w))) ?_
  · rw [sub_le_comm, pairing_comm, pairing_comm (x ⊗ₑ y), disp, displacement, dist_comm]
    exact le_trans (le_abs_self _) (abs_pairing_sub_le ..)
  rw [← pairing_push (diff A).coord]
  have h : push (diff A).coord (push (shear A (.id _)) (v ⊗ₑ w)) = w ⊗ₑ v := by
    rw [coord_shear, push_trans, push_symm_push, push_swap]
  rw [h, add_comm, ← pairing_tens]
  exact pairing_le_grade _ (isSplit_tens ..)

variable [Control G]

theorem swap (hx : Capped A x) (hy : Capped A y) :
    hi A y x = hi A x y ∧ lo A y x = push (negGate A) (lo A x y) := by
  have h := (diff A).grades_push (diff A) (.swap ..) (negGate A) (.refl _)
    (by intro; simp) (by intro _ _; rfl) (hx.prod hy)
  rwa [push_swap, push_refl, and_comm] at h

theorem even (hx : Capped A x) (hy : Capped A y) (ex : IsEven A x) (ey : IsEven A y) :
    IsEven A (hi A x y) ∧ IsEven A (lo A x y) :=
  ((ex.prod ey).grades _ (hx.prod hy)).symm

theorem anchors (A : ALab K) (s t : ℝ) :
    hi A (anchor G _ s) (anchor G _ t) = anchor G _ (max s t) ∧
    lo A (anchor G _ s) (anchor G _ t) = anchor G _ (min s t) := by
  rcases le_total t s with h|h
  · rw [max_eq_left h, min_eq_right h]
    exact of_emits (emits_anchor _ _ h)
  · obtain ⟨a,b⟩ := swap (caps_anchor G A t).capped (caps_anchor G A s).capped
    obtain ⟨a',b'⟩ := of_emits (emits_anchor G A h)
    rw [max_eq_right h, min_eq_left h, a,b,a',b', push_anchor]
    exact ⟨rfl,rfl⟩

variable [Split G]

/-- Comparing the outputs of two sorters costs no more total defect
or squared displacement than comparing their inputs. -/
theorem transfer {v w : State G B.lab} (f : A.Hom B)
    (hx : Capped A x) (hy : Capped A y) (hv : Capped B v) (hw : Capped B w) :
    disp B f.toMap (lo A x y) (lo B v w) ^ 2 + disp B f.toMap (hi A x y) (hi B v w) ^ 2 ≤
      disp B f.toMap x v ^ 2 + disp B f.toMap y w ^ 2 ∧
    defect B f.toMap (lo A x y) (lo B v w) + defect B f.toMap (hi A x y) (hi B v w) ≤
      defect B f.toMap x v + defect B f.toMap y w := by
  have h := (respects_hom (diff A) (diff B) (f.prod f) f.toMap f.toMap
    (fun a => (map_sub f a.2 a.1).symm) (fun _ => rfl)).transfer (hx.prod hy) (hv.prod hw)
  rw [← disp_prod_sq B B f.toMap f.toMap x, ← defect_prod B B f.toMap f.toMap x]
  exact ⟨h.disp_sq_le, h.defect_le⟩

variable {z : State G B.lab}

theorem hi_left (f : A.Hom B) (hx : Capped A x) (hy : Capped A y) (hz : Capped B z) :
    ArrowDrop B f.toMap x z B f.toMap (hi A x y) z :=
  ArrowDrop.trans ⟨(disp_fst B f.toMap x z y).le, (defect_fst B f.toMap x z y).le⟩
    ((diff A).source_ker (f.comp (.fst _ _)) (hx.prod hy) hz)

theorem hi_right (f : A.Hom B) (hx : Capped A x) (hy : Capped A y) (hz : Capped B z) :
    ArrowDrop B f.toMap y z B f.toMap (hi A x y) z := by
  rw [(swap hy hx).1]
  exact hi_left _ hy hx hz

omit [Control G] in
theorem to_hi {S : Lab K} (A : ALab K) (x y : State G A.lab)
    (f : Map S A.lab) (z : State G S) :
    disp A f z (hi A x y) ≤ disp A f z x + disp A f z y ∧
    defect A f z (hi A x y) ≤ defect A f z x + defect A f z y := by
  have h := (diff A).target_ker f z (x ⊗ₑ y)
  exact ⟨h.disp_le.trans (disp_column_le A A f f ..),
    h.defect_le.trans (defect_column_le A A f f ..)⟩

theorem lo_right (f : Map B.lab A.lab) (hx : Capped A x) (hy : Capped A y) (hz : Capped B z) :
    ArrowDrop A f z y A f z (lo A x y) := by
  let v := (Map.const _ A.lab (0 : A)).pair f
  have h := (diff A).target_quot v hz (hx.prod hy)
  rw [show (diff A).p.toMap.comp v = f from Map.ext fun _ => sub_zero _] at h
  exact ArrowDrop.trans ⟨(disp_inr ..).le, (defect_inr ..).le⟩ h

theorem lo_left (f : Map B.lab A.lab) (hx : Capped A x) (hy : Capped A y) (hz : Capped B z) :
    ArrowDrop A (valueNeg A f) z x A f z (lo A x y) := by
  let v := (valueNeg A f).pair (Map.const _ A.lab (0 : A))
  have h := (diff A).target_quot v hz (hx.prod hy)
  rw [show (diff A).p.toMap.comp v = f from Map.ext fun a =>
    (zero_sub (-(f a : A))).trans (neg_neg _)] at h
  exact ArrowDrop.trans ⟨(disp_inl ..).le, (defect_inl ..).le⟩ h

omit [Control G] in
theorem from_lo (f : A.Hom B) (x y : State G A.lab) (z : State G B.lab) :
    disp B f.toMap (lo A x y) z ≤ disp B f.toMap x z + disp B f.toMap y z ∧
    defect B f.toMap (lo A x y) z ≤ defect B (valueNeg B f.toMap) x z + defect B f.toMap y z := by
  have h := (diff A).source_quot B f.toMap (x ⊗ₑ y) z
  have e : f.toMap.comp (diff A).p.toMap = valueRow B (valueNeg B f.toMap) f.toMap :=
    Map.ext fun a => (map_sub f a.2 a.1).trans (sub_eq_neg_add ..)
  rw [e] at h
  rw [← disp_neg B _ x]
  exact ⟨h.disp_le.trans (disp_row_le ..), h.defect_le.trans (defect_row_le ..)⟩

theorem disp_lo_left (f : Map B.lab A.lab)
    (hx : Capped A x) (hy : Capped A y) (hz : Capped B z) :
    disp A f z (lo A x y) ≤ disp A f z x :=
  (lo_left f hx hy hz).disp_le.trans_eq (disp_neg ..)

theorem defect_lo_left (f : Map B.lab A.lab)
    (hx : Capped A x) (hy : Capped A y) (hz : Capped B z) (e : IsEven A x) :
    defect A f z (lo A x y) ≤ defect A f z x :=
  (lo_left f hx hy hz).defect_le.trans_eq (e.defect_neg_right ..)

omit [Control G] in
theorem defect_from_lo (f : A.Hom B) (e : IsEven A x) :
    defect B f.toMap (lo A x y) z ≤ defect B f.toMap x z + defect B f.toMap y z := by
  rw [← e.defect_neg_left B f z]
  exact (from_lo ..).2

theorem caps (hx : Capped A x) (hy : Capped A y) (t : ℝ) :
    (Low A (.id _) x t ∨ Low A (.id _) y t → Low A (.id _) (hi A x y) t) ∧
    (High (.reg A) x t ∨ High (.reg A) y t → High (.reg A) (lo A x y) t) := by
  have h := (caps_anchor G A t).capped
  constructor
  · exact Or.rec (hi_left (.id A) hx hy h).emit (hi_right (.id A) hx hy h).emit
  · exact Or.rec (fun k => (lo_left (.id _) hx hy h).emit k.emit.neg) (lo_right (.id _) hx hy h).emit

end OAI.NumberTheory.Langlands.EN.Comparator
