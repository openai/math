module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Rows.Cuts
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Quotient
public import OAI.NumberTheory.BirchSwinnertonDyer.FMSubobject
import Mathlib.CategoryTheory.Abelian.Exact

/-!
# Exact sequences: helpers on cuts and arrays
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

namespace BSD.P3.Global

open BirchSwinnertonDyer.CategoryTheory.Subobject (MapsTo)

variable {C : Type*} [Category* C] [Abelian C]
variable {X Y Z V W U : C} {f : X ⟶ Y} {g : Y ⟶ Z}

theorem pair_iff : ExactPair f g ↔ imageSubobject f = kernelSubobject g := by
  constructor
  · intro h
    exact h.sc.exact_iff_image_eq_kernel.mp h.exact
  · intro h
    exact ⟨Subobject.image_le_kernel_iff.mp h.le, (ShortComplex.exact_iff_image_eq_kernel _).mpr h⟩

variable {S : Subobject X} {T : Subobject Y} {D : Subobject Z}

theorem ses_arrow (S : Subobject X) : IsSES S.arrow S.proj :=
  (Subobject.subSC_shortExact S).ses

open Subobject in
theorem pair_restrict (hf : MapsTo f S T) (hg : MapsTo g T D) :
    ExactPair hf.restrict hg.restrict ↔ S.push f = T ⊓ kernelSubobject g := by
  change ExactPair (subRestrict f hf.push_le) (subRestrict g hg.push_le) ↔ _
  rw [pair_iff, ← (push_injective T.arrow).eq_iff, image_subRestrict_push,
    kernel_subRestrict, push_pull, image_arrow]

/-- Restrict a map to cuts, with the specified kernel cut. -/
theorem ses_restrict {S : Subobject Y} (st : S ≤ T) (hg : MapsTo g T D)
    (hker : S = T ⊓ kernelSubobject g) (himg : T.push g = D) :
    IsSES (Subobject.ofLE _ _ st) hg.restrict := by
  rw [← MapsTo.restrict_of_le]
  exact ⟨(pair_restrict ..).mpr (by rw [Subobject.push_id]; exact hker),
    inferInstance, hg.epi_restrict_iff.mpr himg⟩

namespace Rows.Matches

variable {ι : Type} [Fintype ι]
variable {r : Rows ι X V} {s : Rows ι Y W} {t : Rows ι Z U}
variable {a : V ⟶ W} {b : W ⟶ U}

theorem pair (hf : Matches r s f a) (hg : Matches s t g b) (h : ExactPair a b) :
    ExactPair f g := by rw [pair_iff, hf.image, hg.kernel, pair_iff.mp h]

theorem ses (hf : Matches r s f a) (hg : Matches s t g b) (h : IsSES a b) :
    IsSES f g :=
  have := h.mono
  have := h.epi
  ⟨hf.pair hg h.toExactPair, hf.mono, hg.epi⟩

end Rows.Matches

/-! ## Grading a cut by array coordinates -/

namespace Rows

variable {ι : Type} [Fintype ι] (r : Rows ι X V)

/-- Use an arbitrary fixed ordering for grading arrays. -/
def enum (ι : Type) [Fintype ι] : Fin (Fintype.card ι) ≃ ι :=
  (Fintype.equivFin ι).symm

/-- Vanishing on the first k coordinates. -/
def vanish (k : ℕ) : Subobject X :=
  (Finset.univ.filter (fun i : Fin (Fintype.card ι) => i.val < k)).inf
    fun i => kernelSubobject (r.π (enum ι i))

/-- i-th graded cut. -/
def part (i : Fin (Fintype.card ι)) (S : Subobject X) : Subobject V :=
  (S ⊓ r.vanish i.val).push (r.π (enum ι i))

theorem le_vanish {k} :
    S ≤ r.vanish k ↔ ∀ i : Fin (Fintype.card ι), i.val < k →
      S ≤ kernelSubobject (r.π (enum ι i)) := by
  simp [vanish]

@[simp] theorem vanish_zero : r.vanish 0 = ⊤ := by simp [vanish]

@[simp] theorem vanish_last : r.vanish (Fintype.card ι) = ⊥ := by
  rw [← r.cut_bot]
  apply le_antisymm
  · refine r.le_cut.mpr fun j => ?_
    obtain ⟨i, rfl⟩ := (enum ι).surjective j
    rw [Subobject.mapsTo_iff_le_pull, Subobject.pull_bot]
    exact r.le_vanish.mp le_rfl i i.isLt
  · simp

theorem vanish_anti : Antitone r.vanish :=
  fun _ _ h => r.le_vanish.mpr fun i hi => r.le_vanish.mp le_rfl i (hi.trans_le h)

theorem vanish_succ (i : Fin (Fintype.card ι)) :
    r.vanish (i.val+1) = r.vanish i.val ⊓ kernelSubobject (r.π (enum ι i)) := by
  refine le_antisymm (le_inf (r.vanish_anti (by omega)) (r.le_vanish.mp le_rfl i (by omega)))
    (r.le_vanish.mpr fun j hj => ?_)
  by_cases e : i = j
  · subst j; exact inf_le_right
  · exact inf_le_left.trans (r.le_vanish.mp le_rfl j (by omega))

theorem image_ι_vanish (i : Fin (Fintype.card ι)) :
    imageSubobject (r.ι' (enum ι i)) ≤ r.vanish i.val :=
  r.le_vanish.mpr fun j h =>
    Subobject.image_le_kernel_iff.mpr (r.ι_π_ne (fun e => by
      cases (enum ι).injective e
      exact h.false))

theorem part_mono (i : Fin (Fintype.card ι)) : Monotone (r.part i) :=
  fun _ _ h => Subobject.push_mono _ (inf_le_inf_right _ h)

@[simp] theorem part_cut (i : Fin (Fintype.card ι)) (S : Subobject V) :
    r.part i (r.cut S) = S := by
  apply le_antisymm
  · exact ((r.cut_π S _).mono_left inf_le_left).push_le
  · have h := r.ι_π (enum ι i)
    rw [part]
    nth_rw 1 [← Subobject.push_id S, ← h, Subobject.push_comp]
    exact Subobject.push_mono _ (le_inf (r.cut_ι S _).push_le
      ((Subobject.push_le_image ..).trans (r.image_ι_vanish i)))

theorem maps_part (S : Subobject X) (i : Fin (Fintype.card ι)) :
    MapsTo (r.π (enum ι i)) (S ⊓ r.vanish i.val) (r.part i S) :=
  MapsTo.push ..

theorem ses_part (S : Subobject X) (i : Fin (Fintype.card ι)) :
    IsSES (Subobject.ofLE (S ⊓ r.vanish (i.val+1)) (S ⊓ r.vanish i.val)
        (inf_le_inf_left _ (r.vanish_anti (Nat.le_succ _))))
      (r.maps_part S i).restrict :=
  ses_restrict _ _ (by rw [vanish_succ, inf_assoc]) rfl

variable {r} {s : Rows ι Y W} {u : V ⟶ W}

theorem Matches.vanish (h : r.Matches s f u) (k : ℕ) :
    MapsTo f (r.vanish k) (s.vanish k) := by
  apply s.le_vanish.mpr
  intro i hi
  rw [Subobject.push_le_iff_le_pull, ← Subobject.kernel_comp, h.π, Subobject.kernel_comp]
  exact (r.le_vanish.mp le_rfl i hi).trans (Subobject.kernel_le_pull ..)

theorem Matches.part (h : r.Matches s f u) (e : MapsTo f S T) (i : Fin (Fintype.card ι)) :
    MapsTo u (r.part i S) (s.part i T) :=
  (e.inf (h.vanish _)).sq_push (h.π (enum ι i))

end Rows

end BSD.P3.Global

end OAI.NumberTheory.BirchSwinnertonDyer
