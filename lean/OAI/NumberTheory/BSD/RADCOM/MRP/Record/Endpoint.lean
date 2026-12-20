module
public import OAI.NumberTheory.BSD.RADCOM.MRP.Record.Statement
public import OAI.NumberTheory.BSD.RADCOM.MRP.Record.Site
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Tensor
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.StackDefs
import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Stack

/-!
# Prefix calculus and displays

The narrow endpoints realize record grades exactly:
`recLo = prev ⊓ recHi`.
This uses positivity: one inclusion is clear, equality follows
by summing lengths over records.

Also criterion `shows_of_bundle` (from a slice per sector to a
total slice); existence of displays.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR Finset
open scoped Classical
variable {C : Sheet} {J : Type}

namespace MRP

/-- Telescope over successive prefixes. -/
theorem sum_telescope {ι L : Type*} [LinearOrder ι] [SemilatticeSup L] [OrderBot L]
    (f : ι → L) (g : L → ℝ) (s : Finset ι) :
    (∑ i ∈ s,
      (g ((s.filter fun j => j < i).sup f ⊔ f i) - g ((s.filter fun j => j < i).sup f))) =
      g (s.sup f) - g ⊥ := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert i s hi ih =>
    have h : i ∉ s := fun him => lt_irrefl i (hi i him)
    rw [sum_insert h, filter_insert, ite_eq_right (lt_irrefl i), filter_true_of_mem hi, sup_insert]
    conv_rhs => rw [sup_comm, ← sub_add_sub_cancel _ (g (s.sup f)), ← ih]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    rw [filter_insert, ite_eq_right (hi j hj).not_gt]

open Arr
variable [C.Tensor] [C.Rectangle] [Fintype J]

namespace Test

def sitePrev (t : Test C J) (π : Equiv.Perm J) (r : Record J) : C.Cut :=
  (univ.filter fun q => q < r).sup (t.siteHi π)

namespace Valid
variable {t : Test C J} (ht : t.Valid)
include ht

section
variable (π : Equiv.Perm J)

@[wt] theorem sitePrev_le (r) : t.sitePrev π r ≤ t.Z.full :=
  Finset.sup_le fun _ _ => ht.siteHi_le ..

theorem siteLo_le_sitePrev (r) : t.siteLo π r ≤ t.sitePrev π r :=
  ht.siteLo_lower fun q hq => Finset.le_sup (mem_filter.mpr ⟨mem_univ q, hq⟩)

theorem sup_siteHi : univ.sup (t.siteHi π) = t.Z.full :=
  le_antisymm (Finset.sup_le fun _ _ => ht.siteHi_le ..)
    ((ht.siteHi_full π).ge.trans (Finset.le_sup (mem_univ _)))

variable [C.Length] [C.ProductLength] [C.PureRects] [C.Ranked]

theorem siteLo_eq (r) : t.siteLo π r = t.siteHi π r ⊓ t.sitePrev π r := by
  let p := t.sitePrev π
  let f := t.siteHi π
  have le (q) : t.siteLo π q ≤ f q ⊓ p q :=
    le_inf (ht.siteLo_le ..) (ht.siteLo_le_sitePrev ..)
  have s : (∑ q, gap (f q) (p q)) = ∑ q, t.mass π q := by
    rw [ht.sum_mass]
    simp_rw [gap_eq_sup, sup_comm (f _) (p _)]
    unfold p f sitePrev
    rw [sum_telescope, ht.sup_siteHi, Cut.len_bot, Ob.len_full, sub_zero]
  have e (q) : gap (f q) (p q) ≤ t.mass π q := by
    rw [gap_eq, ← ht.len_site]
    exact sub_le_sub_left (len_mono (le q)) _
  have a := (sum_eq_sum_iff_of_le (fun q _ => e q)).mp s r (mem_univ r)
  rw [gap_eq, ← ht.len_site] at a
  exact eq_of_len_eq (le r) (sub_right_inj.mp a).symm

end

variable {Λ : Type} [Fintype Λ] (X : C.Stack Λ) (π : Λ → Equiv.Perm J)

omit ht [Fintype J] in
theorem box_left_full {Z : C.Ob} {U : Λ → C.Cut}
    (hu : ∀ s, U s ≤ Z.full) :
    (X.tensorLeft Z).box (fun s => U s * (X.part s).full) =
      univ.sup (fun s => U s * (X.inc s).im) := by
  rw [Stack.box_eq]
  refine sup_congr rfl fun s _ => ?_
  rw [Stack.tensorLeft_inc, ← X.src_inc, map_id_mul (hu s) le_rfl]
  rfl

theorem recHi_box (r) :
    t.recHi X π r = (X.tensorLeft t.Z).box
      (fun s => t.siteHi (π s) r * (X.part s).full) :=
  (box_left_full X (fun s => ht.siteHi_le (π s) r)).symm

theorem recLo_box (r) :
    t.recLo X π r = (X.tensorLeft t.Z).box
      (fun s => t.siteLo (π s) r * (X.part s).full) :=
  (box_left_full X (fun s => (ht.siteLo_le (π s) r).trans (ht.siteHi_le ..))).symm

theorem sup_recHi_box (d : Finset (Record J)) :
    d.sup (t.recHi X π) = (X.tensorLeft t.Z).box
      (fun s => d.sup (t.siteHi (π s)) * (X.part s).full) := by
  rw [funext (ht.recHi_box X π), ← Stack.box_finset_sup]
  simp_rw [Cut.finset_sup_mul]

theorem prev_box (r) :
    t.prev X π r = (X.tensorLeft t.Z).box
      (fun s => t.sitePrev (π s) r * (X.part s).full) :=
  ht.sup_recHi_box ..

theorem sup_recHi :
    univ.sup (t.recHi X π) = (t.Z * X.total).full := by
  rw [ht.sup_recHi_box]
  simp_rw [ht.sup_siteHi, ← Ob.full_mul]
  exact (X.tensorLeft t.Z).box_full

@[wt] theorem recHi_le (r) : t.recHi X π r ≤ (t.Z * X.total).full := by
  rw [ht.recHi_box]; exact Stack.box_le_full ..

@[wt] theorem recLo_le (r) : t.recLo X π r ≤ t.recHi X π r := by
  rw [ht.recHi_box, ht.recLo_box]
  exact Stack.box_mono _ (fun _ => mul_le_mul' (ht.siteLo_le ..) le_rfl)

@[wt] theorem prev_le (r) : t.prev X π r ≤ (t.Z * X.total).full :=
  Finset.sup_le fun _ _ => ht.recHi_le ..

theorem recLo_le_prev (r) : t.recLo X π r ≤ t.prev X π r := by
  rw [ht.prev_box, ht.recLo_box]
  exact Stack.box_mono _ (fun _ => mul_le_mul' (ht.siteLo_le_sitePrev ..) le_rfl)

theorem recLo_eq [C.Length] [C.ProductLength] [C.PureRects] [C.Ranked] (r) :
    t.recLo X π r = t.recHi X π r ⊓ t.prev X π r := by
  rw [ht.prev_box, ht.recLo_box, ht.recHi_box, ← Stack.box_inf]
  congr 1
  funext s
  rw [ht.siteLo_eq, Cut.inf_mul_cut (ht.siteHi_le ..) (ht.sitePrev_le ..) le_rfl]

theorem shows_of_bundle {X : C.Stack Λ} {π : Λ → Equiv.Perm J} {r : Record J}
    {Y : C.Stack Λ} {S : C.Slice} {F : Λ → C.Slice}
    (h : Slice.Bundle F S (X.tensorLeft t.Z) Y)
    (hi : ∀ s, (F s).hi = t.siteHi (π s) r * (X.part s).full)
    (lo : ∀ s, (F s).lo = t.siteLo (π s) r * (X.part s).full) :
    t.Shows X π r Y S where
  valid := h.total
  host := h.host.symm
  obj := h.obj.symm
  hi := by rw [ht.recHi_box, h.hi, funext hi]
  lo := by rw [ht.recLo_box, h.lo, funext lo]
  over s := by
    rw [id_mul_comp _ (by wt)]
    exact (h.inc s).comp (h.pr s)

variable [C.Ab]

theorem exists_shows (r : Record J) :
    ∃ Y S, t.Shows X π r Y S := by
  let F (s : Λ) := (t.Z * X.part s).slice
    (t.siteLo (π s) r * (X.part s).full)
    (t.siteHi (π s) r * (X.part s).full)
  let Y := stack (fun s => (F s).obj)
  refine ⟨Y, Slice.bundle F (X.tensorLeft t.Z) Y, ht.shows_of_bundle
    (Slice.bundle_spec (fun s => Ob.valid_slice ..) (fun _ => rfl) (fun _ => rfl))
    (fun s => Ob.hi_slice (by wt))
    (fun s => Ob.lo_slice (mul_le_mul' (ht.siteLo_le ..) le_rfl) (by wt))⟩

theorem exists_display : ∃ d : Display t X π, d.Valid := by
  choose Y S h using ht.exists_shows X π
  exact ⟨⟨Y,S⟩, ht, h⟩

end Valid
end Test

attribute [wt_fwd] Display.Valid.test Display.Valid.shows_at
    Test.Shows.valid Test.Shows.host Test.Shows.obj

end MRP
end OAI.NumberTheory.BSD.RADCOM
