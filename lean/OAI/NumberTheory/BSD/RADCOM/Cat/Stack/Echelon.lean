module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.EchelonDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Split
public import OAI.NumberTheory.BSD.RADCOM.Cat.Projector
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Wt
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic

/-!
# Echelon splitting

By pinching once along each projection, construct a monotone,
length-preserving retraction onto split cuts.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open OAI.NumberTheory.HeckeWeil.AR

variable {C : Sheet} {X : C.Ob} {U V : C.Cut}

namespace Arr

theorem pinch_mono (p : C.Arr) : Monotone p.pinch := fun _ _ h =>
  sup_le_sup (inf_le_inf_right _ h) (p.map_mono h)

namespace Proj
variable {p : C.Arr} (hp : p.Proj X)
include hp

theorem pinch_le_full (U : C.Cut) : p.pinch U ≤ X.full :=
  sup_le (inf_le_right.trans (by rw [← hp.src]; apply ker_le_full))
    (by rw [← hp.tgt]; apply map_le_full)

theorem pinch_eq (hu : U ≤ X.full) (h : p.map U ≤ U) : p.pinch U = U := by
  rw [pinch, hp.map_eq_inf h, sup_comm]
  exact (hp.stable_iff hu).mp h

theorem map_pinch (U : C.Cut) : p.map (p.pinch U) = p.map U := by
  rw [pinch, map_sup, hp.map_of_le (map_le_im ..)]
  apply sup_eq_right.mpr
  exact (map_mono _ inf_le_left)

theorem map_pinch_le (U : C.Cut) : p.map (p.pinch U) ≤ p.pinch U :=
  hp.map_pinch U ▸ le_sup_right

theorem pinch_disjoint (U : C.Cut) : Disjoint (U ⊓ p.ker) (p.map U) :=
  hp.disjoint.symm.mono inf_le_right (p.map_le_im U)

theorem charge_pinch (q : C.Charge) (hu : U ≤ X.full) : q (p.pinch U) = q U := by
  rw [pinch, q.sup (hp.pinch_disjoint _), q.map_eq_gap (by rwa [hp.src]),
    Charge.gap, add_sub_cancel]

theorem len_pinch [C.Length] (hu : U ≤ X.full) : len (p.pinch U) = len U :=
  hp.charge_pinch (Length.charge C) hu

/-- Pinching preserves arrow compatibility if projectors intertwine. -/
theorem pinch_preserves {q f : C.Arr} {Y : C.Ob} (hq : q.Proj Y)
    (hf : f :ₒ X ⟶ Y) (hn : f ⊚ p = q ⊚ f) (h : f.map U ≤ V) :
    f.map (p.pinch U) ≤ q.pinch V := by
  rw [pinch, pinch, map_sup, ← map_comp, hn, map_comp]
  refine sup_le_sup ?_ (q.map_mono h)
  exact le_inf ((map_mono _ inf_le_left).trans h)
    ((map_mono _ inf_le_right).trans ((hp.intertwine_iff hq hf).mp hn).2)

end Proj
end Arr

open Arr
namespace Stack
variable {ι : Type*} [Finite ι] (s : C.Stack ι)

@[simp, wt] theorem src_proj (i : ι) : (s.proj i).src = s.total := s.src_pr i
@[simp, wt] theorem tgt_proj (i : ι) : (s.proj i).tgt = s.total := s.tgt_inc i

theorem proj_proj (i : ι) : (s.proj i).Proj s.total := by
  refine ⟨by wt, ?_⟩
  rwₒ [proj, comp_assoc, ← comp_assoc (s.pr i), s.pr_inc, id_comp]

theorem proj_proj_ne {i j : ι} (h : i ≠ j) :
    s.proj i ⊚ s.proj j = s.total.zero s.total := by
  rwₒ [proj, proj, comp_assoc, ← comp_assoc (s.pr i), s.pr_inc_ne h, zero_comp, comp_zero,
    s.src_pr, s.tgt_inc]

theorem proj_comm (i j : ι) : s.proj i ⊚ s.proj j = s.proj j ⊚ s.proj i := by
  by_cases h : i = j
  · rw [h]
  · rw [s.proj_proj_ne h, s.proj_proj_ne (Ne.symm h)]

theorem echelon_induction (P : C.Cut → Prop) (hu : P U)
    (step : ∀ i V, P V → P ((s.proj i).pinch V)) : P (s.echelon U) :=
  List.foldlRecOn (motive := P) _ _ hu fun V hv i _ => step i V hv

theorem echelon_rel {D : Sheet} (t : D.Stack ι) (R : C.Cut → D.Cut → Prop)
    {U : C.Cut} {V : D.Cut} (h : R U V)
    (step : ∀ i u v, R u v → R ((s.proj i).pinch u) ((t.proj i).pinch v)) :
    R (s.echelon U) (t.echelon V) :=
  List.foldl_rel (r := R) h fun i _ => step i

theorem echelon_le_full (hu : U ≤ s.total.full) : s.echelon U ≤ s.total.full :=
  s.echelon_induction (· ≤ _) hu fun i _ _ => (s.proj_proj i).pinch_le_full _

theorem echelon_mono : Monotone s.echelon := fun _ _ h =>
  s.echelon_rel s (· ≤ ·) h fun i _ _ a => (s.proj i).pinch_mono a

theorem Split.echelon_eq {s : C.Stack ι} (hu : s.Split U) : s.echelon U = U := by
  refine s.echelon_induction (· = U) rfl ?_
  rintro i _ rfl
  exact (s.proj_proj i).pinch_eq hu.le_full (hu.project i)

theorem split_echelon (hu : U ≤ s.total.full) : s.Split (s.echelon U) := by
  refine (split_iff_project (s.echelon_le_full hu)).mpr fun i => ?_
  let := Fintype.ofFinite ι
  obtain ⟨l, r, e⟩ := List.append_of_mem
    (show i ∈ Finset.univ.toList by simp)
  simp only [echelon, e, List.foldl_append, List.foldl_cons]
  refine List.foldlRecOn (motive := fun V => (s.proj i).map V ≤ V) _ _
    ((s.proj_proj i).map_pinch_le _) ?_
  intro V hv j _
  exact (s.proj_proj j).pinch_preserves (s.proj_proj j) (s.proj_proj i).toOn
    (s.proj_comm i j) hv

theorem charge_echelon (q : C.Charge) (hu : U ≤ s.total.full) : q (s.echelon U) = q U :=
  (s.echelon_induction (fun V => V ≤ s.total.full ∧ q V = q U) ⟨hu, rfl⟩
    (fun i V h => ⟨(s.proj_proj i).pinch_le_full V,
      ((s.proj_proj i).charge_pinch q h.1).trans h.2⟩)).2

theorem len_echelon [C.Length] (hu : U ≤ s.total.full) : len (s.echelon U) = len U :=
  s.charge_echelon (Length.charge C) hu

theorem gap_echelon [C.Length] (hu : U ≤ s.total.full) (V : C.Cut) :
    gap (s.echelon U) (s.echelon V) ≤ gap U V := by
  rw [gap, gap, s.len_echelon hu, ← s.len_echelon (inf_le_left.trans hu : U ⊓ V ≤ _)]
  exact sub_le_sub_left (len_mono (le_inf
    (s.echelon_mono inf_le_left) (s.echelon_mono inf_le_right))) _

theorem d1_echelon [C.Length] (hu : U ≤ s.total.full) (hv : V ≤ s.total.full) :
    d1 (s.echelon U) (s.echelon V) ≤ d1 U V :=
  add_le_add (s.gap_echelon hu _) (s.gap_echelon hv _)

theorem dist_echelon [C.Length] (hu : U ≤ s.total.full) (hv : V ≤ s.total.full) :
    dist (s.echelon U) (s.echelon V) ≤ dist U V := s.d1_echelon hu hv

theorem echelon_preserves (t : C.Stack ι) {f : C.Arr} (hf : f :ₒ s.total ⟶ t.total)
    (hn : ∀ i, f ⊚ s.proj i = t.proj i ⊚ f) (h : f.map U ≤ V) :
    f.map (s.echelon U) ≤ t.echelon V :=
  s.echelon_rel t (fun u v => f.map u ≤ v) h fun i _ _ =>
    (s.proj_proj i).pinch_preserves (t.proj_proj i) hf (hn i)

end Stack
end OAI.NumberTheory.BSD.RADCOM.Sheet
