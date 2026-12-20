module
public import OAI.NumberTheory.BSD.RADCOM.MRP.Record.Endpoint
import OAI.NumberTheory.BSD.RADCOM.C05.Geom.StackSign
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Length
import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Length
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product
import Mathlib.Tactic.LinearCombination

/-!
# Grading across records: level sets

Total mass is conserved by the grading; grading a split cut acts
as expected.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR Finset
open scoped Classical
variable {C : Sheet} {J : Type}

namespace MRP

private theorem len_diff {C : Sheet} [C.Length] (p u h : C.Cut) :
    gap ((p ⊔ u) ⊓ h) (h ⊓ p) = len (u ⊓ (p ⊔ h)) - len (u ⊓ p) := by
  rw [gap_of_ge (le_inf (inf_le_right.trans le_sup_left) inf_le_left)]
  have a := len_val (p ⊔ u) h
  have b := len_val u p
  have c := len_val h p
  have d := len_val u (p ⊔ h)
  rw [sup_comm p u, sup_assoc, sup_comm u p] at a
  rw [sup_comm u p] at b
  rw [sup_comm h p] at c
  linear_combination a + b - c - d

open Arr
variable [C.Tensor] [C.Rectangle] [Fintype J] {Λ : Type} [Fintype Λ]
variable {t : Test C J} {X : C.Stack Λ} {π : Λ → Equiv.Perm J} {d : Display t X π}

namespace Display

theorem gradeCut_mono (d : Display t X π) (r) : Monotone (d.gradeCut r) :=
  fun _ _ h => (d.slice r).push_mono (sup_le_sup le_rfl (mul_le_mul' le_rfl h))

namespace Valid

variable (hd : d.Valid)
include hd

@[wt] theorem gradeCut_le (r U) :
    d.gradeCut r U ≤ (d.Y r).total.full := by
  rw [gradeCut, ← (hd.shows_at r).obj]
  exact (hd.shows_at r).valid.push_le _

theorem gradeCut_full (r) : d.gradeCut r X.total.full = (d.Y r).total.full := by
  have s := hd.shows_at r
  rw [gradeCut, ← Ob.full_mul, sup_of_le_right (hd.test.prev_le ..),
      ← s.host, s.valid.push_full, s.obj]

theorem over_sector (r s) :
    (d.slice r).Over (d.slice r)
      ((X.tensorLeft t.Z).inc s ⊚ (X.tensorLeft t.Z).pr s)
      ((d.Y r).inc s ⊚ (d.Y r).pr s) := by
  rw [Stack.tensorLeft_inc, Stack.tensorLeft_pr, ← id_mul_comp _ (by wt)]
  exact (hd.shows_at r).over s

omit hd [Fintype J] [C.Tensor] [C.Rectangle] in
private theorem rel_sum {S : C.Slice} {x y : Λ → C.El} (h : ∀ s, S.Rel (x s) (y s)) :
    S.Rel (∑ s, x s) (∑ s, y s) := by
  suffices ∀ z : Finset Λ, S.Rel (z.sum x) (z.sum y) from this _
  intro z
  induction z using Finset.induction_on with
  | empty => simpa using S.rel_zero
  | @insert s z h' ih =>
    rw [sum_insert h', sum_insert h']
    exact (h _).add ih

theorem over_diagSign (r a) :
    (d.slice r).Over (d.slice r) ((X.tensorLeft t.Z).diagSign a) ((d.Y r).diagSign a) := by
  have h := hd.shows_at r
  apply h.valid.over h.valid (by wt) (by wt)
  intro x y hxy
  rw [← (X.tensorLeft t.Z).pack_pr_of_mem (x := ((X.tensorLeft t.Z).diagSign a) x) (by wt),
    ← (d.Y r).pack_pr_of_mem (x := ((d.Y r).diagSign a) y) (by wt),
    Stack.pack_eq, Stack.pack_eq]
  refine rel_sum (fun s => ?_)
  rw [Stack.pr_diagSign_apply, Stack.pr_diagSign_apply]
  split
  · exact (hd.over_sector r s).rel hxy
  · rw [map_neg, map_neg]
    exact ((hd.over_sector r s).rel hxy).neg

omit hd [Fintype J] [C.Rectangle] in
private theorem diagSign_left (X : C.Stack Λ) (Z : C.Ob) (a) :
    (X.tensorLeft Z).diagSign a = Z.id * X.diagSign a := by
  rw [Stack.diagSign, Stack.diagSign, ← Stack.tensorLeft_diag
    (V := Z) (W := Z)]
  · congr 1
    funext s
    split <;> simp [Ob.id_mul]
  · intro s; split <;> wt
  · wt

theorem diagSign_gradeCut (r a) {U} (hu : U ≤ X.total.full) :
    ((d.Y r).diagSign a).map (d.gradeCut r U) =
      d.gradeCut r ((X.diagSign a).map U) := by
  have h := hd.shows_at r
  have e : ((X.tensorLeft t.Z).diagSign a).map (d.slice r).hi = (d.slice r).hi := by
    rw [h.hi, hd.test.recHi_box, Stack.map_diagSign_box]
  rw [gradeCut, gradeCut, ← h.valid.push_inf_hi, (hd.over_diagSign r a).map_push inf_le_right,
    (Stack.iso_diagSign ..).mono.map_inf, e, h.valid.push_inf_hi,
    Arr.map_sup, hd.test.prev_box, Stack.map_diagSign_box,
    diagSign_left, Arr.map_id_mul le_rfl (by wt)]

variable [C.Length] [C.ProductLength] [C.PureRects] [C.Ranked]

theorem gradeCut_bot (r) : d.gradeCut r ⊥ = ⊥ := by
  have s := hd.shows_at r
  rw [gradeCut, Cut.mul_bot_cut, sup_bot_eq, ← s.valid.push_inf_hi,
      s.hi, inf_comm, ← hd.test.recLo_eq, ← s.lo, s.valid.push_lo]

theorem len_gradeCut (r U) :
    len (d.gradeCut r U) =
      len ((t.Z.full * U) ⊓ (t.prev X π r ⊔ t.recHi X π r)) -
        len ((t.Z.full * U) ⊓ t.prev X π r) := by
  have s := hd.shows_at r
  rw [gradeCut, ← s.valid.push_inf_hi, s.valid.len_push inf_le_right,
      s.hi, s.lo, hd.test.recLo_eq, len_diff]

theorem sum_len_gradeCut {U} (hu : U ≤ X.total.full) :
    ∑ r, len (d.gradeCut r U) = t.Z.rk * len U := by
  simp_rw [hd.len_gradeCut, Test.prev]
  rw [sum_telescope _ (fun V => len ((t.Z.full * U) ⊓ V)), hd.test.sup_recHi,
    inf_of_le_left (by wt), inf_bot_eq, Cut.len_bot, sub_zero,
    Cut.len_mul le_rfl hu, Ob.len_full]

theorem sum_rank : ∑ r, (d.Y r).total.rk = t.Z.rk * X.total.rk := by
  simpa only [hd.gradeCut_full, Ob.len_full] using hd.sum_len_gradeCut le_rfl

end Valid
end Display

variable [C.Length] [C.ProductLength] [C.PureRects]

private theorem gap_site (ht : t.Valid) (π : Equiv.Perm J) (r)
    {Y : C.Ob} {U} (hu : U ≤ Y.full) :
    gap (t.siteHi π r * U) (t.siteLo π r * Y.full) = t.mass π r * len U := by
  have hi := ht.siteHi_le π r
  have lo := ht.siteLo_le π r
  rw [gap_eq, Cut.mul_inf_mul_cut hi (lo.trans hi) hu le_rfl,
    inf_of_le_right lo, inf_of_le_left hu, Cut.len_mul hi hu,
    Cut.len_mul (lo.trans hi) hu, ← sub_mul, ht.len_site]

namespace Display.Valid
variable (hd : d.Valid)
include hd

theorem rank_part (r s) :
    ((d.Y r).part s).rk = t.mass (π s) r * (X.part s).rk := by
  have e := (hd.over_sector r s).len_eq
  rwₒ [Mono.len_comp, Epi.len_eq, Stack.tgt_pr, map_comp,
      (hd.shows_at r).hi, (hd.shows_at r).lo, hd.test.recHi_box, hd.test.recLo_box,
      Stack.map_pr_box _ (by intro; wt),
      gap_map _ (by wt), Stack.comap_inc_box _ (by intro; wt),
      gap_site hd.test _ _ le_rfl] at e
  exact e

variable {U : Λ → C.Cut}

omit [C.Length] [C.ProductLength] [C.PureRects] in
private theorem band_le (r) (hu : ∀ s, U s ≤ (X.part s).full) :
    (X.tensorLeft t.Z).box (fun s => t.siteHi (π s) r * U s) ≤ (d.slice r).hi := by
  rw [(hd.shows_at r).hi, hd.test.recHi_box]
  exact Stack.box_mono _ (fun s => mul_le_mul' le_rfl (hu s))

private theorem len_band (r) (hu : ∀ s, U s ≤ (X.part s).full) :
    len ((d.slice r).push ((X.tensorLeft t.Z).box (fun s => t.siteHi (π s) r * U s))) =
      ∑ s, t.mass (π s) r * len (U s) := by
  have h := hd.shows_at r
  rw [h.valid.len_push (hd.band_le r hu), h.lo, hd.test.recLo_box, Stack.gap_box _ (by intro; wt)]
  exact sum_congr rfl fun s _ => gap_site hd.test _ _ (hu s)

variable [C.Ranked]

theorem gradeCut_box_band (r) (hu : ∀ s, U s ≤ (X.part s).full) :
    d.gradeCut r (X.box U) =
      (d.slice r).push ((X.tensorLeft t.Z).box (fun s => t.siteHi (π s) r * U s)) := by
  have le (q) : (d.slice q).push ((X.tensorLeft t.Z).box (fun s => t.siteHi (π s) q * U s)) ≤
      d.gradeCut q (X.box U) := by
    refine Slice.push_mono _ (le_trans ?_ le_sup_right)
    rw [← X.tensorLeft_box _ hu le_rfl]
    exact Stack.box_mono _ (fun _ => mul_le_mul' (hd.test.siteHi_le ..) le_rfl)
  symm
  refine eq_of_len_eq (le r)
    ((sum_eq_sum_iff_of_le (fun q _ => len_mono (le q))).mp ?_ r (mem_univ r))
  rw [hd.sum_len_gradeCut (X.box_le_full _), X.len_box hu]
  simp_rw [fun q => hd.len_band q hu]
  rw [sum_comm, mul_sum]
  exact sum_congr rfl fun _ _ => by rw [← sum_mul, hd.test.sum_mass]

theorem len_gradeCut_box (r) (hu : ∀ s, U s ≤ (X.part s).full) :
    len (d.gradeCut r (X.box U)) = ∑ s, t.mass (π s) r * len (U s) := by
  rw [hd.gradeCut_box_band r hu, hd.len_band r hu]

theorem gradeCut_box (r) (U : Λ → C.Cut) :
    d.gradeCut r (X.box U) =
      univ.sup fun s => (d.slice r).push (t.Z.full * (X.inc s).map (U s)) := by
  apply le_antisymm
  · let V (s) := U s ⊓ (X.part s).full
    have hv (s) : V s ≤ (X.part s).full := inf_le_right
    have h := (hd.shows_at r).valid
    have le := hd.band_le r hv
    rw [← X.box_inf_full U, hd.gradeCut_box_band r hv,
        h.push_le_iff le, Stack.box_le_iff]
    intro s
    rw [← h.push_le_iff ((Stack.map_inc_le_box ..).trans le),
      Stack.tensorLeft_inc, map_id_mul (hd.test.siteHi_le ..) (by rw [X.src_inc]; exact hv s)]
    exact Finset.le_sup_of_le (mem_univ s) (Slice.push_mono _ (mul_le_mul'
      (hd.test.siteHi_le ..) ((X.inc s).map_mono inf_le_left)))
  · exact Finset.sup_le fun s _ => Slice.push_mono _ ((mul_le_mul' le_rfl
      (X.map_inc_le_box U s)).trans le_sup_right)

end Display.Valid
end MRP
end OAI.NumberTheory.BSD.RADCOM
