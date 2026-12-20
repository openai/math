module

public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Inner.Cell
public import OAI.NumberTheory.BSD.RADCOM.C02.Witt.RowAPI

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Dusk.Inner

open Filter OAI.NumberTheory.RankCircuits Spectrum Momentum MeasureTheory
open scoped RealInnerProductSpace Pointwise

variable {S : Scene} {F : Frame S} {p : Nat.Primes}
variable {α : Type} [Finite α] [Nonempty α]


open Witt

variable {D : Type} [AddCommGroup D]
variable {U : Set F.M}

omit [Nonempty α] in
open scoped Classical in
private lemma deep_force [TransferAPI.{1}] {T : Scene} {M : Model.{1} T (Cp p)}
    (v : (α → Ainf p) →ₗ[Ainf p] W p M.A)
    (f : α → D) (l : Rows p D)
    (hl : ∀ z ∈ l, W.Deep z.1.k z.2 (v (z.1.val ∘ f)))
    (r : Row p D) (a : ℝ) :
    W.Deep r.k (a - (Rows.len ((r,a)::l) - l.len)) (v (r.val ∘ f)) := by
  let := Fintype.ofFinite α
  let y := fun i : α => v (Pi.single i 1)
  have eq (g : D → Ainf p) : (∑ i, y i * W.scalar M.A (g (f i))) = v (g ∘ f) := by
    simp only [← M.algebraMap_apply,← Algebra.commutes, ← Algebra.smul_def, y,
      ← map_smul, ← map_sum]
    congr 1
    funext i
    simp [Pi.single_apply]
  rw [← eq, sub_sub_eq_add_sub, add_sub_right_comm]
  exact TransferAPI.one_digit l f y (fun z hz => by rw [eq]; exact hl z hz) r a

private def Bill (x : F.M) (f : α → D) (U : Set F.M) (l k : Rows p D) :=
  cellRows F x f U k ≤ cellRows F x f U l + cash ((k.len - l.len) * (Λ _).real U)


variable {x : F.M} {f : α → D} {l k j : Rows p D}
omit [Finite α] [Nonempty α] in
private lemma Bill.trans (h : Bill x f U l k) (g : Bill x f U k j) : Bill x f U l j := by
  unfold Bill at *
  refine (g.trans (add_le_add_left h _)).trans ?_
  rw [add_assoc, ← map_add, ← add_mul]
  rw [show k.len - l.len + (j.len - k.len) = j.len - l.len by ring]

omit [Finite α] [Nonempty α] in
private lemma Bill.of_le (h : cellRows F x f U k ≤ cellRows F x f U l)
    (g : l.len ≤ k.len) : Bill x f U l k :=
  h.trans (le_add_of_nonneg_right (cash_nonneg
    (mul_nonneg (sub_nonneg.mpr g) measureReal_nonneg)))

variable [RowAPI] [TransferAPI.{1}] (hU : Away U)
include hU

/-- Extend the last digit, previous digits already held. -/
private lemma last (r : Row p D) (a : ℝ) {n} (hn : r.k = n+1)
    (h : (r.cut n,a) ∈ l) : Bill x f U l ((r,a)::l) := by
  let u := Store.root (cellRows F x f U l)
  let s : Sat u := Classical.ofNonempty
  let v := view F x
  have hf : u.Held (F.site x) f := Store.root_has.mpr (stamp_le_cellRows ..)
  have hl : ∀ z ∈ l, W.Deep z.1.k z.2 (v.wproj s U (z.1.val ∘ f)) :=
    fun _ hz => ((v.cell_le s hU).mp (cell_le_cellRows _ _ _ _ hz)).2
  have old : W.Deep n a (v.wproj s U (r.val ∘ f)) := by
    simpa only [Row.cut,hn,min_eq_left n.le_succ] using hl _ h
  let d := Rows.len ((r,a)::l) - l.len
  let gap := fun i => if i = n then d else 0
  have gd : 0 ≤ d := sub_nonneg.mpr (RowAPI.len_anti (by
    rw [Rows.ker_cons]; exact inf_le_right))
  have sum : ∑ i ∈ Finset.range r.k, gap i = d := by simp [gap,hn]
  have bill := v.pay_cell (a:=a) (k:=r.k) s hU (hf.comp r.val) gap (fun i _ => by
    by_cases e : i = n <;> simp [gap,e,gd]) (fun i hi => by
      by_cases hi' : i = n
      · simpa only [gap,ite_eq_left hi'] using W.deep_iff.mp
          (deep_force (v.wproj s U) f l hl r a) i hi
      · simpa only [gap,ite_eq_right hi',sub_zero] using W.deep_iff.mp old i (by omega))
  rw [sum] at bill
  rw [Bill,cellRows_cons,add_comm (cell ..)]
  simpa [u] using bill

private lemma cons (r : Row p D) (a : ℝ) : Bill x f U l ((r,a)::l) := by
  induction hn : r.k generalizing r with
  | zero =>
    refine Bill.of_le ?_ (RowAPI.len_anti (by rw [Rows.ker_cons]; exact inf_le_right))
    rw [cellRows_cons,hn,nil hU]
    refine add_le_token (le_trans ?_ (stamp_le_cellRows ..)) le_rfl
    exact stamp_le _ _ _ (fun _ _ => congrArg _)
  | succ n ih =>
    refine (ih (r.cut n) (by simp [Row.cut, hn])).trans
      ((last hU r a hn List.mem_cons_self).trans (Bill.of_le ?_ (RowAPI.len_anti ?_)))
    · rw [cellRows_cons, cellRows_cons, cellRows_cons]
      exact add_le_add le_rfl (le_add_of_nonneg_left (token_nn _))
    · rw [Rows.ker_cons,Rows.ker_cons,Rows.ker_cons]
      exact le_inf inf_le_left (le_inf (inf_le_left.trans (RowAPI.ker_cut ..)) inf_le_right)

private lemma front : Bill x f U l (k ++ l) := by
  induction k with
  | nil => exact Bill.of_le le_rfl le_rfl
  | cons z k ih => exact ih.trans (cons hU z.1 z.2)

private lemma rows :
    cellRows F x f U l + cellRows F x f U k ≤ cellRows F x f U l +
      cash ((Rows.len (l ++ k) - l.len) * (Λ _).real U) := by
  have e : Rows.len (l ++ k) = Rows.len (k ++ l) := by
    rw [Rows.len,Rows.len,Rows.ker_append,Rows.ker_append,inf_comm]
  rw [add_comm (cellRows ..), ← cellRows_append, e]
  exact front hU

omit hU
theorem cells : CellAPI where
  laws h := {
    pre j _ _ _ _ := pre_cell j h
    const x c k a := const h x k a c
    zero := zero h
    none := nil h
    empty := empty h
    stamp _ _ _ _ := stamp_le_cell h
    step _ _ _ _ hle _ := step h _ _ _ _ hle
    mono _ _ _ _ _ hle := mono h _ _ _ _ hle
    add := add h
    neg := neg h
    congr := mod_p h
    frob := frob h
    sub := subset h
    cut := cut h
    move _ _ _ _ _ _ hm := move h _ _ _ _ _ hm
    pay := pay h
    rows _ _ _ _ _ _ := rows h
  }

end OAI.NumberTheory.BSD.RADCOM.Dusk.Inner
