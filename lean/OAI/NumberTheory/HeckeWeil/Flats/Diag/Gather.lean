module

public import OAI.NumberTheory.HeckeWeil.Flats.Diag.Parallel

/-!
# SIMD batched lookup

Pad array to power-of-two number of rows; stack data rows, request rows,
padding. Deliver by key (row and lane), matching the unique data cell
of the requested key; use that all data rows precede all request rows.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Diag

open Scale
open scoped Classical

variable {c : Scale} {σ ι κ α : Type}

/-- Request any row, any lane, of the data table.
As with scalar batch, the cost doesn't depend on concentration of requests. -/
def gather (data : σ × c.Lane → ι → α) (s : σ × c.Lane)
    (req : κ → ι × Fin c.H) (i : κ) : α :=
  data (s.1, (laneCode c).symm (req i).2) (req i).1

/-- SIMD price for gathering with n rows (data plus requests)
and width parameter w (row key plus payload). -/
@[oom_hint] def gatherPrice (c : Scale) (n w : ℕ) :=
  2 ^ ⌜400⌝ * (1 + n) * (1 + c.dH + Nat.clog 2 n) ^ 3 * (1 + c.dH + Nat.clog 2 n + w)

open Parallel Bitonic

variable [Bus ι] [Finite (Pin ι)] [Finite ι] [Finite κ] [Bus α] [Finite (Pin α)]
  {D : Deck (σ × c.Lane)} [Slides D]

@[wire_rule] lemma gather_cost {data : σ × c.Lane → ι → α}
    {req : σ × c.Lane → κ → ι × Fin c.H} {k k' : ℕ}
    (hd : Cost D data k) (hr : Cost D req k') :
    Cost D (fun s => gather data s (req s))
      (k + (k' + gatherPrice c (Nat.card ι + Nat.card κ) (width ι + width α))) := by
  apply hd.bind
  apply (hr.weaken _).bind
  let n := Nat.card ι
  let m := Nat.card κ
  let r := Nat.clog 2 (n + m)
  have size : n + m ≤ 2 ^ r := Nat.le_pow_clog (by decide) _
  let a : ι ≃ Fin n := Finite.equivFin _
  let b : κ ≃ Fin m := Finite.equivFin _
  let L := width (ι × Fin c.H)
  let keyRow (s : σ × c.Lane) (i : Pos r) : Fin (2 ^ L) :=
    if h : i.val < n then serial (a.symm ⟨_, h⟩, pid s)
    else if h' : i.val - n < m then serial (req s (b.symm ⟨_, h'⟩)) else 0
  let valRow (s : σ × c.Lane) (i : Pos r) :=
    if h : i.val < n then some (data s (a.symm ⟨_, h⟩)) else none
  let key t j := keyRow (t, ((pack c r).symm j).2) ((pack c r).symm j).1
  let val t j := valRow (t, ((pack c r).symm j).2) ((pack c r).symm j).1
  have kp t i l : key t (pack c r (i, l)) = keyRow (t, l) i := by simp [key]
  have vp t i l : val t (pack c r (i, l)) = valRow (t, l) i := by simp [val]
  have kc : Cost ((D.add data).add req) (slab key) 0 := by
    refine Cost.congr (x := keyRow) ?_ (fun _ => funext fun _ => (kp ..).symm)
    unfold keyRow; wire; oom
  have vc : Cost ((D.add data).add req) (slab val) 0 := by
    refine Cost.congr (x := valRow) ?_ (fun _ => funext fun _ => (vp ..).symm)
    unfold valRow; wire; oom
  have cmp : Gates (fun p : Fin (2 ^ L) × Fin (2 ^ L) => p.1 ≤ p.2)
      (2 ^ ⌜32⌝ * (1 + L)) := by wire; oom
  refine Makes.restrict ((deliver_cost cmp kc vc).le (by oom +zetaDelta)) ?_
  rintro _ ⟨⟨i, p⟩, rfl⟩
  let q : Pos r := ⟨n + (b i).val, by omega⟩
  have qn : ¬ q.val < n := by simp [q]
  refine ⟨⟨q, some p⟩, ?_⟩
  funext s
  change send (deliver (key s.1) (val s.1) (pack c r (q, s.2))) (some p) =
    send (gather data s (req s) i) p
  suffices deliver (key s.1) (val s.1) (pack c r (q, s.2)) = some (gather data s (req s) i) by
    rw [this]; rfl
  let row := (req s i).1
  let j : Pos r := ⟨(a row).val, by omega⟩
  let l := (laneCode c).symm (req s i).2
  have kj : j.val < n := (a row).isLt
  have kq : key s.1 (pack c r (q, s.2)) = serial (req s i) := by
    rw [kp]; simp [keyRow, q]
  apply deliver_rule (j := pack c r (j, l))
  · exact (pack_lt (kj.trans_le (not_lt.mp qn) : j < q) ..).le
  · rw [kq, kp]; simp [keyRow, pid, j, l, row]
  · rw [vp]; simp [valRow, j, gather, l, row]
  intro k
  obtain ⟨⟨h, d⟩, rfl⟩ := (pack c r).surjective k
  rw [kq, kp, vp]
  by_cases t : h.val < n
  · simp only [keyRow, valRow, dite_eq_left t, pid]
    intro e _
    unfold gather
    rw [← serial_injective e]
    simp
  · simp [valRow, t]

end OAI.NumberTheory.HeckeWeil.Flats.Diag
