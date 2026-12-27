module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Defs

/-!
# Redepthing

A change of depth labels by a bounded amount preserves format
and the growth classes at matrix entries, provided that bound
is moderate. This does *not* by itself assert anything about
propagation; the rate estimate needs a fresh check.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

structure Redepth where
  d : ℤ → ℤ
  k : ℤ
  near : ∀ x, |d x - x| ≤ |k|

namespace Redepth

variable (r : Redepth) (X : Shape)

lemma lower (x) : |x| ≤ |r.d x| + |r.k| := by
  have h := abs_add_le (x - r.d x) (r.d x)
  rw [sub_add_cancel,add_comm,abs_sub_comm] at h
  exact h.trans (add_le_add le_rfl (r.near x))

lemma upper (x) : |r.d x| ≤ |x| + |r.k| := by
  have h := abs_add_le (r.d x - x) x
  rw [sub_add_cancel,add_comm] at h
  exact h.trans (add_le_add le_rfl (r.near x))

def emb (n : ℕ) : {i // (r.d (X.d i)).natAbs ≤ n} ↪ X.Ball (n+r.k.natAbs) where
  toFun i := ⟨i.1, (show (X.d i.1).natAbs ≤ (r.d (X.d i.1)).natAbs + r.k.natAbs by
    have h := r.lower (X.d i.1)
    rw [← Int.natCast_natAbs, ← Int.natCast_natAbs, ← Int.natCast_natAbs] at h
    exact_mod_cast h).trans (Nat.add_le_add_right i.2 _)⟩
  inj' _ _ h := Subtype.ext (congrArg (fun i : X.Ball _ => i.1) h)

theorem bound (n : ℕ) :
    |(Nat.card {i // (r.d (X.d i)).natAbs ≤ n} : ℝ)| ≤ Nat.card (X.Ball (n+r.k.natAbs)) := by
  rw [abs_of_nonneg (Nat.cast_nonneg _), Nat.cast_le]
  exact Nat.card_le_card_of_injective _ (emb r X n).injective

abbrev shape : Shape where
  ι := X.ι
  d x := r.d (X.d x)
  finite n := Finite.of_injective _ (emb r X n).injective
  moderate := by
    have m : Moderate (fun n : ℕ => ell n) (fun n => (n:ℝ)) := Poly.refl _
    have f := X.moderate.comp (fun n => n+r.k.natAbs)
    refine (f.mono ?_).of_le' (bound r X)
    exact ((m.add (.const _ r.k.natAbs)).congr (fun _ => (Nat.cast_add ..).symm)).ell

abbrev seq {C : Type*} (r : Redepth) (A : DSeq C) : DSeq C :=
  ⟨r.shape A.toShape,A.obj⟩

variable {I : Type*} {r : I → Redepth} {u : I → ℝ}

theorem format {X : I → Shape}
    (hk : Moderate u (fun i => (r i).k)) (hx : Format u X) :
    Format u (fun i => (r i).shape (X i)) := by
  let v (p : I × ℕ) := |u p.1| + ell p.2
  have hu : Poly v (fun p => u p.1) :=
    (Poly.refl v).of_le' fun _ => le_add_of_nonneg_right (ell_nonneg _)
  have hn : Moderate v (fun p => p.2) :=
    (Poly.refl v).of_le' fun _ => by
      rw [abs_of_nonneg (ell_nonneg _)]
      exact le_add_of_nonneg_left (abs_nonneg _)
  have hm : Moderate v (fun p => ↑(p.2 + (r p.1).k.natAbs : ℕ)) :=
    (hn.add ((hk.abs.comp Prod.fst).mono hu)).congr (by simp)
  exact ((hx.reindex Prod.fst hu).moderate (fun p => p.2 + (r p.1).k.natAbs) hm).of_le'
    (fun p => (r p.1).bound (X p.1) p.2)

variable {X Y : I → Shape} {s : I → Redepth}
    (hr : Moderate u (fun i => (r i).k))
    (hs : Moderate u (fun i => (s i).k))

include hr

theorem restore {x : I → ℤ}
    (hx : Moderate u (fun i => (r i).d (x i))) :
    Moderate u (fun i => x i) :=
  (hx.abs.add hr.abs).of_le' (fun _ => by exact_mod_cast lower ..)

theorem send {x : I → ℤ}
    (hx : Moderate u (fun i => x i)) :
    Moderate u (fun i => (r i).d (x i)) :=
  (hx.abs.add hr.abs).of_le' (fun _ => by exact_mod_cast upper ..)

abbrev Spots (r s : I → Redepth) (X Y : I → Shape) :=
  Entry (fun i => (r i).shape (X i)) (fun i => (s i).shape (Y i))

abbrev erase (r s : I → Redepth) (e : Spots r s X Y) : Entry X Y :=
  ⟨e.i,e.x,e.y⟩

abbrev mark (r s : I → Redepth) (e : Entry X Y) : Spots r s X Y :=
  ⟨e.i,e.x,e.y⟩

include hs

theorem push :
    Poly (Entry.param u) (fun e : Spots r s X Y => (erase r s e).param u) := by
  refine ((Entry.poly u).abs.add ?_).add ?_
  · exact (restore ((hr.comp Entry.i).mono (Entry.poly u)) (Entry.moderate_x u)).ell
  · exact (restore ((hs.comp Entry.i).mono (Entry.poly u)) (Entry.moderate_y u)).ell

theorem pull :
    Poly (Entry.param u) (fun e : Entry X Y => (mark r s e).param u) := by
  refine ((Entry.poly u).abs.add ?_).add ?_
  · exact (send ((hr.comp Entry.i).mono (Entry.poly u)) (Entry.moderate_x u)).ell
  · exact (send ((hs.comp Entry.i).mono (Entry.poly u)) (Entry.moderate_y u)).ell

end Redepth

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth
