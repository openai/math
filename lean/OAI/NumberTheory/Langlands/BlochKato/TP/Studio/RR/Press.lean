module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Truss
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Scaling

/-!
# Fresh spectator width change and compensation notation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

variable {P : Type*} [AddCommGroup P]

def pairBox (x y : ℕ) (A C : P) : Box P := Finsupp.single x A + Finsupp.single y C

def boost (B : Box P) (x y : ℕ) (A C : P) := pairBox x y A C + B

theorem boost_swap (B : Box P) (x y) (A C) :
    boost B x y A C = boost B y x C A := by rw [boost,boost,pairBox,pairBox,add_comm (Finsupp.single ..)]

theorem boost_cut (B : Box P) (x y) (A C) :
    boost B x y A C = cut (cut B x (-A)) y (-C) := by
  simp only [boost, pairBox, cut, Finsupp.single_neg, sub_neg_eq_add]
  ac_rfl

variable {x y z : ℕ}

theorem boost_z (d : Ax x y z) (B : Box P) (A C) :
    boost B x y A C z = B z := by
  rw [boost_cut,cut_away d.zy.symm,cut_away d.zx.symm]

theorem put_erase (d : Ax x y z) (B : Box P) (A C D Z) :
    cut (cut (put (boost B x y A C) z Z) x A) y D =
      put (cut B y (D-C)) z Z := by
  unfold put
  rw [boost_z d,cut_away d.zy.symm,cut_comm _ z x,cut_comm _ z y]
  congr 1
  rw [boost_cut,cut_comm _ y x,← cut_add,← cut_add,neg_add_cancel,cut_zero]
  rw [sub_eq_add_neg, add_comm (-C)]

variable (t : Weight)

theorem freshZ (q : Term (Box P)) (ne : x ≠ y) :
    ∃ z, Ax x y z ∧ 0 < t.w z ∧ ∀ B ∈ q.vars, B z = 0 := by
  have fin := q.finite.biUnion (fun B _ => B.support.finite_toSet)
  obtain ⟨z,hz⟩ := (((fin.union t.fin).insert x).insert y).exists_notMem
  simp only [Set.mem_insert_iff,Set.mem_union,Set.mem_iUnion,Finset.mem_coe,
    Finsupp.mem_support_iff,Set.mem_ofPred_eq] at hz
  push Not at hz
  exact ⟨z, ⟨ne,hz.1,hz.2.1⟩, by rw [hz.2.2.2]; exact t.pos _, hz.2.2.1⟩

variable [Fuel P]

theorem w_put (B : Box P) (z Z) :
    (t.atBox (put B z Z)).w z = t.w z + mass Z := by
  rw [Weight.atBox_w,put_at]

variable {L : Type*} [ConditionallyCompleteLattice L] [Ranked L] [OrderBot L] [Valley L]

variable {t} [Lattice P] [IsOrderedAddMonoid P] [Flowing P] {W : Box P → L}

theorem Rect.press {ι : Type*} (h : Rect t W) (q : Term ι) {B : ι → Box P}
    (zero : ∀ i ∈ q.vars, B i z = 0) (hn : 0 ≤ t.w z)
    {Z : P} {m} (cost : t.w z + mass Z = m) (hm : 0 ≤ m) :
    t.w z * rk (q.eval (fun i => W (put (B i) z Z))) =
      m * rk (q.eval (fun i => W (B i))) := by
  obtain ⟨k,g⟩ := h.scaling q B z
  have a := g 0 (by simpa)
  rw [q.congr (v := fun i => W (B i)) (fun i hi => congrArg W (put_self (zero i hi))),
    map_zero, add_zero] at a
  rw [g Z (cost.symm ▸ hm),cost,a]
  exact mul_left_comm ..

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
