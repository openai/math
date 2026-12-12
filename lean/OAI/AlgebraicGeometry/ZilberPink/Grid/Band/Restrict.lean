module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Band.Truncation

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard Band

variable [M : World] [Arith M] [DropKit M] {ρ : ★ ℝ} {b : ValuedLattice ρ}
variable {i j : Ix} {J K L : Band}

def DropSpec.band (i : Ix) (h : K ≤ J) : DropSpec (J.wire i) (K.wire i) :=
  ⟨_,fall i J (J.high K.lo),rise i K (J.high K.lo),((J.cut K.lo).ses i).surj,((finish h).ses i).inj⟩

namespace ValuedLattice

/-- Restriction from band J to sub-band K. -/
def restrict (K : Band) (x : b.Obj (J.wire i)) : b.Obj (K.wire i) :=
  pull (rise i K (J.high K.lo)) (push (fall i J (J.high K.lo)) x)

theorem residue_band (h : K ≤ J) (x : b.Obj (J.wire i)) :
    residue (.band i h) x = restrict K x := rfl

theorem joint_restrict (K : Band) : Joint (restrict (b := b) (i := i) (J := J) K) :=
  (joint_pull _).comp (joint_push _)

@[gcongr] theorem restrict_mono (K : Band) : Monotone (restrict (b := b) (i := i) (J := J) K) :=
  (joint_restrict K).mono

theorem restrict_bot (h : K ≤ J) : restrict K (⊥ : b.Obj (J.wire i)) = ⊥ :=
  residue_bot (.band i h)

theorem restrict_top (h : K ≤ J) : restrict K (⊤ : b.Obj (J.wire i)) = ⊤ :=
  residue_top (.band i h)

theorem restrict_lo (l : J.lo = K.lo) (x : b.Obj (J.wire i)) :
    restrict K x = pull (rise i K J) x := by
  have : J.high K.lo = J := by ext <;> simp [← l]
  rw [restrict,this]; simp

theorem restrict_hi (h : K ≤ J) (l : K.hi = J.hi) (x : b.Obj (J.wire i)) :
    restrict K x = push (fall i J K) x := by
  have : J.high K.lo = K := Band.ext (finish h).1 ((J.hi_high K.lo).trans l.symm)
  rw [restrict,this]; simp

@[simp] theorem restrict_self (x : b.Obj (J.wire i)) : restrict J x = x := by
  simp [restrict_lo rfl]

theorem size_split (h : J.Split K L) (x : b.Obj (J.wire i)) :
    size (restrict K x) + size (restrict L x) = size x := by
  rw [restrict_lo h.1,restrict_hi h.right h.2.2]
  exact size_grade (h.ses i) x

theorem restrict_trans (h : K ≤ J) (g : L ≤ K) (x : b.Obj (J.wire i)) :
    restrict L (restrict K x) = restrict L x := by
  let A := J.high K.lo
  let C := J.high L.lo
  let B := K.high L.lo
  let U := J.high K.hi
  have a : A.Split K U := finish h
  have c : C.Split B U := ⟨(finish (g.trans h)).1.trans (finish g).1.symm,
    (hi_high ..).trans a.2.1, by simp [U,C]⟩
  have ca : C.len ≤ A.len := len_mono <| Band.le_iff.mpr <|
    ⟨a.1.le.trans ((lo_anti (K.high_le _)).trans c.1.ge),by simp [C,A]⟩
  have sq := drop_square i (H:=K) ca (len_mono c.left)
    (by rw [a.len,c.len]; ac_rfl)
  unfold restrict
  rw [← beck sq,← pull_comp,← push_comp,
    rise_comp i (len_mono (finish g).left) (len_mono c.left),
    fall_comp i (len_mono (J.high_le _)) ca]

theorem size_three (h : K ≤ J) (x : b.Obj (J.wire i)) :
    size (restrict (J.low K.lo) x) + size (restrict K x) +
      size (restrict (J.high K.hi) x) = size x := by
  have d := J.high_le K.lo
  rw [add_assoc, ← restrict_trans d (finish h).left,
    ← restrict_trans d (finish h).right, size_split (finish h), size_split (J.cut K.lo)]

theorem gap_split (h : J.Split K L) (x y : b.Obj (J.wire i)) :
    gap (restrict K x) (restrict K y) + gap (restrict L x) (restrict L y) ≤ gap x y := by
  have g N : size (restrict N x ⊔ restrict N y) ≤ size (restrict N (x ⊔ y)) :=
    size_strict.monotone <|
      sup_le (restrict_mono N le_sup_left) (restrict_mono N le_sup_right)
  simp only [gap_eq]
  linarith only [size_split h (x ⊔ y),size_split h y,g K,g L]

theorem size_restrict (h : K ≤ J) (x : b.Obj (J.wire i)) : size (restrict K x) ≤ size x := by
  simpa [restrict_bot h] using (joint_restrict K).ht_sub_le (bot_le (a:=x))

theorem room_restrict (h : K ≤ J) (x : b.Obj (J.wire i)) :
    (K.wire i).mass ρ - size (restrict K x) ≤ (J.wire i).mass ρ - size x := by
  simpa [restrict_top h] using (joint_restrict K).ht_sub_le (le_top (a:=x))

end ValuedLattice

end OAI.AlgebraicGeometry.ZilberPink.Grid
