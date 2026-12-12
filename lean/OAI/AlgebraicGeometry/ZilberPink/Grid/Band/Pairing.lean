module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Band.Restrict
public import OAI.AlgebraicGeometry.ZilberPink.Grid.Lattice.Isogeny

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard Band ValuedLattice

variable [M : World] [Arith M] [DropKit M] {ρ : ★ ℝ} {b : ValuedLattice ρ}
variable {i j : Ix} {J K L : Band}

/-- Matrix behavior on bands: natural for rise and fall. -/
@[implicit_reducible] def BandPairing (f : (K : Band) → Hom (K.wire i) (K.wire j)) : Prop :=
  (∀ J K, (rise j J K).comp (f J) = (f K).comp (rise i J K)) ∧
  (∀ J K, (fall j J K).comp (f J) = (f K).comp (fall i J K))

namespace BandPairing
variable {f : (K : Band) → Hom (K.wire i) (K.wire j)} (hf : BandPairing f)
include hf

theorem arr (K : Band) {x : b.Obj (J.wire i)} {y : b.Obj (J.wire j)}
    (h : Arr (f J) x y) : Arr (f K) (restrict K x) (restrict K y) := by
  rw [restrict,restrict,arr_pull,hf.1]
  refine Arr.comp ?_ (pull_arr ..)
  rw [push_arr,← hf.2]
  exact (arr_push ..).comp h

theorem restrict_push (K : Band) (x : b.Obj (J.wire i)) :
    push (f K) (restrict K x) ≤ restrict K (push (f J) x) :=
  (hf.arr K (arr_push ..)).push_le

theorem restrict_pull (K : Band) (x : b.Obj (J.wire j)) :
    restrict K (pull (f J) x) ≤ pull (f K) (restrict K x) :=
  (hf.arr K (pull_arr ..)).le_pull

theorem size_push_split (h : J.Split K L) (x : b.Obj (J.wire i)) :
    size (push (f K) (restrict K x)) + size (push (f L) (restrict L x)) ≤ size (push (f J) x) :=
  (add_le_add (size_mono (hf.restrict_push K x)) (size_mono (hf.restrict_push L x))).trans_eq
    (size_split h _)

theorem size_pull_split (h : J.Split K L) (x : b.Obj (J.wire j)) :
    size (pull (f J) x) ≤ size (pull (f K) (restrict K x)) + size (pull (f L) (restrict L x)) :=
  (size_split h _).symm.trans_le
    (add_le_add (size_mono (hf.restrict_pull K x)) (size_mono (hf.restrict_pull L x)))

variable (b) in
include b in
theorem kernel (z : (f J).kernel.mass ρ = 0) (l : K ≤ J) : (f K).kernel.mass ρ = 0 := by
  rw [← pull_bot_iff (b:=b)] at z ⊢
  have := congrArg (fun g => pull (b:=b) g ⊥) (hf.1 K J)
  simpa [pull_comp,pull_bot (rise_inj _ (len_mono l)),z] using this

variable (b) in
include b in
theorem cokernel (z : (f J).cokernel.mass ρ = 0) (l : K ≤ J) : (f K).cokernel.mass ρ = 0 := by
  rw [← push_top_iff (b:=b)] at z ⊢
  have := congrArg (fun g => push (b:=b) g ⊤) (hf.2 J K).symm
  simpa [push_comp,push_top (fall_surj _ (len_mono l)),z] using this

theorem restrict_push_iso (z : (f J).kernel.mass ρ = 0) (l : K ≤ J) (x : b.Obj (J.wire i)) :
    restrict K (push (f J) x) = push (f K) (restrict K x) := by
  have a {N} (u : N ≤ J) : size (restrict N x) ≤ size (restrict N (push (f J) x)) := by
    rw [← size_push_iso (hf.kernel b z u)]
    exact size_mono (hf.restrict_push N x)
  symm
  apply eq_of_size_le (hf.restrict_push K x)
  rw [size_push_iso (hf.kernel b z l)]
  linarith only [size_three l (push (f J) x),size_push_iso z x,size_three l x,
    a (J.low_le K.lo),a (J.high_le K.hi)]

theorem restrict_pull_iso (z : (f J).cokernel.mass ρ = 0) (l : K ≤ J) (x : b.Obj (J.wire j)) :
    restrict K (pull (f J) x) = pull (f K) (restrict K x) := by
  have a {N} (u : N ≤ J) :
      (N.wire j).mass ρ - size (restrict N x) ≤
      (N.wire i).mass ρ - size (restrict N (pull (f J) x)) := by
    rw [← room_pull_iso (hf.cokernel b z u)]
    exact sub_le_sub_left (size_mono (hf.restrict_pull N x)) _
  apply eq_of_size_le (hf.restrict_pull K x)
  have m (i : Ix) := size_three l (⊤ : b.Obj (J.wire i))
  simp [restrict_top l,restrict_top (J.low_le _),restrict_top (J.high_le _)] at m
  linarith only [m i,m j,room_pull_iso (hf.cokernel b z l) (restrict K x),
    size_three l (pull (f J) x),room_pull_iso z x,size_three l x,
    a (J.low_le K.lo),a (J.high_le K.hi)]

theorem restrict_push_inj (h : (f J).Inj) (l : K ≤ J) (x : b.Obj (J.wire i)) :
    restrict K (push (f J) x) = push (f K) (restrict K x) :=
  hf.restrict_push_iso (pull_bot_iff.mp (pull_bot (b:=b) h)) l x

theorem restrict_pull_surj (h : (f J).Surj) (l : K ≤ J) (x : b.Obj (J.wire j)) :
    restrict K (pull (f J) x) = pull (f K) (restrict K x) :=
  hf.restrict_pull_iso (push_top_iff.mp (push_top (b:=b) h)) l x

end BandPairing

end OAI.AlgebraicGeometry.ZilberPink.Grid
