module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Band.Reindex
public import OAI.AlgebraicGeometry.ZilberPink.Grid.Columns

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard Band Matrix
variable [M : World] [Arith M] [ExternalKit M] {ρ : ★ ℝ} {b : ValuedLattice ρ}
variable {I J : Type} [FrameIx I] [FrameIx J]

namespace Band
variable (K : Band)

def send (i : I) : Hom (K.line Unit) (K.line I) := K.zMap (pin _ i)
def read (i : I) : Hom (K.line I) (K.line Unit) := K.zMap (eye _ i)

theorem twines_send (i : I) : BandPairing (fun K => K.send i) := twines_zMap _
theorem twines_read (i : I) : BandPairing (fun K => K.read i) := twines_zMap _

variable [Fintype I]

@[simp] theorem read_send (i : I) : (K.read i).comp (K.send i) = .id _ := by
  rw [read,send,← zMap_mul,eye_pin,zMap_one]

theorem read_send_ne {i j : I} (h : i ≠ j) : (K.read i).comp (K.send j) = 0 := by
  rw [read,send,← zMap_mul,eye_pin_ne h,zMap_zero]

theorem send_inj (i : I) : (K.send i).Inj := Hom.inj_of_leftInverse (K.read_send i)
theorem read_surj (i : I) : (K.read i).Surj := Hom.surj_of_rightInverse (K.read_send i)

theorem send_pMap (i : I) : K.send i = K.pMap (pin _ i) := by rw [send,← pMap_int,map_pin]
theorem read_pMap (i : I) : K.read i = K.pMap (eye _ i) := by rw [read,← pMap_int,map_eye]

theorem zMap_entry [Fintype J] (f : Matrix J I (★ ℤ)) (i : I) (j : J) :
    ((K.read j).comp (K.zMap f)).comp (K.send i) = K.zMap (of fun _ _ => f j i) := by
  rw [read,send,← zMap_mul,← zMap_mul,eye_mul_pin]

theorem pMap_entry [Fintype J] (f : Matrix J I (★ ℤ_[2])) (i : I) (j : J) :
    ((K.read j).comp (K.pMap f)).comp (K.send i) = K.pMap (of fun _ _ => f j i) := by
  rw [read_pMap,send_pMap,← pMap_mul,← pMap_mul,eye_mul_pin]

theorem sum_send_read : ∑ i : I, (K.send i).comp (K.read i) = .id _ := by
  classical
  simp only [send,read,← zMap_mul]
  rw [← zMap_one,← sum_pin_eye]
  let m : Matrix I I (★ ℤ) →+ _ := ⟨⟨K.zMap,K.zMap_zero⟩,K.zMap_add⟩
  exact (map_sum m _ _).symm

end Band

namespace ValuedLattice
variable [Fintype I] {K : Band} {A : Wire}
variable (x : I → b.Obj (K.line Unit))

/-- Juxtapose a scalar family. -/
def rack : b.Obj (K.line I) := Finset.univ.sup (fun i => push (K.send i) (x i))

theorem rack_le (y : b.Obj (K.line I)) :
    rack x ≤ y ↔ ∀ i, Arr (K.send i) (x i) y := by
  simp [rack,Finset.sup_le_iff,push_le]

theorem arr_send (i : I) : Arr (K.send i) (x i) (rack x) := (rack_le ..).mp le_rfl i

theorem rack_arr (f : Hom (K.line I) A) (z : b.Obj A) :
    Arr f (rack x) z ↔ ∀ i, Arr (f.comp (K.send i)) (x i) z := by
  rw [← le_pull,rack_le]; simp only [arr_pull]

theorem arr_read (i : I) : Arr (K.read i) (rack x) (x i) := by
  rw [rack_arr]
  intro j
  rcases eq_or_ne i j with rfl|h
  · simp
  · simp [read_send_ne K h]

theorem le_rack (y : b.Obj (K.line I)) :
    y ≤ rack x ↔ ∀ i, Arr (K.read i) y (x i) := by
  refine ⟨fun h i => (arr_read x i).mono_left h,fun g => ?_⟩
  rw [← arr_id,← sum_send_read]
  exact Arr.sum _ _ fun i _ => (arr_send x i).comp (g i)

theorem arr_rack (f : Hom A (K.line I)) (z : b.Obj A) :
    Arr f z (rack x) ↔ ∀ i, Arr ((K.read i).comp f) z (x i) := by
  rw [← push_le,le_rack]; simp only [push_arr]

@[simp] theorem pull_send (i : I) : pull (K.send i) (rack x) = x i :=
  le_antisymm ((pull_mono _ (arr_read x i).le_pull).trans (by rw [← pull_comp]; simp))
    (arr_send x i).le_pull

@[simp] theorem push_read (i : I) : push (K.read i) (rack x) = x i :=
  le_antisymm (arr_read x i).push_le
    (le_trans (by rw [← push_comp]; simp) (push_mono _ (arr_send x i).push_le))

theorem rack_le_rack (y : I → b.Obj (K.line Unit)) :
    rack x ≤ rack y ↔ ∀ i, x i ≤ y i := by
  rw [rack_le]; simp [← le_pull]

theorem rack_sup (y : I → b.Obj (K.line Unit)) :
    rack (fun i => x i ⊔ y i) = rack x ⊔ rack y :=
  eq_of_forall_ge_iff fun z => by simp [sup_le_iff,rack_le,forall_and]

theorem rack_inf (y : I → b.Obj (K.line Unit)) :
    rack (fun i => x i ⊓ y i) = rack x ⊓ rack y :=
  eq_of_forall_le_iff fun z => by simp [le_inf_iff,le_rack,forall_and]

@[simp] theorem rack_bot : rack (fun _ : I => (⊥ : b.Obj (K.line Unit))) = ⊥ := by
  rw [← le_bot_iff,rack_le]; simp

@[simp] theorem rack_top : rack (fun _ : I => (⊤ : b.Obj (K.line Unit))) = ⊤ := by
  rw [← top_le_iff,le_rack]; simp

@[simp] theorem size_rack : size (rack x) = ∑ i, size (x i) := by
  unfold rack
  classical
  let f := fun i => push (K.send i) (x i)
  suffices ∀ s : Finset I, size (s.sup f) = ∑ i ∈ s, size (x i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h : pull (K.send i) (s.sup f) = ⊥ := by
      have g : s.sup f ≤ pull (K.read i) ⊥ := Finset.sup_le fun j hj => by
        rw [le_pull]; unfold f; rw [push_arr,read_send_ne K (ne_of_mem_of_not_mem hj hi).symm]
        exact arr_zero ..
      apply le_bot_iff.mp
      exact (pull_mono _ g).trans (by rw [← pull_comp,read_send,pull_id])
    rw [Finset.sup_insert,size_sup,ih,Finset.sum_insert hi]
    rw [show f i = push _ _ from rfl, gap_adj,h,gap_bot]

theorem gap_rack (y : I → b.Obj (K.line Unit)) :
    gap (rack x) (rack y) = ∑ i, gap (x i) (y i) := by
  simp [gap_eq,← rack_sup,Finset.sum_sub_distrib]

theorem restrict_rack (L : Band) :
    restrict L (rack x) = rack (fun i => restrict L (x i)) :=
  le_antisymm ((le_rack ..).mpr fun i => (twines_read i).arr L (arr_read x i))
    ((rack_le ..).mpr fun i => (twines_send i).arr L (arr_send x i))

end ValuedLattice

end OAI.AlgebraicGeometry.ZilberPink.Grid
