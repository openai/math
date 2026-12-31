module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Day
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Matches

/-!
# Normalize auxiliary cutoffs via raising
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1.Duo

open Scale Studio

variable {K : Type} [Group K] [TopologicalSpace K]
  [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {E : Point}

variable (T : Zoom E) (D : Day K E)

/-- Cutoff normalization is valid: the second cutoff can be changed freely. -/
structure Steady : Prop where
  id (x a α) : D.staff.raise x a α a α = Warp.CoOp.id _ _
  comp (x) {a α b β c γ} (l : a ≤ b) (m : b ≤ c) :
    (D.staff.raise x b β c γ).putR (D.staff.raise x a α b β) =
      D.staff.raise x a α c γ

abbrev row (x : ℕ) (c γ : ℝ) (i : ℕ) :=
  (D.staff.patch x c γ).F (height D.p i)

abbrev Sec (x : ℕ) (c γ : ℝ) (J : Set (Paint K)) (d : Paint K) :=
  Case T (row D x c γ) J d 0

abbrev climber (x : ℕ) (a α c γ : ℝ) (J) :=
  (D.staff.raise x a α c γ).cut (Set.empty_subset J)

def climb (x : ℕ) (a α c γ : ℝ) (J) (d) :
    Sec T D x a α J d →ₗ[T.target.R] Sec T D x c γ J d :=
  run T (fun _ => (climber D x a α c γ J).op _) (add_zero d).le 0

def ride (x z : ℕ) (B : Seam K) (c γ a α : ℝ) (r : Paint K)
    {d e} (pay : d + r ≤ e) :
    Sec T D z a α {seam x z B} d →ₗ[T.target.R]
      Sec T D x c γ {seam x z B} e :=
  run T (fun _ => (D.staff.move x z B c γ a α r).op _) pay 0

/-- Agreement of fees and cutoffs before and after normalization. -/
def Crossing (x z : ℕ) (B : Seam K) (c γ a α : ℝ) (r s : Paint K) : Prop :=
  ∀ m, (((climber D x c γ c 0 _).op m).putL
    ((D.staff.move x z B c γ a α r).op m)).Matches
      (((D.staff.move x z B c 0 a 0 s).op m).putR ((climber D z a α a 0 _).op m))

variable {x z : ℕ} {a α b β c γ : ℝ} {J J' : Set (Paint K)} {d e : Paint K}
  {B : Seam K} {r s : Paint K}

lemma climb_grow (le : d ≤ e) (v) :
    climb T D x a α c γ J e (grow T _ J le 0 v) =
      grow T _ J le 0 (climb T D x a α c γ J d v) := by
  unfold climb
  rw [run_pre,run_post]

open Fabric

lemma climb_inlay (sub : J ⊆ J') (v) :
    climb T D x a α c γ J' d (inlay T _ sub d 0 v) =
      inlay T _ sub d 0 (climb T D x a α c γ J d v) := by
  unfold climb
  rw [inlay_run]
  simp only [climber, Warp.CoOp.cut_op, Op.cut_cut]

set_option backward.isDefEq.respectTransparency.types false in
lemma move_ride (pay : d + r ≤ e) :
    D.move T x z B c a r (fun _ h => h) pay 0 =
      ride T D x z B c 0 a 0 r pay := by
  simp only [Day.move, Day.ferry, ride, Warp.CoOp.cut_op, Op.cut, Op.restrict_refl]

variable {D T}

lemma Crossing.map (h : Crossing D x z B c γ a α r s)
    (pr : d + r ≤ e) (ps : d + s ≤ e) (v) :
    climb T D x c γ c 0 _ _ (ride T D x z B c γ a α r pr v) =
      D.move T x z B c a s (fun _ h => h) ps 0 (climb T D z a α a 0 _ _ v) := by
  rw [move_ride]
  apply twiceH_sq
  intro i
  have g := (h (height D.p i)).map pr ps
  rw [Op.putL_map,Op.putR_map] at g
  exact g

namespace Steady

variable (st : Steady D)
include st

lemma climb_comp (l : a ≤ b) (m : b ≤ c) (v) :
    climb T D x b β c γ J d (climb T D x a α b β J d v) =
      climb T D x a α c γ J d v := by
  apply twiceH_tri
  intro i
  unfold climber
  rw [← st.comp x (β := β) l m]
  simp only [Warp.CoOp.cut_op,Warp.CoOp.putR_op,Op.cut_putR,Op.putR_map]
  rfl

lemma climb_self (v) :
    climb T D x a α a α J d v = v := by
  unfold climb climber
  rw [st.id]
  simp only [Warp.CoOp.cut_op,Warp.CoOp.id_op,Op.cut,Op.restrict_id]
  exact pass_self T (fun i => (row D x a α i).to_up J le_rfl) v

variable (T) in
def center (x c γ J d) :
    Sec T D x c γ J d ≃ₗ[T.target.R] D.room T x c J d 0 where
  __ := climb T D x c γ c 0 J d
  invFun := climb T D x c 0 c γ J d
  left_inv v := (st.climb_comp le_rfl le_rfl v).trans (st.climb_self v)
  right_inv v := (st.climb_comp le_rfl le_rfl v).trans (st.climb_self v)

lemma climb_square (le : a ≤ c) (v) :
    climb T D x c γ c 0 J d (climb T D x a α c γ J d v) =
      D.raise T x a c J d 0 (climb T D x a α a 0 J d v) := by
  change _ = climb T D x a 0 c 0 J d _
  rw [st.climb_comp le le_rfl, st.climb_comp le_rfl le]

end Steady

lemma Crossing.after (h : Crossing D x z B c γ a α r s)
    (pr : d + r ≤ e) {f : Paint K} (le : e ≤ f) (ps : d + s ≤ f) (v) :
    grow T _ _ le 0 (climb T D x c γ c 0 _ _ (ride T D x z B c γ a α r pr v)) =
      D.move T x z B c a s (fun _ h => h) ps 0 (climb T D z a α a 0 _ _ v) := by
  rw [← climb_grow, ride, run_post]
  exact h.map (pr.trans le) ps _

end OAI.NumberTheory.Langlands.BlochKato.TP.D1.Duo
