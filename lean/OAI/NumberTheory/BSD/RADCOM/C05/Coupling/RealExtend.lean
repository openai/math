module
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Padded
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Iteration
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Round
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Ultra
import OAI.NumberTheory.BSD.RADCOM.HMat.DetBasic

/-! Extending the two-kind system to real widths by ℚ-linear rounding. -/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05

open Filter Sheet
open scoped Topology

variable {C : Sheet} [C.Length] [C.Tensor] [C.Linear KB]
variable {T : Tower} {k : Kinds} {pool : Set ℕ} {s : Finset ℕ}

namespace Round

abbrev D (k : Kinds) (s) := k.dom s true

def applyW (r : Round) (W : Padded T C) (i : ℕ) : Padded T C where
  wall s := {
    X A := W.X s (r.mat i A)
    d p A := W.d s (r.step i p) (r.mat i A) }
  mul s t A B := W.mul s t (r.mat i A) (r.mat i B)
  mark s H A x := W.mark s H (r.mat i A) x

variable (r : Round) {W : Padded T C}

omit [C.Length] [C.Tensor] [C.Linear KB] in
theorem agree (W : Padded T C) (i) :
    (r.applyW W i).toTensorWalls.Agree pool WallDom.rat W.toTensorWalls where
  wall _ := by
    constructor
    · intro A a; dsimp only [applyW]; rw [r.mat_rat i a.2]
    · intro A p a hp; dsimp only [applyW]; rw [r.mat_rat i a.2, r.step_rat i hp]
  mul _ _ _ a b := by dsimp only [applyW]; rw [r.mat_rat i a.2, r.mat_rat i b.2]


theorem plus_step {p : Wall ℤ} (hp : (D k s).Step p) (i) (A) :
    r.mat i (A+p.wt) = r.mat i A + (r.step i p).wt := by
  rw [r.add, r.step_wt i hp]

theorem plus_grade {H} (h : k.Allows s H) (i) (A) :
    r.mat i (A+H) = r.mat i A + H := by
  rw [r.add, r.mat_rat i h.entries]

variable (h : W.IsTwo k pool false) {U : Ultrafilter ℕ} (u : (U : Filter ℕ) ≤ atTop)
include h u

theorem laws (hs : ↑s ⊆ pool) :
    WallRep.ELaws U (fun i ↦ (r.applyW W i).wall s) (D k s) := by
  constructor
  all_goals dsimp only [applyW]
  · intro A p a hp
    apply Eventually.filter_mono u
    filter_upwards [r.eventually_step hp] with i p'
    rw [r.plus_step hp]
    exact (h.laws hs).on (r.valid i a) p'
  · intro A p a hp z
    apply Eventually.filter_mono u
    filter_upwards [r.eventually_step hp] with i p'
    exact (h.laws hs).zero (r.valid i a) p' (r.step_zero i z)
  · intro A p q a hp hq same
    apply Eventually.filter_mono u
    filter_upwards [r.eventually_step hp, r.eventually_step hq] with i p' q'
    rw [r.plus_step hp, r.step_add]
    exact (h.laws hs).add (r.valid i a) p' q' same
  · intro A p q a hp hq
    apply Eventually.filter_mono u
    filter_upwards [r.eventually_step hp, r.eventually_step hq] with i p' q'
    rw [r.plus_step hp, r.plus_step hq]
    exact (h.laws hs).comm (r.valid i a) p' q'


theorem action :
    TensorWalls.ERightAction U (fun i ↦ (r.applyW W i).toTensorWalls)
      pool (D k) (D k) (fun i ↦ (r.applyW W i).toTensorWalls) := by
  constructor
  all_goals dsimp only [TensorWalls.X, TensorWalls.d, applyW]
  · intro s t A B hs ht st a b
    filter_upwards with i
    rw [r.add]
    exact h.action.on hs ht st (r.valid i a) (r.valid i b)
  · intro s t A B hs ht st a b
    filter_upwards with i using h.action.iso hs ht st (r.valid i a) (r.valid i b)
  · intro s A hs a
    filter_upwards with i
    rw [r.zero]
    exact h.action.mul_unit hs (r.valid i a)
  · intro s t v A B H hs ht hv st sv tv a b c
    filter_upwards with i
    rw [r.add, r.add]
    exact h.action.assoc hs ht hv st sv tv (r.valid i a) (r.valid i b) (r.valid i c)
  · intro s t A B p hs ht st a b hp
    apply Eventually.filter_mono u
    filter_upwards [r.eventually_step hp] with i p'
    rw [r.plus_step hp, r.add]
    exact h.action.d_left hs ht st (r.valid i a) (r.valid i b) p'
  · intro s t A B p hs ht st a b hp
    apply Eventually.filter_mono u
    filter_upwards [r.eventually_step hp] with i p'
    rw [r.plus_step hp, r.add]
    exact h.action.d_right hs ht st (r.valid i a) (r.valid i b) p'


theorem markLaws (hs : ↑s ⊆ pool) :
    WallRep.EMarkLaws U (fun i ↦ (r.applyW W i).wall s) (D k s)
      (k.Allows s) (fun i ↦ (r.applyW W i).mark s) where
  on a b x := Eventually.of_forall fun i ↦ by
    dsimp only [applyW]; rw [r.plus_grade b]
    exact (h.markLaws hs).on (r.valid i a) b x
  one a := Eventually.of_forall fun i ↦ (h.markLaws hs).one (r.valid i a)
  add a b x y := Eventually.of_forall fun i ↦ (h.markLaws hs).add (r.valid i a) b x y
  mul a b c x y := Eventually.of_forall fun i ↦ by
    dsimp only [applyW]; rw [r.plus_grade b]
    exact (h.markLaws hs).mul (r.valid i a) b c x y
  comm a b x hp := by
    apply Eventually.filter_mono u
    filter_upwards [r.eventually_step hp] with i p'
    dsimp only [applyW]
    rw [r.plus_grade b, r.plus_step hp]
    exact (h.markLaws hs).comm (r.valid i a) b x p'

theorem standard :
    Padded.EStandard U (r.applyW W) pool (D k) k.Allows where
  action := r.action h u
  compat := by
    intro s t A B H x hs ht st a b c hx
    filter_upwards with i
    dsimp only [TensorWalls.X, applyW]
    rw [r.plus_grade c, r.add]
    exact h.compat hs ht st (r.valid i a) (r.valid i b) c hx
  laws hs := r.laws h u hs
  linear hs := fun _ a x ↦ Eventually.of_forall fun i ↦ h.linear hs (r.valid i a) x
  markLaws hs := r.markLaws h u hs
  cover hs := by
    intro A p q a hp hq alt
    apply Eventually.filter_mono u
    filter_upwards [r.eventually_step hp, r.eventually_step hq] with i p' q'
    simp only [applyW, r.plus_step hp, r.plus_step hq]
    exact h.cover hs (r.valid i a) p' q' alt
  markCover hs := by
    intro A H x y a b s p
    filter_upwards with i
    simp only [applyW, r.plus_grade b]
    exact h.markCover hs (r.valid i a) b s p
  sym := {
    unit := Eventually.of_forall fun i ↦ by
      dsimp only [TensorWalls.X, applyW]; rw [r.zero]; exact h.coherent.unit
    comm hs ht st a b := Eventually.of_forall fun i ↦
      h.coherent.comm hs ht st (r.valid i a) (r.valid i b)
  }

variable [UPTheory] [C.Ab] [C.Rectangle] [C.ProductLength]

theorem two :
    (Padded.ultra U (r.applyW W)).IsTwo k pool true := by
  have t {s : Finset ℕ} {A} (hs : ↑s ⊆ pool) (a : (D k s).Valid A) :
      Tendsto (fun i ↦ ((r.applyW W i).X s A).rk) U (𝓝 (A.restr s).detP) := by
    have l := (HMat.continuous_detP.tendsto _).comp (r.tendsto a.entries s)
    exact (l.mono_left u).congr fun i ↦ (h.rk hs (r.valid i a)).symm
  have fits : Padded.Bounded U (r.applyW W) pool (D k) :=
    fun _ _ hs a ↦ .of_tendsto (t hs a)
  have g := r.standard h u
  exact ⟨g.coverLaws (.two ..) fits, g.coherent (.two ..) fits,
    fun hs a ↦ WallRep.ultra_rk (t hs a)⟩

end Round

public theorem realExtend [UPTheory] [C.Ab] [C.Rectangle] [C.ProductLength]
    {W : Padded T C} (h : W.IsTwo k pool false) (U : Ultrafilter ℕ) [FreeUl U] :
    ∃ V : Padded T (UPow U C),
      V.IsTwo k pool true ∧
      V.toTensorWalls.Agree pool WallDom.rat (W.toTensorWalls.map (UP.diag U C)) := by
  obtain ⟨r⟩ := Round.exists_round
  refine ⟨_, r.two h (FreeUl.le_atTop U), ?_⟩
  have g := r.agree (pool:=pool) W
  exact {
    wall hs := {
      X a := UP.ob_congr (Eventually.of_forall fun i ↦ ((g i).wall hs).X a)
      d a p := UP.arr_congr (Eventually.of_forall fun i ↦ ((g i).wall hs).d a p)
    }
    mul hs ht st a b := UP.arr_congr (Eventually.of_forall fun i ↦ (g i).mul hs ht st a b)
  }

end OAI.NumberTheory.BSD.RADCOM.C05
