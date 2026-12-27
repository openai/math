module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo.BoardMat.Ops
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.RHom
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.BasicShifts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blocks

/-!
# Simulating matrix families

Purely a generic action of moderate matrix families with lattice bounds. In
particular we don't assume the actor supports an action of sequences with
wild denominators, nor any rank comparison.

We need several simulators working together (one lab per packet); this
interface is called a Festival.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo

open P2 P2.H _root_.CategoryTheory CategoryTheory Filter BoardMat

universe u

variable {A : Arith.{u}} [Shifts A] {K : Level}

namespace Tariff

variable (A)

/-- Depth for a nonnegative tariff. -/
def depth (b : Tariff K) : Depth A := A.depth b.pin

@[simp] theorem depth_zero : (0 : Tariff K).depth A = 0 := by simp [depth]

theorem depth_cost {b : Tariff K} (hb : 0 ≤ b) :
    (b.depth A).cost = b.total :=
  (A.depth_cost (pin_nonneg hb) b.isPin).trans b.pin_width

theorem depth_add {b c : Tariff K} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    depth A (b+c) = b.depth A + c.depth A := by
  rw [depth,pin_add]
  exact A.depth_add (pin_nonneg hb) b.isPin (pin_nonneg hc) c.isPin


theorem depth_mono {b c : Tariff K} (hb : 0 ≤ b) (h : b ≤ c) :
    b.depth A ≤ c.depth A := calc
  _ ≤ b.depth A + depth A (c-b) := le_add_of_nonneg_right (Depth.nonneg _)
  _ = _ := by rw [← depth_add A hb (sub_nonneg.mpr h), add_sub_cancel]

theorem depth_single (w : Place K) {t : ℝ} (ht : 0 ≤ t) :
    depth A (Finsupp.single w t) = A.shiftAt K w t := by
  rw [depth, pin_single, A.depth_place _ _ ht]

theorem depth_over (K : Level) (w : Place ℚ) {t : ℝ} (ht : 0 ≤ t) :
    depth A (over K w t) = A.shiftBase w t := by
  rw [depth, pin_over, A.depth_base _ ht]

theorem depth_infinity (K : Level) {t : ℝ} (ht : 0 ≤ t) :
    depth A (infinity K t) = A.shiftArch t := depth_over _ _ _ ht

theorem depth_coprm {b c : Tariff K} (hb : 0 ≤ b) (hc : 0 ≤ c) (h : b ⊓ c = 0) :
    (b.depth A).Coprm (c.depth A) := by
  rw [Depth.Coprm, depth, depth, ← A.depth_inf (pin_nonneg hb) b.isPin
    (pin_nonneg hc) c.isPin, ← pin_inf, h, pin_zero, A.depth_zero]
  rfl

theorem depth_coprm_local {b : Tariff K} (hb : 0 ≤ b) {w : Place K} (h : b w = 0) (t : ℝ) :
    (b.depth A).Coprm (A.shiftAt K w t) := by
  classical
  rcases le_total t 0 with ht|ht
  · rw [Shift.of_nonpos _ ht]; exact Depth.coprm_zero _
  rw [← depth_single _ _ ht]
  refine depth_coprm _ hb (Finsupp.single_nonneg.mpr ht) ?_
  ext w'
  by_cases hw : w = w'
  · subst w'; simp [h, ht]
  · simpa [hw] using hb w'

end Tariff

attribute [-simp] End.one_def End.mul_def

/-- A growth-compatible rational matrix action. -/
structure Simulator (K : Level) (X : Axis) (M : A.C) where
  eval : BoardMat X K → RHom M M
  eval_one : eval 1 = 1
  eval_zero : eval 0 = 0
  eval_add {B C : BoardMat X K} :
    Moderate B → Moderate C → eval (B+C) = eval B + eval C
  eval_mul {B C : BoardMat X K} :
    Moderate B → Moderate C → eval (B*C) = eval B * eval C
  eval_congr {B C : BoardMat X K} :
    Moderate B → (∀ᶠ n in atTop, B n = C n) → eval B = eval C
  carries {b c : Tariff K} {B : BoardMat X K} :
    0 ≤ b → 0 ≤ c → Bound B (b-c) →
      Carries (b.depth A) (c.depth A) (eval B).gen

attribute [simp] Simulator.eval_one Simulator.eval_zero

/-- Simulations on common space, identifying the probe axis. Different
simulations commute if at least one acts away from probe. -/
structure Festival (A : Arith.{u}) [Shifts A] (K : Level) {J : Type} (xs : J → Axis) where
  M : A.C
  [neutral : Neutral M]
  mass_one : mass M = 1
  pilot : Simulator K probe M
  sim : ∀ j, Simulator K (xs j).lab M
  align (j : J) {B : BoardMat probe K} (h : Moderate B) :
    (sim j).eval (B.sideL (xs j)) = pilot.eval B
  cross {j k : J} (h : j ≠ k)
    {B : BoardMat (xs j).lab K} {C : BoardMat (xs k) K}
    (hb : Moderate B) (hc : Moderate C) :
    Commute ((sim j).eval B) ((sim k).eval C.onProbe)

attribute [instance] Festival.neutral

namespace Simulator

variable {X Y : Axis} {M : A.C} (s : Simulator K X M)
variable {B C : BoardMat X K} {ι : Type*}

def restrict (e : Expansion Y X K) : Simulator K Y M where
  eval D := s.eval (e.lift D)
  eval_one := by simp
  eval_zero := by simp
  eval_add h k := by rw [map_add,s.eval_add (e.moderate h) (e.moderate k)]
  eval_mul h k := by rw [map_mul,s.eval_mul (e.moderate h) (e.moderate k)]
  eval_congr h k := s.eval_congr (e.moderate h) (e.congr k)
  carries h k t := s.carries h k (e.bound t)

theorem eval_neg (h : Moderate B) : s.eval (-B) = -s.eval B := by
  rw [eq_neg_iff_add_eq_zero, ← s.eval_add h.neg h, neg_add_cancel, eval_zero]

theorem eval_sub (h : Moderate B) (k : Moderate C) :
    s.eval (B-C) = s.eval B - s.eval C := by
  rw [sub_eq_add_neg, sub_eq_add_neg, s.eval_add h k.neg, s.eval_neg k]

theorem eval_sum {t : Finset ι} {f : ι → BoardMat X K}
    (h : ∀ i ∈ t, Moderate (f i)) :
    s.eval (∑ i ∈ t, f i) = ∑ i ∈ t, s.eval (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
      rw [Finset.forall_mem_insert] at h
      rw [Finset.sum_insert hi, Finset.sum_insert hi,
        s.eval_add h.1 (.sum h.2), ih h.2]

theorem commute (h : Moderate B) (k : Moderate C) (e : Commute B C) :
    Commute (s.eval B) (s.eval C) := by
  rw [commute_iff_eq, ← s.eval_mul h k, ← s.eval_mul k h, e.eq]

theorem carries_to_zero {b : Tariff K} (hb : 0 ≤ b) (h : Bound B b) :
    Carries (b.depth A) 0 (s.eval B).gen := by
  rw [← Tariff.depth_zero A (K := K)]
  exact s.carries hb le_rfl (by simpa)

/-! ### Integral evaluation for bound zero -/

open Classical in
def solid (B : BoardMat X K) : End M :=
  if h : ∃ f, RHom.mapEnd M f = s.eval B then h.choose else 0

theorem map_solid (h : Bound B 0) : RHom.mapEnd M (s.solid B) = s.eval B := by
  have hc := s.carries_to_zero le_rfl h
  rw [Tariff.depth_zero, Carries.both_zero_iff] at hc
  obtain ⟨f,hf⟩ := hc
  have he : ∃ f, RHom.mapEnd M f = s.eval B := ⟨End.coeEnd f, RHom.ext hf⟩
  rw [solid, _root_.dite_eq_left he]; exact he.choose_spec

variable [Bundle M]

omit [Shifts A] in
theorem solid_ext {f g : End M}
    (h : RHom.mapEnd M f = RHom.mapEnd M g) : f = g :=
  End.coeHom_injective (RHom.map_injective h)

@[simp] theorem solid_zero : s.solid 0 = 0 :=
  solid_ext (by rw [s.map_solid .zero, eval_zero, map_zero])

@[simp] theorem solid_one : s.solid 1 = 1 :=
  solid_ext (by rw [s.map_solid .one, eval_one, map_one])

theorem solid_mul {D : BoardMat X K}
    (h : Bound B 0) (k : Bound C 0) (l : Bound D 0) (e : B*C=D) :
    s.solid B * s.solid C = s.solid D :=
  solid_ext (by rw [map_mul, s.map_solid h, s.map_solid k, s.map_solid l,
    ← s.eval_mul h.moderate k.moderate, e])

theorem solid_sum {t : Finset ι} {f : ι → BoardMat X K}
    (h : ∀ i ∈ t, Bound (f i) 0) (k : Bound B 0) (e : ∑ i ∈ t, f i = B) :
    ∑ i ∈ t, s.solid (f i) = s.solid B := by
  apply solid_ext
  rw [map_sum, s.map_solid k, ← e]
  rw [s.eval_sum (fun i hi => (h i hi).moderate)]
  exact Finset.sum_congr rfl fun i hi => s.map_solid (h i hi)

variable [Fintype ι] (a : ∀ n, X.idx n → ι)

/-- Blocks from coordinate groups. -/
def blocks : Blocks ι (End M) where
  p i := s.solid (project K (fun n j => a n j = i))
  pp i := s.solid_mul (bound_project _) (bound_project _) (bound_project _) (by
    rw [project_mul_project]; simp)
  ortho {i j} h := by
    rw [← s.solid_zero]
    refine s.solid_mul (bound_project _) (bound_project _) .zero ?_
    rw [project_mul_project]
    have he : (fun n k => a n k = i ∧ a n k = j) = (fun _ _ => False) := by
      funext n k
      exact eq_false (fun u => h (u.1.symm.trans u.2))
    rw [he,project_false]
  sum := by
    rw [← s.solid_one]
    refine s.solid_sum (fun _ _ => bound_project _) .one ?_
    rw [sum_project]; simp

theorem blocks_sel (t : Set ι) :
    (s.blocks a).sel t = s.solid (project K (fun n j => a n j ∈ t)) := by
  classical
  unfold Blocks.sel
  refine s.solid_sum (fun _ _ => bound_project _) (bound_project _) ?_
  rw [sum_project]; simp

theorem map_blocks (i : ι) : RHom.mapEnd M ((s.blocks a).p i) =
    s.eval (project K (fun n j => a n j = i)) := s.map_solid (bound_project _)

theorem map_blocks_sel (t : Set ι) : RHom.mapEnd M ((s.blocks a).sel t) =
    s.eval (project K (fun n j => a n j ∈ t)) := by
  rw [blocks_sel]; exact s.map_solid (bound_project _)

end Simulator

namespace Festival

variable {J : Type} {xs : J → Axis} (f : Festival A K xs) (j : J)

theorem commune {B : BoardMat probe K} {C : BoardMat (xs j) K}
    (h : Moderate B) (k : Moderate C) :
    Commute (f.pilot.eval B) ((f.sim j).eval C.onProbe) := by
  rw [← f.align j h]
  exact (f.sim j).commute (h.sideL _) k.onProbe (commute_side ..)

theorem align_solid {B : BoardMat probe K} (h : Bound B 0) :
    (f.sim j).solid (B.sideL _) = f.pilot.solid B := by
  apply Simulator.solid_ext
  rw [(f.sim j).map_solid (h.sideL _), f.pilot.map_solid h, f.align j h.moderate]

end Festival

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo
