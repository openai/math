module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Roots
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Stages

/-!
# Regular locus for sheet kernels

Points are integral pairs on an integral monic equation with derivative
norm ≥ .9. Use distance weighting the dependent-coordinate distance by .9;
then on each small disk this is the free-coordinate distance.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal

open Filter Topology

open Polynomial Study

structure Panel (p : ℕ) [Fact p.Prime] where
  F : Polynomial (Polynomial (Cp p))
  monic : F.Monic
  bound : PolyBound₂ F 1
  alg (i j) : (F.coeff i).coeff j ∈ algField p

namespace Panel

variable {p : ℕ} [Fact p.Prime]
local notation "K" => Cp p

@[ext] structure Pt (P : Panel p) where
  z : K
  u : K
  norm_z : ‖z‖ ≤ 1
  norm_u : ‖u‖ ≤ 1
  eqn : (baseEval P.F z).eval u = 0
  deriv : 9/10 ≤ ‖(derivative (baseEval P.F z)).eval u‖

variable {P : Panel p} {x y : Pt P}

instance : Dist (Pt P) where
  dist x y := max (dist x.z y.z) (9/10 * dist x.u y.u)

lemma dist_def (x y : Pt P) :
    dist x y = max (dist x.z y.z) (9/10 * dist x.u y.u) := rfl

lemma dist_z (x y : Pt P) : dist x.z y.z ≤ dist x y := le_max_left ..

lemma dist_u (x y : Pt P) : 9/10 * dist x.u y.u ≤ dist x y := le_max_right ..

instance : IsUltrametricDist (Pt P) where
  dist_triangle_max x y z := max_le
    ((dist_triangle_max x.z y.z z.z).trans (max_le_max (dist_z ..) (dist_z ..)))
    (by
      rcases le_max_iff.mp (dist_triangle_max x.u y.u z.u) with h | h
      · exact le_max_of_le_left ((mul_le_mul_of_nonneg_left h (by norm_num)).trans (dist_u ..))
      · exact le_max_of_le_right ((mul_le_mul_of_nonneg_left h (by norm_num)).trans (dist_u ..)))

instance : MetricSpace (Pt P) where
  dist_self _ := by simp [dist_def]
  dist_comm x y := by rw [dist_def, dist_def, dist_comm x.z, dist_comm x.u]
  dist_triangle x y z := (IsUltrametricDist.dist_triangle_max x y z).trans
    (max_le (le_add_of_nonneg_right (dist_nonneg.trans (dist_z ..)))
      (le_add_of_nonneg_left (dist_nonneg.trans (dist_z ..))))
  eq_of_dist_eq_zero {x y} h := Pt.ext
    (dist_le_zero.mp ((dist_z x y).trans_eq h))
    (dist_le_zero.mp (by linarith [dist_u x y]))

def Over (E : Subfield K) (x : Pt P) : Prop := x.z ∈ E ∧ x.u ∈ E

abbrev Good (x : Pt P) : Prop := Over (algField p) x

lemma good_z (h : x.z ∈ algField p) : Good x :=
  ⟨h,alg_of_root (coeff_baseEval_mem P.alg h) (P.monic.map _).ne_zero x.eqn⟩

lemma stages_over (h : Good x) : ∀ᶠ E in stages p, Over E x :=
  (stages_mem h.1).and (stages_mem h.2)

lemma start (x : Pt P) {a : K} (ha : dist a x.z ≤ 3/4) :
    HenselData (baseEval P.F a) x.u (9/10) (5/6) :=
  P.bound.start P.monic x.norm_z x.eqn x.deriv (by norm_num) (by norm_num)
    (ha.trans (by norm_num))

def move (x : Pt P) (a : K) (ha : dist a x.z ≤ 3/4) : Pt P where
  z := a
  u := hensel (baseEval P.F a) x.u
  norm_z := Ultra.via (ha.trans (by norm_num)) x.norm_z
  norm_u := (start x ha).norm_le_of_dist (start x ha).close
  eqn := (start x ha).equation
  deriv := ((start x ha).norm_deriv (start x ha).close).symm ▸ (start x ha).deriv

lemma dist_move (x : Pt P) (a : K) (ha : dist a x.z ≤ 3/4) :
    dist (move x a ha) x = dist a x.z := by
  refine max_eq_left ?_
  have h := P.bound.start P.monic x.norm_z x.eqn x.deriv
    (show 0 ≤ dist a x.z / (9/10) by positivity)
    (by linarith) (x' := a) (by linarith)
  exact (le_div_iff₀' (by norm_num)).mp h.close

lemma eq_move (h : dist y x ≤ 3/4) :
    y = move x y.z ((dist_z ..).trans h) :=
  Pt.ext rfl ((start x ((dist_z ..).trans h)).unique (by linarith [dist_u y x]) y.eqn)

lemma dist_small (h : dist y x ≤ 3/4) : dist y x = dist y.z x.z :=
  calc
    _ = dist (move x y.z ((dist_z ..).trans h)) x := congrArg (dist · x) (eq_move h)
    _ = _ := dist_move ..

lemma dense_good : Dense {x : Pt P | Good x} := by
  intro x
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨a,ha,h⟩ := exists_alg x.z (lt_min hε (by norm_num : (0:ℝ) < 3/4))
  rw [dist_comm, lt_min_iff] at h
  refine ⟨move x a h.2.le, good_z ha, ?_⟩
  rw [dist_comm,dist_move]
  exact h.1

structure BaseField (P : Panel p) (E : Subfield K) : Prop where
  closed : IsClosed (E : Set K)
  eqn (i j) : (P.F.coeff i).coeff j ∈ E

lemma baseField (P : Panel p) : ∀ᶠ E in stages p, BaseField P E := by
  filter_upwards [stages_closed,stages_poly₂ P.alg] with E h₁ h₂
  exact ⟨h₁,h₂⟩

lemma over_move {E : Subfield K} (hE : BaseField P E) (hx : Over E x) {a : K} (ha : a ∈ E)
    (hd : dist a x.z ≤ 3/4) : Over E (move x a hd) :=
  ⟨ha, (start x hd).mem hE.closed (coeff_baseEval_mem hE.eqn ha) hx.2⟩

variable {Ω : Type*}

def Reg (A : Arena K Ω) (x : Ω → Pt P) : Prop :=
  A.Reg (fun t => (x t).z) ∧ A.Reg (fun t => (x t).u)

lemma reg_const (A : Arena K Ω) (x : Pt P) : Reg A (fun _ => x) :=
  ⟨A.const _, A.const _⟩

lemma Reg.move {A : Arena K Ω} {x : Ω → Pt P} (hx : Reg A x)
    {a : Ω → K} (ha : A.Reg a) (hd : ∀ t, dist (a t) (x t).z ≤ 3/4) :
    Reg A (fun t => Panel.move (x t) (a t) (hd t)) :=
  ⟨ha,A.reg_hensel_baseEval ha hx.2 (fun t => start (x t) (hd t))⟩

end Panel

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal
