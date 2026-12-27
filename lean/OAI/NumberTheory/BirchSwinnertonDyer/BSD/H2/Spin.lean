module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Anchor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.Splitter
import OAI.NumberTheory.BirchSwinnertonDyer.Cross

/-!
# Anchor flow and splitter formulas
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
open CAT
open P2.Count (Scale)
open CategoryTheory MonoidalCategory

variable {P : Places} {G : Rig} {σ : Scale} {A C D : Label σ}

namespace Assignment
variable (B : Assignment G σ) {X : Raw G} [X.Geo]

omit [X.Geo] in
@[simp] theorem centered_act (e : A ≅ C) (x : B.point X A) :
    Centered (B.act e x) ↔ Centered x := by simp [act]

theorem centered_ten {x : B.point X A} {y : B.point X C}
    (hx : Centered x) (hy : Centered y) : Centered (B.ten x y) :=
  (hx.ten hy).act _

theorem dist_ten_of_centered {x x' : B.point X A}
    (hx : Centered x) (hx' : Centered x') (y y' : B.point X C) :
    dist (B.ten x y) (B.ten x' y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 := by
  rw [dist_ten, hx.dist_ten hx']

theorem norm_ten_of_centered {x : B.point X A} (hx : Centered x) (y : B.point X C) :
    dist 0 (B.ten x y) ^ 2 = dist 0 x ^ 2 + dist 0 y ^ 2 := by
  simpa using B.dist_ten_of_centered centered_zero hx 0 y


theorem emits_mix {x x' : B.point X A} {y y' : B.point X C} {f : Label.Map A C}
    (h : B.emits x f y) (h' : B.emits x' f y') (s : ℝ) :
    B.emits (mix s x x') f (mix s y y') := by
  rw [emits, ten_mix, act_mix, h, h']

theorem emits_scale [X.Conical] {x : B.point X A} {y : B.point X C} {f : Label.Map A C}
    (h : B.emits x f y) (s : ℝ) : B.emits (scale s x) f (scale s y) := by
  rw [emits, ten_scale, act_scale, h]

omit [X.Geo] in
theorem isClosed_emits (f : Label.Map A C) :
    IsClosed {p : B.point X A × B.point X C | B.emits p.1 f p.2} := by
  unfold emits
  exact isClosed_eq (by fun_prop) (by fun_prop)

theorem emits_R (S : System P G) (v : P) {x : B.point S.gen A} {y : B.point S.gen C}
    {f : Label.Map A C} (h : B.emits x f y) : B.emits (S.R v x) f (S.R v y) := by
  rw [emits, ← R_label_ten, ← R_label_act, h]

end Assignment


namespace PRE
variable (B : PRE P G σ) (j : Option P)

theorem act_hot (e : A ≅ C) (x : B.st j A) (t : ℝ) :
    B.act e ((B.hot j A).flow x t) = (B.hot j C).flow (B.act e x) t :=
  Direction.map_flow _ _ _ (B.continuous_act e) (B.act_mix e) 0 (fun s hs => by
    rw [B.hot_flow _ hs, B.act_zero, B.hot_flow _ hs]
    exact B.act_c j hs e) _ _

theorem ten_hot (x : B.st j A) (y : B.st j C) (t : ℝ) :
    B.ten ((B.hot j A).flow x t) ((B.hot j C).flow y t) =
      (B.hot j (A ⊗ C)).flow (B.ten x y) t :=
  Direction.map₂_flow _ _ _ _ (B.continuous_ten A C) B.ten_mix 0 0 (fun s hs => by
    rw [B.hot_flow _ hs, B.hot_flow _ hs, B.ten_zero_zero, B.hot_flow _ hs]
    exact B.ten_c j hs ..) _ _ _

theorem emits_hot {x : B.st j A} {y : B.st j C} {f : Label.Map A C}
    (h : B.emits x f y) (t : ℝ) :
    B.emits ((B.hot j A).flow x t) f ((B.hot j C).flow y t) := by
  rw [Assignment.emits, B.ten_hot, B.act_hot, h]

theorem centered_hot {x : B.st j A} (hx : Centered x) (t : ℝ) :
    Centered ((B.hot j A).flow x t) :=
  Direction.flow_mem _ isClosed_centered (fun s _ _ h h' => Centered.mix h h' s) 0
    (fun s hs => by rw [B.hot_flow _ hs]; exact B.centered_c j hs A) hx t

end PRE


namespace Anchored

variable (B : Anchored P G σ) (j : Option P)

theorem act_spin (e : A ≅ C) (x : B.st j A) (t : ℝ) :
    B.act e ((B.spin j A).shift t x) = (B.spin j C).shift t (B.act e x) :=
  Splitter.map_shift _ _ _ (B.continuous_act e) (B.act_mix e) 0 (fun s => by
    rw [spin_zero, B.act_zero, spin_zero]
    exact B.act_c j trivial e) _ _

theorem ten_spin (x : B.st j A) (y : B.st j C) (t : ℝ) :
    B.ten ((B.spin j A).shift t x) ((B.spin j C).shift t y) =
      (B.spin j (A ⊗ C)).shift t (B.ten x y) :=
  Splitter.map₂_shift _ _ _ _ (B.continuous_ten A C) B.ten_mix 0 0 (fun s => by
    rw [spin_zero, spin_zero, B.ten_zero_zero, spin_zero]
    exact B.ten_c j trivial ..) _ _ _

@[simp] theorem emits_spin (x : B.st j A) (y : B.st j C) (f : Label.Map A C) (t : ℝ) :
    B.emits ((B.spin j A).shift t x) f ((B.spin j C).shift t y) ↔ B.emits x f y := by
  rw [Assignment.emits, Assignment.emits, B.ten_spin, B.act_spin,
    ← dist_eq_zero, Splitter.dist_shift_shift, dist_eq_zero]

theorem centered_spin {x : B.st j A} (hx : Centered x) (t : ℝ) :
    Centered ((B.spin j A).shift t x) :=
  Splitter.shift_mem _ isClosed_centered (fun s _ _ h h' => Centered.mix h h' s) 0
    (fun _ => by rw [spin_zero]; exact B.centered_c j trivial A) hx t


theorem scale_c {s : ℝ} (hs : 0 ≤ s) (t : ℝ) (A : Label σ) :
    scale s (B.c none t A) = B.c none (s*t) A := by
  simpa using (B.spin none A).scale_shift_zero hs t

theorem plus_c (x : B.st none A) (t : ℝ) :
    plus x (B.c none t A) = (B.spin none A).shift t x := by
  simpa using (B.spin none A).plus_shift_zero x t

@[simp] theorem R_spin (v : P) (x : B.st none A) (t : ℝ) :
    B.R v ((B.spin none A).shift t x) = (B.spin (some v) A).shift t (B.R v x) :=
  Splitter.map_shift_of_short _ _ _ (B.dist_R v) (by simp) 0 (by simp) x t

/-- Longitudinal coordinate, later the (non-normalized) entropy valuation. -/
def coord (x : B.st j A) : ℝ :=
  (B.spin j A).coord 0 x

@[simp] theorem coord_zero (A : Label σ) : B.coord j (0 : B.st j A) = 0 := by simp [coord]

@[simp] theorem coord_R (v : P) (x : B.st none A) :
    B.coord (some v) (B.R v x) = B.coord none x := by
  unfold coord
  simpa using Splitter.coord_map_of_short (B.spin none A) (B.spin (some v) A)
    _ (B.dist_R v) (by simp) 0 (by simp) 0 x

theorem speed_sq (A : Label σ) :
    (B.spin j A).speed ^ 2 = A.rate := by rw [spin_speed, Real.sq_sqrt A.rate_nonneg]


@[simp] theorem coord_spin (x : B.st j A) (t : ℝ) :
    B.coord j ((B.spin j A).shift t x) = B.coord j x + t * A.rate := by
  rw [coord, Splitter.coord_shift, speed_sq]; rfl

@[simp] theorem coord_c (t : ℝ) (A : Label σ) :
    B.coord j (B.c j t A) = t * A.rate := by
  rw [← spin_zero, coord_spin, coord_zero, zero_add]

@[simp] theorem coord_act (x : B.st j A) (e : A ≅ C) :
    B.coord j (B.act e x) = B.coord j x := by
  have h : (B.spin j A).speed = (B.spin j C).speed := by
    rw [← Splitter.dist_shift_one _ 0, ← B.dist_act e, B.act_spin, Splitter.dist_shift_one]
  unfold coord
  simpa using Splitter.coord_map_of_short (B.spin j A) (B.spin j C) (B.act e)
    (fun _ _ => (B.dist_act e ..).le) h 0 (B.act_spin j e 0) 0 x

theorem pair_c (x : B.st j A) (t : ℝ) :
    pair x (B.c j t A) = t * B.coord j x := by
  simpa [coord] using (B.spin j A).pair_shift_zero t x

theorem coord_ten {x : B.st j A} (hx : Centered x) (y : B.st j C) :
    B.coord j (B.ten x y) = B.coord j x + B.coord j y := by
  suffices pair (B.ten x y) (B.c j 1 (A ⊗ C)) =
      pair x (B.c j 1 A) + pair y (B.c j 1 C) by
    simpa only [pair_c, one_mul] using this

  have hc : Centered (B.c j 1 A) := B.centered_c j trivial _
  rw [← B.ten_c j trivial, pair, pair, pair, B.norm_ten_of_centered hx y,
    B.norm_ten_of_centered hc _, B.dist_ten_of_centered hx hc]
  ring

theorem dist_c_sq (x : B.st j A) (t : ℝ) :
    dist x (B.c j t A) ^ 2 = dist 0 x ^ 2 - 2*t*B.coord j x + t^2*A.rate := by
  rw [← spin_zero, Splitter.dist_shift_sq, speed_sq, coord, Splitter.coord_swap,
    dist_comm x 0]
  ring

end Anchored

namespace Bouquet
variable {B : Anchored P G σ} (Q : Bouquet B) {j : Option P}

theorem spin {x : B.st j A} (hx : x ∈ Q.set j A) (t : ℝ) :
    (B.spin j A).shift t x ∈ Q.set j A :=
  Splitter.shift_mem _ (Q.closed ..) (fun s _ _ => Q.mix s) 0
    (fun s => by rw [B.spin_zero]; exact Q.anchor ..) hx t

end Bouquet
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
