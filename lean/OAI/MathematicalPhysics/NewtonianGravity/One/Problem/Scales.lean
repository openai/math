module

public import OAI.MathematicalPhysics.NewtonianGravity.One.World
public import OAI.MathematicalPhysics.NewtonianGravity.One.Order
import OAI.MathematicalPhysics.NewtonianGravity.Three.KnobTac

/-!
# Relations between query scales

* $h,n$ (indices; ratio fixed per design), dominated by ...
* $u=L^η$ (layout costs), dominated by ...
* $a=L^A$ (processor-scale data costs), dominated by ...
* $L$ itself. $V,w,t$ are comparable up to powers of $L$, $w$ is tiny at scale $a$.

These scales (including widths etc.) are comparable between adjacent
queries, with ratios bounded up to design-dependent constants.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Problem
open Filter
open Three (Knobs hierarchy)

variable (P : Problem)

/-! ## Separation of scales -/

private theorem sep {a b : P.Query → ℝ} (ha : Tendsto a P.queries atTop)
    (h : ∀ n : ℕ, ∀ᶠ q in P.queries, a q ^ n ≤ b q) :
    Separated P.queries a b := by
  refine separated_iff.mpr fun n => ?_
  filter_upwards [ha.eventually (eventually_ge_atTop 2), h n] with q h2 hq
  have e : scaleBar (a q) = a q := by
    rw [scaleBar, abs_of_pos (zero_lt_two.trans_le h2), max_eq_left h2]
  rw [e]
  exact hq.trans ((le_abs_self _).trans (abs_le_scaleBar _))

theorem sep_n_ep (e : P.Outer → ℝ) (he : ∀ᶠ o in P.outer, 0 < e o) :
    Separated P.queries (fun q => q.n) (fun q => q.L ^ e q.o) := by
  refine P.sep (tendsto_natCast_atTop_atTop.comp P.tendsto_n) fun j => ?_
  refine P.at_n (F := fun o n => (n : ℝ) ^ j ≤ ((2 : ℝ) ^ n) ^ (e o)) ?_
  filter_upwards [he] with o ho
  filter_upwards [(tendsto_pow_const_div_const_pow_of_one_lt j
    (Real.one_lt_rpow one_lt_two ho)).eventually (ge_mem_nhds zero_lt_one)] with n hn
  rw [← Real.rpow_natCast_mul zero_lt_two.le, mul_comm, Real.rpow_mul_natCast zero_lt_two.le]
  exact (div_le_one (pow_pos (Real.rpow_pos_of_pos zero_lt_two _) _)).mp hn

theorem sep_n_u : Separated P.queries (fun q => q.n) Query.u :=
  P.sep_n_ep (fun o => o.k.η) (Eventually.of_forall fun _ => Knobs.lo_pos ..)

theorem subscale_h_n : Subscale P.queries (fun q => q.h) (fun q => q.n) :=
  Moderate.self.of_bound (Eventually.of_forall fun q => by
    rw [Real.norm_natCast, Real.norm_natCast]
    exact Nat.cast_le.mpr q.h_le_n)

theorem subscale_n_h : Subscale P.queries (fun q => q.n) (fun q => q.h) := by
  refine moderate_iff.mpr ⟨2, ?_⟩
  filter_upwards [P.above_h (fun o => (P.l o.k : ℝ))] with q h
  change ‖(↑(P.l q.k * q.h) : ℝ)‖ ≤ _
  rw [sq, Real.norm_natCast, Nat.cast_mul]
  have le := (le_abs_self (q.h : ℝ)).trans (abs_le_scaleBar _)
  exact mul_le_mul (h.le.trans le) le (Nat.cast_nonneg _) (scaleBar_pos _).le

theorem sep_h_u : Separated P.queries (fun q => q.h) Query.u :=
  Tiny.scale P.sep_n_u P.subscale_h_n

private theorem pow_comp {e f : Knobs → ℝ} (j : ℕ)
    (h : ∀ᶠ k in hierarchy, e k * j ≤ f k) :
    ∀ᶠ q in P.queries, (q.L ^ e q.k) ^ j ≤ q.L ^ f q.k := by
  filter_upwards [P.query_k.eventually h] with q h
  rw [← Real.rpow_mul_natCast q.L_pos.le]
  exact Real.rpow_le_rpow_of_exponent_le q.one_le_L h

theorem sep_u_a : Separated P.queries Query.u Query.a :=
  P.sep P.tendsto_u fun j => P.pow_comp (e := Knobs.η) (f := Knobs.A) j (by knobs)

theorem sep_a_Lpw {x : ℝ} (hx : 0 < x) :
    Separated P.queries Query.a (fun q => q.L ^ x) :=
  P.sep P.tendsto_a fun j => P.pow_comp (e := Knobs.A) (f := fun _ => x) j (by knobs)

theorem sep_a_L : Separated P.queries Query.a Query.L := by
  simpa only [Real.rpow_one] using P.sep_a_Lpw zero_lt_one

theorem tiny_neg {x : ℝ} (hx : 0 < x) :
    Tiny P.queries Query.a (fun q => q.L ^ (-x)) := by
  refine Tiny.congr (P.sep_a_Lpw hx) ?_
  filter_upwards [((tendsto_rpow_atTop hx).comp P.tendsto_L).eventually
    (eventually_ge_atTop 2)] with q h
  change 2 ≤ q.L ^ x at h
  rw [Real.rpow_neg q.L_pos.le, scaleBar, abs_of_pos (Real.rpow_pos_of_pos q.L_pos _), max_eq_left h]

theorem tiny_w : Tiny P.queries Query.a Query.w := P.tiny_neg P.margin.pos

theorem tiny_t : Tiny P.queries Query.a Query.t :=
  P.tiny_w.of_le (Eventually.of_forall fun q => by
    rw [Real.norm_of_nonneg q.t_pos.le]
    exact q.t_le.trans (pow_le_of_le_one q.w_pos.le q.w_le_one (by decide)))

/-! ## Polynomial bounds in L -/

theorem unit_of_bounds {f : P.Query → ℝ} {x y : ℝ}
    (lo : ∀ᶠ q in P.queries, q.L ^ x ≤ f q)
    (hi : ∀ᶠ q in P.queries, f q ≤ q.L ^ y) :
    ModUnit P.queries Query.L f := by
  obtain ⟨n, hn⟩ := exists_nat_gt y
  obtain ⟨m, hm⟩ := exists_nat_gt (-x)
  have hb (q : P.Query) (j : ℕ) : q.L ^ (j : ℝ) ≤ scaleBar q.L ^ j :=
    (Real.rpow_natCast _ _).le.trans
      (pow_le_pow_left₀ q.L_pos.le ((le_abs_self _).trans (abs_le_scaleBar _)) _)
  constructor
  · refine moderate_iff.mpr ⟨n, ?_⟩
    filter_upwards [lo, hi] with q hlo hhi
    rw [Real.norm_of_nonneg ((Real.rpow_nonneg q.L_pos.le _).trans hlo)]
    exact hhi.trans ((Real.rpow_le_rpow_of_exponent_le q.one_le_L hn.le).trans (hb q n))
  · refine modLe_lower_iff.mpr ⟨m, ?_⟩
    filter_upwards [lo] with q hlo
    refine le_trans ?_ (hlo.trans (le_abs_self _))
    rw [← inv_inv (q.L ^ x), ← Real.rpow_neg q.L_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos q.L_pos _)
      ((Real.rpow_le_rpow_of_exponent_le q.one_le_L hm.le).trans (hb q m))

theorem unit_rpow (x : ℝ) : ModUnit P.queries Query.L (fun q => q.L ^ x) :=
  P.unit_of_bounds (x := x) (y := x) (Eventually.of_forall fun _ => le_rfl)
    (Eventually.of_forall fun _ => le_rfl)

theorem w_unit : ModUnit P.queries Query.L Query.w := P.unit_rpow _

theorem t_unit : ModUnit P.queries Query.L Query.t :=
  P.unit_of_bounds (y := 0) (Eventually.of_forall Query.L_rpow_le_t)
    (Eventually.of_forall fun q => q.t_le_one.trans (Real.rpow_zero _).ge)

theorem V_unit : ModUnit P.queries Query.L Query.V :=
  P.unit_of_bounds (y := 1) (Eventually.of_forall Query.L_rpow_le_V)
    (Eventually.of_forall fun q => q.V_le_L.trans (Real.rpow_one _).ge)

/-! ## Regular ratios -/

variable {P}

/-- A positive scale with a per-design finite table giving the adjacent ratio. -/
structure Regular (f : P.Query → ℝ) : Prop where
  pos (q) : 0 < f q
  table : ∃ r : Knobs → Side × Fin (P.r + 1) → ℝ, ∀ q,
    f q.next / f q = r q.k ((edge q.i).side, q.song.entry (edge q.i))

namespace Regular
variable {f g : P.Query → ℝ}

theorem mul (h : Regular f) (k : Regular g) : Regular (fun q => f q * g q) where
  pos _ := mul_pos (h.pos _) (k.pos _)
  table := by
    obtain ⟨r, hr⟩ := h.table
    obtain ⟨s, hs⟩ := k.table
    refine ⟨fun j i => r j i * s j i, fun q => ?_⟩
    rw [mul_div_mul_comm, hr, hs]

theorem div (h : Regular f) (k : Regular g) : Regular (fun q => f q / g q) where
  pos _ := div_pos (h.pos _) (k.pos _)
  table := by
    obtain ⟨r, hr⟩ := h.table
    obtain ⟨s, hs⟩ := k.table
    refine ⟨fun j i => r j i / s j i, fun q => ?_⟩
    rw [div_div_div_comm, hr, hs]

theorem rpow (h : Regular f) (e : Knobs → ℝ) : Regular (fun q => f q ^ e q.k) where
  pos _ := Real.rpow_pos_of_pos (h.pos _) _
  table := by
    obtain ⟨r, hr⟩ := h.table
    refine ⟨fun j i => r j i ^ e j, fun q => ?_⟩
    beta_reduce
    rw [← hr, Real.div_rpow (h.pos _).le (h.pos _).le]
    rfl

theorem pow (h : Regular f) (n : ℕ) : Regular (fun q => f q ^ n) := by
  simpa only [Real.rpow_natCast] using h.rpow (fun _ => n)

private theorem next_c (h : Regular f) :
    ModBoth P.queries (fun q => (q.x.c : ℝ)) f (fun q => f q.next) := by
  obtain ⟨r, hr⟩ := h.table
  have b (o : P.Outer) :=
    (Set.finite_range (fun i => max (r o.k i) (r o.k i)⁻¹)).bddAbove
  let c (o : P.Outer) := Classical.choose (b o)
  have ratio : ∀ᶠ q in P.queries, max (f q.next / f q) (f q.next / f q)⁻¹ ≤
      scaleBar q.x.c := by
    filter_upwards [P.above_c c] with q hc
    rw [hr]
    refine le_trans ?_ (hc.le.trans ((le_abs_self _).trans (abs_le_scaleBar _)))
    exact Classical.choose_spec (b q.o) (Set.mem_range_self _)
  constructor
  · refine ⟨1, ratio.mono fun q hq => ?_⟩
    rw [Real.norm_of_nonneg (h.pos _).le, Real.norm_of_nonneg (h.pos _).le, pow_one]
    rw [inv_div] at hq
    exact (div_le_iff₀ (h.pos _)).mp (max_le_iff.mp hq).2
  · refine ⟨1, ratio.mono fun q hq => ?_⟩
    rw [Real.norm_of_nonneg (h.pos _).le, Real.norm_of_nonneg (h.pos _).le, pow_one]
    exact (div_le_iff₀ (h.pos _)).mp (max_le_iff.mp hq).1

theorem shift_c (h : Regular f) (j : ℤ) :
    ModBoth P.queries (fun q => (q.x.c : ℝ)) f (fun q => f (q.shift j)) := by
  have step (k : ℤ) :
      ModBoth P.queries (fun q => (q.x.c : ℝ)) (fun q => f (q.shift k))
        (fun q => f (q.shift (k + 1))) := by
    simp only [← Query.shift_shift]
    exact h.next_c.comp_tendsto (P.tendsto_shift k)
  induction j using Int.induction_on with
  | zero => simpa only [Query.shift_zero] using
      (ModBoth.of_eventuallyEq (f := f) (EventuallyEq.refl _ _))
  | succ i ih => exact ih.trans (step _)
  | pred i ih =>
    have g := step (-(i : ℤ) - 1)
    rw [sub_add_cancel] at g
    exact ih.trans g.symm

theorem shift (h : Regular f) (j : ℤ) :
    ModBoth P.queries (fun q => (q.h : ℝ)) f (fun q => f (q.shift j)) :=
  (h.shift_c j).scale (Moderate.self.of_bound
    (Eventually.of_forall fun q => by
      rw [Real.norm_natCast, Real.norm_natCast]
      exact Nat.cast_le.mpr q.c_le_h))

theorem next (h : Regular f) :
    ModBoth P.queries (fun q => (q.h : ℝ)) f (fun q => f q.next) := h.shift 1

theorem prev (h : Regular f) :
    ModBoth P.queries (fun q => (q.h : ℝ)) f (fun q => f q.prev) := h.shift (-1)

end Regular

variable (P)

/-- Finite gain table. -/
def stepGain (k : Knobs) (i : Side × Fin (P.r + 1)) : ℝ × ℝ :=
  match i.1 with
  | .future => (P.theme k).gain i.2
  | .past => ((P.theme k).gain i.2)⁻¹

theorem Query.step_eq {P : Problem} (q : P.Query) (e : Edge) :
    q.song.step e = P.stepGain q.k (e.side, q.song.entry e) := by
  rcases e with ⟨_ | _, _⟩ <;> rfl

theorem L_regular : Regular (P := P) Query.L where
  pos := Query.L_pos
  table := by
    refine ⟨fun k i => (P.stepGain k i).1 * (P.stepGain k i).2 ^ 2, fun q => ?_⟩
    apply (div_eq_iff q.L_pos.ne').mpr
    have h := q.song.L_step (edge q.i)
    rw [q.step_eq, src_edge, dst_edge] at h
    exact h

theorem V_regular : Regular (P := P) Query.V where
  pos := Query.V_pos
  table := by
    refine ⟨fun k i => (P.stepGain k i).2, fun q => ?_⟩
    apply (div_eq_iff q.V_pos.ne').mpr
    have h := q.song.V_step (edge q.i)
    rw [q.step_eq, src_edge, dst_edge] at h
    exact h

theorem a_regular : Regular (P := P) Query.a := P.L_regular.rpow Knobs.A

theorem u_regular : Regular (P := P) Query.u := P.L_regular.rpow Knobs.η

theorem w_regular : Regular (P := P) Query.w := P.L_regular.rpow (fun _ => -P.W)

theorem factor_regular : Regular (P := P) Query.factor :=
  ((P.L_regular.pow _).div (P.L_regular.pow _)).div (P.V_regular.pow _)

theorem t_regular : Regular (P := P) Query.t :=
  ((P.L_regular.pow P.D.d).div (P.factor_regular.mul
    (P.L_regular.mul (P.w_regular.pow _)))).rpow
      (fun _ => ((↑(2 * spinDim P.D.d + 2) : ℝ)⁻¹))

/-! ## Polynomial equivalence of query and predictor scales -/

namespace Here

open NC

variable {P} {α : Type} {S : Late P.Outer α} {q : α → P.Query}

private theorem subscale_two_pow {l : Filter α} {u v : α → ℕ}
    (h : ∀ᶠ a in l, u a ≤ 2 * v a) :
    Subscale l (fun a => (2 : ℝ) ^ u a) (fun a => (2 : ℝ) ^ v a) := by
  refine moderate_iff.mpr ⟨2, ?_⟩
  filter_upwards [h] with a ha
  rw [Real.norm_of_nonneg (pow_nonneg (by norm_num) _)]
  refine (pow_le_pow_right₀ one_le_two ha).trans ?_
  rw [mul_comm, pow_mul]
  exact pow_le_pow_left₀ (by positivity) ((le_abs_self _).trans (abs_le_scaleBar _)) _

theorem subscale_L (h : Here S q) : Subscale S.l (fun a => (q a).L) S.L :=
  subscale_two_pow (h.size.mono fun _ => And.left)

theorem subscale_L' (h : Here S q) : Subscale S.l S.L (fun a => (q a).L) :=
  subscale_two_pow (h.size.mono fun _ => And.right)

end Here

end OAI.MathematicalPhysics.NewtonianGravity.One.Problem
