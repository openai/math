module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecVectorSearch

/-!
# Local residual tests

Single-vector search for solving equations known analytically to be
well-conditioned, locally. We can even work *in the halo* of a
limited point: a small box can be arranged uniformly on a workload
using advice at the program level.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped FilterAll Ultra.Grow Ultra.LocalTactic
open Ultra

variable {M : Model} {P : Plan} {U W : Work}

namespace CoordSpace

variable {E : Type} [Coords E]

/-- Max-coordinate norm. -/
def height (x : E) : ℝ :=
  letI := Fintype.ofFinite (Option (Coords.Index E))
  ‖coord0 x‖

theorem height_nonneg (x : E) : 0 ≤ height x :=
  letI := Fintype.ofFinite (Option (Coords.Index E))
  norm_nonneg _

theorem le_height (x : E) (i : Option (Coords.Index E)) :
    |coord0 x i| ≤ height x :=
  letI := Fintype.ofFinite (Option (Coords.Index E))
  norm_le_pi_norm (coord0 x) i

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [CoordSpace E]

theorem height_le (x : E) : height x ≤ ‖x‖ :=
  letI := Fintype.ofFinite (Option (Coords.Index E))
  (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i => coord0_le x i

theorem norm_le (x : E) : ‖x‖ ≤ 2 * height x :=
  bound x _ (height_nonneg x) (fun i => le_height x i)

/-- Clip in coordinates. -/
def clamp (r : ℝ) (x : E) : E :=
  assemble (fun i => min |r| (max (-|r|) (Coords.get x i)))

theorem coord0_clamp (r : ℝ) (x : E) (i : Option (Coords.Index E)) :
    coord0 (clamp r x) i = min |r| (max (-|r|) (coord0 x i)) := by
  cases i with
  | some i => exact get_assemble _ i
  | none => simp [coord0]

theorem clamp_bound (r : ℝ) (x : E) : ‖clamp r x‖ ≤ 2 * |r| :=
  bound _ _ (abs_nonneg _) fun i => by
    rw [clamp, get_assemble]
    exact abs_le.mpr ⟨le_min (neg_le_self (abs_nonneg _)) (le_max_left ..), min_le_left ..⟩

theorem clamp_eq {r : ℝ} {x : E} (h : ‖x‖ ≤ r) : clamp r x = x := by
  obtain ⟨i, b⟩ := exists_bound (clamp r x - x)
  obtain ⟨l, t⟩ := abs_le.mp ((coord0_le x i).trans (h.trans (le_abs_self _)))
  rw [coord0_sub, coord0_clamp, max_eq_right l, min_eq_right t, sub_self, abs_zero, mul_zero] at b
  exact sub_eq_zero.mp (norm_le_zero_iff.mp b)

end CoordSpace

variable {E : Hy Type}
    [∀ [UIdx], NormedAddCommGroup E] [∀ [UIdx], NormedSpace ℝ E]
    [∀ [UIdx], Coords E] [∀ [UIdx], CoordSpace E]

open CoordSpace

/-- The size condition used on vector types e.g. for search and ODE.
Automatic on a fixed type. -/
def SmallDim (M : Model) (F : Hy Type) [∀ [UIdx], Coords F] : Prop :=
  Std M.stage (Nat.card (Coords.Index F))

theorem SmallDim.fixed {F : Type} [Coords F] : SmallDim M F :=
  Std.const _

section
variable {F : Hy Type} [∀ [UIdx], Coords F]

theorem SmallDim.option (s : SmallDim M F)
    [∀ [UIdx], Fintype (Option (Coords.Index F))] :
    Std M.stage (Fintype.card (Option (Coords.Index F))) :=
  (s.map (· + 1)).congr (filter_all _ => by
    let := Fintype.ofFinite (Coords.Index F)
    dsimp only
    rw [Nat.card_eq_fintype_card, ← Fintype.card_option]
    congr 1
    exact Subsingleton.elim ..)

theorem Comp.height {x : Vars F} (h : Comp P W x) (s : SmallDim P F) :
    Comp P W (height x) :=
  letI : ∀ [UIdx], Fintype (Option (Coords.Index F)) := Fintype.ofFinite _
  have g : Comp P W (coord0 x) := .pi h.coord
  (g.vecAccess (K := Listing.fixed _) s.option).norm (.std s.option)

end

theorem Comp.clamp {r : Var ℝ} {x : Vars E}
    (h : Comp P W x) (c : Comp P W r) :
    Comp P W (clamp r x) :=
  of_coord fun i =>
    (c.abs.min (c.abs.neg.max (h.coord i))).congr (here_all (coord0_clamp ..).symm)

theorem Comp.from_options {z : Vars (Option (Coords.Index E) → ℝ)}
    (h : Comp P W z) :
    Comp P W (assemble (fun i => z (some i))) := by
  refine of_coord fun i => ?_
  refine (ite (.fixed (i.isSome = true)) (h.app i) zero).congr (here_all ?_)
  change (if i.isSome = true then z i else 0) = coord0 (assemble _) i
  cases i with
  | some j => exact (get_assemble (fun s => z (some s)) j).symm
  | none => rfl

theorem search_one (P : Plan) (s : SmallDim P E)
    (f : Vars (E → ℝ))
    (score : ∀ ⦃U⦄, U ⊒[P] W → ∀ x : Vars E, Comp P U x → Comp P U (f x))
    (x : Vars E) (bound : ∀ [Point], Active W → ‖x‖ ≲[P.poly] 1)
    (test : ∀ [Point], Active W → ∀ y : Family E,
      ‖y - x‖ ≺[P.poly] 1 → f y ≺[P.poly] 1) :
    ∃ y : Vars E, Comp P W y ∧ Neglig P W (f y) := by
  let : ∀ [UIdx], Fintype (Option (Coords.Index E)) := Fintype.ofFinite _
  let L : Family (Listing (Option (Coords.Index E))) := Listing.fixed _
  let read : Family ((Option (Coords.Index E) → ℝ) → E) :=
    fun v => assemble fun i => v (some i)
  suffices ∃ v : Vars (Option (Coords.Index E) → ℝ),
      VecAccess P W L v ∧ Neglig P W (f (read v)) by
    obtain ⟨v, a, b⟩ := this
    exact ⟨_, (a.feasible s.option).from_options, b⟩
  refine search_vec_scalar P
    (here_all (¡(P.lt_base s.option)).le.trans (Nat.le_self_pow (by decide) _))
    (fun v => f (read v))
    (fun _ e _ a => score e _ (a.feasible s.option).from_options) (coord0 x) ?_ ?_
  · intro _ p
    have : Ev (‖coord0 x‖ ≤ ‖x‖) := filter_all _ => height_le x
    ugrow [this, bound p]
  · intro _ p v d
    apply test p (read v)
    have : Ev (‖read v - x‖ ≤ 2 * ‖v - coord0 x‖) :=
      filter_all _ => CoordSpace.bound _ _ (norm_nonneg _) fun i => by
        change |coord0 (read v - x) (some i)| ≤ _
        rw [coord0_sub]
        dsimp only [read, coord0, Option.elim]
        rw [get_assemble]
        exact norm_le_pi_norm (v - coord0 x) _
    ugrow [this, d]

variable {F : Hy Type}
    [∀ [UIdx], NormedAddCommGroup F] [∀ [UIdx], NormedSpace ℝ F]
    [∀ [UIdx], Coords F] [∀ [UIdx], CoordSpace F]

theorem negligible_height {x : Family E} {b : Budget} :
    height x ≺[b] 1 ↔ ‖x‖ ≺[b] 1 := by
  have h : Ev (0 ≤ height x ∧ height x ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * height x) :=
    filter_all _ => ⟨height_nonneg x, height_le x, CoordSpace.norm_le x⟩
  constructor <;> intro s <;> ugrow [h, s]

/-- Residual criterion for computing a point. We try vectors `y`,
clip by `c`, and evaluate a residual `f`. The hypothesis is that
negligible residual detects the target up to negligible error; the
clip need only preserve points negligibly close to the target, also
up to negligible error. -/
theorem Comp.of_clipped_residual (P : Plan)
    (s : SmallDim P E) (sf : SmallDim P F)
    {x : Vars E} (bound : ∀ [Point], Active W → ‖x‖ ≲[P.poly] 1)
    (c : Vars (E → E)) (f : Vars (E → F))
    (clip : ∀ ⦃U⦄, U ⊒[P] W → ∀ y : Vars E, Comp P U y → Comp P U (c y))
    (score : ∀ ⦃U⦄, U ⊒[P] W → ∀ y : Vars E, Comp P U y → Comp P U (f (c y)))
    (near : ∀ [Point], Active W → ∀ y : Family E,
      ‖y - x‖ ≺[P.poly] 1 → ‖c y - x‖ ≺[P.poly] 1)
    (test : ∀ [Point], Active W → ∀ y : Family E, ‖y‖ ≲[P.poly] 1 →
      (‖c y - x‖ ≺[P.poly] 1 ↔ ‖f (c y)‖ ≺[P.poly] 1)) :
    Comp P W x := by
  obtain ⟨y, h, b⟩ := search_one P s (fun y => CoordSpace.height (f (c y)))
    (fun _ e y g => (score e y g).height sf) x bound (by
      intro _ p y d
      have t : Ev (‖y‖ ≤ ‖y - x‖ + ‖x‖) := filter_all _ => norm_le_norm_sub_add ..
      exact negligible_height.mpr ((test p y (by ugrow [t, d, bound p])).mp (near p y d)))
  refine (clip .rfl y h).close (fun p => ?_)
  simpa only [norm_sub_rev] using (test p y (h.bound_norm p)).mpr
    (negligible_height.mp (b.strict p))

private theorem floor_std {k : ℕ} {x : Hy ℝ} (h : x ≲[Budget.level k] 1) :
    Std k ⌊x⌋ := by
  obtain ⟨r, s, b⟩ := (Budget.bound_one _).mp h
  refine (s.map (fun r => Set.Icc ⌊-r⌋ ⌊r⌋)).of_mem_finite
    (.of_forall (Set.finite_Icc ..)) ?_
  exact filter_all _ =>
    ⟨Int.floor_mono (abs_le.mp ¡b).1, Int.floor_mono (abs_le.mp ¡b).2⟩

private theorem digit_error (x d : ℝ) (p : 0 < d) :
    |(⌊d * x⌋ : ℤ) / d - x| ≤ d⁻¹ := by
  have a := Int.floor_le (d * x)
  have b := Int.lt_floor_add_one (d * x)
  rw [div_sub' p.ne', abs_div, abs_of_pos p, inv_eq_one_div]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) p.le

/-- We can get a computable approximation (through any earlier level)
of fixed, even nonstandard, limited data. -/
theorem approximate_center (P : Plan) (W : Work) {k : ℕ} (early : k < P.stage)
    {x : Family E} (bound : ‖x‖ ≲[Budget.level P.stage] 1) :
    ∃ y : Family E, Comp P W y ∧ ‖y - x‖ ≺[Budget.level k] 1 := by
  let d : Hy ℝ := giant P.stage
  have sd := std_giant (Nat.zero_le k |>.trans_lt early)
  have h : Huge k d := huge_natCast_iff.mpr (not_std_giant early)
  have md : d ≲[Budget.level P.stage] 1 := (sd.map Nat.cast).level_bound
  let a : Family (Option (Coords.Index E) → ℝ) := fun i => ⌊d * coord0 x i⌋ / d
  have c : Comp P W a := by
    refine .pi (fun i => (Comp.int_std (floor_std ?_)).div (.nat_std sd)
      (fun _ => by ugrow [h.one_lt]))
    have : Ev (|coord0 x i| ≤ ‖x‖) := filter_all _ => coord0_le ..
    ugrow [this, bound, md]
  let y : Family E := assemble (fun i => a (some i))
  refine ⟨y, c.from_options, ?_⟩
  have : Ev (‖y - x‖ ≤ 2 * d⁻¹) :=
    filter_all _ => CoordSpace.bound _ _ (inv_nonneg.mpr (¡h.pos).le) fun i => by
      change |coord0 (y - x) (some i)| ≤ _
      rw [coord0_sub]
      dsimp only [y, coord0, Option.elim]
      rw [get_assemble]
      exact digit_error _ _ ¡h.pos
  ugrow [this, h.pos, h.one_strict, Budget.level_le_subpow k d]

/-- A workload-wide infinitesimal majorant with computable
inverse-natural value. -/
theorem halo_majorant (P : Plan) {k : ℕ} (early : k < P.stage)
    {x : Var ℝ} (h : ∀ [Point], Active W → x ≺[Budget.level k] 1) :
    ∃ r : Hy ℝ, Ev (0 < r) ∧ Std P.stage r ∧ Comp P W r ∧
      r ≺[Budget.level k] 1 ∧ Here W (|x| ≤ r) := by
  let Q : Plan := ⟨P.toModel, k, early⟩
  obtain ⟨n, s, e, b⟩ := Q.overspill (success := fun n => Here W (|x| * (n : ℝ) ≤ 1))
    (by
      intro n sn
      have md : ↑n ≲[Budget.level k] 1 := (sn.map Nat.cast).level_bound
      exact .of fun p => by ugrow [h p, md])
    (by show_local)
  have hn : Huge k n := huge_natCast_iff.mpr e
  refine ⟨(n : ℝ)⁻¹, filter_all _ => inv_pos.mpr ¡hn.pos, s.map (fun n => (n : ℝ)⁻¹),
    (Comp.nat_std (P := P) s).inv (fun _ => by ugrow [hn.one_lt]), ?_, ?_⟩
  · ugrow [hn.pos, hn.one_strict, Budget.level_le_subpow k n]
  · exact here_all ((le_div_iff₀ ¡hn.pos).mpr ¿b).trans (one_div _).le

/-- Halo residual, with a computable halo center (possibly
row-dependent). -/
theorem Comp.of_halo_residual_var (P : Plan) {k : ℕ} (early : k < P.stage)
    (s : SmallDim P E) (sf : SmallDim P F)
    (f : Vars (E → F)) {x z : Vars E} (cz : Comp P W z)
    (near : ∀ [Point], Active W → ‖x - z‖ ≺[Budget.level k] 1)
    (score : ∀ ⦃U⦄, U ⊒[P] W → ∀ y : Vars E, Comp P U y →
      (∀ [Point], Active U → ‖y - z‖ ≺[Budget.level k] 1) → Comp P U (f y))
    (test : ∀ [Point], Active W → ∀ y : Family E, ‖y - z‖ ≺[Budget.level k] 1 →
      (‖y - x‖ ≺[P.poly] 1 ↔ ‖f y‖ ≺[P.poly] 1)) :
    Comp P W x := by
  obtain ⟨r, pos, std, cr, hr, b⟩ := halo_majorant P early (x := ‖x - z‖) near
  let c : Vars (E → E) := fun y => CoordSpace.clamp (r + r) (y - z) + z
  have small [Point] (y : Family E) : ‖c y - z‖ ≺[Budget.level k] 1 := by
    have : Ev (‖c y - z‖ ≤ 2 * |r + r|) :=
      filter_all _ => by
        dsimp only [c]
        rw [add_sub_cancel_right]
        exact clamp_bound ..
    ugrow [this, hr]
  have cc {U} (e : U ⊒[P] W) {y : Vars E} (h : Comp P U y) :
      Comp P U (c y) :=
    ((h.sub (cz.mono e)).clamp ((cr.add cr).mono e)).add (cz.mono e)
  refine of_clipped_residual P s sf ?_ c f (fun _ e _ => cc e)
    (fun _ e y h => score e _ (cc e h) (fun _ => small y)) ?_
    (fun p y _ => test p _ (small y))
  · intro _ p
    have : Ev (‖x‖ ≤ ‖x - z‖ + ‖z‖) := filter_all _ => norm_le_norm_sub_add ..
    ugrow [this, near p, cz.bound_norm p, (Budget.level_mono early.le).trans P.stage_le_poly]
  · intro _ p y d
    have t : Ev (‖y - x‖ ≤ r) := by
      ugrow [d, pos, P.stage_le_poly, (std.map (·⁻¹)).level_bound]
    have : Ev (‖c y - x‖ = ‖y - x‖) :=
      filter_all _ => by
        have l : ‖y - z‖ ≤ r + r :=
          (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
            (add_le_add ¡t ((le_abs_self _).trans ¡(b.ev p)))
        dsimp only [c]
        rw [clamp_eq l, sub_add_cancel]
    ugrow [this, d]

omit [∀ [UIdx], CoordSpace E] [∀ [UIdx], Coords E] [∀ [UIdx], NormedSpace ℝ E] in
private theorem halo_trans {k : ℕ} {x y z : Family E}
    (a : ‖x - y‖ ≺[Budget.level k] 1) (b : ‖y - z‖ ≺[Budget.level k] 1) :
    ‖x - z‖ ≺[Budget.level k] 1 := by
  have : Ev (‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖) :=
    filter_all _ => norm_sub_le_norm_sub_add_norm_sub ..
  ugrow [this, a, b]

/-- Halo residual, with a fixed, limited center. -/
theorem Comp.of_halo_residual (P : Plan) {k : ℕ} (early : k < P.stage)
    (s : SmallDim P E) (sf : SmallDim P F)
    (f : Vars (E → F)) {x : Vars E} {z : Family E}
    (bound : ‖z‖ ≲[Budget.level k] 1)
    (near : ∀ [Point], Active W → ‖x - z‖ ≺[Budget.level k] 1)
    (score : ∀ ⦃U⦄, U ⊒[P] W → ∀ y : Vars E, Comp P U y →
      (∀ [Point], Active U → ‖y - z‖ ≺[Budget.level k] 1) → Comp P U (f y))
    (test : ∀ [Point], Active W → ∀ y : Family E, ‖y - z‖ ≺[Budget.level k] 1 →
      (‖y - x‖ ≺[P.poly] 1 ↔ ‖f y‖ ≺[P.poly] 1)) :
    Comp P W x := by
  obtain ⟨w, c, h⟩ := approximate_center P W early (bound.mono (Budget.level_mono early.le))
  exact of_halo_residual_var P early s sf f c
    (fun p => halo_trans (near p) (by simpa only [norm_sub_rev] using h))
    (fun _ e y g d => score e y g (fun p => halo_trans (d p) h))
    (fun p y d => test p y (halo_trans d h))

/-! ### Convenience versions on fixed types -/

variable {X Y : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [Coords X] [CoordSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Coords Y] [CoordSpace Y]

theorem Comp.of_local_residual (P : Plan) {k : ℕ} (early : k < P.stage)
    (f : Var (X → Y)) {x : Var X} {z : Hy X} (center : Std k z)
    (near : ∀ [Point], Active W → ‖x - z‖ ≺[Budget.level k] 1)
    (score : ∀ ⦃U⦄, U ⊒[P] W → ∀ y : Var X, Comp P U y →
      (∀ [Point], Active U → ‖y - z‖ ≺[Budget.level k] 1) → Comp P U (f y))
    (test : ∀ [Point], Active W → ∀ y : Hy X, ‖y - z‖ ≺[Budget.level k] 1 →
      (‖y - x‖ ≺[P.poly] 1 ↔ ‖f y‖ ≺[P.poly] 1)) :
    Comp P W x :=
  of_halo_residual P early .fixed .fixed f (center.map (‖·‖)).level_bound near score test

theorem Comp.of_residual (P : Plan) {x : Var X}
    (bound : ∀ [Point], Active W → ‖x‖ ≲[P.poly] 1)
    (D : Var (Set X)) (c : Var (X → X)) (f : Var (X → Y))
    (valid : Here W (∀ y, c y ∈ D))
    (clip : ∀ ⦃U⦄, U ⊒[P] W → ∀ y : Var X, Comp P U y → Comp P U (c y))
    (score : ∀ ⦃U⦄, U ⊒[P] W → ∀ y : Var X, Comp P U y → Here U (y ∈ D) → Comp P U (f y))
    (near : ∀ [Point], Active W → ∀ y : Hy X, ‖y - x‖ ≺[P.poly] 1 → ‖c y - x‖ ≺[P.poly] 1)
    (test : ∀ [Point], Active W → ∀ y : Hy X, Ev (y ∈ D) →
      (‖y - x‖ ≺[P.poly] 1 ↔ ‖f y‖ ≺[P.poly] 1)) :
    Comp P W x :=
  of_clipped_residual P .fixed .fixed bound c f clip
    (fun _ e y g => score e _ (clip e y g) (here_all (¿(valid.mono e)) y))
    near (fun p y _ => test p _ (filter_all _ => (¡(valid.ev p)) y))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas
