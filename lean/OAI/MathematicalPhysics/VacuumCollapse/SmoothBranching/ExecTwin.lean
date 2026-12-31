module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ExecUniform

/-!
# Coherence

FEAS in Full mode admits a simple description. A variable is `Settled`
if (apart from a finite number of rows) it is exactly determined by
a finite prefix of the input words. This is exactly `Runs` for word-
valued variables. And `Comp` means moderate with a settled approximant
(error negligible).

We deduce the twin test for comparing two problems. We also give a
rescaling argument for the solver (`magnify`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped FilterAll Ultra.Grow

section
namespace Feas
open Ultra

variable {M : Model} {P : Plan} {U W : Work}

open Exec Filter

variable {α β : Hy Type}

/-- Version of a variable with explicit row number. -/
abbrev readRow {α : Hy Type} (x : Vars α) : Family (ℕ → α) := fun i => @x _ ⟨i⟩

abbrev aliveRow (W : Work) : Hy (ℕ → Prop) := readRow W.active

/-- Word inputs (naturals reduced at the word width). -/
abbrev clippedInputs (M : Model) (W : Work) : Var (ℕ → ℕ) := fun i => W.inputs i % M.cap

/-- Tails with matching input prefixes. -/
def matched (M : Model) (W : Work) : Hy (ℕ → ℕ → ℕ → Prop) :=
  fun n i j =>
    aliveRow W i ∧ aliveRow W j ∧ n ≤ i ∧ n ≤ j ∧
    ∀ a < n, readRow (clippedInputs M W) i a = readRow (clippedInputs M W) j a

/-- Determined on a tail by finite input prefix. -/
def Settled (M : Model) (W : Work) {α : Hy Type} (x : Vars α) : Prop :=
  Ev (∀ᶠ n in atTop, ∀ i j, matched M W n i j → readRow x i = readRow x j)

theorem here_rows {p : Var Prop} :
    Here W p ↔ Ev (∀ i, aliveRow W i → readRow p i) :=
  ⟨fun h => filter_all _ => fun i hi => by
     let : Query inferInstance := ⟨i⟩
     exact (¡h) hi,
   fun h => filter_all _ => fun hi => (¡h) row hi⟩

namespace Settled
variable {x : Vars α} {y : Vars β}

theorem fixed (x : Family α) : Settled M W x :=
  .of_forall (Eventually.of_forall fun _ _ _ _ => rfl)

theorem follows (h : Settled M W x)
    (e : Ev (∀ i j, aliveRow W i → aliveRow W j → readRow x i = readRow x j → readRow y i = readRow y j)) :
    Settled M W y := by
  filter_upwards [h, e] with _ h e
  exact h.mono fun _ t i j m => e i j m.1 m.2.1 (t i j m)

theorem map (h : Settled M W x) (f : Family (α → β)) :
    Settled M W (f x) :=
  h.follows (.of_forall (fun _ _ _ _ => congrArg f))

theorem congr {z : Vars α} (h : Settled M W x) (e : Here W (x = z)) :
    Settled M W z :=
  h.follows (filter_all _ => by
    have H : ∀ i, aliveRow W i → readRow x i = readRow z i := (¡(here_rows.mp e))
    exact fun i j hi hj ij => (H i hi).symm.trans (ij.trans (H j hj)))

theorem prod (h : Settled M W x) (g : Settled M W y) :
    Settled M W (x, y) :=
  filter_all _ => ((¡h).and ¡g).mono fun _ t i j m =>
    Prod.ext (t.1 i j m) (t.2 i j m)

end Settled

private theorem finite_prefix (p : Program) (w : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ x y : ℕ → ℕ,
      (∀ a < n, x a % 2 ^ w = y a % 2 ^ w) →
      p.run w x = p.run w y := by
  induction p with
  | var i =>
    filter_upwards [eventually_gt_atTop i] with n h x y e
    rw [Program.run_var, Program.run_var, e i h]
  | zero =>
    exact Eventually.of_forall fun _ x y _ => by rw [Program.run_zero, Program.run_zero]
  | succ p ih =>
    filter_upwards [ih] with n h x y e
    rw [Program.run_succ, Program.run_succ, h x y e]
  | mux p q t s h₁ h₂ h₃ h₄ =>
    filter_upwards [h₁, h₂, h₃, h₄] with n a b c d x y e
    rw [Program.run_mux, Program.run_mux, a x y e, b x y e, c x y e, d x y e]
  | drop k p ih =>
    obtain ⟨m, h⟩ := ih.exists
    filter_upwards [eventually_ge_atTop (k + m)] with n hn x y e
    rw [Program.run_drop, Program.run_drop]
    exact h _ _ fun a ha => e (k + a) (by omega)
  | scan p q h g =>
    filter_upwards [h, g] with n a b x y e
    rw [Program.run_scan, Program.run_scan, a x y e]
    congr 1
    funext i t
    exact b _ _ fun
      | 0, _ => rfl
      | 1, _ => rfl
      | k + 2, h => e k (by omega)

namespace Model.Full

theorem index_rows (full : M.Full) :
    Ev (∀ i j, readRow M.index i = readRow M.index j) := by
  obtain ⟨x, e⟩ := full.2
  filter_upwards [e] with _ h i j
  exact (@h ⟨i⟩).trans (@h ⟨j⟩).symm

theorem width (full : M.Full) :
    ∃ w : Hy ℕ, Across (M.width = w) :=
  let ⟨x, e⟩ := full.2
  ⟨(2 ^ x) ^ 8, filter_all _ => congrArg (fun i => (2 ^ i) ^ 8) ¡e⟩

theorem allows (full : M.Full) {α : Type} (x : Hy α) : Allows M x :=
  fun h => by simp [full.1] at h

end Model.Full

variable {z : Var ℕ}

theorem Runs.settled (full : M.Full) (h : Runs M W z) :
    Settled M W z := by
  obtain ⟨w, e⟩ := full.width
  obtain ⟨_, p, _, k, r⟩ := h
  have run : Here W (k ≤ row → p.run w W.inputs = z) :=
    here_all (by dsimp only at *; rw [← show M.width = w from ¡e]; exact (¿r))
  have inp : Here W (∀ a, W.inputs a % 2 ^ w = clippedInputs M W a) :=
    here_all (by dsimp only at *; rw [← show M.width = w from ¡e]; intro; rfl)
  filter_upwards [here_rows.mp run, here_rows.mp inp] with _ R I
  filter_upwards [eventually_ge_atTop k, finite_prefix p w] with n kn fp i j m
  obtain ⟨u, v, a, b, c⟩ := m
  exact (R i u (kn.trans a)).symm.trans ((fp _ _ (fun k hk =>
    (I i u k).trans ((c k hk).trans (I j v k).symm))).trans (R j v (kn.trans b)))

private theorem table_rows (w n : ℕ) (x : ℕ → ℕ → ℕ) (z : ℕ → ℕ) (p : ℕ → Prop)
    (bd : ∀ i, p i → z i < 2 ^ w)
    (sep : ∀ i j, p i → p j →
      (∀ a < n, x i a % 2 ^ w = x j a % 2 ^ w) → z i = z j) :
    ∃ s : Program, ∀ i, p i → s.run w (x i) = z i := by
  let key (i : ℕ) : Tuple w n := fun a => Fin.ofNat _ (x i a)
  let choose (k : Tuple w n) := Classical.epsilon (fun i => p i ∧ key i = k)
  obtain ⟨s, h⟩ := Program.table w n fun k => Fin.ofNat _ (z (choose k))
  refine ⟨s, fun i hi => ?_⟩
  let j := choose (key i)
  have e : p j ∧ key j = key i := Classical.epsilon_spec (show ∃ j, p j ∧ key j = key i from ⟨i, hi, rfl⟩)
  rw [h]
  change z j % _ = _
  rw [Nat.mod_eq_of_lt (bd j e.1)]
  exact sep j i e.1 hi fun a ha => congrArg Fin.val (congrFun e.2 ⟨a, ha⟩)

theorem Settled.runs (full : M.Full) (h : Settled M W z) (bd : Here W (z < M.cap)) :
    Runs M W z := by
  obtain ⟨w, e⟩ := full.width
  have : Ev (∃ n, ∃ s : Program, ∀ [Query inferInstance], W.active → n ≤ row →
      s.run M.width W.inputs = z) := by
    filter_upwards [e, h, bd] with _ eq H B
    obtain ⟨n, k⟩ := H.exists
    have I (i a : ℕ) : readRow (clippedInputs M W) i a = readRow W.inputs i a % 2 ^ w := by
      rw [← @eq ⟨i⟩]
      rfl
    obtain ⟨s, r⟩ := table_rows w n (readRow W.inputs) (readRow z) (fun i => aliveRow W i ∧ n ≤ i)
      (fun i hi => by
        rw [← @eq ⟨i⟩]
        exact @B ⟨i⟩ hi.1)
      (fun i j hi hj e => k i j ⟨hi.1, hj.1, hi.2, hj.2, fun a ha =>
        (I i a).trans ((e a ha).trans (I j a).symm)⟩)
    refine ⟨n, s, fun h₁ h₂ => ?_⟩
    rw [eq]
    exact r row ⟨h₁, h₂⟩
  obtain ⟨n, r⟩ := ev_exists.mp this
  obtain ⟨s, ok⟩ := ev_exists.mp r
  exact ⟨bd, s, full.allows s, n, ok⟩

theorem ExactRat.settled {x : Var ℝ} (full : M.Full) (h : ExactRat M W x) :
    Settled M W x :=
  let ⟨_, _, _, a, b, c, _, e⟩ := h
  (((a.run.settled full).prod ((b.run.settled full).prod (c.run.settled full))).map
    (fun t => ((t.1 : ℝ) - t.2.1) / t.2.2)).congr (here_all (¿e).symm)

variable {E : Hy Type}
    [∀ [UIdx], NormedAddCommGroup E] [∀ [UIdx], NormedSpace ℝ E]
    [∀ [UIdx], Coords E] [∀ [UIdx], CoordSpace E]

variable {x : Vars E}

theorem ExactVec.settled (full : M.Full) (h : ExactVec M W x) :
    Settled M W x := by
  have : Ev (∀ k : Option (Coords.Index E), ∀ᶠ n in atTop,
      ∀ i j, matched M W n i j → coord0 (readRow x i) k = coord0 (readRow x j) k) :=
    ev_forall'.mpr fun k => (h k).settled full
  filter_upwards [this] with _ t
  filter_upwards [eventually_all.mpr t] with n s i j m
  obtain ⟨k, b⟩ := CoordSpace.exists_bound (readRow x i - readRow x j)
  rw [CoordSpace.coord0_sub, s k i j m, sub_self, abs_zero, mul_zero] at b
  exact sub_eq_zero.mp (norm_le_zero_iff.mp b)

theorem Comp.of_settled (full : P.Full) (h : Settled P W x)
    (modest : ∀ [Point], Active W → ‖x‖ ≲[P.poly] 1) :
    Comp P W x := by
  intro i
  let y : Var ℝ := coord0 x i
  have m : Modest P W y := .of fun a => by
    have : Ev (|y| ≤ ‖x‖) := .of_forall (CoordSpace.coord0_le ..)
    ugrow [this, modest a]
  have d : Settled P W P.D := Safe.D.run.settled full
  have s : Settled P W (P.quant y) :=
    (h.prod d).map (fun p => ⌊(coord0 p.1 i + p.2) * (p.2 : ℝ) ^ 2⌋₊)
  have r := s.runs full (here_all lt_trans ¿m.quant.left ¡P.cells_lt_cap)
  change Computed P W y
  exact ⟨m, _, r.decode m.quant.left, .of fun a => by ugrow [m.quant.right.ev a, P.strict_mesh]⟩

omit [∀ [UIdx], NormedSpace ℝ E] [∀ [UIdx], Coords E] [∀ [UIdx], CoordSpace E] in
private theorem modest_close {y : Vars E}
    (m : ∀ [Point], Active W → ‖x‖ ≲[P.poly] 1) (d : Neglig P W ‖x - y‖) :
    ∀ [Point], Active W → ‖y‖ ≲[P.poly] 1 :=
  fun a => by
    have : Ev (‖y‖ ≤ ‖x‖ + ‖x - y‖) := filter_all _ => by
      simpa only [sub_sub_cancel] using norm_sub_le x (x - y)
    ugrow [this, m a, d.strict a]

theorem comp_iff_settled (P : Plan) (full : P.Full) :
    Comp P W x ↔
      (∀ [Point], Active W → ‖x‖ ≲[P.poly] 1) ∧
      ∃ y : Vars E, Settled P W y ∧ Neglig P W ‖x - y‖ := by
  constructor
  · intro h
    obtain ⟨y, r, d⟩ := h.approx_vec
    exact ⟨h.bound_norm, y, r.settled full, d⟩
  · rintro ⟨m, y, s, d⟩
    exact (Comp.of_settled (P := P) full s (modest_close m d)).close d.strict

theorem Comp.full_fixed (full : P.Full) {x : Family E}
    (modest : ∀ [Point], Active W → ‖x‖ ≲[P.poly] 1) :
    Comp P W x :=
  of_settled full (.fixed x) modest

/-! ## Following -/

/-- In Full mode all rows use the same growth budget. -/
theorem Neglig.at_row {x : Var ℝ} (h : Neglig P W x) (full : P.Full) [Point]
    (j : Hy ℕ) (a : Ev (aliveRow W j)) :
    readRow x j ≺[P.poly] 1 := by
  refine P.strict_one.mpr fun m hm => ?_
  filter_upwards [here_rows.mp (h m hm), a, full.index_rows] with _ H A e
  have b : |readRow x j| ≤ ((readRow P.base j : ℝ) ^ m)⁻¹ := H _ A
  have eq : readRow P.base j = P.base := congrArg (fun i => 2 ^ i) (e j row)
  rwa [eq] at b

variable {F : Hy Type}
    [∀ [UIdx], NormedAddCommGroup F] [∀ [UIdx], NormedSpace ℝ F]
    [∀ [UIdx], Coords F] [∀ [UIdx], CoordSpace F]

theorem Comp.follow_settled {y : Vars F} {v : Vars α}
    (hx : Comp P W x) (full : P.Full) (s : Settled P W v)
    (modest : ∀ [Point], Active W → ‖y‖ ≲[P.poly] 1)
    (couple : ∀ [Point], Active W → ∀ j : Hy ℕ, Ev (aliveRow W j) → Ev (v = readRow v j) →
      ‖x - readRow x j‖ ≺[P.poly] 1 → ‖y - readRow y j‖ ≺[P.poly] 1) :
    Comp P W y := by
  obtain ⟨_, b, sb, d⟩ := (comp_iff_settled P full).mp hx
  let choose : Family (α × E → ℕ) := fun p =>
    Classical.epsilon (fun j => aliveRow W j ∧ p.1 = readRow v j ∧ p.2 = readRow b j)
  refine (comp_iff_settled P full).mpr
    ⟨modest, _, (s.prod sb).map (fun p => readRow y (choose p)), .of fun a => ?_⟩
  let j : Hy ℕ := choose (v, b)
  have ok : Ev (aliveRow W j ∧ v = readRow v j ∧ b = readRow b j) := filter_all _ =>
    Classical.epsilon_spec (show ∃ j, aliveRow W j ∧ v = readRow v j ∧ b = readRow b j from
      ⟨row, ¡a, rfl, rfl⟩)
  apply couple a j ok.left ok.right.left
  have near : ‖readRow x j - readRow b j‖ ≺[P.poly] 1 := d.at_row full j ok.left
  have : Ev (‖x - readRow x j‖ ≤ ‖x - b‖ + ‖readRow x j - readRow b j‖) := filter_all _ => by
    simpa only [← ¡ok.right.right, sub_sub_sub_cancel_right] using
      norm_sub_le (x - b) (readRow x j - b)
  ugrow [this, near, d.strict a]

/-- Follow rule: a moderate output respecting agreement (up to negligible)
of the input is feasible if the input is, in full mode. -/
theorem Comp.follow {y : Vars F} (hx : Comp P W x) (full : P.Full)
    (modest : ∀ [Point], Active W → ‖y‖ ≲[P.poly] 1)
    (couple : ∀ [Point], Active W → ∀ j : Hy ℕ, Ev (aliveRow W j) →
      ‖x - readRow x j‖ ≺[P.poly] 1 → ‖y - readRow y j‖ ≺[P.poly] 1) :
    Comp P W y :=
  hx.follow_settled full (.fixed ()) modest fun a j b _ => couple a j b

/-- A function (not depending on row) respecting negligible tweaks. -/
theorem Comp.follow_map (hx : Comp P W x) (full : P.Full) (f : Family (E → F))
    (modest : ∀ [Point], Active W → ‖f x‖ ≲[P.poly] 1)
    (couple : ∀ [Point], Active W → ∀ y : Family E,
      ‖x - y‖ ≺[P.poly] 1 → ‖f x - f y‖ ≺[P.poly] 1) :
    Comp P W (f x) :=
  hx.follow full modest fun a _ _ => couple a _

/-! ## Twin -/

/-- Workload all active, inputs all zero. -/
def blank : Work := ⟨True, fun _ => 0⟩

theorem active_blank [Point] : Active blank := .of_forall trivial

/-- Pairs of problems (`x : Hy (Bool → α)`): make a variable (`x side`)
by alternating between the two, so each recurs infinitely often. -/
def side : Var Bool := decide (row % 2 = 1)

theorem side_cases [Point] : Ev (side = false) ∨ Ev (side = true) :=
  ev_or.mp (.of_forall (by intro; cases side <;> simp))

theorem here_side (W : Work) (p : Hy (Bool → Prop))
    (h : ∀ b : Bool, Ev (p b)) :
    Here W (p side) := by
  have : Ev (∀ b, p b) := filter_all _ => fun
    | false => ¡(h false)
    | true => ¡(h true)
  exact here_all (¡this) side

/-- Case split for local conditions, e.g. at `side`. -/
theorem two_cases (motive : Hy Bool → Prop) (b : Hy Bool)
    (loc : Local 0 motive) (both : ∀ s : Bool, motive s) : motive @b := by
  have h : Ev (b = false ∨ b = true) := .of_forall (by intro; cases b <;> simp)
  rcases ev_or.mp h with e|e <;> exact (loc.congr e).mpr (both _)

private theorem twins_equal {u : Vars α} (s : Settled M blank u) :
    ∃ i j : Hy ℕ, Ev (readRow side i = false) ∧ Ev (readRow side j = true) ∧
      Ev (readRow u i = readRow u j) := by
  have : Ev (∃ i j, readRow side i = false ∧ readRow side j = true ∧ readRow u i = readRow u j) := by
    filter_upwards [s] with _ h
    obtain ⟨n, hn⟩ := h.exists
    refine ⟨2 * n, 2 * n + 1, ?_, ?_, hn _ _ ⟨trivial, trivial, by omega, by omega, ?_⟩⟩
    · change decide (2 * n % 2 = 1) = false
      simp
    · change decide ((2 * n + 1) % 2 = 1) = true
      simp
    · simp [blank, clippedInputs, readRow]
  simpa only [ev_exists, ev_and] using this

theorem Runs.twin (full : M.Full) (x : Hy (Bool → ℕ)) (h : Runs M blank (x side)) :
    Ev (x false = x true) :=
  let ⟨i, j, a, b, e⟩ := twins_equal (h.settled full)
  filter_all _ => by rw [← ¡a, ← ¡b]; exact (¡e)

theorem Comp.twin (P : Plan) (full : P.Full) (x : Family (Bool → E))
    (h : Comp P blank (x side)) [Point] :
    ‖x false - x true‖ ≺[P.poly] 1 := by
  obtain ⟨_, y, s, d⟩ := (comp_iff_settled P full).mp h
  obtain ⟨i, j, a, b, e⟩ := twins_equal s
  have near (k : Hy ℕ) :
      ‖x (readRow side k) - readRow y k‖ ≺[P.poly] 1 :=
    d.at_row full k (.of_forall trivial)
  have : Ev (‖x false - x true‖ ≤
      ‖x (readRow side i) - readRow y i‖ + ‖x (readRow side j) - readRow y j‖) :=
    filter_all _ => by
      rw [¡a, ¡b, ¡e]
      simpa only [sub_sub_sub_cancel_right] using
        norm_sub_le (x false - readRow y j) (x true - readRow y j)
  ugrow [this, near i, near j]

theorem Comp.of_twin (P : Plan) (full : P.Full) (x : Family (Bool → E))
    (modest : ∀ [Point], Active W → ‖x false‖ ≲[P.poly] 1)
    (distance : ∀ [Point], Active W → ‖x false - x true‖ ≺[P.poly] 1) :
    Comp P W (x side) := by
  apply (Comp.full_fixed (P := P) full modest).close
  intro _ a
  have : Ev (‖x side - x false‖ ≤ ‖x false - x true‖) := .of_forall (by
    intro
    cases side
    · rw [sub_self, norm_zero]
      exact norm_nonneg _
    · rw [norm_sub_rev])
  ugrow [this, distance a]

end Feas
end

namespace CPU
open Ultra Feas Param

/-! ## Twin session at a given Scale -/

namespace Session
variable [Scale]

theorem exists_index (h : Huge TicketLvl hh⁻¹) :
    ∃ i : Hy ℕ, (∀ n : Hy ℕ, Std TicketLvl n → Ev (n < i)) ∧
      hh ≐[Budget.level YY] ((((2 ^ i : ℕ) : ℝ) ^ 256))⁻¹ := by
  let d : ℝ := 2 ^ 256
  have d1 : 1 < d := one_lt_pow₀ (by norm_num) (by decide)
  have : Ev (∃ i : ℕ, d ^ i ≤ hh⁻¹ ∧ hh⁻¹ < d ^ (i + 1)) :=
    filter_all _ => exists_nat_pow_near (¡h.one_lt).le d1
  obtain ⟨i, e⟩ := ev_exists.mp this
  refine ⟨i, fun n sn => ?_, ?_⟩
  · have big := h _ (sn.map (fun n => d ^ (n + 1)))
    exact filter_all _ => Nat.lt_of_succ_lt_succ
      ((pow_right_strictMono₀ d1).lt_iff_lt.mp ((¡big).trans ¡e.right))
  · have a : Ev (0 < d ^ i) := .of_forall (pow_pos (one_pos.trans d1) _)
    have u := e.right
    simp only [pow_succ] at u
    have eq : Ev ((((2 ^ i : ℕ) : ℝ) ^ 256) = d ^ i) := .of_forall (by
      intro
      simp only [Nat.cast_pow, Nat.cast_ofNat, d, ← pow_mul]
      rw [mul_comm])
    have cost : d ≲ 1 := .const _
    ugrow [a, u, e.left, eq, cost]

/-- Full-mode session realizing the given scale at every row.
Use e.g. `letI := Session.twin h`; session scale defeq scale from
the context. -/
@[instance_reducible]
def twin (h : Huge TicketLvl hh⁻¹) : Session where
  index := (exists_index h).choose
  full := true
  wave := hh
  late n sn := filter_all _ => fun [_] => ¡((exists_index h).choose_spec.1 n sn)
  valid_wave := ⟨h.pos.mono inv_pos.mp, (exists_index h).choose_spec.2⟩

theorem twin_full (h : Huge TicketLvl hh⁻¹) : (@model (twin h)).Full :=
  ⟨rfl, (exists_index h).choose, .of_forall (fun [_] => rfl)⟩

end Session

/-! ## Rescaling -/

/-- Session at higher resolution in Full mode. Used as input type to
the test provided in `magnify` below. -/
structure Magnifier (orig : Session) where
  after : Session
  before_full : (@model orig).Full
  full : (@model after).Full
  /-- Higher resolution. -/
  index_le : Across ((@model orig).index ≤ (@model after).index)
  budget [Point] : (@plan after .high).poly = (@plan orig .high).poly

namespace Magnifier
variable {s : Session} (L : Magnifier s)

abbrev high := @plan L.after .high

abbrev low := @plan L.after .low

/-- Same active rows; freeze the inputs as seen at original width. -/
def work (_L : Magnifier s) (W : Work) : Work :=
  ⟨W.active, clippedInputs model W⟩

theorem base_le : Across (model.base ≤ L.high.base) :=
  filter_all _ => Nat.pow_le_pow_right (by decide) ¡L.index_le

theorem cap_le : Across (model.cap ≤ L.high.cap) :=
  filter_all _ => Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_left ¡L.base_le _)

theorem inputs (W : Work) :
    Across (clippedInputs L.high (L.work W) = clippedInputs model W) :=
  filter_all _ => funext fun _ =>
    Nat.mod_eq_of_lt ((Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le ¡L.cap_le)

theorem matched_eq (W : Work) :
    Ev (matched L.high (L.work W) = matched model W) := by
  have e : Ev (readRow (clippedInputs L.high (L.work W)) = readRow (clippedInputs model W)) := by
    filter_upwards [L.inputs W] with _ h
    exact funext fun i => @h ⟨i⟩
  exact filter_all _ => by
    funext n i j
    dsimp only [matched] at *
    rw [¡e]
    rfl

variable {W : Work}

theorem settled_iff {α : Hy Type} (x : Vars α) :
    Settled L.high (L.work W) x ↔ Settled model W x := by
  rw [Settled, Settled, ← ev_iff]
  exact filter_all _ => by rw [¡(L.matched_eq W)]

variable {E : Hy Type}
    [∀ [UIdx], NormedAddCommGroup E] [∀ [UIdx], NormedSpace ℝ E]
    [∀ [UIdx], Coords E] [∀ [UIdx], CoordSpace E]

/-- High precision is information-only, unchanged under magnification. -/
theorem high_iff (x : Vars E) :
    Comp L.high (L.work W) x ↔ Comp (plan .high) W x := by
  rw [comp_iff_settled L.high L.full, comp_iff_settled (plan .high) L.before_full]
  simp only [L.settled_iff, neglig_iff]
  simp only [high, @budget _ L]
  rfl

theorem transfer {x : Vars E} (h : Comp (plan .high) W x) :
    Comp L.high (L.work W) x := (L.high_iff x).mpr h

end Magnifier

@[instance_reducible] private def sessionAt (i : Var ℕ)
    (late : ∀ c : Hy ℕ, Std TicketLvl c → Across (c < i)) : Session where
  index := i
  late := late
  full := true
  wave := ((((2 ^ i : ℕ) : ℝ) ^ 256))⁻¹
  valid_wave := ⟨.of_forall (by intro; positivity), .refl _, .refl _⟩

variable [s : Session]

/-- In Full mode, magnifiers at arbitrarily high polynomial resolution. -/
theorem exists_magnifier (full : model.Full) {n : Hy ℕ} (hn : Std YY n) :
    ∃ L : Magnifier s, Across ((model.base : ℝ) ^ n ≤ L.high.base) := by
  let m : Hy ℕ := n + 1
  let i : Var ℕ := model.index
  have late : ∀ c : Hy ℕ, Std TicketLvl c → Across (c < i * m) :=
    fun c hc => filter_all _ => lt_of_lt_of_le ¡(model.late c hc)
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have base [Point] :
      (fun [UIdx] => ((@model (sessionAt (i * m) late)).base : ℝ)) =
        (fun [UIdx] => (model.base : ℝ) ^ (m : ℝ)) := by
    funext
    change ((2 ^ (i * m) : ℕ) : ℝ) = ((2 ^ i : ℕ) : ℝ) ^ (m : ℝ)
    rw [pow_mul, Nat.cast_pow, Real.rpow_natCast]
  refine ⟨⟨sessionAt (i * m) late, full, ?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨j, e⟩ := full.2
    exact ⟨rfl, j * m, filter_all _ => congrArg (· * m) ¡e⟩
  · exact filter_all _ => Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  · intro
    change Budget.poly YY (@model (sessionAt (i * m) late)).base = _
    rw [base]
    have s : Std YY (↑m : Hy ℝ) := hn.map (fun n => ((n + 1 : ℕ) : ℝ))
    exact ((plan .high).huge.scale_eq_rpow s
      (.of_forall (Nat.cast_pos.mpr (Nat.succ_pos _)))).2.1
  · refine .of fun [_] => ?_
    exact filter_all j => by
      change _ ≤ ((@model (sessionAt (i * m) late)).base : ℝ)
      rw [congrFun base j, Real.rpow_natCast]
      exact pow_le_pow_right₀ (¡(plan .high).huge.one_lt).le (Nat.le_succ _)

variable {E : Hy Type}
    [∀ [UIdx], NormedAddCommGroup E] [∀ [UIdx], NormedSpace ℝ E]
    [∀ [UIdx], Coords E] [∀ [UIdx], CoordSpace E]

variable {F : Hy Type}
    [∀ [UIdx], NormedAddCommGroup F] [∀ [UIdx], NormedSpace ℝ F]
    [∀ [UIdx], Coords F] [∀ [UIdx], CoordSpace F]

variable {W : Work} {x : Vars E} {y : Vars F}

/-- Rescaling principle. To prove high precision feasibility in full
mode, it suffices to prove low precision feasibility in magnified
instances. The high precision input hypotheses are still available
there (`Magnifier.transfer`). Also allows passing a tuple `x` of
high-precision parameters for which we can even assume low precision
feasibility there (i.e., control on magnitude). -/
theorem magnify (full : model.Full) (hx : Comp (plan .high) W x)
    (test : ∀ L : Magnifier s, Comp L.low (L.work W) x → Comp L.low (L.work W) y) :
    Comp (plan .high) W y := by
  obtain ⟨m, sm, b⟩ := hx.modest_norm
  refine Comp.closed fun n sn => ?_
  obtain ⟨L, e⟩ := exists_magnifier full (n := max m n)
    (sm.map₂ sn max)
  have dominates (j : Hy ℕ) (le : Ev (j ≤ max m n)) [Point] :
      Ev ((model.base : ℝ) ^ j ≤ L.low.base) :=
    filter_all _ => le_trans (pow_le_pow_right₀ (¡model.huge_base.one_lt).le ¡le) ¡e.ev
  have mild [Point] (a : Active (L.work W)) : ‖x‖ ≲[L.low.poly] 1 := by
    have b' : Ev (‖x‖ ≤ (model.base : ℝ) ^ m) := by simpa only [abs_norm] using b.ev a
    ugrow [b', dominates m (.of_forall (le_max_left ..)), L.low.same_base]
  have h := L.transfer hx
  obtain ⟨z, hz, d⟩ := (letI := L.after; (test L (h.demote .low mild)).promote)
  refine ⟨z, (L.high_iff z).mp hz, fun a => ?_⟩
  unfold Plan.step
  have pos : Ev (0 < (model.base : ℝ) ^ n) := model.huge_base.pos.mono (pow_pos · _)
  ugrow [pos, d.strict a, dominates n (.of_forall (le_max_right ..)), L.low.same_base]

theorem magnify_plain (full : model.Full)
    (test : ∀ L : Magnifier s, Comp L.low (L.work W) y) :
    Comp (plan .high) W y :=
  magnify full (Comp.zero (E := ℝ)) fun L _ => test L

end CPU

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
