module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecLocal

/-!
# Quantization, uniform approximation and large finite sets

* Work also with **deterministic oracles** on word queries
  (`uniform_step`, using `step_uniform` and substitution).
* Scalar `Comp` tables admit grid approximation with negligible error,
  by such oracles (`grid_oracle`). This will also let us iterate
  approximate transitions.
* Finite sums, maxima, minimization search.
* Simultaneous coordinate approximations and promotion to higher precision.
* Products (with size bounds on subproducts), program-level-standard length.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

section
namespace Exec.Program

/-! ## Input substitution -/

/-- Lift through the two slots bound in `scan`. -/
def lift₂ (σ : ℕ → Program) : ℕ → Program :=
  push (.var 0) (push (.var 1) (fun i => .drop 2 (σ i)))

def subst : Program → (ℕ → Program) → Program
  | .var i, σ => σ i
  | .zero, _ => .zero
  | .succ p, σ => .succ (p.subst σ)
  | .mux p q r s, σ => .mux (p.subst σ) (q.subst σ) (r.subst σ) (s.subst σ)
  | .drop n p, σ => p.subst (fun i => σ (n + i))
  | .scan p q, σ => .scan (p.subst σ) (q.subst (lift₂ σ))

variable {w : ℕ}

private theorem eval_lift₂ (σ : ℕ → Program) (c a : Word w) (x : ℕ → Word w) :
    (fun i => (lift₂ σ i).eval (push c (push a x))) =
      push c (push a (fun i => (σ i).eval x)) := by
  funext i
  match i with
  | 0 =>
    change (var 0).eval _ = c
    rw [eval]; rfl
  | 1 =>
    change (var 1).eval _ = a
    rw [eval]; rfl
  | i + 2 =>
    change (drop 2 (σ i)).eval _ = (σ i).eval x
    rw [eval]
    congr
    funext j
    rw [Nat.add_comm]
    rfl

theorem eval_subst (p : Program) (σ : ℕ → Program) (x : ℕ → Word w) :
    (p.subst σ).eval x = p.eval (fun i => (σ i).eval x) := by
  induction p generalizing σ x <;> simp only [subst, eval, *, eval_lift₂]

/-- Substitution, allowing new inputs not reduced modulo the word cap. -/
theorem run_subst (p : Program) (σ : ℕ → Program) (x y : ℕ → ℕ)
    (h : ∀ i, (σ i).run w x = y i % 2 ^ w) :
    (p.subst σ).run w x = p.run w y := by
  unfold run
  rw [eval_subst]
  congr 2
  exact funext fun i => Fin.ext (h i)

end Exec.Program
end

namespace Feas
open scoped FilterAll Ultra.Grow Ultra.LocalTactic
open Ultra Exec

variable {M : Model} {P : Plan} {W : Work}

/-! ## Deterministic `step_uniform` -/

/-- A deterministic oracle on words. -/
def Accessible (M : Model) (W : Work) (f : Var (ℕ → ℕ → ℕ)) : Prop :=
  ∀ ⦃U⦄, U ⊒[M] W → ∀ i x : Var ℕ, Runs M U i → Runs M U x → Runs M U (f i x)

@[local_rule]
theorem loc_accessible (M) : Local₂ M.stage (Accessible M) := by show_local

/-- If we can produce some executable result according to a specification
(in the sense of working at all refinements), then there exists a deterministic
table of results, executable on all executable inputs. -/
theorem uniform_step (eligible : Var (ℕ → ℕ → Prop)) (post : Var (ℕ → ℕ → ℕ → Prop))
    (h : ∀ ⦃U⦄, U ⊒[M] W → ∀ i x : Var ℕ, Runs M U i → Runs M U x → Here U (eligible i x) →
      ∃ y : Var ℕ, Runs M U y ∧ Here U (post i x y)) :
    ∃ f : Var (ℕ → ℕ → ℕ), Accessible M W f ∧
      Here W (∀ i < M.cap, ∀ x < M.cap, eligible i x → post i x (f i x)) := by
  obtain ⟨f, hf, s, hs, tail⟩ := step_uniform eligible post h
  refine ⟨f, ?_, here_all fun i hi x hx => ((¿hf) i x).2 hi hx⟩
  rintro U e i x ⟨bi, t, ht, ti⟩ ⟨bx, u, hu, tx⟩
  obtain ⟨n, hn, shift⟩ := e.2
  let σ (t u : Program) (n : ℕ) := push t (push u (fun j => .var (n + j)))
  have hσ : Allows M (σ t u n) :=
    (((Allows.const σ).app ht).app hu).app hn
  refine ⟨here_all ((¿(hf.mono e)) i x).1, s.subst (σ t u n),
    ((Allows.const Program.subst).app hs).app hσ, ?_⟩
  apply ((tail.mono e).and (ti.and tx)).mp
  exact here_all fun g => Eq.trans (Program.run_subst _ _ _ _ (by
    intro j
    match j with
    | 0 => exact g.2.1.trans (Nat.mod_eq_of_lt ¿bi).symm
    | 1 => exact g.2.2.trans (Nat.mod_eq_of_lt ¿bx).symm
    | j + 2 =>
      exact (Program.run_var ..).trans
        (congrArg (· % M.cap) ((¿shift) j)))) (g.1 i x)

/-- As `uniform_step`, allowing for an error required to be negligible.
Overspill at the precision level ensures a **single** oracle works. -/
theorem uniform_close (P : Plan) (eligible : Var (ℕ → ℕ → Prop))
    (post : Var (ℕ → ℕ → ℕ → Prop)) (err : Var (ℕ → ℕ → ℕ → ℝ))
    (h : ∀ ⦃U⦄, U ⊒[P] W → ∀ i x : Var ℕ, Runs P U i → Runs P U x → Here U (eligible i x) →
      ∃ y : Var ℕ, Runs P U y ∧ Here U (post i x y) ∧ Neglig P U (err i x y)) :
    ∃ (f : Var (ℕ → ℕ → ℕ)) (δ : Var ℝ), Accessible P W f ∧ Neglig P W δ ∧
      Here W (∀ i < P.cap, ∀ x < P.cap, eligible i x →
        post i x (f i x) ∧ |err i x (f i x)| ≤ δ) := by
  have step (m : Hy ℕ) (hm : Std P.k m) :
      ∃ f : Var (ℕ → ℕ → ℕ), Accessible P W f ∧
        Here W (∀ i < P.cap, ∀ x < P.cap, eligible i x →
          post i x (f i x) ∧ |err i x (f i x)| ≤ P.step m) := by
    apply uniform_step eligible (fun i x y => post i x y ∧ |err i x y| ≤ P.step m)
    intro U e i x hi hx ok
    obtain ⟨y, r, g, d⟩ := h e i x hi hx ok
    exact ⟨y, r, g.and (d m hm)⟩
  obtain ⟨m, _, hm, f, r, g⟩ := P.overspill step (by unfold Plan.step; show_local)
  exact ⟨f, P.step m, r, neglig_of_step hm (here_all (abs_of_pos ¡(P.step_pos m)).le), g⟩

/-! ## Quantization -/

namespace Model
variable (M)

/-- Number of scalar grid codes. Uses four times base many bits. -/
def cells : Var ℕ := M.D ^ 4

/-- Grid spacing. Fine enough to accumulate negligible rounding error
even with D steps. -/
def mesh : Var ℝ := ((M.D : ℝ) ^ 2)⁻¹

/-- Decode a grid point. -/
def decode : Var (ℕ → ℝ) := fun i => i / (M.D : ℝ) ^ 2 - M.D

/-- Quantize on range [-D,D]. -/
def quant : Var (ℝ → ℕ) := fun x => ⌊(x + M.D) * (M.D : ℝ) ^ 2⌋₊

theorem mesh_pos : Across (0 < M.mesh) :=
  filter_all _ => by
    intro q
    have d : 0 < M.D := Nat.two_pow_pos _
    unfold mesh
    positivity

theorem decode_mono : Across (Monotone M.decode) :=
  filter_all _ => fun h =>
    sub_le_sub (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (sq_nonneg _)) le_rfl

private theorem quantize (d x : ℝ) (hd : 2 < d) (hx : |x| ≤ d) :
    let n : ℕ := ⌊(x + d) * d ^ 2⌋₊
    (n : ℝ) < d ^ 4 ∧ |x - (n / d ^ 2 - d)| ≤ (d ^ 2)⁻¹ := by
  have pos : 0 < d := by linarith
  obtain ⟨lo, hi⟩ := abs_le.mp hx
  intro n
  have l : ↑n ≤ (x + d) * d ^ 2 :=
    Nat.floor_le (mul_nonneg (neg_le_iff_add_nonneg.mp lo) (sq_nonneg _))
  have u : (x + d) * d ^ 2 < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  constructor
  · calc
      _ ≤ _ := l
      _ < d ^ 2 * d ^ 2 := by
        apply mul_lt_mul_of_pos_right _ (by positivity)
        linarith [mul_lt_mul_of_pos_right hd pos]
      _ = _ := by ring
  · rw [show x - (n / d ^ 2 - d) = ((x + d) * d ^ 2 - n) / d ^ 2 by
          rw [sub_div, mul_div_cancel_right₀ _ (by positivity)]; ring,
        abs_div, abs_of_nonneg (sub_nonneg.mpr l), abs_of_nonneg (sq_nonneg _), inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

theorem quant_ok : Across (∀ x : ℝ, |x| ≤ M.D →
    M.quant x < M.cells ∧ |x - M.decode (M.quant x)| ≤ M.mesh) := by
  refine .of fun [_] => ?_
  have hd : Ev (2 < (M.D : ℝ)) := M.huge_D _ (.const 2)
  exact filter_all _ => fun x hx =>
    let h := quantize M.D x ¡hd hx
    ⟨Nat.cast_lt (α := ℝ) |>.mp (by simpa only [cells, quant, Nat.cast_pow] using h.1), h.2⟩

end Model

theorem Safe.cells : Safe M W M.cells := D.pow (.const 4)

theorem Model.cells_lt_cap (M : Model) : Across (M.cells < M.cap) :=
  M.D_pow_lt (.const 4)

theorem ExactRat.bigD : ExactRat M W (M.D : Var ℝ) := .nat .D

theorem ExactRat.quant {x : Var ℝ} (h : ExactRat M W x) : Safe M W (M.quant x) :=
  ((h.add bigD).mul (bigD.pow (.const 2))).floor

theorem Safe.decode {q : Var ℕ} (h : Safe M W q) : ExactRat M W (M.decode q) :=
  ((ExactRat.nat h).div (ExactRat.bigD.pow (.const 2))).sub .bigD

theorem Runs.decode {q : Var ℕ} (h : Runs M W q) (b : Here W (q < M.cells)) :
    ExactRat M W (M.decode q) :=
  (Safe.cells.down h (here_all (¿b).le)).decode

theorem Modest.abs_le_D {x : Var ℝ} (h : Modest P W x) : Here W (|x| ≤ P.D) :=
  .of fun a => by ugrow [h.bound a, P.strict_D, P.huge_D.pos]

theorem Modest.quant {x : Var ℝ} (h : Modest P W x) :
    Here W (P.quant x < P.cells ∧ |x - P.decode (P.quant x)| ≤ P.mesh) :=
  here_all (¡P.quant_ok) x ¿h.abs_le_D

theorem Plan.strict_mesh (P : Plan) [Point] : P.mesh ≺[P.poly] 1 := by
  unfold Model.mesh
  ugrow [P.strict_D]

theorem Comp.grid {x : Var ℝ} (h : Comp P W x) :
    ∃ q : Var ℕ, Runs P W q ∧ Here W (q < P.cells) ∧ Neglig P W (x - P.decode q) := by
  obtain ⟨y, r, e⟩ := h.approx
  have m : Modest P W y := .of fun a => by ugrow [h.bound a, e.strict a]
  refine ⟨_, r.quant.run, m.quant.left, .of fun a => ?_⟩
  have : Ev (x - P.decode (P.quant y) = (x - y) + (y - P.decode (P.quant y))) :=
    .of_forall (sub_add_sub_cancel ..).symm
  ugrow [this, e.strict a, m.quant.right.ev a, P.strict_mesh]

/-- Given computable access on some domain, get **one** scalar grid table
uniformly accurate up to negligible error on the whole domain.
The domain need not be executable. -/
theorem grid_oracle (P : Plan) (eligible : Var (ℕ → ℕ → Prop)) (z : Var (ℕ → ℕ → ℝ))
    (h : ∀ ⦃U⦄, U ⊒[P] W → ∀ i j : Var ℕ, Runs P U i → Runs P U j → Here U (eligible i j) →
      Comp P U (z i j)) :
    ∃ (q : Var (ℕ → ℕ → ℕ)) (δ : Var ℝ), Accessible P W q ∧ Neglig P W δ ∧
      Here W (∀ i < P.cap, ∀ j < P.cap, eligible i j →
        q i j < P.cells ∧ |z i j - P.decode (q i j)| ≤ δ) :=
  uniform_close P eligible (fun _ _ t => t < P.cells) (fun i j t => z i j - P.decode t)
    (fun _ e i j hi hj ok => (h e i j hi hj ok).grid)

theorem grid_oracle₁ (P : Plan) (eligible : Var (ℕ → Prop)) (z : Var (ℕ → ℝ))
    (h : ∀ ⦃U⦄, U ⊒[P] W → ∀ i : Var ℕ, Runs P U i → Here U (eligible i) → Comp P U (z i)) :
    ∃ (q : Var (ℕ → ℕ)) (δ : Var ℝ),
      (∀ ⦃U⦄, U ⊒[P] W → ∀ i : Var ℕ, Runs P U i → Runs P U (q i)) ∧
      Neglig P W δ ∧ Here W (∀ i < P.cap, eligible i →
        q i < P.cells ∧ |z i - P.decode (q i)| ≤ δ) := by
  obtain ⟨q, δ, r, d, ok⟩ := grid_oracle P (fun i _ => eligible i) (fun i _ => z i)
    (fun _ e i _ hi _ => h e i hi)
  exact ⟨fun i => q i i, δ, fun _ e i hi => r e i i hi hi, d,
    here_all fun i hi => (¿ok) i hi i hi⟩

/-! ## Search -/

theorem Flag.all (p : Var (ℕ → Prop))
    (test : ∀ ⦃U⦄, U ⊒[M] W → ∀ i : Var ℕ, Runs M U i → Flag M U (p i)) :
    Flag M W (∀ i < M.cap, p i) :=
  (Flag.ex (fun i => ¬p i) (fun _ e i hi => (test e i hi).not)).not.congr (here_all by simp)

theorem Flag.imp {p q : Var Prop} (hp : Flag M W p) (hq : Flag M W q) :
    Flag M W (p → q) :=
  (hp.not.or hq).congr (here_all or_iff_not_imp_left.trans (by rw [not_not]))

private theorem min_exists {α : Type} [LinearOrder α] (n : ℕ) (p : ℕ → Prop) (f : ℕ → α)
    (h : ∃ i < n, p i) :
    ∃ i < n, p i ∧ ∀ j < n, p j → f i ≤ f j := by
  classical
  obtain ⟨i, hi⟩ := h
  simpa only [Finset.mem_filter, Finset.mem_range, and_assoc, and_imp] using
    Finset.exists_min_image ((Finset.range n).filter p) f ⟨i, by simpa using hi⟩

theorem argmin_word (eligible : Var (ℕ → Prop)) (q : Var (ℕ → ℕ))
    (nonempty : Here W (∃ i < M.cap, eligible i))
    (test : ∀ ⦃U⦄, U ⊒[M] W → ∀ i : Var ℕ, Runs M U i → Flag M U (eligible i))
    (run : ∀ ⦃U⦄, U ⊒[M] W → ∀ i : Var ℕ, Runs M U i → Runs M U (q i)) :
    ∃ i : Var ℕ, Runs M W i ∧
      Here W (eligible i ∧ ∀ j < M.cap, eligible j → q i ≤ q j) := by
  obtain ⟨i, hi, ok⟩ := search_exact (M := M) (W := W)
    (fun i => eligible i ∧ ∀ j < M.cap, eligible j → q i ≤ q j)
    (fun _ e i hi => (test e i hi).and (.all _ (fun _ d j hj =>
      (test (d.trans e) j hj).imp (((run e i hi).mono d).le (run (d.trans e) j hj)))))
  exact ⟨i, hi, here_all (¿ok) (min_exists _ _ _ ¿nonempty)⟩

/-- Search a finite space for a minimizer, up to negligible.
The space can even use the full word range. -/
theorem find_min (P : Plan) (eligible : Var (ℕ → Prop)) (z : Var (ℕ → ℝ))
    (nonempty : Here W (∃ i < P.cap, eligible i))
    (test : ∀ ⦃U⦄, U ⊒[P] W → ∀ i : Var ℕ, Runs P U i → Flag P U (eligible i))
    (h : ∀ ⦃U⦄, U ⊒[P] W → ∀ i : Var ℕ, Runs P U i → Here U (eligible i) → Comp P U (z i)) :
    ∃ (i : Var ℕ) (δ : Var ℝ), Runs P W i ∧ Neglig P W δ ∧
      Here W (eligible i ∧ ∀ j < P.cap, eligible j → z i ≤ z j + δ) := by
  obtain ⟨q, δ, run, d, a⟩ := grid_oracle₁ P eligible z h
  obtain ⟨i, hi, best⟩ := argmin_word eligible q nonempty test run
  refine ⟨i, δ + δ, hi, .of (fun active => by ugrow [d.strict active]), ?_⟩
  exact here_all ⟨(¿best).1, fun j hj g => by
    have e₁ := (abs_le.mp ((¿a) i ¿hi.bound (¿best).1).2).2
    have e₂ := (abs_le.mp ((¿a) j hj g).2).1
    have l := (¡P.decode_mono) ((¿best).2 j hj g)
    linarith only [l, e₁, e₂]⟩

/-- Maximum over an executable finite space. -/
theorem Comp.of_max (P : Plan) {x : Var ℝ}
    (eligible : Var (ℕ → Prop)) (z : Var (ℕ → ℝ))
    (upper : Here W (∀ i < P.cap, eligible i → z i ≤ x))
    (attain : Here W (∃ i < P.cap, eligible i ∧ z i = x))
    (test : ∀ ⦃U⦄, U ⊒[P] W → ∀ i : Var ℕ, Runs P U i → Flag P U (eligible i))
    (h : ∀ ⦃U⦄, U ⊒[P] W → ∀ i : Var ℕ, Runs P U i → Here U (eligible i) → Comp P U (z i)) :
    Comp P W x := by
  obtain ⟨i, δ, hi, d, ok⟩ := find_min P eligible (fun i => -z i)
    (here_all let ⟨i, hi, g, _⟩ := ¿attain; ⟨i, hi, g⟩)
    test (fun _ e i hi g => (h e i hi g).neg)
  have b : Here W (|x - z i| ≤ δ) := here_all by
    obtain ⟨j, hj, g, e⟩ := (¿attain)
    have l := (¿ok).2 j hj g
    rw [abs_of_nonneg (sub_nonneg.mpr ((¿upper) i ¿hi.bound (¿ok).1))]
    linarith only [l, e]
  exact (h .rfl i hi ok.left).close_real fun a => by ugrow [b.ev a, d.strict a]

variable {n : Var ℕ}

theorem Comp.of_max_range (P : Plan) {x : Var ℝ}
    (hn : Runs P W n) (z : Var (ℕ → ℝ))
    (upper : Here W (∀ i < n, z i ≤ x))
    (attain : Here W (∃ i < n, z i = x))
    (h : ∀ ⦃U⦄, U ⊒[P] W → ∀ i : Var ℕ, Runs P U i → Here U (i < n) → Comp P U (z i)) :
    Comp P W x :=
  of_max P (· < n) z (here_all fun i _ => (¿upper) i)
    (here_all let ⟨i, l, e⟩ := ¿attain; ⟨i, lt_trans l ¿hn.bound, l, e⟩)
    (fun _ e _ hi => hi.lt (hn.mono e)) h

/-! ## Refining to give an input -/

def feed (W : Work) (i : Var ℕ) : Work :=
  ⟨W.active, push i W.inputs⟩

theorem Ref.feed (i : Var ℕ) : feed W i ⊒[M] W :=
  ⟨filter_all _ => fun a => a, 1, Allows.const _,
    here_all fun j => by rw [Nat.add_comm]; rfl⟩

theorem Runs.feed {i : Var ℕ} (h : Here W (i < M.cap)) :
    Runs M (feed W i) i :=
  (var_mod 0).congr (show Here W (i % M.cap = i) from here_all Nat.mod_eq_of_lt ¿h)

/-- At an active point, can refine and arrange for any desired word
input to be executable (for using a computation hypothesis to deduce
bounds). -/
theorem Active.give [Point] (a : Active W) {i : Var ℕ} (b : Ev (i < M.cap))
    {p : Var Prop} (g : Ev p) :
    ∃ U : Work, U ⊒[M] W ∧ Active U ∧ Runs M U i ∧ Here U p := by
  let V : Work := cut W (i < M.cap ∧ p)
  have h : Here V (i < M.cap ∧ p) := here_cut _
  have t : Active V := Active.cut_iff.mpr ⟨a, filter_all _ => ⟨¡b, ¡g⟩⟩
  exact ⟨feed V i, (Ref.feed i).trans (.cut _), t, .feed h.left, h.right⟩

/-! ## Sums and averages -/

theorem Runs.sum_range_mod (hn : Runs M W n) (f : Var (ℕ → ℕ))
    (h : ∀ ⦃U⦄, U ⊒[M] W → ∀ i : Var ℕ, Runs M U i → Here U (i < n) → Runs M U (f i)) :
    Runs M W ((∑ i ∈ Finset.range n, f i) % M.cap) :=
  hn.loop (fun t => (∑ i ∈ Finset.range t, f i) % M.cap)
    (zero.congr (here_all by simp))
    (fun _ e i hi l ih => (ih.add_mod (h e i hi l)).congr
      (here_all by simp only [Finset.sum_range_succ, Nat.mod_add_mod]))

theorem Safe.sum_range (hn : Safe M W n) (f : Var (ℕ → ℕ))
    (h : ∀ ⦃U⦄, U ⊒[M] W → ∀ i : Var ℕ, Runs M U i → Here U (i < n) → Safe M U (f i)) :
    Safe M W (∑ i ∈ Finset.range n, f i) := by
  have r := hn.run.sum_range_mod f (fun _ e i hi l => (h e i hi l).run)
  let V : Work := cut W (0 < n)
  have mx : Here V (∃ j < n, ∀ i < n, f i ≤ f j) := here_all by
    simpa only [Finset.mem_range] using Finset.exists_max_image (Finset.range n) f
      ⟨0, Finset.mem_range.mpr ¿(here_cut _)⟩
  obtain ⟨j, bj⟩ := here_exists.mp mx
  have bw : Here V (j < M.cap) :=
    here_all lt_trans ¿bj.left ¿(hn.run.bound.on_cut _)
  have e : feed V j ⊒[M] W := (Ref.feed j).trans (.cut _)
  obtain ⟨k, hk, b⟩ := (h e j (.feed bw) bj.left).2
  change Here V _ at b
  obtain ⟨m, hm, bn⟩ := hn.2
  refine of_mod r (hm.map₂ hk (· + ·)) ?_
  exact here_all calc
    _ ≤ ∑ _ ∈ Finset.range n, M.D ^ k := by
      apply Finset.sum_le_sum
      intro i hi
      have l := Finset.mem_range.mp hi
      have pos := Nat.zero_lt_of_lt l
      exact le_trans ((¿bj.right.uncut) pos i l) ((¿b.uncut) pos)
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul, pow_add]
      exact Nat.mul_le_mul_right _ (¿bn)

theorem ExactRat.sum_decode (hn : Safe M W n) (q : Var (ℕ → ℕ))
    (h : ∀ ⦃U⦄, U ⊒[M] W → ∀ i : Var ℕ, Runs M U i → Here U (i < n) → Safe M U (q i)) :
    ExactRat M W (∑ i ∈ Finset.range n, M.decode (q i)) := by
  apply (((nat (hn.sum_range q h)).div (bigD.pow (.const 2))).sub ((nat hn).mul bigD)).congr
  exact here_all by
    dsimp only [Model.decode]
    rw [Finset.sum_sub_distrib, Nat.cast_sum, Finset.sum_div, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]

private theorem mean_le (n : ℕ) (f : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ i < n, |f i| ≤ c) :
    |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f i| ≤ c := by
  rcases n.eq_zero_or_pos with rfl | pos
  · simpa using hc
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)⁻¹),
    inv_mul_le_iff₀ (by positivity)]
  exact (Finset.abs_sum_le_sum_abs ..).trans
    ((Finset.sum_le_sum (g := fun _ => c) (fun i hi => h i (Finset.mem_range.mp hi))).trans
      (by simp))

private theorem modest_mean (hn : Runs P W n) (f : Var (ℕ → ℝ))
    (h : ∀ ⦃U⦄, U ⊒[P] W → ∀ i : Var ℕ, Runs P U i → Here U (i < n) → Comp P U (f i)) :
    Modest P W ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f i) := by
  refine .of fun a => ?_
  by_cases pos : Ev (0 < n)
  · have : Ev (∃ i < n, ∀ j < n, |f j| ≤ |f i|) := filter_all _ => by
      simpa only [Finset.mem_range] using Finset.exists_max_image (Finset.range n)
        (fun j => |f j|) ⟨0, Finset.mem_range.mpr ¡pos⟩
    obtain ⟨i, hi⟩ := ev_exists.mp this
    obtain ⟨U, e, a', r, l⟩ := a.give (M := P) (i := i)
      (filter_all _ => lt_trans (¡hi).1 ¡(hn.bound.ev a)) (p := i < n)
      (filter_all _ => (¡hi).1)
    have b : Ev (|(n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, f j| ≤ |f i|) :=
      hi.mono fun g => mean_le _ _ _ (abs_nonneg _) g.2
    ugrow [b, (h e i r l).bound a']
  · have : Ev ((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, f j = 0) :=
      (ev_not.mpr pos).mono fun g => by simp [Nat.eq_zero_of_not_pos g]
    ugrow [this]

namespace Comp

theorem mean_range_real (P : Plan) (hn : Safe P W n) (f : Var (ℕ → ℝ))
    (h : ∀ ⦃U⦄, U ⊒[P] W → ∀ i : Var ℕ, Runs P U i → Here U (i < n) → Comp P U (f i)) :
    Comp P W ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f i) := by
  obtain ⟨q, δ, run, d, ok⟩ := grid_oracle₁ P (· < n) f h
  have r : ExactRat P W ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, P.decode (q i)) :=
    (ExactRat.nat hn).inv.mul (.sum_decode hn q fun _ e i hi l =>
      Safe.cells.down (run e i hi) (here_all ((¿(ok.mono e)) i ¿hi.bound ¿l).1.le))
  refine comp_real.mpr ⟨modest_mean (P := P) hn.run f h, _, r, .of fun a => ?_⟩
  have b : Ev (|(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f i
      - (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, P.decode (q i)| ≤ |δ|) := filter_all _ => by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    exact mean_le _ _ _ (abs_nonneg _) (fun i hi =>
      le_trans ((¡(ok.ev a)) i (lt_trans hi ¡(hn.run.bound.ev a)) hi).2 (le_abs_self _))
  ugrow [b, d.strict a]

variable {E : Hy Type}
    [∀ [UIdx], NormedAddCommGroup E] [∀ [UIdx], NormedSpace ℝ E]
    [∀ [UIdx], Coords E] [∀ [UIdx], CoordSpace E]

/-- Averages, even at lengths that aren't moderate (but must be safe). -/
theorem mean_range (P : Plan) (hn : Safe P W n) (f : Vars (ℕ → E))
    (h : ∀ ⦃U⦄, U ⊒[P] W → ∀ i : Var ℕ, Runs P U i → Here U (i < n) → Comp P U (f i)) :
    Comp P W ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, f i) := by
  refine of_coord fun j =>
    (mean_range_real P hn (fun i => coord0 (f i) j) (fun _ e i hi l =>
      (h e i hi l).coord j)).congr ?_
  exact here_all by
    change _ = CoordSpace.coordL j (_ • ∑ i ∈ Finset.range n, f i)
    rw [map_smul, map_sum]
    rfl

/-- Sums, with moderate length. -/
theorem sum_range (hn : Comp P W (n : Var ℝ)) (f : Vars (ℕ → E))
    (h : ∀ ⦃U⦄, U ⊒[P] W → ∀ i : Var ℕ, Runs P U i → Here U (i < n) → Comp P U (f i)) :
    Comp P W (∑ i ∈ Finset.range n, f i) := by
  apply (hn.smul (mean_range P hn.safe f h)).congr
  exact here_all by
    dsimp only
    rcases n.eq_zero_or_pos with e | e
    · simp [e]
    · rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul]

theorem smaller_nat (hn : Comp P W (n : Var ℝ)) {i : Var ℕ} (hi : Runs P W i)
    (l : Here W (i ≤ n)) :
    Comp P W (i : Var ℝ) :=
  hi.feasible P fun a => by
    have e : Ev ((i : ℝ) ≤ n) := (l.ev a).mono fun h => Nat.cast_le.mpr h
    have p : Ev (0 ≤ (i : ℝ)) := .of_forall (Nat.cast_nonneg _)
    ugrow [e, p, hn.bound a]

theorem sum_range' (hn : Comp P W (n : Var ℝ)) (f : Vars (ℕ → E))
    (h : ∀ ⦃U⦄, U ⊒[P] W → ∀ i : Var ℕ, Comp P U (i : Var ℝ) → Here U (i < n) →
      Comp P U (f i)) :
    Comp P W (∑ i ∈ Finset.range n, f i) :=
  hn.sum_range f fun _ e i hi l =>
    h e i ((hn.mono e).smaller_nat hi (here_all (¿l).le)) l

theorem sum_range_std {n : Hy ℕ} (hn : Std P.stage n)
    {f : Vars (ℕ → E)} (h : ∀ i : Hy ℕ, Ev (i < n) → Comp P W (f i)) :
    Comp P W (∑ i ∈ Finset.range n, f i) :=
  sum_range (nat_std hn) f fun _ e _ hi l =>
    select_nat P f hi hn l (fun j l => (h j l).mono e)

variable {ι : Hy Type}

private def fetch {α : Type} (s : Finset α) (i : ℕ) : Option α :=
  if h : i < s.card then some (s.equivFin.symm ⟨i, h⟩).val else none

private theorem fetch_ok {α : Type} (s : Finset α) (i : ℕ) (hi : i < s.card) :
    ∃ x ∈ s, fetch s i = some x := by
  rw [fetch, dite_eq_left hi]
  exact ⟨_, (s.equivFin.symm ⟨i, hi⟩).property, rfl⟩

private theorem sum_fetch {α G : Type} [AddCommMonoid G]
    (s : Finset α) (f : Option α → G) :
    ∑ i ∈ Finset.range s.card, f (fetch s i) = ∑ i ∈ s, f (some i) := by
  rw [← Fin.sum_univ_eq_sum_range, ← Finset.sum_coe_sort s]
  exact Fintype.sum_equiv s.equivFin.symm _ _ fun i => by rw [fetch, dite_eq_left i.isLt]

/-- Summing over an arbitrary set of program-standard size (constant
across the workload). Option indices to allow varying emptiness of `ι`. -/
theorem sum_std_option (s : Family (Finset ι)) (hs : Std P.stage s.card)
    (f : Vars (Option ι → E))
    (h : ∀ i : Family (Option ι), Ev (∃ x ∈ s, i = some x) → Comp P W (f i)) :
    Comp P W (∑ i ∈ s, f (some i)) :=
  (sum_range_std hs (f := fun i => f (fetch s i))
    (fun _ l => h _ (filter_all _ => fetch_ok _ _ ¡l))).congr (here_all sum_fetch ..)

theorem sum_std [∀ [UIdx], Nonempty ι] (s : Family (Finset ι)) (hs : Std P.stage s.card)
    (f : Vars (ι → E))
    (h : ∀ i : Family ι, Ev (i ∈ s) → Comp P W (f i)) :
    Comp P W (∑ i ∈ s, f i) :=
  sum_std_option s hs (fun x => f (x.getD Classical.ofNonempty))
    (fun _ m => h _ (filter_all _ => by
      obtain ⟨j, hj, e⟩ := (¡m)
      rw [e]
      exact hj))

theorem sum_fixed_type {I : Type} (s : Hy (Finset I)) (hs : Std P.stage s.card)
    (f : Vars (I → E))
    (h : ∀ i : Hy I, Ev (i ∈ s) → Comp P W (f i)) :
    Comp P W (∑ i ∈ s, f i) := by
  rcases isEmpty_or_nonempty I with e | ne
  · exact zero.congr (here_all (Finset.sum_eq_zero (fun i _ => isEmptyElim i)).symm)
  · exact sum_std s hs f h

theorem sum_univ_std [∀ [UIdx], Nonempty ι] [∀ [UIdx], Fintype ι]
    (hs : Std P.stage (Fintype.card ι)) (f : Vars (ι → E))
    (h : ∀ i : Family ι, Comp P W (f i)) :
    Comp P W (∑ i, f i) :=
  sum_std Finset.univ hs f fun i _ => h i

theorem sum_vector [∀ [UIdx], Fintype ι]
    {f : Vars (ι → E)} (hf : Comp P W f)
    (hs : Std P.stage (Fintype.card ι)) :
    Comp P W (∑ i, f i) :=
  sum_std_option Finset.univ hs (fun i => i.elim 0 f) (fun i _ => hf.app_option i zero)

private theorem fetch_surj {α : Type} (s : Finset α) (x : α) (m : x ∈ s) :
    ∃ i < s.card, fetch s i = some x := by
  refine ⟨_, (s.equivFin ⟨x, m⟩).isLt, ?_⟩
  rw [fetch, dite_eq_left (s.equivFin ⟨x, m⟩).isLt, Fin.eta, Equiv.symm_apply_apply]

theorem of_max_std [∀ [UIdx], Nonempty ι] {x : Var ℝ}
    (s : Family (Finset ι)) (hs : Std P.stage s.card) (f : Vars (ι → ℝ))
    (upper : Here W (∀ i ∈ s, f i ≤ x))
    (attain : Here W (∃ i ∈ s, f i = x))
    (h : ∀ i : Family ι, Ev (i ∈ s) → Comp P W (f i)) :
    Comp P W x := by
  let get : Family (ℕ → ι) := fun i => (fetch s i).getD Classical.ofNonempty
  have mem : Ev (∀ i < s.card, get i ∈ s) := filter_all _ => fun i l => by
    obtain ⟨_, m, e⟩ := fetch_ok s i l
    dsimp only [get]
    rw [e]
    exact m
  apply of_max_range P (.std hs) (fun i => f (get i))
  · exact here_all fun i l => (¿upper) _ ((¡mem) i l)
  · exact here_all by
      obtain ⟨j, m, g⟩ := (¿attain)
      obtain ⟨i, l, e⟩ := fetch_surj s j m
      exact ⟨i, l, by dsimp only [get]; rw [e]; exact g⟩
  · exact fun _ e _ hi l =>
      select_nat P (fun i => f (get i)) hi hs l fun j k =>
        (h _ (filter_all _ => (¡mem) j ¡k)).mono e

private theorem sum_int_range {G : Type} [AddCommMonoid G] (a b : ℤ) (f : ℤ → G) :
    ∑ i ∈ Finset.range (b + 1 - a).toNat, f (a + i) = ∑ j ∈ Finset.Icc a b, f j := by
  refine Finset.sum_bij (fun i _ => a + i) ?_ ?_ ?_ (fun _ _ => rfl)
  · simp only [Finset.mem_range, Finset.mem_Icc]
    omega
  · intros; omega
  · simp only [Finset.mem_range, Finset.mem_Icc]
    exact fun j l => ⟨(j - a).toNat, by omega, by omega⟩

/-- Sum over an integer interval. Only offsets need be known. -/
theorem sum_int_Icc_rel {a b : Var ℤ} {origin : Var ℝ}
    (ha : Comp P W ((a : ℝ) - origin)) (hb : Comp P W ((b : ℝ) - origin))
    (f : Vars (ℤ → E))
    (h : ∀ ⦃U⦄, U ⊒[P] W → ∀ i : Var ℤ, Comp P U ((i : ℝ) - origin) →
      Here U (i ∈ Finset.Icc a b) → Comp P U (f i)) :
    Comp P W (∑ i ∈ Finset.Icc a b, f i) := by
  have d : Comp P W (↑(b + 1 - a) : Var ℝ) :=
    ((hb.add one).sub ha).congr (here_all by dsimp only; push_cast; ring)
  refine (d.toNat.sum_range' (fun i => f (a + i)) ?_).congr (here_all sum_int_range ..)
  intro U e i hi l
  exact h e _ (((ha.mono e).add hi).congr (here_all by dsimp only; push_cast; ring))
    (here_all Finset.mem_Icc.mpr (by have := (¿l); dsimp only at *; omega))

theorem sum_int_Icc {a b : Var ℤ}
    (ha : Comp P W (a : Var ℝ)) (hb : Comp P W (b : Var ℝ))
    (f : Vars (ℤ → E))
    (h : ∀ ⦃U⦄, U ⊒[P] W → ∀ i : Var ℤ, Comp P U (i : Var ℝ) →
      Here U (i ∈ Finset.Icc a b) → Comp P U (f i)) :
    Comp P W (∑ i ∈ Finset.Icc a b, f i) :=
  sum_int_Icc_rel (ha.sub zero) (hb.sub zero) f
    (fun _ e i hi => h e i (hi.congr (here_all sub_zero _)))

private theorem sum_nat_range {G : Type} [AddCommMonoid G] (a b : ℕ) (f : ℕ → G) :
    ∑ i ∈ Finset.range (b + 1 - a), f (a + i) = ∑ j ∈ Finset.Icc a b, f j := by
  refine Finset.sum_bij (fun i _ => a + i) ?_ ?_ ?_ (fun _ _ => rfl)
  · simp only [Finset.mem_range, Finset.mem_Icc]
    omega
  · intros; omega
  · simp only [Finset.mem_range, Finset.mem_Icc]
    exact fun j _ => ⟨j - a, by omega, by omega⟩

theorem nat_sub {a b : Var ℕ}
    (ha : Comp P W (a : Var ℝ)) (hb : Comp P W (b : Var ℝ)) :
    Comp P W (↑(a - b) : Var ℝ) :=
  ((ha.sub hb).max zero).congr (here_all by
    dsimp only
    rcases le_total b a with h | h
    · rw [Nat.cast_sub h, max_eq_left (sub_nonneg.mpr (Nat.cast_le.mpr h))]
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero,
          max_eq_right (sub_nonpos.mpr (Nat.cast_le.mpr h))])

theorem nat_add {a b : Var ℕ}
    (ha : Comp P W (a : Var ℝ)) (hb : Comp P W (b : Var ℝ)) :
    Comp P W (↑(a + b) : Var ℝ) :=
  (ha.add hb).congr (here_all (Nat.cast_add ..).symm)

theorem nat_mul {a b : Var ℕ}
    (ha : Comp P W (a : Var ℝ)) (hb : Comp P W (b : Var ℝ)) :
    Comp P W (↑(a * b) : Var ℝ) :=
  (ha.mul hb).congr (here_all (Nat.cast_mul ..).symm)

theorem nat_div {a b : Var ℕ}
    (ha : Comp P W (a : Var ℝ)) (hb : Comp P W (b : Var ℝ)) :
    Comp P W (↑(a / b) : Var ℝ) :=
  ha.smaller_nat (ha.safe.run.div hb.safe.run) (here_all Nat.div_le_self ..)

theorem nat_mod {a b : Var ℕ}
    (ha : Comp P W (a : Var ℝ)) (hb : Comp P W (b : Var ℝ)) :
    Comp P W (↑(a % b) : Var ℝ) :=
  ha.smaller_nat (ha.safe.run.mod hb.safe.run) (here_all Nat.mod_le ..)

theorem sum_nat_Icc {a b : Var ℕ}
    (ha : Comp P W (a : Var ℝ)) (hb : Comp P W (b : Var ℝ))
    (f : Vars (ℕ → E))
    (h : ∀ ⦃U⦄, U ⊒[P] W → ∀ i : Var ℕ, Comp P U (i : Var ℝ) →
      Here U (i ∈ Finset.Icc a b) → Comp P U (f i)) :
    Comp P W (∑ i ∈ Finset.Icc a b, f i) := by
  refine (((hb.nat_add (nat 1)).nat_sub ha).sum_range' (fun i => f (a + i)) ?_).congr
    (here_all sum_nat_range ..)
  intro U e i hi l
  exact h e _ ((ha.mono e).nat_add hi)
    (here_all Finset.mem_Icc.mpr (by have := (¿l); dsimp only at *; omega))

end Comp

/-! ## Simultaneous choices -/

private theorem min_choice {β : Type} [Nonempty β] (good : β → Prop) (cost : β → ℕ) :
    ∃ x : β, ∀ y, good y → good x ∧ cost x ≤ cost y := by
  classical
  by_cases h : ∃ y, good y
  · have ex : ∃ n : ℕ, ∃ y, good y ∧ cost y = n :=
      let ⟨y, g⟩ := h; ⟨_, y, g, rfl⟩
    obtain ⟨x, g, e⟩ := Nat.find_spec ex
    exact ⟨x, fun y hy => ⟨g, e.trans_le (Nat.find_min' ex ⟨y, hy, rfl⟩)⟩⟩
  · exact ⟨Classical.ofNonempty, fun y hy => (h ⟨y, hy⟩).elim⟩

/-- Choice over a hyper-index, where for each index we need an executable
value with a given property. Internal choice by minimizing program number.
No restriction on the size of the index set. -/
theorem Runs.choice {α : Hy Type} (p : Vars (α → ℕ → Prop))
    (h : ∀ a : Family α, ∃ y : Var ℕ, Runs M W y ∧ Here W (p a y)) :
    ∃ table : Vars (α → ℕ), ∀ a : Family α, Runs M W (table a) ∧ Here W (p a (table a)) := by
  obtain ⟨num, inj⟩ := Countable.exists_injective_nat Program
  have : Nonempty Program := ⟨Program.zero⟩
  let T (i : UIdx) := Program × ℕ × (Query i → ℕ)
  let good [i : UIdx] (a : α) (t : T i) :=
    ∀ [q : Query i], W.active →
      t.2.2 q < M.cap ∧ p a (t.2.2 q) ∧
      (t.2.1 ≤ row → t.1.run M.width W.inputs = t.2.2 q)
  let best [i : UIdx] (a : α) : T i :=
    (min_choice (good a) (fun t => num t.1)).choose
  refine ⟨fun a => (best a).2.2 inferInstance, fun a => ?_⟩
  obtain ⟨y, ⟨b, s, hs, n, tail⟩, g⟩ := h a
  have ok : Ev (good a (best a) ∧ num (best a).1 ≤ num s) :=
    filter_all _ => (min_choice (good a) (fun t => num t.1)).choose_spec
      ⟨s, n, fun _ => y⟩ (fun act => ⟨(¡b) act, (¡g) act, (¡tail) act⟩)
  refine ⟨⟨filter_all _ => fun act => ((¡ok).1 act).1, (best a).1, ?_, (best a).2.1,
    filter_all _ => fun act => ((¡ok).1 act).2.2⟩,
    filter_all _ => fun act => ((¡ok).1 act).2.1⟩
  intro e
  have st : Std M.stage (num (best a).1) :=
    ((hs e).map num).of_le (filter_all _ => (¡ok).2)
  exact (st.map (Function.invFun num)).congr
    (filter_all _ => Function.leftInverse_invFun inj _)

/-- Scalar grid approximation simultaneously (internal family,
errors negligible at every index). -/
theorem Comp.grid_many {α : Hy Type} (f : Vars (α → ℝ))
    (h : ∀ a : Family α, Comp P W (f a)) :
    ∃ q : Vars (α → ℕ), ∀ a : Family α, Runs P W (q a) ∧ Here W (q a < P.cells) ∧
      Neglig P W (f a - P.decode (q a)) := by
  have step (m : Hy ℕ) (hm : Std P.k m) :
      ∀ a : Family α, ∃ i : Var ℕ, Runs P W i ∧
        Here W (i < P.cells ∧ |f a - P.decode i| ≤ P.step m) := by
    intro a
    obtain ⟨i, r, b, n⟩ := (h a).grid
    exact ⟨i, r, b.and (n m hm)⟩
  obtain ⟨m, _, hm, ok⟩ := P.overspill step (by unfold Plan.step; show_local)
  obtain ⟨q, spec⟩ := Runs.choice
    (fun a i => i < P.cells ∧ |f a - P.decode i| ≤ P.step m) ok
  exact ⟨q, fun a => ⟨(spec a).1, (spec a).2.left, neglig_of_step hm (spec a).2.right⟩⟩

namespace CoordSpace

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coords E] [CoordSpace E]

/-- Assemble a vector from coordinates. -/
def assemble (f : Coords.Index E → ℝ) : E :=
  (surj f).choose

theorem get_assemble (f : Coords.Index E → ℝ) (i) :
    Coords.get (assemble f) i = f i :=
  (surj f).choose_spec i

end CoordSpace

/-- Vector with exactly executable rational coordinates. -/
def ExactVec (M : Model) (W : Work) {E : Hy Type} [∀ [UIdx], Coords E] (x : Vars E) : Prop :=
  ∀ i : Family (Option (Coords.Index E)), ExactRat M W (coord0 x i)

@[local_rule]
theorem loc_exactVec (M) {E : Hy Type} [∀ [UIdx], Coords E] :
    Local₂ M.stage (fun W => ExactVec M W (E := E)) := by show_local

section
variable {E : Hy Type}
    [∀ [UIdx], NormedAddCommGroup E] [∀ [UIdx], NormedSpace ℝ E]
    [∀ [UIdx], Coords E] [∀ [UIdx], CoordSpace E]
    {x : Vars E}

theorem ExactVec.feasible (P : Plan) (h : ExactVec P W x)
    (m : ∀ [Point], Active W → ‖x‖ ≲[P.poly] 1) :
    Comp P W x := by
  refine Comp.of_coord fun i => (h i).feasible P (fun a => ?_)
  have b : Ev (|coord0 x i| ≤ ‖x‖) := .of_forall (CoordSpace.coord0_le ..)
  ugrow [b, m a]

theorem neglig_coords
    (h : ∀ i : Family (Option (Coords.Index E)), Neglig P W (coord0 x i)) :
    Neglig P W ‖x‖ := by
  refine .of fun a => ?_
  let i : Family (Option (Coords.Index E)) := (CoordSpace.exists_bound x).choose
  have b : Ev (‖x‖ ≤ 2 * |coord0 x i|) := .of_forall (CoordSpace.exists_bound x).choose_spec
  ugrow [b, (h i).strict a]

theorem Comp.approx_many {α : Hy Type} (f : Vars (α → E))
    (h : ∀ a : Family α, Comp P W (f a)) :
    ∃ g : Vars (α → E), ∀ a : Family α,
      ExactVec P W (g a) ∧ Neglig P W ‖f a - g a‖ := by
  obtain ⟨qs, spec⟩ := grid_many (α := α × Option (Coords.Index E))
    (fun p => coord0 (f p.1) p.2) (fun p => (h p.1).coord p.2)
  let g : Vars (α → E) := fun a =>
    CoordSpace.assemble (fun i => P.decode (qs (a, some i)))
  refine ⟨g, fun a => ?_⟩
  let q : Vars (Option (Coords.Index E) → ℕ) := fun i => qs (a, i)
  let x : Vars E := f a
  let y : Vars E := g a
  have ok (i : Family (Option (Coords.Index E))) :
      ExactRat P W (coord0 y i) ∧ Neglig P W (coord0 (x - y) i) := by
    by_cases e : Ev (i = none)
    · exact ⟨ExactRat.zero.congr (here_all by dsimp only; rw [¡e]; rfl),
        Neglig.zero.congr (here_all by dsimp only; rw [¡e]; rfl)⟩
    · have d : Here W (coord0 y i = P.decode (q i)) := here_all by
        have s := (¡(ev_not.mpr e))
        dsimp only at *
        generalize i = j at s ⊢
        cases j with
        | none => exact (s rfl).elim
        | some j => exact CoordSpace.get_assemble _ j
      obtain ⟨r, b, n⟩ := spec (a, i)
      change Neglig P W (coord0 x i - P.decode (q i)) at n
      exact ⟨(r.decode b).congr (here_all (¿d).symm),
        n.congr (here_all by dsimp only; rw [CoordSpace.coord0_sub, ¿d])⟩
  exact ⟨fun i => (ok i).1, neglig_coords (fun i => (ok i).2)⟩

/-- Vector analogue of scalar `Comp.approx`. -/
theorem Comp.approx_vec (h : Comp P W x) :
    ∃ y : Vars E, ExactVec P W y ∧ Neglig P W ‖x - y‖ :=
  let ⟨g, ok⟩ := approx_many (fun _ : Unit => x) (fun _ => h)
  ⟨g (), ok ()⟩

open CPU in
/-- A computable vector can be promoted to high precision
within negligible error (at original precision). -/
theorem Comp.promote [Session] {p : Precision} (h : Comp (plan p) W x) :
    ∃ y : Vars E, Comp (plan .high) W y ∧ Neglig (plan p) W ‖x - y‖ := by
  obtain ⟨y, r, d⟩ := h.approx_vec
  refine ⟨y, r.feasible (plan .high) (fun a => ?_), d⟩
  have m : ‖y‖ ≲[(plan p).poly] 1 := by
    have : Ev (‖y‖ ≤ ‖x‖ + ‖x - y‖) := filter_all _ =>
      (norm_le_insert' y x).trans (by rw [norm_sub_rev])
    ugrow [this, h.bound_norm a, d.strict a]
  rw [Precision.high_poly]
  exact m.mono p.le_powb

end

/-! ## Products of program-standard length -/

namespace ExactVec

variable {E : Hy Type} [∀ [UIdx], Coords E]
    {x y : Vars E}

theorem congr (h : ExactVec M W x) (e : Here W (x = y)) :
    ExactVec M W y :=
  fun i => (h i).congr (here_all by dsimp only; rw [¿e])

theorem fixed {K : Type} [Coords K] {z : Var K}
    (h : ∀ i : Coords.Index K, ExactRat M W (Coords.get z i)) :
    ExactVec M W z := by
  intro i
  obtain ⟨i₀, e⟩ := exists_constant i
  have r : ExactRat M W (coord0 z i₀) := by
    cases i₀ with
    | none => exact .zero
    | some j => exact h j
  exact r.congr (here_all by dsimp only; rw [¡e])

theorem real {a : Var ℝ} : ExactVec M W a ↔ ExactRat M W a :=
  ⟨fun h => h (some ()), fun r => fixed (fun _ => r)⟩

theorem complex {a : Var ℂ} :
    ExactVec M W a ↔ ExactRat M W a.re ∧ ExactRat M W a.im :=
  ⟨fun h => ⟨h (some false), h (some true)⟩,
    fun g => fixed (fun | false => g.1 | true => g.2)⟩

end ExactVec

/-- Exactly executable multiplication. -/
class ExactMul (K : Type) [Monoid K] [Coords K] : Prop where
  one {M : Model} {W : Work} : ExactVec M W (1 : Var K)
  mul {M : Model} {W : Work} {a b : Var K} :
    ExactVec M W a → ExactVec M W b → ExactVec M W (a * b)

instance : ExactMul ℝ where
  one := ExactVec.real.mpr .one
  mul a b := ExactVec.real.mpr ((ExactVec.real.mp a).mul (ExactVec.real.mp b))

instance : ExactMul ℂ where
  one := ExactVec.complex.mpr ⟨.one, .zero⟩
  mul a b :=
    let ⟨ar, ai⟩ := ExactVec.complex.mp a
    let ⟨br, bi⟩ := ExactVec.complex.mp b
    ExactVec.complex.mpr
      ⟨((ar.mul br).sub (ai.mul bi)).congr (here_all (Complex.mul_re ..).symm),
       ((ar.mul bi).add (ai.mul br)).congr (here_all (Complex.mul_im ..).symm)⟩

variable {ι : Hy Type} [∀ [UIdx], Nonempty ι] {K : Type}

theorem ExactVec.prod_std [CommMonoid K] [Coords K] [ExactMul K]
    (s : Family (Finset ι)) (hs : Std M.stage s.card) (f : Vars (ι → K))
    (h : ∀ i : Family ι, Ev (i ∈ s) → ExactVec M W (f i)) :
    ExactVec M W (∏ i ∈ s, f i) := by
  have loc : Local M.stage (fun n : Hy ℕ =>
      ∀ t : Family (Finset ι), Ev (t.card = n) → Ev (t ⊆ s) →
        ExactVec M W (∏ i ∈ t, f i)) := by show_local
  refine loc.induction ?_ ?_ _ hs s (.of_forall rfl) (.of_forall (fun m => m))
  · exact fun _ e _ => ExactMul.one.congr (here_all by
      dsimp only
      rw [Finset.card_eq_zero.mp ¡e, Finset.prod_empty])
  · intro n _ ih t size sub
    classical
    have : Ev (∃ i, i ∈ t) := size.mono fun e =>
      Finset.card_pos.mp (e.symm ▸ Nat.succ_pos _)
    obtain ⟨i, m⟩ := ev_exists'.mp this
    have e : Ev ((t.erase i).card = n) := filter_all _ => by
      dsimp only at *
      rw [Finset.card_erase_of_mem ¡m, ¡size, Nat.add_sub_cancel]
    exact (ExactMul.mul (h i (filter_all _ => (¡sub) ¡m))
      (ih _ e (filter_all _ => (Finset.erase_subset ..).trans ¡sub))).congr
        (here_all Finset.mul_prod_erase _ _ ¡m)

variable [NormedField K]

private theorem prod_le {α : Type} (s : Finset α) (f : α → K) :
    ‖∏ i ∈ s, f i‖ ≤ ∏ i ∈ s, max 1 ‖f i‖ := by
  rw [norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => le_max_right ..)

private theorem prod_error {α : Type} (s : Finset α) (f g : α → K)
    (δ : ℝ) (hδ : 0 ≤ δ) (l : δ ≤ 1) (h : ∀ i ∈ s, ‖f i - g i‖ ≤ δ) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤
      δ * 3 ^ s.card * ∏ i ∈ s, max 1 ‖f i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hδ
  | @insert i s ni ih =>
    let u := max 1 ‖f i‖
    let v := (3 : ℝ) ^ s.card
    let R := ∏ j ∈ s, max 1 ‖f j‖
    let F := ∏ j ∈ s, f j
    let G := ∏ j ∈ s, g j
    have I : ‖F - G‖ ≤ δ * v * R :=
      ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    have d := h i (Finset.mem_insert_self ..)
    have pu : 1 ≤ u := le_max_left ..
    have pv : 1 ≤ v := one_le_pow₀ (by norm_num)
    have b : ‖g i‖ ≤ 2 * u := by
      linarith only [norm_le_insert' (g i) (f i), norm_sub_rev (f i) (g i), d, l, pu,
        show ‖f i‖ ≤ u from le_max_right ..]
    simp only [Finset.prod_insert ni, Finset.card_insert_of_notMem ni, pow_succ]
    change ‖f i * F - g i * G‖ ≤ δ * (v * 3) * (u * R)
    have le : ‖f i - g i‖ ≤ u * v * δ :=
      d.trans (le_mul_of_one_le_left hδ (one_le_mul_of_one_le_of_one_le pu pv))
    calc
      _ ≤ ‖f i - g i‖ * ‖F‖ + ‖g i‖ * ‖F - G‖ := by
        rw [← norm_mul, ← norm_mul,
          show f i * F - g i * G = (f i - g i) * F + g i * (F - G) by ring]
        exact norm_add_le ..
      _ ≤ (u * v * δ) * R + (2 * u) * (δ * v * R) :=
        add_le_add
          (mul_le_mul le (prod_le s f) (norm_nonneg _) ((norm_nonneg _).trans le))
          (mul_le_mul b I (norm_nonneg _) ((norm_nonneg _).trans b))
      _ = _ := by ring

private theorem prod_error_hy (P : Plan) [Point]
    (s : Family (Finset ι)) (hs : Std P.stage s.card)
    (f g : Family (ι → K))
    (m : (∏ i ∈ s, max 1 ‖f i‖) ≲[P.poly] 1)
    (h : ∀ i : Family ι, Ev (i ∈ s) → ‖f i - g i‖ ≺[P.poly] 1) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≺[P.poly] 1 := by
  by_cases ne : Ev s.Nonempty
  · have : Ev (∃ j ∈ s, ∀ i ∈ s, ‖f i - g i‖ ≤ ‖f j - g j‖) :=
      ne.mono (fun t => Finset.exists_max_image s _ t)
    obtain ⟨j, ok⟩ := ev_exists'.mp this
    have d := h j (ok.mono And.left)
    have l : Ev (‖f j - g j‖ ≤ 1) := by ugrow [d]
    have : Ev (‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤
        ‖f j - g j‖ * 3 ^ s.card * ∏ i ∈ s, max 1 ‖f i‖) :=
      filter_all _ => prod_error s f g _ (norm_nonneg _) ¡l (¡ok).2
    ugrow [this, m, d, P.std_bound (hs.map ((3 : ℝ) ^ ·))]
  · have : Ev (‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ = 0) :=
      (ev_not.mpr ne).mono (fun e => by simp [Finset.not_nonempty_iff_eq_empty.mp e])
    ugrow [this]

variable [NormedSpace ℝ K] [Coords K] [CoordSpace K] [ExactMul K]

/-- Product of program-standardly many computable scalars, assuming
the product of max norms (norms floored by 1) is moderate. -/
theorem Comp.prod_std (s : Family (Finset ι)) (hs : Std P.stage s.card)
    (f : Vars (ι → K))
    (h : ∀ i : Family ι, Ev (i ∈ s) → Comp P W (f i))
    (m : ∀ [Point], Active W → (∏ i ∈ s, Max.max 1 ‖f i‖) ≲[P.poly] 1) :
    Comp P W (∏ i ∈ s, f i) := by
  classical
  let u : Vars (ι → K) := fun i => if i ∈ s then f i else 0
  have hu (i : Family ι) : Comp P W (u i) := by
    by_cases e : Ev (i ∈ s)
    · exact (h i e).congr (here_all (ite_eq_left ¡e).symm)
    · exact zero.congr (here_all (ite_eq_right ¡(ev_not.mpr e)).symm)
  obtain ⟨g, r⟩ := approx_many u hu
  have err [Point] (a : Active W) :
      ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≺[P.poly] 1 := by
    refine prod_error_hy P s hs f g (m a) (fun i e => ?_)
    have : Ev (‖f i - g i‖ = ‖u i - g i‖) :=
      filter_all _ => by dsimp only [u]; rw [ite_eq_left ¡e]
    ugrow [this, (r i).2.strict a]
  refine ((ExactVec.prod_std s hs g (fun i _ => (r i).1)).feasible P (fun a => ?_)).close err
  have b : Ev (‖∏ i ∈ s, g i‖ ≤
      (∏ i ∈ s, Max.max 1 ‖f i‖) + ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖) :=
    filter_all _ => (norm_le_insert' _ _).trans (add_le_add (prod_le s f) (norm_sub_rev ..).le)
  ugrow [b, m a, err a]

/-- Raising to a program-standard power. -/
theorem Comp.pow_stage {x : Var K} (hx : Comp P W x) {n : Hy ℕ} (hn : Std P.stage n)
    (m : ∀ [Point], Active W → ‖x ^ n‖ ≲[P.poly] 1) :
    Comp P W (x ^ n) := by
  refine (prod_std (Finset.range n) (by simpa only [Finset.card_range]) (fun _ => x)
    (fun _ _ => hx) (fun a => ?_)).congr (here_all by simp)
  have e : Ev ((∏ _i ∈ Finset.range n, Max.max 1 ‖x‖) ≤ 1 + ‖x ^ n‖) :=
    filter_all _ => by
      rw [Finset.prod_const, Finset.card_range]
      rcases le_total 1 ‖x‖ with h | h
      · rw [max_eq_right h, norm_pow]
        exact le_add_of_nonneg_left zero_le_one
      · rw [max_eq_left h, one_pow]
        exact le_add_of_nonneg_right (norm_nonneg _)
  have p : Ev (0 ≤ ∏ _i ∈ Finset.range n, Max.max 1 ‖x‖) :=
    .of_forall (Finset.prod_nonneg (fun _ _ => zero_le_one.trans (le_max_left ..)))
  ugrow [e, p, m a]

/-- A convenient bound for use with `Comp.prod_std`. E.g., factors bounded
in a subpower budget and set size standard at the same level. -/
theorem prod_bound (s : Family (Finset ι)) (f : Family (ι → ℝ))
    {b : Budget} (powers : ∀ ⦃x : Hy ℝ⦄, x ≲[b] 1 → x ^ s.card ≲[b] 1)
    (h : ∀ i : Family ι, Ev (i ∈ s) → f i ≲[b] 1) :
    (∏ i ∈ s, f i) ≲[b] 1 := by
  by_cases ne : Ev s.Nonempty
  · have : Ev (∃ j ∈ s, ∀ i ∈ s, |f i| ≤ |f j|) :=
      ne.mono (fun t => Finset.exists_max_image s _ t)
    obtain ⟨j, ok⟩ := ev_exists'.mp this
    have bound : |f j| ≲[b] 1 := by ugrow [h j (ok.mono And.left)]
    have : Ev (|∏ i ∈ s, f i| ≤ |f j| ^ s.card) := ok.mono fun g => by
      rw [Finset.abs_prod, ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) g.2
    ugrow [this, powers bound]
  · have : Ev (∏ i ∈ s, f i = 1) :=
      (ev_not.mpr ne).mono (fun e => by simp [Finset.not_nonempty_iff_eq_empty.mp e])
    ugrow [this]

end Feas

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
