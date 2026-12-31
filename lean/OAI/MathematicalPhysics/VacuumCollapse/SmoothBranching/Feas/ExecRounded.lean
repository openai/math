module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecResidual

/-!
# Rounded iteration

For Vm ODEs (including short rays) and similar long computations.
We can step with (negligibly) approximate answers. At each step, we round to
the internal grid. Thus for instance, taking `D` steps, with the increment
specified in units of `1/D`, the *scaled increment* also has negligible
error. And we can pack the whole vector into a word.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped FilterAll Ultra.Grow Ultra.LocalTactic
open Ultra

variable {M : Model} {P : Plan} {U W : Work}

theorem Flag.all_std {ι : Hy Type}
    [∀ [UIdx], Nonempty ι] [∀ [UIdx], Fintype ι]
    (size : Std M.stage (Fintype.card ι))
    (p : Vars (ι → Prop)) (h : ∀ i : Family ι, Flag M W (p i)) :
    Flag M W (∀ i, p i) := by
  have loc : Local M.stage (fun n : Hy ℕ =>
      ∀ s : Family (Finset ι), Ev (s.card = n) → Flag M W (∀ i ∈ s, p i)) := by show_local
  refine (loc.induction ?_ ?_ _ size Finset.univ (.of_forall (Finset.card_univ))).congr
    (here_all by simp)
  · exact fun s e => Flag.of_here (here_all by dsimp only; rw [Finset.card_eq_zero.mp ¡e]; simp)
  · intro n _ ih s e
    classical
    have : Ev (∃ i, i ∈ s) := e.mono fun a => Finset.card_pos.mp (a.symm ▸ Nat.succ_pos _)
    obtain ⟨i, m⟩ := ev_exists'.mp this
    have e' : Ev ((s.erase i).card = n) := filter_all _ => by
      dsimp only at *
      rw [Finset.card_erase_of_mem ¡m, ¡e, Nat.add_sub_cancel]
    exact ((h i).and (ih _ e')).congr (here_all by
      dsimp only
      rw [← Finset.forall_mem_insert, Finset.insert_erase ¡m])

section
variable {ι : Hy Type} {L : Family (Listing ι)}

private theorem dim_size (size : Std M.stage L.n) :
    Here W (L.n ≤ M.base ^ 6) :=
  here_all (¡(M.lt_base size)).le.trans (Nat.le_self_pow (by decide) _)

theorem Runs.digit_std {u : Var ℕ}
    (h : Runs M W u) (size : Std M.stage L.n) (i : Family ι) :
    Runs M W (L.digit M.cells u i) :=
  h.digit (.std (size.of_le (.of_forall (L.rank_lt i).le))) (dim_size size)

variable [∀ [UIdx], Nonempty ι] [∀ [UIdx], Fintype ι]

theorem pack (L : Family (Listing ι)) (size : Std M.stage L.n)
    (x : Vars (ι → ℕ)) (hx : ∀ i : Family ι, Runs M W (x i))
    (bound : Here W (∀ i, x i < M.cells)) :
    ∃ u : Var ℕ, Runs M W u ∧ Here W (∀ i, L.digit M.cells u i = x i) := by
  obtain ⟨u, r, e⟩ := search_exact (fun v => ∀ i, L.digit M.cells v i = x i)
    (fun _ d _ rv => Flag.all_std (size.congr (.of_forall L.card.symm)) _
      (fun i => (rv.digit_std size i).eq ((hx i).mono d)))
  exact ⟨u, r, here_all (¿e) (by
    obtain ⟨v, b, a⟩ := L.realize x (¿bound)
    exact ⟨v, b.trans ((¡M.fits) _ ¿(dim_size size)), a⟩)⟩

end

variable {E : Hy Type}
    [∀ [UIdx], NormedAddCommGroup E] [∀ [UIdx], NormedSpace ℝ E]
    [∀ [UIdx], Coords E] [∀ [UIdx], CoordSpace E]

theorem ExactVec.add {x y : Vars E} (a : ExactVec M W x) (b : ExactVec M W y) :
    ExactVec M W (x + y) :=
  fun i => ((a i).add (b i)).congr (here_all (CoordSpace.coord0_add ..).symm)

theorem ExactVec.smul {x : Vars E} {q : Var ℝ} (b : ExactVec M W x) (a : ExactRat M W q) :
    ExactVec M W (q • x) :=
  fun i => (a.mul (b i)).congr (here_all (CoordSpace.coord0_smul ..).symm)

private structure Decoder (P : Plan) (read : Vars (ℕ → E)) : Prop where
  exact_of {U : Work} (v : Var ℕ) : Runs P U v → ExactVec P U (read v)
  round {U : Work} (x : Vars E) : ExactVec P U x → Modest P U ‖x‖ →
    ∃ v : Var ℕ, Runs P U v ∧ Here U (‖read v - x‖ ≤ 2 * P.mesh)

private theorem decoder (P : Plan) (s : SmallDim P E) :
    ∃ read : Vars (ℕ → E), Decoder P read := by
  let : ∀ [UIdx], Fintype (Option (Coords.Index E)) := Fintype.ofFinite _
  let L : Family (Listing (Option (Coords.Index E))) := Listing.fixed _
  have size : Std P.stage L.n := s.option
  let read : Vars (ℕ → E) := fun v =>
    CoordSpace.assemble (fun i => P.decode (L.digit P.cells v (some i)))
  refine ⟨read, ?_, ?_⟩
  · intro U v rv i
    have d := (rv.digit_std size i).decode (here_all Nat.mod_lt _ ¡P.cells_pos)
    refine (ExactRat.ite (.fixed (i.isSome = true)) d .zero).congr (here_all ?_)
    change (if i.isSome = true then P.decode (L.digit P.cells v i) else 0) = coord0 (read v) i
    cases i with
    | some j => exact (CoordSpace.get_assemble (fun i => P.decode (L.digit P.cells v (some i))) j).symm
    | none => rfl
  · intro U x hx m
    have b : Here U (∀ i,
        P.quant (coord0 x i) < P.cells ∧
        |coord0 x i - P.decode (P.quant (coord0 x i))| ≤ P.mesh) :=
      here_all fun i => (¡P.quant_ok) _
        ((CoordSpace.coord0_le ..).trans ((le_abs_self _).trans ¿m.abs_le_D))
    obtain ⟨v, r, e⟩ := pack L size (fun i => P.quant (coord0 x i)) (fun i => (hx i).quant.run)
      (here_all fun i => ((¿b) i).1)
    exact ⟨v, r, here_all CoordSpace.bound _ _ (¡P.mesh_pos).le (fun i => by
      change |coord0 (read v - x) (some i)| ≤ _
      rw [CoordSpace.coord0_sub, abs_sub_comm]
      dsimp only [read, coord0, Option.elim]
      rw [CoordSpace.get_assemble, (¿e) _]
      exact ((¿b) (some i)).2)⟩

private theorem Decoder.step {read : Vars (ℕ → E)} (dec : Decoder P read)
    (x : Vars E) (hx : ExactVec P W x) (bx : Modest P W ‖x‖)
    {d : Var ℝ} (hd : ExactRat P W d)
    (bd : Here W (1 ≤ d ∧ d ≤ P.D))
    (f : Vars E) (c : Comp P W f) :
    ∃ v : Var ℕ, Runs P W v ∧ Neglig P W ‖d • (read v - x) - f‖ := by
  obtain ⟨g, r, b⟩ := c.approx_vec
  have cg : Comp P W g := c.close (fun a => by simpa only [norm_sub_rev] using b.strict a)
  let y : Vars E := x + d⁻¹ • g
  have by' : Modest P W ‖y‖ := by
    refine .of fun a => ?_
    have : Ev (‖y‖ ≤ ‖x‖ + |d⁻¹| * ‖g‖) :=
      filter_all _ => (norm_add_le ..).trans (by rw [norm_smul, Real.norm_eq_abs])
    ugrow [this, bx.bound a, bd.ev a, cg.bound_norm a]
  obtain ⟨v, rv, e⟩ := dec.round y (hx.add (r.smul hd.inv)) by'
  refine ⟨v, rv, .of fun a => ?_⟩
  have : Ev (‖d • (read v - x) - f‖ ≤ |d| * ‖read v - y‖ + ‖f - g‖) :=
    filter_all _ => by
      dsimp only
      rw [norm_sub_rev f g]
      refine (norm_sub_le_norm_sub_add_norm_sub _ g _).trans ?_
      have nz : d ≠ 0 := (zero_lt_one.trans_le (¡(bd.ev a)).1).ne'
      dsimp only [y]
      rw [←Real.norm_eq_abs, ←norm_smul, ←sub_sub, smul_sub _ (_ - _), smul_inv_smul₀ nz]
  have e' := e.ev a
  unfold Model.mesh at e'
  ugrow [this, e', bd.ev a, P.strict_D, b.strict a]

private theorem Decoder.init {read : Vars (ℕ → E)} (dec : Decoder P read)
    (x : Vars E) (c : Comp P W x) :
    ∃ v : Var ℕ, Runs P W v ∧ Neglig P W ‖read v - x‖ := by
  simpa only [sub_zero, one_smul] using dec.step 0
    (fun i => ExactRat.zero.congr (here_all (CoordSpace.coord0_zero i).symm))
    (by simpa only [norm_zero] using (Comp.zero (P := P) (W := W)).modest)
    .one (.of (fun _ => filter_all _ => ⟨le_rfl, (¡P.huge_D.one_lt).le⟩)) x c

variable {n : Var ℕ}

/-- Build an approximate trajectory by rounded iteration.

The increment is specified after multiplying by `d`, e.g. the inverse
time step. Scaled increment error negligible along the trajectory,
provided the iterates are in the given domain; only ask for
computability on that domain.
-/
theorem iterate_approx (P : Plan) (s : SmallDim P E) (hn : Runs P W n)
    {d : Var ℝ} (hd : ExactRat P W d) (bd : Here W (1 ≤ d ∧ d ≤ P.D))
    {x : Vars E} (c : Comp P W x)
    (S : Vars (ℕ → Set E)) (f : Vars (ℕ → E → E))
    (bound : ∀ [Point], Active W → ∀ (i : Hy ℕ) (y : Family E), Ev (i < n) → Ev (y ∈ S i) → ‖y‖ ≲[P.poly] 1)
    (step : ∀ ⦃U⦄, U ⊒[P] W → ∀ (i : Var ℕ) (y : Vars E),
      Runs P U i → Here U (i < n) → Comp P U y → Here U (y ∈ S i) → Comp P U (f i y)) :
    ∃ (v : Vars (ℕ → E)) (δ : Var ℝ),
      ExactVec P W (v n) ∧ Neglig P W ‖v 0 - x‖ ∧ Neglig P W δ ∧
      Here W (∀ i < n, v i ∈ S i → ‖d • (v (i + 1) - v i) - f i (v i)‖ ≤ δ) := by
  obtain ⟨read, dec⟩ := decoder P s
  obtain ⟨start, h, b⟩ := dec.init x c
  have go (m : Hy ℕ) (hm : Std P.k m) :
      ∃ z : Var (ℕ → ℕ), Runs P W (z n) ∧
        Here W (z 0 = start ∧ ∀ i < n, read (z i) ∈ S i →
          ‖d • (read (z (i + 1)) - read (z i)) - f i (read (z i))‖ ≤ P.step m) := by
    apply walk_to (fun i k => read k ∈ S i)
      (fun i k l => ‖d • (read l - read k) - f i (read k)‖ ≤ P.step m) hn h
    intro U e i k hi hk hil ok
    have ex := dec.exact_of k hk
    have bx : Modest P U ‖read k‖ := .of fun a => bound (a.up e) i _ (hil.ev a) (ok.ev a)
    obtain ⟨l, r, err⟩ := dec.step _ ex bx (hd.mono e) (bd.mono e) _
      (step e i _ hi hil (ex.feasible P bx.bound) ok)
    exact ⟨l, r, here_all (le_abs_self _).trans ¿(err m hm)⟩
  obtain ⟨m, _, hm, z, r, hz⟩ := P.overspill go (by unfold Plan.step; show_local)
  refine ⟨fun i => read (z i), P.step m, dec.exact_of _ r, b.congr ?_, neglig_of_step hm ?_, hz.right⟩
  · exact here_all by dsimp only; rw [(¿hz).1]
  · exact here_all (abs_of_pos ¡(P.step_pos m)).le

private theorem bootstrap (p : Hy (ℕ → Prop)) (k : Hy ℕ)
    (h : ∀ j : Hy ℕ, Ev (j ≤ k) → Ev (∀ i < j, p i) → Ev (p j)) :
    Ev (∀ i ≤ k, p i) := by
  have : Ev (∀ j ≤ k, (∀ i < j, p i) → p j) :=
    ev_forall.mpr fun j => ev_imp.mpr fun hj => ev_imp.mpr (h j hj)
  exact filter_all _ => by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih => exact fun hj => (¡this) j hj (fun i hi => ih i hi (hi.le.trans hj))

/-- Endpoint computability via rolled-out iteration.

The state sequence `u` is moderate. We have a rule `f` for the
scaled increment, computable in a small tube, and an analytic stability
hypothesis: on each prefix, a trajectory that starts negligibly
close, stays in the tube (up to, but not including, the prefix endpoint),
and solves with negligible scaled errors has negligible endpoint error.

We can then compute the quoted endpoint. -/
theorem Comp.roll (P : Plan) (dim : SmallDim P E) (hn : Runs P W n)
    {d : Var ℝ} (hd : ExactRat P W d) (bd : Here W (1 ≤ d ∧ d ≤ P.D))
    (u : Vars (ℕ → E)) (init : Comp P W (u 0))
    (f : Vars (ℕ → E → E))
    (bound : ∀ [Point], Active W → ∀ i : Hy ℕ, Ev (i ≤ n) → ‖u i‖ ≲[P.poly] 1)
    (step : ∀ ⦃U⦄, U ⊒[P] W → ∀ (i : Var ℕ) (y : Vars E),
      Runs P U i → Here U (i < n) → Comp P U y →
      Here U (‖y - u i‖ ≤ (P.base : ℝ)⁻¹) → Comp P U (f i y))
    (stable : ∀ [Point], Active W → ∀ (j : Hy ℕ) (v : Family (ℕ → E)),
      Ev (j ≤ n) → ‖v 0 - u 0‖ ≺[P.poly] 1 →
      Ev (∀ i < j, ‖v i - u i‖ ≤ (P.base : ℝ)⁻¹) →
      (∀ i : Hy ℕ, Ev (i < j) → ‖d • (v (i + 1) - v i) - f i (v i)‖ ≺[P.poly] 1) →
      ‖v j - u j‖ ≺[P.poly] 1) :
    Comp P W (u n) := by
  obtain ⟨v, δ, r, b, small, h⟩ := iterate_approx P dim hn hd bd init
    (fun i => {y | ‖y - u i‖ ≤ (P.base : ℝ)⁻¹}) f (by
      intro _ a i y hi hy
      change Ev (‖y - u i‖ ≤ (P.base : ℝ)⁻¹) at hy
      have : Ev (‖y‖ ≤ ‖y - u i‖ + ‖u i‖) := .of_forall (norm_le_norm_sub_add ..)
      ugrow [this, hy, bound a i (hi.mono fun g => g.le), P.same_base]) step
  have close [Point] (a : Active W) : ‖v n - u n‖ ≺[P.poly] 1 := by
    let p : Hy (ℕ → Prop) := fun i => ‖v i - u i‖ ≤ (P.base : ℝ)⁻¹
    have near (j : Hy ℕ) (hj : Ev (j ≤ n)) (prior : Ev (∀ i < j, p i)) : ‖v j - u j‖ ≺[P.poly] 1 := by
      refine stable a j v hj (b.strict a) prior (fun i hi => ?_)
      have : Ev (‖d • (v (i + 1) - v i) - f i (v i)‖ ≤ δ) :=
        filter_all _ => (¡(h.ev a)) i (lt_of_lt_of_le ¡hi ¡hj) ((¡prior) i ¡hi)
      ugrow [this, small.strict a]
    have ok := bootstrap p n (fun j hj prior => by
      unfold p
      ugrow [near j hj prior, P.same_base, P.huge.pos])
    exact near n (.of_forall le_rfl) (filter_all _ => fun i hi => (¡ok) i hi.le)
  refine (r.feasible P (fun a => ?_)).close (fun a => by simpa only [norm_sub_rev] using close a)
  have : Ev (‖v n‖ ≤ ‖v n - u n‖ + ‖u n‖) := .of_forall (norm_le_norm_sub_add ..)
  ugrow [this, close a, bound a n (.of_forall le_rfl)]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas
