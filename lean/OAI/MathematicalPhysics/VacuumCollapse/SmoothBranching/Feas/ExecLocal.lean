module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecArithmetic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Local

/-!
# FEAS locality, closure, and dispatch

* `Local` rules: exact predicates at the program level, approximate
  predicates at the precision level.
* Uses of induction (powers, dispatch).
* `Comp.closed`: we can approximate separately by accuracy. There
  are important consequences even for exact `Runs` results: e.g.
  existence of executable outputs that hit a tolerance for each
  accuracy threshold suffices to find an executable output that
  hits all thresholds, via overspill (`Plan.overspill`).
* `Comp.dispatch`: glue over as many cases as standard at the program
  level. Useful e.g. when we have an algorithm (or even different
  proof) for each possibility for a varying discrete parameter, and
  want one algorithm that handles all possibilities.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped FilterAll Ultra.LocalTactic
open Ultra

variable {M : Model} {P : Plan} {U W : Work}

/-! ## Locality -/

@[local_rule]
theorem loc_ref (M) : Local₂ M.stage (Ref M) := by show_local

@[local_rule]
theorem loc_runs (M) : Local₂ M.stage (Runs M) := by show_local

@[local_rule]
theorem loc_flag (M) : Local₂ M.stage (Flag M) := by show_local

@[local_rule]
theorem loc_safe (M) : Local₂ M.stage (Safe M) := by show_local

@[local_rule]
theorem loc_exact (M) : Local₂ M.stage (ExactRat M) := by show_local

@[local_rule]
theorem loc_modest (P) : Local₂ P.k (Modest P) := by show_local

@[local_rule]
theorem loc_neglig (P) : Local₂ P.k (Neglig P) := by show_local

@[local_rule]
theorem loc_computed (P) : Local₂ P.k (Computed P) := by
  show_local
  exact P.early.le

@[local_rule]
theorem loc_comp (P) {E : Hy Type} [∀ [UIdx], Coords E] :
    Local₂ P.k (fun W => Comp P W (E := E)) := by
  show_local

/-! ## Closure -/

variable {x : Var ℝ}

/-- Overspill to an accuracy beyond all required. -/
theorem Plan.overspill (P : Plan) {success : Hy ℕ → Prop}
    (h : ∀ m : Hy ℕ, Std P.k m → success @m)
    (loc : Local P.stage success) :
    ∃ m : Hy ℕ, Std P.stage m ∧ ¬Std P.k m ∧ success m := by
  by_contra bad
  have base := h _ (.const 0)
  refine bad ⟨fresh P.k, std_fresh P.early, not_std_fresh,
    loc.induction base ?_ _ (std_fresh P.early)⟩
  intro m hm ih
  have : Std P.k m := by_contra fun nh => bad ⟨m, hm, nh, ih⟩
  exact h _ (this.map Nat.succ)

theorem neglig_of_step {m : Hy ℕ} (hm : ¬Std P.k m)
    (b : Here W (|x| ≤ P.step m)) :
    Neglig P W x :=
  fun _ hn =>
    let he := P.step_anti ((not_std_iff.mp hm _ hn).mono le_of_lt)
    here_all le_trans ¿b ¡he

namespace Comp
open scoped Ultra.Grow

/-- Exact approximations separately by accuracy suffice. -/
theorem closed_exact (mod : Modest P W x)
    (h : ∀ m : Hy ℕ, Std P.k m →
      ∃ y : Var ℝ, ExactRat P W y ∧ Here W (|x - y| ≤ P.step m)) :
    Comp P W x := by
  obtain ⟨_, _, hm, y, r, b⟩ := P.overspill h (by unfold Plan.step; show_local)
  exact comp_real.mpr ⟨mod, y, r, neglig_of_step hm b⟩

theorem closed_real
    (h : ∀ m : Hy ℕ, Std P.k m →
      ∃ y : Var ℝ, Comp P W y ∧ ∀ [Point], Active W → x - y ≲ P.step m) :
    Comp P W x := by
  apply closed_exact
  · obtain ⟨y, hy, d⟩ := h _ (.const 0)
    exact .of fun a => by ugrow [P.same_step (.const 0), d a, hy.bound a]
  · intro m hm
    obtain ⟨y, hy, d⟩ := h _ (hm.map (· + 1))
    obtain ⟨z, r, ne⟩ := hy.approx
    refine ⟨z, r, .of fun a => ?_⟩
    have : Ev (x - z = (x - y) + (y - z)) := .of_forall (sub_add_sub_cancel ..).symm
    ugrow [this, d a, ne.strict a, P.step_succ m, P.same_step hm, (P.step_pos m).ev]

variable {E : Hy Type}
    [∀ [UIdx], NormedAddCommGroup E] [∀ [UIdx], NormedSpace ℝ E]
    [∀ [UIdx], Coords E] [∀ [UIdx], CoordSpace E]

/-- Closure under approximation by computable quantities. -/
theorem closed {v : Vars E}
    (h : ∀ m : Hy ℕ, Std P.k m →
      ∃ w : Vars E, Comp P W w ∧ ∀ [Point], Active W → ‖v - w‖ ≲ P.step m) :
    Comp P W v := by
  refine of_coord fun i => closed_real fun m hm => ?_
  obtain ⟨w, hw, d⟩ := h m hm
  refine ⟨_, hw.coord i, fun a => ?_⟩
  have : Ev (|coord0 v i - coord0 w i| ≤ ‖v - w‖) :=
    filter_all _ => (CoordSpace.coord0_sub v w i) ▸ CoordSpace.coord0_le (v - w) i
  ugrow [this, d a]

end Comp

/-! ## Powers -/

theorem ExactRat.pow (h : ExactRat M W x) {n : Hy ℕ} (hn : Std M.stage n) :
    ExactRat M W (x ^ n) := by
  have loc : Local M.stage (fun k : Hy ℕ => ExactRat M W (x ^ k)) := by
    show_local
  exact loc.induction (one.congr (here_all (pow_zero _).symm))
    (fun _ _ ih => (ih.mul h).congr (here_all (pow_succ ..).symm)) n hn

theorem Comp.pow_std {K : Type} [NormedField K] [Coords K] [CompField K]
    {z : Var K} (h : Comp P W z) {n : Hy ℕ} (hn : Std P.k n) :
    Comp P W (z ^ n) := by
  have loc : Local P.k (fun k : Hy ℕ => Comp P W (z ^ k)) := by
    show_local
  exact loc.induction (kone.congr (here_all (pow_zero _).symm))
    (fun _ _ ih => (ih.kmul h).congr (here_all (pow_succ ..).symm)) n hn

private theorem zpow_split {K : Type} [NormedField K] (x : K) (i : ℤ) :
    x ^ i.toNat * x⁻¹ ^ (-i).toNat = x ^ i := by
  rcases i with n | n
  · simp
  · simp

theorem ExactRat.zpow (h : ExactRat M W x) {i : Hy ℤ} (hi : Std M.stage i) :
    ExactRat M W (x ^ i) :=
  ((h.pow (hi.map Int.toNat)).mul (h.inv.pow (hi.map (fun i => (-i).toNat)))).congr
    (here_all zpow_split ..)

theorem Comp.zpow_std {K : Type} [NormedField K] [Coords K] [CompField K]
    {z : Var K} (h : Comp P W z) {i : Hy ℤ} (hi : Std P.k i)
    (sep : ∀ [Point], Active W → 1 ≲[P.poly] ‖z‖) :
    Comp P W (z ^ i) :=
  ((h.pow_std (hi.map Int.toNat)).kmul
    ((h.kinv sep).pow_std (hi.map (fun i => (-i).toNat)))).congr
      (here_all zpow_split ..)

/-! ## Dispatch -/

variable {i : Var ℕ} {n : Hy ℕ}

theorem Here.on_cut {p : Var Prop} (h : Here W p) (q : Var Prop) :
    Here (cut W q) p :=
  filter_all _ => fun a => (¡h) a.1

/-- Some activity. -/
def HasActive (W : Work) : Prop := ∃ _ : Point, Active W

theorem Here.vacuous (h : ¬HasActive W) {p : Var Prop} : Here W p :=
  .of fun a => (h ⟨_, a⟩).elim

theorem HasActive.ev {p : Hy Prop} (hl : HasActive W) (h : Here W p) : Ev p := by
  obtain ⟨a, h'⟩ := hl
  exact h.ev h'

variable {α β : Hy Type} {v : Vars α} {w : Vars β}

/-- A variable has few choices, accessible to the program.
`Std` size of the set of possibilities; can test equality to
each possible value. -/
def Few (M : Model) (W : Work) {α : Hy Type} (v : Vars α) : Prop :=
  (∃ s : Family (Finset α), Std M.stage s.card ∧ Here W (v ∈ s)) ∧
  ∀ x : Family α, Flag M W (v = x)

@[local_rule]
theorem loc_few (M) {α : Hy Type} :
    Local₂ M.stage (fun W => Few M W (α := α)) := by
  show_local

/-- Dispatch: it suffices to prove the result on each live slice
`v = a`, for a local result that is trivial on empty workloads,
can be glued across executable tests, and is stable under refinement. -/
theorem dispatch_local (h : Few M W v)
    (R : Work → Prop) (loc : Local M.stage R)
    (empty : ∀ {U : Work}, Here U False → R U)
    (mono : ∀ {U V : Work}, R V → U ⊒[M] V → R U)
    (glue : ∀ {U : Work} {p : Var Prop}, Flag M U p → R (cut U p) → R (cut U (¬p)) → R U)
    (cases : ∀ a : Family α, HasActive (cut W (v = a)) → R (cut W (v = a))) :
    R W := by
  have l : Local M.stage (fun k : Hy ℕ =>
      ∀ (s : Family (Finset α)), Ev (s.card = k) →
        ∀ U : Work, U ⊒[M] W → Here U (v ∈ s) → R U) := by
    show_local [loc]
  obtain ⟨s, hs, m⟩ := h.1
  refine l.induction ?_ ?_ _ hs s (.of_forall rfl) W .rfl m
  · exact fun s e _ _ b => empty
      (here_all (Finset.card_ne_zero.mpr ⟨_, ¿b⟩) ¡e)
  · intro k _ ih t size U e b
    classical
    let : ∀ [i : UIdx], Nonempty α := ⟨@v _ ⟨0⟩⟩
    have : Ev (∃ a, a ∈ t) := size.mono fun e =>
      Finset.card_pos.mp (e.symm ▸ Nat.succ_pos _)
    obtain ⟨a, ma⟩ := ev_exists'.mp this
    apply glue ((h.2 a).mono e)
    · have r : R (cut W (v = a)) :=
        (em _).elim (cases a) (fun g => empty (.vacuous g))
      exact mono r (((Ref.cut _).trans e).into_cut (here_cut _))
    · refine ih (t.erase a) ?_ _ ((Ref.cut _).trans e)
        (here_all Finset.mem_erase.mpr ⟨¿(here_cut _), ¿(b.on_cut _)⟩)
      exact filter_all _ => by
        dsimp only at *
        rw [Finset.card_erase_of_mem ¡ma, ¡size, Nat.add_sub_cancel]

theorem Runs.dispatch {y : Var ℕ} (hi : Few M W v)
    (cases : ∀ j : Family α, HasActive (cut W (v = j)) → Runs M (cut W (v = j)) y) :
    Runs M W y :=
  dispatch_local hi (fun U => Runs M U y) (by show_local)
    (fun h => zero.congr (here_all False.elim ¿h))
    mono Flag.branch cases

theorem Safe.dispatch {y : Var ℕ} (hi : Few M W v)
    (cases : ∀ j : Family α, HasActive (cut W (v = j)) → Safe M (cut W (v = j)) y) :
    Safe M W y :=
  dispatch_local hi (fun U => Safe M U y) (by show_local)
    (fun h => zero.congr (here_all False.elim ¿h))
    mono branch cases

theorem ExactRat.dispatch {y : Var ℝ} (hi : Few M W v)
    (cases : ∀ j : Family α, HasActive (cut W (v = j)) → ExactRat M (cut W (v = j)) y) :
    ExactRat M W y :=
  dispatch_local hi (fun U => ExactRat M U y) (by show_local)
    (fun h => zero.congr (here_all False.elim ¿h))
    mono branch cases

theorem Flag.dispatch {p : Var Prop} (hi : Few M W v)
    (cases : ∀ j : Family α, HasActive (cut W (v = j)) → Flag M (cut W (v = j)) p) :
    Flag M W p :=
  Runs.dispatch hi cases

namespace Comp

private theorem dispatch_real (hi : Few P W v)
    (cases : ∀ j : Family α, HasActive (cut W (v = j)) → Comp P (cut W (v = j)) x) :
    Comp P W x := by
  apply closed_exact
  · refine .of fun a => ?_
    let j : Family α := v
    have ac : Active (cut W (v = j)) :=
      Active.cut_iff.mpr ⟨a, .of_forall rfl⟩
    exact (cases j ⟨_, ac⟩).bound ac
  intro m hm
  refine dispatch_local hi
    (fun U => ∃ y : Var ℝ, ExactRat P U y ∧ Here U (|x - y| ≤ P.step m))
    ?_ ?_ ?_ ?_ ?_
  · show_local
  · exact fun h => ⟨0, .zero, here_all False.elim ¿h⟩
  · exact fun ⟨y, r, d⟩ e => ⟨y, r.mono e, d.mono e⟩
  · classical
    rintro U p f ⟨y, r, d⟩ ⟨z, s, e⟩
    refine ⟨_, ExactRat.glue f r s, ?_⟩
    exact here_all by
      dsimp only
      split
      · exact (¿d.uncut) ‹_›
      · exact (¿e.uncut) ‹_›
  · intro j hj
    obtain ⟨y, r, d⟩ := (cases j hj).approx
    exact ⟨y, r, d m hm⟩

variable {E : Hy Type} [∀ [UIdx], Coords E]

/-- To prove `Comp`, can restrict in turn to slices indexed by a
variable with few choices. -/
theorem dispatch (P : Plan) {w : Vars E} (hi : Few P W v)
    (cases : ∀ j : Family α, HasActive (cut W (v = j)) → Comp P (cut W (v = j)) w) :
    Comp P W w :=
  of_coord fun s => dispatch_real hi (fun j hj => (cases j hj).coord s)

theorem select (P : Plan) (f : Vars (α → E)) (hv : Few P W v)
    (cases : ∀ j : Family α, HasActive (cut W (v = j)) → Comp P W (f j)) :
    Comp P W (f v) :=
  dispatch P hv fun j hj =>
    ((cases j hj).mono (.cut _)).congr (here_all congrArg f (Eq.symm ¿(here_cut _)))

theorem app_few [∀ [UIdx], Finite α] {f : Vars (α → E)}
    (hf : Comp P W f) (hv : Few P W v) :
    Comp P W (f v) :=
  select P f hv fun j _ => hf.app j

theorem coord_few {x : Vars E} {k : Vars (Option (Coords.Index E))}
    (hx : Comp P W x) (hk : Few P W k) :
    Comp P W (coord0 x k) :=
  select P (coord0 x) hk fun j _ => hx.coord j

end Comp

theorem Flag.fixed (p : Hy Prop) : Flag M W p :=
  (em (Ev p)).elim
    (fun h => .of_here (.of_ev h))
    (fun h => .of_not (.of_ev (ev_not.mpr h)))

namespace Few

theorem mono (h : Few M W v) (e : U ⊒[M] W) : Few M U v :=
  let ⟨⟨s, hs, m⟩, f⟩ := h
  ⟨⟨s, hs, m.mono e⟩, fun a => (f a).mono e⟩

theorem test (h : Few M W v) (p : Family (α → Prop)) :
    Flag M W (p v) :=
  Flag.dispatch h fun j _ =>
    (Flag.fixed (p j)).congr (here_all iff_of_eq (congrArg p (Eq.symm ¿(here_cut _))))

theorem fixed (x : Family α) : Few M W x :=
  ⟨⟨{x}, (.congr (.const 1) (.of_forall (Finset.card_singleton x).symm)),
    here_all Finset.mem_singleton_self x⟩,
    fun a => Flag.fixed (x = a)⟩

theorem congr {w : Vars α} (h : Few M W v) (eq : Here W (v = w)) : Few M W w :=
  let ⟨⟨s, hs, m⟩, f⟩ := h
  ⟨⟨s, hs, here_all by dsimp only at *; exact ¿eq ▸ (¿m)⟩,
    fun a => (f a).congr (here_all by dsimp only at *; rw [¿eq])⟩

theorem vacuous (h : Here W False) : Few M W v :=
  ⟨⟨∅, (.congr (.const 0) (.of_forall Finset.card_empty.symm)),
    here_all False.elim ¿h⟩, fun _ => .of_not (here_all False.elim ¿h)⟩

theorem branch {p : Var Prop} (f : Flag M W p)
    (t : Few M (cut W p) v) (e : Few M (cut W (¬p)) v) :
    Few M W v := by
  classical
  obtain ⟨⟨s, hs, m⟩, g⟩ := t
  obtain ⟨⟨r, hr, n⟩, h⟩ := e
  exact ⟨⟨s ∪ r,
    (hs.map₂ hr (· + ·)).of_le (.of_forall (Finset.card_union_le ..)),
    Here.branch
      (here_all Finset.mem_union_left _ ¿m)
      (here_all Finset.mem_union_right _ ¿n)⟩,
    fun a => f.branch (g a) (h a)⟩

theorem dispatch (hv : Few M W v)
    (cases : ∀ a : Family α, HasActive (cut W (v = a)) → Few M (cut W (v = a)) w) :
    Few M W w :=
  dispatch_local hv (fun U => Few M U w) (by show_local)
    vacuous mono branch cases

theorem map (hv : Few M W v) (f : Family (α → β)) :
    Few M W (f v) :=
  dispatch hv fun j _ =>
    (fixed (f j)).congr (here_all congrArg f (Eq.symm ¿(here_cut _)))

theorem map₂ {γ : Hy Type} (hv : Few M W v) (hw : Few M W w)
    (f : Family (α → β → γ)) :
    Few M W (f v w) :=
  dispatch hv fun j _ => ((hw.map (f j)).mono (.cut _)).congr
    (here_all congrArg (f · w) (Eq.symm ¿(here_cut _)))

theorem safe (h : Few M W i) (hn : Std M.stage n) (b : Here W (i < n)) :
    Safe M W i :=
  Safe.dispatch h fun j hl =>
    have lt : Ev (j < n) := hl.ev
      (here_all lt_of_eq_of_lt (Eq.symm ¿(here_cut _)) ¿(b.on_cut _))
    (Safe.std (hn.of_le (lt.mono le_of_lt))).congr (here_all Eq.symm ¿(here_cut _))

end Few

theorem Runs.few (h : Runs M W i)
    (hn : Std M.stage n) (b : Here W (i < n)) :
    Few M W i := by
  refine ⟨⟨Finset.range n, ?_, here_all Finset.mem_range.mpr ¿b⟩, fun j => ?_⟩
  · simpa only [Finset.card_range]
  · by_cases l : Ev (j < n)
    · exact h.eq (.std (hn.of_le (l.mono le_of_lt)))
    · exact Flag.of_not (here_all
        ne_of_lt (lt_of_lt_of_le ¿b (le_of_not_gt ¡(ev_not.mpr l))))

theorem Comp.select_nat (P : Plan) {E : Hy Type} [∀ [UIdx], Coords E] (f : Vars (ℕ → E))
    (hi : Runs P W i) (hn : Std P.stage n) (b : Here W (i < n))
    (cases : ∀ j : Hy ℕ, Ev (j < n) → Comp P W (f j)) :
    Comp P W (f i) :=
  select P f (hi.few hn b) fun j l => cases j (l.ev
    (here_all lt_of_eq_of_lt (Eq.symm ¿(here_cut _)) ¿(b.on_cut _)))

theorem Few.of_inj (f : Family (α → β)) (inj : Ev (Function.Injective f))
    (h : Few M W (f v)) : Few M W v := by
  let : ∀ [i : UIdx], Nonempty α := ⟨@v _ ⟨0⟩⟩
  exact (h.map (Function.invFun f)).congr
    (here_all Function.leftInverse_invFun ¡inj v)

theorem Few.fin {j : Vars (Fin n)} (hn : Std M.stage n)
    (h : Runs M W j.val) : Few M W j :=
  of_inj Fin.val (.of_forall (fun e => Fin.val_injective e))
    (h.few hn (here_all j.isLt))

theorem Few.fin_safe {j : Vars (Fin n)} (h : Few M W j) (hn : Std M.stage n) :
    Safe M W j.val :=
  (h.map Fin.val).safe hn (here_all j.isLt)

theorem Few.of_finite {I : Type} [Finite I] {v : Var I}
    (test : ∀ x : I, Flag M W (v = x)) :
    Few M W v := by
  let := Fintype.ofFinite I
  refine ⟨⟨Finset.univ, .const _, here_all Finset.mem_univ _⟩, fun x => ?_⟩
  obtain ⟨a, e⟩ := exists_constant x
  exact (test a).congr (here_all by dsimp only at *; rw [¡e])

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas
