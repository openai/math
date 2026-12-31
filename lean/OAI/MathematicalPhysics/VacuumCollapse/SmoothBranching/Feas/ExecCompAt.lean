module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ExecUniform

/-!
# Accuracy at one cost

For cross-level induction in CPU computations. `Comp (plan .low)` does
not admit induction to lengths standard only at YY. But its
one-cost version here does. It is suited to expressions of good size
(nonnegative cost); basic ring operations lose no accuracy, even when
iterated that long, in this regime.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped FilterAll Ultra.Grow Ultra.LocalTactic
open Ultra

variable {M : Model} {P : Plan} {U W : Work}

open CPU Param

variable [Session]

/-- A quantity of nonnegative cost, computable to accuracy `a`. -/
def CompAt (W : Work) (a : Hy ℝ) {E : Hy Type}
    [∀ [UIdx], NormedAddCommGroup E] [∀ [UIdx], Coords E] (x : Vars E) : Prop :=
  (∀ [Point], Active W → ‖x‖ ≲[CPU.sub] 1) ∧
  ∃ y : Vars E, Comp (plan .high) W y ∧
    ∀ [Point], Active W → ‖y‖ ≲[CPU.sub] 1 ∧ ‖x - y‖ ≲[CPU.sub] hh ^ a

@[local_rule]
theorem loc_compAt {E : Hy Type}
    [∀ [UIdx], NormedAddCommGroup E] [∀ [UIdx], Coords E] :
    Local YY (fun z : Family (Job inferInstance × ℝ × ([Query inferInstance] → E)) =>
      CompAt z.1 z.2.1 (E := E) z.2.2) := by
  show_local

variable {E : Hy Type}
    [∀ [UIdx], NormedAddCommGroup E] [∀ [UIdx], NormedSpace ℝ E]
    [∀ [UIdx], Coords E] [∀ [UIdx], CoordSpace E]

variable {x y : Vars E} {a : Hy ℝ} {p : Precision}

theorem Comp.at_cost (cx : Comp (plan p) W x)
    (m : ∀ [Point], Active W → ‖x‖ ≲[CPU.sub] 1) (sa : Std p.level a) :
    CompAt W a x := by
  obtain ⟨y, cy, e⟩ := cx.promote
  refine ⟨m, y, cy, fun w => ⟨?_, p.negligible_iff.mp (e.strict w) a sa⟩⟩
  have : Ev (‖y‖ ≤ ‖x‖ + ‖x - y‖) :=
    filter_all _ => by simpa only [sub_sub_cancel] using norm_sub_le x (x - y)
  ugrow [this, m w, e.strict w, p.sub_le]

theorem Comp.of_at_cost
    (h : ∀ a : Hy ℝ, Std p.level a → CompAt W a x) :
    Comp (plan p) W x := by
  refine closed fun n sn => ?_
  obtain ⟨_, y, cy, e⟩ := h _ (sn.map (fun n => (n : ℝ) + 1))
  refine ⟨y, cy.demote p (fun w => (e w).1.mono p.sub_le), fun w => ?_⟩
  have hs : Ev (hh ≤ (model.base : ℝ)⁻¹) := by
    ugrow [hh_session, model.huge_base.pos, model.huge_base.one_strict,
      Budget.level_mono YY_le_TicketLvl, Budget.level_le_subpow TicketLvl model.base,
      hh_session_pos]
  have small : Ev (hh ^ ((n : ℝ) + 1) ≤ (plan p).step n * hh) :=
    filter_all _ => by
      have pos := (¡hh_session_pos)
      rw [Real.rpow_add pos, Real.rpow_natCast, Real.rpow_one]
      exact mul_le_mul_of_nonneg_right
        ((pow_le_pow_left₀ pos.le ¡hs n).trans_eq (inv_pow ..)) pos.le
  have pos : Ev (0 < hh ^ ((n : ℝ) + 1)) :=
    filter_all _ => Real.rpow_pos_of_pos ¡hh_session_pos _
  ugrow [pos, small, (e w).2, session_ok.strict]

namespace CompAt

section

omit [∀ [UIdx], NormedSpace ℝ E] [∀ [UIdx], CoordSpace E]

theorem of_high (cx : Comp (plan .high) W x)
    (m : ∀ [Point], Active W → ‖x‖ ≲[CPU.sub] 1) : CompAt W a x :=
  ⟨m, x, cx, fun w => ⟨m w, by simp only [sub_self, norm_zero]; ugrow []⟩⟩

theorem mono (h : CompAt W a x) (r : U ⊒[model] W) : CompAt U a x :=
  let ⟨m, y, c, e⟩ := h
  ⟨fun w => m (w.up r), y, c.mono r, fun w => e (w.up r)⟩

theorem congr (h : CompAt W a x) (eq : Here W (x = y)) : CompAt W a y := by
  obtain ⟨m, z, c, e⟩ := h
  refine ⟨fun w => ?_, z, c, fun w => ⟨(e w).1, ?_⟩⟩
  · have : Ev (‖x‖ = ‖y‖) := (eq.ev w).mono fun h => congrArg _ h
    ugrow [this, m w]
  · have : Ev (‖x - z‖ = ‖y - z‖) := filter_all _ => by rw [¡(eq.ev w)]
    ugrow [this, (e w).2]

theorem weaken (h : CompAt W a x) {b : Hy ℝ} (le : Ev (b ≤ a)) : CompAt W b x := by
  obtain ⟨m, y, c, e⟩ := h
  refine ⟨m, y, c, fun w => ⟨(e w).1, ?_⟩⟩
  have lt : Ev (hh < 1) := by ugrow [session_ok.strict]
  have le' : Ev (hh ^ a ≤ hh ^ b) :=
    filter_all _ => Real.rpow_le_rpow_of_exponent_ge ¡hh_session_pos (¡lt).le ¡le
  have pos : Ev (0 < hh ^ a) := filter_all _ => Real.rpow_pos_of_pos ¡hh_session_pos _
  ugrow [le', pos, (e w).2]

end

theorem zero : CompAt W a (E := E) 0 :=
  of_high .zero (fun _ => by simp only [norm_zero]; ugrow [])

theorem neg (h : CompAt W a x) : CompAt W a (-x) :=
  let ⟨m, y, c, e⟩ := h
  ⟨by simpa only [norm_neg], -y, c.neg, by simpa only [← neg_sub', norm_neg]⟩

theorem add (hx : CompAt W a x) (hy : CompAt W a y) :
    CompAt W a (x + y) := by
  obtain ⟨mx, x', cx, ex⟩ := hx
  obtain ⟨my, y', cy, ey⟩ := hy
  refine ⟨fun w => ?_, _, cx.add cy, fun w => ⟨?_, ?_⟩⟩
  · have : Ev (‖x + y‖ ≤ ‖x‖ + ‖y‖) := .of_forall (norm_add_le ..)
    ugrow [this, mx w, my w]
  · have : Ev (‖x' + y'‖ ≤ ‖x'‖ + ‖y'‖) := .of_forall (norm_add_le ..)
    ugrow [this, (ex w).1, (ey w).1]
  · have : Ev (‖x + y - (x' + y')‖ ≤ ‖x - x'‖ + ‖y - y'‖) :=
      filter_all _ => by rw [add_sub_add_comm]; exact norm_add_le ..
    ugrow [this, (ex w).2, (ey w).2]

theorem sub (hx : CompAt W a x) (hy : CompAt W a y) : CompAt W a (x - y) :=
  (hx.add hy.neg).congr (here_all (sub_eq_add_neg ..).symm)

variable {K : Type} [NormedField K] [Coords K] [CompField K]

theorem one : CompAt W a (E := K) 1 :=
  of_high .kone (fun _ => by simp only [norm_one]; ugrow [])

theorem mul {x y : Var K} (hx : CompAt W a x) (hy : CompAt W a y) :
    CompAt W a (x * y) := by
  obtain ⟨mx, x', cx, ex⟩ := hx
  obtain ⟨my, y', cy, ey⟩ := hy
  refine ⟨fun w => ?_, _, cx.kmul cy, fun w => ⟨?_, ?_⟩⟩
  · simp only [norm_mul]
    ugrow [mx w, my w]
  · simp only [norm_mul]
    ugrow [(ex w).1, (ey w).1]
  · have : Ev (‖x * y - x' * y'‖ ≤ ‖x‖ * ‖y - y'‖ + ‖x - x'‖ * ‖y'‖) := filter_all _ => by
      rw [show x * y - x' * y' = x * (y - y') + (x - x') * y' by ring, ← norm_mul, ← norm_mul]
      exact norm_add_le ..
    ugrow [this, mx w, (ey w).1, (ex w).2, (ey w).2]

theorem conj {z : Var ℂ} (hz : CompAt W a z) :
    CompAt W a (starRingEnd ℂ z) := by
  obtain ⟨m, y, c, e⟩ := hz
  refine ⟨?_, _, c.conj, ?_⟩
  · simpa only [Complex.norm_conj]
  · simpa only [← map_sub, Complex.norm_conj]

theorem ofReal {x : Var ℝ} (hx : CompAt W a x) : CompAt W a (x : Var ℂ) := by
  obtain ⟨m, y, c, e⟩ := hx
  refine ⟨?_, _, c.ofReal, ?_⟩
  · simpa only [Complex.norm_real]
  · simpa only [← Complex.ofReal_sub, Complex.norm_real]

theorem pow {x : Var K} (hx : CompAt W a x) {n : Hy ℕ} (sn : Std YY n) :
    CompAt W a (x ^ n) := by
  have loc : Local YY (fun n : Hy ℕ => CompAt W a (x ^ n)) := by show_local
  exact loc.induction (one.congr (here_all (pow_zero x).symm))
    (fun _ _ ih => (ih.mul hx).congr (here_all (pow_succ ..).symm)) _ sn

omit [Session] in
private theorem card_induction {ι : Hy Type} [∀ [UIdx], Nonempty ι]
    [∀ [UIdx], DecidableEq ι]
    (R : Family (Finset ι) → Prop) (l : Local YY R)
    (s : Family (Finset ι)) (hs : Std YY s.card)
    (base : ∀ t : Family (Finset ι), Ev (t = ∅) → R t)
    (step : ∀ (t : Family (Finset ι)) (i : Family ι),
      Ev (i ∈ t) → Ev (i ∈ s) → R (t.erase i) → R t) :
    R s := by
  have loc : Local YY (fun n : Hy ℕ =>
      ∀ t : Family (Finset ι), Ev (t.card = n) → Ev (t ⊆ s) → R t) := by show_local [l]
  refine loc.induction ?_ ?_ _ hs s (.of_forall rfl) (.of_forall (fun m => m))
  · exact fun t e _ => base t (e.mono Finset.card_eq_zero.mp)
  · intro n _ ih t size sub
    have : Ev (∃ i, i ∈ t) := size.mono fun e =>
      Finset.card_pos.mp (e.symm ▸ Nat.succ_pos _)
    obtain ⟨i, m⟩ := ev_exists'.mp this
    have e : Ev ((t.erase i).card = n) := filter_all _ => by
      dsimp only at *
      rw [Finset.card_erase_of_mem ¡m, ¡size, Nat.add_sub_cancel]
    exact step t i m (filter_all _ => (¡sub) ¡m)
      (ih _ e (filter_all _ => (Finset.erase_subset ..).trans ¡sub))

theorem sum_std {ι : Hy Type} [∀ [UIdx], Nonempty ι]
    (s : Family (Finset ι)) (hs : Std YY s.card) (f : Vars (ι → E))
    (h : ∀ i : Family ι, Ev (i ∈ s) → CompAt W a (f i)) :
    CompAt W a (∑ i ∈ s, f i) := by
  classical
  refine card_induction (fun t => CompAt W a (∑ i ∈ t, f i)) (by show_local) s hs ?_ ?_
  · exact fun _ e => zero.congr (here_all by dsimp only; rw [¡e, Finset.sum_empty])
  · exact fun _ i m mi ih =>
      ((h i mi).add ih).congr (here_all Finset.add_sum_erase _ _ ¡m)

theorem prod_std {ι : Hy Type} [∀ [UIdx], Nonempty ι]
    (s : Family (Finset ι)) (hs : Std YY s.card) (f : Vars (ι → K))
    (h : ∀ i : Family ι, Ev (i ∈ s) → CompAt W a (f i)) :
    CompAt W a (∏ i ∈ s, f i) := by
  classical
  refine card_induction (fun t => CompAt W a (∏ i ∈ t, f i)) (by show_local) s hs ?_ ?_
  · exact fun _ e => one.congr (here_all by dsimp only; rw [¡e, Finset.prod_empty])
  · exact fun _ i m mi ih =>
      ((h i mi).mul ih).congr (here_all Finset.mul_prod_erase _ _ ¡m)

theorem sum {ι : Type} (s : Finset ι) (f : Vars (ι → E))
    (h : ∀ i ∈ s, CompAt W a (f i)) :
    CompAt W a (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact zero.congr (here_all (Finset.sum_empty ..).symm)
  | @insert i s ni ih =>
    exact (add (h i (Finset.mem_insert_self ..))
      (ih (fun j m => h j (Finset.mem_insert_of_mem m)))).congr
        (here_all (Finset.sum_insert ni).symm)

end CompAt

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas
