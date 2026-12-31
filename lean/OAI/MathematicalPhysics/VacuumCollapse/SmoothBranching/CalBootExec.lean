module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.BootPlan
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecArithmetic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Taylor.Taylor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Taylor.DualRat
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecFD

/-!
# Executing the boot plan

Angles (normal and screen frames), rates of the bridges,
and lens prescriptions (Taylor coefficients) chosen at boot
are rational and hence computable without the year dependence
of the rest of the geometry.

The following arguments are entirely about the design, *not*
about its realization, which can need oracles.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

public theorem Focus.isPoly (f : Focus) :
    Taylor.IsPoly (max f.D (2*f.m+2)) f.poly := by
  unfold poly rad2 focusBase
  simp only [div_eq_mul_inv]
  have x := Taylor.IsPoly.proj (Fin.succ (0 : Fin 2))
  have y := Taylor.IsPoly.proj (Fin.succ (1 : Fin 2))
  have z := Taylor.IsPoly.proj (0 : Fin 3)
  refine .add (.add ?_ (.add ?_ ?_)) (.add (.const _) ?_)
  · refine (((x.pow _).add (y.pow _)).add ?_ |>.add ?_).mono ?_
    · exact ((x.add y).smul_const _).pow _
    · exact ((x.sub y).smul_const _).pow _
    omega
  · exact (((z.pow _).add (.const _)).add (.const _) |>.mul
      ((x.pow _).add (y.pow _))).mono (by omega)
  · exact (x.const_smul _).mono (by omega)
  · exact (z.const_smul _).mono (by omega)

theorem Taylor.IsPoly.finite_coefficient_range {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} {n} (hf : IsPoly n f) :
    (Set.range (coeff f)).Finite := by
  refine (((through ι n).finite_toSet.image (coeff f)).insert 0).subset
    (Set.range_subset_iff.mpr fun s => ?_)
  rcases le_or_gt s.card n with hs | hs
  · exact .inr ⟨s, mem_through.mpr hs, rfl⟩
  exact .inl (hf.coeff_zero hs)

theorem Code.Layout.finite_gain (l : Layout) (v : Levels) :
    (Set.range (l.gain v)).Finite :=
  (((Set.finite_singleton ((v.aG - v.aW) / l.ampLen)).insert
    ((v.aG - v.a) / l.ampLen)).insert 0).subset
    (Set.range_subset_iff.mpr (l.gain_cases v))

open Ultra

theorem Ultra.Std.ap_finite {α β : Type*} {f : Hy (α → β)} {k} (hf : Std k f)
    (x : Hy α) (h : Ev (Set.range f).Finite) : Std k (f x) :=
  (hf.map Set.range).of_mem_finite h (.of_forall ⟨x, rfl⟩)

namespace Cal.BootExec

open Code CPU

variable [BootPlan] [Built] [WriterMap] [BootPlanOK] [BootSpecs]

public theorem std_rate (n : Hy Node) : Std Param.YY (BootPlan.plan.design.rate n) := by
  refine (BootPlanOK.std.map (fun p => p.design.rate)).ap_finite n ?_
  filter_upwards [BootSpecs.rate] with _ r
  rw [r]
  exact ((layout.finite_gain Param.volts).image
    (fun x => (1 + Param.t - x - 2 * Param.ι) / Param.t)).subset
    (Set.range_subset_iff.mpr (fun n => ⟨_, ⟨n, rfl⟩, rfl⟩))

public theorem std_target (e : Hy Link) (s : Hy (Multiset (Fin 3))) :
    Std Param.YY (Taylor.coeff (BootPlan.plan.design.target e) s) := by
  refine (BootPlanOK.std.map (fun p (z : Link × Multiset (Fin 3)) =>
    Taylor.coeff (p.design.target z.1) z.2)).ap_finite (e, s) ?_
  filter_upwards [BootSpecs.target] with _ r
  rw [r]
  let f : Aperture → Focus := fun a => { D := Param.D, m := Param.apM a }
  refine (Set.finite_iUnion fun a => (f a).isPoly.finite_coefficient_range).subset
    (Set.range_subset_iff.mpr ?_)
  exact fun z => Set.mem_iUnion.mpr ⟨layout.lens z.1, z.2, rfl⟩

public theorem std_phase (g : Hy Gate) (i : Hy (Option (Fin 4))) :
    Std Param.YY (BootPlan.plan.design.phase g i) := by
  refine (BootPlanOK.std.map (fun p (z : Gate × Option (Fin 4)) =>
    p.design.phase z.1 z.2)).ap_finite (g, i) ?_
  filter_upwards [BootSpecs.phase] with _ r
  let q := ((2 : ℝ) ^ (Param.bY * 256))⁻¹
  let f (k : Option (Fin 2)) (j) := (BootPlan.bank k).phase j
  refine (Set.finite_iUnion fun k => Set.finite_iUnion fun j =>
    (Set.finite_singleton ((1 : ℝ) • f k j)).insert (q • f k j)).subset
    (Set.range_subset_iff.mpr fun z => ?_)
  rw [r]
  refine Set.mem_iUnion.mpr ⟨gateKey z.1, Set.mem_iUnion.mpr ⟨z.2, ?_⟩⟩
  unfold phaseRatio gateJump
  split
  · split
    · exact .inl rfl
    · exact .inr rfl
  · exact .inr rfl

end Cal.BootExec

/-! ## Rationality of parameters -/

public section

/-- Rationality of a real. -/
@[expose] def QReal (x : ℝ) : Prop := ∃ q : ℚ, (q : ℝ) = x

namespace QReal

variable {x y : ℝ}

private noncomputable def R := (Rat.castHom ℝ).fieldRange

theorem rat (q : ℚ) : QReal q := ⟨q, rfl⟩
theorem int (i : ℤ) : QReal i := ⟨i, Rat.cast_intCast _⟩
theorem nat (n : ℕ) : QReal n := ⟨n, Rat.cast_natCast _⟩
theorem zero : QReal 0 := R.zero_mem
theorem one : QReal 1 := R.one_mem
theorem numeral (n : ℕ) [n.AtLeastTwo] : QReal (OfNat.ofNat n) :=
  ⟨OfNat.ofNat n, Rat.cast_ofNat n⟩
theorem decimal (m : ℕ) (s : Bool) (e : ℕ) :
    QReal (OfScientific.ofScientific m s e) :=
  ⟨_, Rat.cast_ofScientific m s e⟩

theorem add (h : QReal x) (k : QReal y) : QReal (x + y) := R.add_mem h k
theorem sub (h : QReal x) (k : QReal y) : QReal (x - y) := R.sub_mem h k
theorem mul (h : QReal x) (k : QReal y) : QReal (x * y) := R.mul_mem h k
theorem div (h : QReal x) (k : QReal y) : QReal (x / y) := R.div_mem h k
theorem neg (h : QReal x) : QReal (-x) := R.neg_mem h
theorem inv (h : QReal x) : QReal x⁻¹ := R.inv_mem h
theorem pow (h : QReal x) (n : ℕ) : QReal (x ^ n) := R.pow_mem h n
theorem zpow (h : QReal x) (n : ℤ) : QReal (x ^ n) := R.zpow_mem h n

end QReal
end

meta section
open Lean Meta Elab Tactic

private partial def qproof (x : Expr) : MetaM Expr := Meta.withIncRecDepth do
  let x := x.headBeta.consumeMData
  let bin n a b : MetaM Expr := do mkAppM n #[← qproof a, ← qproof b]
  match_expr x with
  | HAdd.hAdd _ _ _ _ a b => bin ``QReal.add a b
  | HSub.hSub _ _ _ _ a b => bin ``QReal.sub a b
  | HMul.hMul _ _ _ _ a b => bin ``QReal.mul a b
  | HDiv.hDiv _ _ _ _ a b => bin ``QReal.div a b
  | HPow.hPow _ α _ _ a n =>
    let thm := if ← isDefEq α (mkConst ``Nat) then ``QReal.pow else ``QReal.zpow
    mkAppM thm #[← qproof a, n]
  | Neg.neg _ _ a => mkAppM ``QReal.neg #[← qproof a]
  | Inv.inv _ _ a => mkAppM ``QReal.inv #[← qproof a]
  | Nat.cast _ _ a => mkAppM ``QReal.nat #[a]
  | Int.cast _ _ a => mkAppM ``QReal.int #[a]
  | Rat.cast _ _ a => mkAppM ``QReal.rat #[a]
  | OfScientific.ofScientific _ _ m s e => mkAppM ``QReal.decimal #[m, s, e]
  | OfNat.ofNat _ n _ =>
    match n.rawNatLit? with
    | some 0 => return mkConst ``QReal.zero
    | some 1 => return mkConst ``QReal.one
    | _ => mkAppOptM ``QReal.numeral #[some n, none]
  | _ =>
    if let some n := x.getAppFn.constName? then
      if uparDefAttr.hasTag (← getEnv) n then
        if let some x' ← unfoldDefinition? x then return ← qproof x'
    let goal ← mkAppM ``QReal #[x]
    if let some v ← withNewMCtxDepth <| withReducible <| findLocalDeclWithType? goal then
      return .fvar v
    throwError "don't know rationality of {x}"

/-- Prove `QReal x` for a real expression `x` built from field operations,
numerals, decimals and casts; also unfolds `upar_def`s (as many parameters
are manifestly rational). Tries assumption at leaves. -/
scoped elab &"show_qreal" : tactic => closeMainGoalUsing `show_qreal fun t _ => do
  let t := (← instantiateMVars t).headBeta.consumeMData
  unless !t.hasExprMVar && t.isAppOfArity ``QReal 1 do
    throwError "expected QReal, no metavariables"
  let p ← qproof t.appArg!
  unless ← isDefEq t (← inferType p) do throwError "show_qreal: mismatch"
  return p

end

public theorem Focus.base_qreal (D m : ℕ) (s) :
    QReal (Taylor.coeff (poly { D, m }) s) := by
  apply (isPoly _).coeff_rat
  intro t _
  change QReal _
  simp only [poly, focusBase, rad2, Taylor.node]
  show_qreal

public theorem Code.Layout.gain_qreal [UIdx] (l : Layout) (n : Node) :
    QReal (l.gain Param.volts n) := by
  rcases l.gain_cases Param.volts n with h | h | h <;> rw [h]
  · exact .zero
  · simp only [Param.volts]
    show_qreal
  · simp only [Param.volts]
    show_qreal

public theorem Cal.phaseRatio_qreal [UIdx] (g) (i) :
    QReal (phaseRatio g i) := by
  unfold phaseRatio gateJump
  split
  · split
    · show_qreal
    · exact .one
  · exact .one

/-! ## Execution -/

namespace Cal.BootExec

open Code CPU Feas

variable [Session] {p : Precision} {W : Work}

theorem comp {x : Hy ℝ} (hx : Std Param.YY x) (hq : Ev (QReal x)) :
    Comp (plan p) W x :=
  .rational_std (hx.mono (show Param.YY ≤ Param.TicketLvl from by decide)) hq

omit [Session] in
theorem stdFin {α : Type} [Finite α] (x : Hy α) : Std Param.YY x :=
  (Std.const Set.univ).of_mem_finite (.of_forall (Set.finite_univ))
    (.of_forall (Set.mem_univ x))

variable [BootPlan] [BootPlanOK] [WriterMap]

public theorem screen (g : Hy Gate) (i : Hy (Option (Fin 4))) :
    Comp (plan p) W ((gatePattern g).scr i) := by
  refine .pi fun a => .pi fun j => comp ?_ (.of_forall ?_)
  · unfold gatePattern
    ustd [stdFin (gateKey g), stdFin i, stdFin a, stdFin j]
  · intro
    obtain ⟨q, h⟩ := (gatePattern_good g).scr_rat i a j
    exact ⟨q, h.symm⟩

variable [Built] [BootSpecs]

public section

theorem rate (n : Hy Node) :
    Comp (plan p) W (BootPlan.plan.design.rate n) := by
  apply comp (std_rate n)
  filter_upwards [BootSpecs.rate] with _ h
  rw [h]
  have := layout.gain_qreal n
  show_qreal

theorem gap :
    Comp (plan p) W BootPlan.plan.design.gap := by
  apply comp (BootPlanOK.std.map (fun p => p.design.gap))
  filter_upwards [BootSpecs.gap] with _ h
  rw [h]
  show_qreal

theorem phase (g : Hy Gate) (i : Hy (Option (Fin 4))) :
    Comp (plan p) W (BootPlan.plan.design.phase g i) := by
  refine .pi fun j => comp ((std_phase g i).app (stdFin j)) ?_
  filter_upwards [BootSpecs.phase] with _ h
  rw [h]
  obtain ⟨q, hq⟩ := (gatePattern_good g).phase_rat i j
  exact (phaseRatio_qreal g i).mul ⟨q, hq.symm⟩

theorem normal (a : Hy Hb.Arm) :
    Comp (plan p) W (BootPlan.plan.design.normal a) :=
  phase a.gate a.slot

theorem target (e : Hy Link) (s : Hy (Multiset (Fin 3))) :
    Comp (plan p) W (Taylor.coeff (BootPlan.plan.design.target e) s) := by
  apply comp (std_target e s)
  filter_upwards [BootSpecs.target] with _ h
  rw [h]
  exact Focus.base_qreal ..

end
end Cal.BootExec

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
