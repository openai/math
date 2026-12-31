module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Avg.OAverageSolver
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDisc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Optical calculus and Picard estimates

For the solver (`O.Average.Solver`), this file works inside a single
axis, on a single phase domain. This encompasses the analytic
estimates, triangularity and uniqueness. It stops short of verifying
the **grammar** hypotheses needed to actually iterate — there can be
nonlocal constraints involving a whole family.

* Elementary rules for the shift mean, the bracket and trace.
  `Well` is the workhorse condition. For example derivatives cost a
  width but preserve `Well` exactly (no shrinking of domains).
* Uniqueness by triangularity, independent of any iteration:
  in a fixed multi-degree the flux filters through strictly lower
  generator degrees; and the only diagonal part in the residual is
  bracketing with the background.
* Two invariant constraints: the homotopy-time cutoff, and hardness
  (support, zero mean). We verify both for the new residual given
  them for the generator. This yields preservation by the update as
  soon as the residual's grammar lets us invoke the guard.
* Simultaneous price estimates. `Pair`, `Bond` let us work with
  paired inputs and their difference, priced according to a
  subadditive tariff and a price increment on the difference.
  For one step (`Step`), we start with two valid generators obeying
  appropriate **weight** bounds (`Strong`). Then we get bounds on the
  result expression, and on both updates — with strict gain, even
  in the difference weight.
* Picard convergence for any tariff (`Run`), given only that all
  iterates are valid: Cauchy follows by taking two iterates offset
  by a fixed number of steps as the two inputs to the estimate. If
  the limit is also valid, we get the equation (`Run.solve`).
* Hence also price and Lipschitz bounds for sessions.

See `O.Average.Core` for background on the method.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Avg

open Set

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open ZoomCalc
open Raw (PriceOn Above)
open OpticK (Phase)

variable [Zoom]

variable {w w' p : ℝ}

section

variable {X : Type} [Sub X] [Prices X] {U : Set X}

omit [Zoom] in
theorem Wide.weaken (h : Wide w U) (hw : w ≤ w') : Wide w' U :=
  fun x hx => (disc_anti hw).trans (h x hx)

variable {R : Type} [Arcs X] [Reps X R]

namespace Well

section

variable {Y S : Type} [Arcs Y] [Reps Y S] {f g : X → Y}

theorem const (c : Y) : Well w U (fun _ => c) :=
  ⟨.const c, fun _ _ => .const c⟩

theorem zero [Zero Y] : Well w U (0 : X → Y) := const 0

theorem one [One Y] : Well w U (1 : X → Y) := const 1

theorem congr (h : Well w U f) (hw : Wide w U) (e : EqOn f g U) : Well w U g :=
  ⟨h.lifts.congr e, fun x hx => (h.hol x hx).congr (e.mono (hw x hx))⟩

theorem weaken (h : Well w U f) (hw : w ≤ w') : Well w' U f :=
  h.restrict subset_rfl hw

end

variable {f g : X → KC}

theorem add (h : Well w U f) (k : Well w U g) : Well w U (f + g) :=
  ⟨h.lifts.add k.lifts, fun x hx => (h.hol x hx).add (k.hol x hx)⟩

theorem sub (h : Well w U f) (k : Well w U g) : Well w U (f - g) :=
  ⟨h.lifts.sub k.lifts, fun x hx => (h.hol x hx).sub (k.hol x hx)⟩

theorem mul (h : Well w U f) (k : Well w U g) : Well w U (f * g) :=
  ⟨h.lifts.mul k.lifts, fun x hx => (h.hol x hx).mul (k.hol x hx)⟩

theorem smul (h : Well w U f) (c : KC) : Well w U (c • f) :=
  (const c).mul h

theorem sum {ι : Type} {s : Finset ι} {f : ι → X → KC} (h : ∀ i ∈ s, Well w U (f i)) :
    Well w U (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

end Well

end

/-! ## Constant directions -/

attribute [local irreducible] difZ

def Deep {X : Type} [Sub X] [Prices X] [Arcs X] (w : ℝ) (U : Set X) (f : X → KC) : Prop :=
  ∀ x ∈ U, Hol f (disc w x)

section

variable {X : Type} [Sub X] [Prices X] [Arcs X] {U : Set X} {f g : X → KC}

theorem Deep.sub (h : Deep w U f) (k : Deep w U g) : Deep w U (f - g) :=
  fun _ hx => (h _ hx).sub (k _ hx)

theorem Well.deep {R : Type} [Reps X R] (h : Well w U f) : Deep w U f := h.hol

end

section

variable {X : Type} [AddCommGroup X] [Module K X] {U : Set X} {f g : X → KC}

def dir (v : X) (f : X → KC) : X → KC := fun x => difZ f x v

theorem dir_zero (v : X) : dir v 0 = 0 := funext fun x => difZ_const 0 x v

variable [Prices X] [Arcs X] [Cart X]

theorem Wide.dir_congr (hw : Wide w U) (e : EqOn f g U) (v : X) :
    EqOn (dir v f) (dir v g) U := by
  intro x hx
  exact difZ_congr (Filter.mem_of_superset (disc_mem_nhdsZ w) fun _ hy => e (hw x hx hy)) v

theorem Deep.atZ (h : Deep w U f) {x} (hx : x ∈ U) : HolAt f x :=
  (h x hx).at_disc mem_disc_self

variable [ArcTheory]

theorem Deep.dir_add (h : Deep w U f) (k : Deep w' U g) (v : X) :
    EqOn (dir v (f + g)) (dir v f + dir v g) U :=
  fun _ hx => (h.atZ hx).difZ_add (k.atZ hx) _

theorem Deep.dir_sub (h : Deep w U f) (k : Deep w' U g) (v : X) :
    EqOn (dir v (f - g)) (dir v f - dir v g) U :=
  fun _ hx => (h.atZ hx).difZ_sub (k.atZ hx) _

theorem Deep.dir_smul (h : Deep w U f) (c : KC) (v : X) :
    EqOn (dir v (c • f)) (c • dir v f) U := by
  intro x hx
  have e := (HolAt.const c).difZ_mul (h.atZ hx) v
  rw [difZ_const, zero_mul, zero_add] at e
  exact e

theorem Deep.dir_sum {ι : Type} {s : Finset ι} {f : ι → X → KC}
    (h : ∀ i ∈ s, Deep w U (f i)) (v : X) :
    EqOn (dir v (∑ i ∈ s, f i)) (∑ i ∈ s, dir v (f i)) U := by
  intro x hx
  rw [Finset.sum_apply, show ∑ i ∈ s, f i = fun x => ∑ i ∈ s, f i x from
    funext fun _ => Finset.sum_apply ..]
  exact HolAt.difZ_sum (fun i hi => (h i hi).atZ hx) v

/-- Cost of one directional derivative, with only disc holomorphy. -/
theorem Deep.price_dir (h : Deep w U f) (hw : Wide w U)
    (hp : PriceOn U p f) {v : X} (hv : Price 0 v) :
    PriceOn U (p - w) (dir v f) := by
  intro x hx
  simpa only [dir, add_zero] using
    (h x hx).price_difZ_disc (fun y hy => hp _ (hw x hx hy)) mem_disc_self hv

variable [TransferTheory] [FilterTheory] {R : Type} [AddCommGroup R] [Module ℝ R]
variable [Reps X R] [RepsCart X R]

theorem Well.dir (h : Well w U f) (hw : Wide w U) (v : X) :
    Well w U (Avg.dir v f) where
  hol x hx := (h.hol x hx).hol_difZ_const (.disc _ _) v
  lifts := by
    have h' := h.lifts.difZ_local (fun x hx => ⟨hw x hx, h.hol x hx⟩)
    have i : LiftsOn (fun x => (x, v)) U := LiftsOn.id.pair (.const v)
    exact h'.comp i (fun _ hx => ⟨hx, trivial⟩)

end

/-! ## Phase functions -/

namespace Proof

def ex (j : Fin 4) : Phase 4 := (Pi.single j 1, 0)

def ep (j : Fin 4) : Phase 4 := (0, Pi.single j 1)

private theorem price_single (j : Fin 4) : Price 0 (Pi.single j 1 : Fin 4 → K) := by
  intro k
  by_cases e : k = j
  · subst k; rw [Pi.single_eq_same]; exact .one
  rw [Pi.single_eq_of_ne e]
  exact .zero

theorem price_ex (j) : Price 0 (ex j) := ⟨price_single _, .zero⟩

theorem price_ep (j) : Price 0 (ep j) := ⟨.zero, price_single _⟩

section

variable {X : Type} {U : Set X} {f g f' g' : X → KC} {ι : Type} {s : Finset ι}

theorem eq_add (a : EqOn f f' U) (b : EqOn g g' U) : EqOn (f + g) (f' + g') U :=
  fun _ h => congrArg₂ (· + ·) (a h) (b h)

theorem eq_sub (a : EqOn f f' U) (b : EqOn g g' U) : EqOn (f - g) (f' - g') U :=
  fun _ h => congrArg₂ (· - ·) (a h) (b h)

theorem eq_mul (a : EqOn f f' U) (b : EqOn g g' U) : EqOn (f * g) (f' * g') U :=
  fun _ h => congrArg₂ (· * ·) (a h) (b h)

theorem eq_smul (a : EqOn f f' U) (c : KC) : EqOn (c • f) (c • f') U :=
  fun _ h => congrArg (c • ·) (a h)

theorem eq_sum {f g : ι → X → KC} (a : ∀ i ∈ s, EqOn (f i) (g i) U) :
    EqOn (∑ i ∈ s, f i) (∑ i ∈ s, g i) U := by
  intro x h
  rw [Finset.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i hi => a i hi h

theorem pay_mul {q} (a : PriceOn U p f) (b : PriceOn U q g) : PriceOn U (p + q) (f * g) :=
  fun _ h => (a _ h).mul (b _ h)

theorem pay_smul (a : PriceOn U p f) {c : KC} (hc : Price 0 c) : PriceOn U p (c • f) :=
  pay_mul (p := 0) (f := fun _ => c) (fun _ _ => hc) a |>.mono (zero_add p).ge

theorem pay_sum {f : ι → X → KC} (a : ∀ i ∈ s, PriceOn U p (f i)) :
    PriceOn U p (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => Raw.PriceOn.add) .zero a

end

end Proof

open Proof

variable {Θ : Type} {Ω : Port}

section

variable {T : Type} [AddCommGroup Θ] [Prices Θ]

theorem Wide.over (hw : Wide w Ω) : Wide w (over Ω : Set (Θ × Phase 4)) := by
  rintro x hx y hy
  rw [disc_prod] at hy
  exact hw _ hx hy.2

variable [Arcs Θ] {f : OH}

theorem Deep.inert (h : Deep w Ω f) : Deep w (over Ω) (inert f : Wave Θ) := by
  intro x hx
  refine (h _ hx).comp Hol.id.snd fun y hy => ?_
  rw [disc_prod] at hy
  exact hy.2

variable [Reps Θ T]

theorem Well.inert (h : Well w Ω f) : Well w (over Ω) (inert f : Wave Θ) :=
  ⟨h.lifts.comp LiftsOn.id.snd (fun _ hx => hx), h.deep.inert⟩

theorem Well.freeze [PriceGroup Θ] {g : Wave Θ} (h : Well w (over Ω) g) (θ : Θ) :
    Well w Ω (freeze g θ) where
  lifts := h.lifts.comp ((LiftsOn.const θ).pair .id) fun _ hz => hz
  hol z hz := by
    refine (h.hol (θ, z) hz).comp ((Hol.const θ).pair .id) fun y hy => ?_
    rw [disc_prod]
    exact ⟨mem_disc_self, hy⟩

end

/-! ## Bracket calculations -/

theorem br_eq_sum (f g : Wave Θ) :
    br f g = ∑ j, (dp j f * dx j g - dx j f * dp j g) := by
  funext x
  rw [Finset.sum_apply]
  rfl

section

variable [AddCommGroup Θ] [Module K Θ]

theorem freeze_dir (v : Phase 4) (f : Wave Θ) (θ : Θ) :
    freeze (dir (0, v) f) θ = dir v (freeze f θ) := by
  funext z
  apply difZ_congr_line
  exact Filter.Eventually.of_forall fun _ => by
    rw [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero]; rfl

theorem dx_dir (j) (f : Wave Θ) : dx j f = dir (0, ex j) f :=
  funext fun x => congrFun (freeze_dir _ f x.1).symm x.2

theorem dp_dir (j) (f : Wave Θ) : dp j f = dir (0, ep j) f :=
  funext fun x => congrFun (freeze_dir _ f x.1).symm x.2

theorem br_dir (f g : Wave Θ) :
    br f g = ∑ j, (dir (0, ep j) f * dir (0, ex j) g - dir (0, ex j) f * dir (0, ep j) g) := by
  simp only [br_eq_sum, dx_dir, dp_dir]

theorem br_zero_left (g : Wave Θ) : br 0 g = 0 := by simp [br_dir, dir_zero]

theorem br_zero_right (f : Wave Θ) : br f 0 = 0 := by simp [br_dir, dir_zero]

variable [Prices Θ] [Arcs Θ] [Cart Θ] {f f' g g' : Wave Θ}

theorem Wide.br_congr (hw : Wide w Ω)
    (a : EqOn f f' (Avg.over Ω)) (b : EqOn g g' (Avg.over Ω)) :
    EqOn (br f g) (br f' g') (Avg.over Ω) := by
  rw [br_dir, br_dir]
  have hw' : Wide w (Avg.over Ω : Set (Θ × Phase 4)) := hw.over
  refine eq_sum fun j _ => ?_
  exact eq_sub (eq_mul (hw'.dir_congr a _) (hw'.dir_congr b _))
    (eq_mul (hw'.dir_congr a _) (hw'.dir_congr b _))

variable [ArcTheory]

theorem Deep.br_sub (h : Deep w (Avg.over Ω) g) (k : Deep w' (Avg.over Ω) g') (f : Wave Θ) :
    EqOn (br f (g - g')) (br f g - br f g') (Avg.over Ω) := by
  rw [br_dir, br_dir, br_dir, ← Finset.sum_sub_distrib]
  refine eq_sum fun j _ => ?_
  rw [sub_sub_sub_comm (dir (0, ep j) f * _) _ _ _, ← mul_sub, ← mul_sub]
  exact eq_sub (eq_mul (fun _ _ => rfl) (h.dir_sub k _))
    (eq_mul (fun _ _ => rfl) (h.dir_sub k _))

theorem Deep.sub_br (h : Deep w (over Ω) f) (k : Deep w' (over Ω) f') (g : Wave Θ) :
    EqOn (br (f - f') g) (br f g - br f' g) (over Ω) := by
  rw [br_dir, br_dir, br_dir, ← Finset.sum_sub_distrib]
  refine eq_sum fun j _ => ?_
  rw [sub_sub_sub_comm (dir (0, ep j) f * _) _ _ _, ← sub_mul, ← sub_mul]
  exact eq_sub (eq_mul (h.dir_sub k _) (fun _ _ => rfl))
    (eq_mul (h.dir_sub k _) (fun _ _ => rfl))

theorem Deep.price_br (h : Deep w (over Ω) f) (k : Deep w' (over Ω) g)
    (hw : Wide w Ω) (hw' : Wide w' Ω) {q}
    (a : Above Ω p f) (b : Above Ω q g) :
    Above Ω ((p - w) + (q - w')) (br f g) := by
  rw [br_dir]
  refine pay_sum fun j _ => ?_
  exact (pay_mul (h.price_dir hw.over a ⟨.zero, price_ep _⟩)
    (k.price_dir hw'.over b ⟨.zero, price_ex _⟩)).sub
    (pay_mul (h.price_dir hw.over a ⟨.zero, price_ex _⟩)
      (k.price_dir hw'.over b ⟨.zero, price_ep _⟩))

variable [TransferTheory] [FilterTheory] {R : Type} [AddCommGroup R] [Module ℝ R]
variable [Reps Θ R] [RepsCart Θ R]

theorem Well.dx (h : Well w (over Ω) f) (hw : Wide w Ω) (j) :
    Well w (over Ω) (dx j f) := by
  rw [dx_dir]
  exact h.dir hw.over _

theorem Well.dp (h : Well w (over Ω) f) (hw : Wide w Ω) (j) :
    Well w (over Ω) (dp j f) := by
  rw [dp_dir]
  exact h.dir hw.over _

theorem Well.br (h : Well w (over Ω) f) (k : Well w (over Ω) g) (hw : Wide w Ω) :
    Well w (over Ω) (br f g) := by
  rw [br_eq_sum]
  exact Well.sum fun _ _ =>
    ((h.dp hw _).mul (k.dx hw _)).sub ((h.dx hw _).mul (k.dp hw _))

end

namespace Proof

theorem eighth : Price 0 (8 : KC)⁻¹ := by
  simpa only [map_inv₀, map_ofNat] using Price.complex 8⁻¹

theorem time_price (ℓ : ℕ) : Price 0 ((ℓ : KC) + 1)⁻¹ := by
  simpa only [map_inv₀, map_add, map_natCast, map_one] using Price.complex (ℓ + 1)⁻¹

end Proof

/-! ## Trace -/

section

variable {M M' : Fin 4 → Fin 4 → OH} {f g : OH}

theorem trace_dir :
    trace M f = (8 : KC)⁻¹ • ∑ i, ∑ j, M i j * dir (ep i) (dir (ep j) f) := by
  funext z
  simp only [Pi.smul_apply, Finset.sum_apply]
  rfl

theorem trace_zero : trace M 0 = 0 := by simp [trace_dir, dir_zero]

theorem Wide.trace_congr (hw : Wide w Ω) (hm : ∀ i j, EqOn (M i j) (M' i j) Ω)
    (e : EqOn f g Ω) : EqOn (trace M f) (trace M' g) Ω := by
  rw [trace_dir, trace_dir]
  refine eq_smul (eq_sum fun i _ => eq_sum fun j _ => ?_) _
  exact eq_mul (hm i j) (hw.dir_congr (hw.dir_congr e _) _)

variable [ArcTheory] [TransferTheory] [FilterTheory]

theorem Well.trace (h : Well w Ω f) (hw : Wide w Ω) (hm : ∀ i j, Well w Ω (M i j)) :
    Well w Ω (trace M f) := by
  rw [trace_dir]
  exact (Well.sum fun i _ => Well.sum fun j _ => (hm i j).mul
    ((h.dir hw _).dir hw _)).smul _

theorem Well.trace_sub (h : Well w Ω f) (k : Well w Ω g) (hw : Wide w Ω) :
    EqOn (Avg.trace M (f - g)) (Avg.trace M f - Avg.trace M g) Ω := by
  rw [trace_dir, trace_dir, trace_dir, ← smul_sub, ← Finset.sum_sub_distrib]
  refine eq_smul (eq_sum fun i _ => ?_) _
  rw [← Finset.sum_sub_distrib]
  refine eq_sum fun j _ => ?_
  rw [← mul_sub]
  refine eq_mul (fun _ _ => rfl) ((hw.dir_congr (h.deep.dir_sub k.deep _) _).trans ?_)
  exact (h.dir hw _).deep.dir_sub (k.dir hw _).deep _

theorem Well.price_trace (h : Well w Ω f) (hw : Wide w Ω)
    {q} (hm : ∀ i j, PriceOn Ω q (M i j)) (hp : PriceOn Ω p f) :
    PriceOn Ω (q + (p - w - w)) (Avg.trace M f) := by
  rw [trace_dir]
  refine pay_smul (pay_sum fun i _ => pay_sum fun j _ => pay_mul (hm i j) ?_) eighth
  exact (h.dir hw _).deep.price_dir hw (h.deep.price_dir hw hp (price_ep _)) (price_ep _)

end

/-! ## Differential polynomials, lifted to series -/

section

variable {σ : Type} [Finite σ]

theorem brS_apply (H G : Series σ (Wave Θ)) (n) :
    brS H G n = ∑ e ∈ n.split, br (H e.1) (G e.2) := rfl

theorem brS_eq_sum (H G : Series σ (Wave Θ)) :
    brS H G =
      ∑ j, ((H.map (dp j)) * (G.map (dx j)) - (H.map (dx j)) * (G.map (dp j))) := by
  ext n : 1
  rw [brS_apply]
  simp only [br_eq_sum]
  rw [Finset.sum_comm]
  simp only [Series.sum_apply, Series.sub_apply, Series.mul_apply, Series.map_apply,
    Finset.sum_sub_distrib]

theorem traceS_dir (M) (H : Series σ OH) :
    H.map (trace M) = (8 : KC)⁻¹ • ∑ i, ∑ j,
      Series.C (M i j) * ((H.map (dir (ep j))).map (dir (ep i))) := by
  ext n : 1
  simp only [Series.smul_apply, Series.sum_apply, Series.C_mul_apply, Series.map_apply]
  exact trace_dir

end

/-! ## Elementary mean rules -/

namespace Proof

variable {i : Type} [Finite i] {F F' : OP i} {A A' : OH}

theorem mean_mul (A : OH) (F : OP i) :
    Clock.mean (inert A * F) = A * Clock.mean F := by
  funext z
  exact Clock.mean_map (fun y => LinearMap.mulLeft K (A y)) F z

theorem mean_smul (c : KC) (F : OP i) :
    Clock.mean (c • F) = c • Clock.mean F := mean_mul (fun _ => c) F

theorem eq_mean (h : EqOn F F' (over Ω)) : EqOn (Clock.mean F) (Clock.mean F') Ω :=
  fun _ hz => Clock.mean_congr fun _ => h hz

theorem eq_inert (h : EqOn A A' Ω) : EqOn (inert A : Wave Θ) (inert A') (over Ω) :=
  fun _ hz => h hz

theorem eq_osc (h : EqOn F F' (over Ω)) : EqOn (Clock.osc F) (Clock.osc F') (over Ω) :=
  eq_sub h (eq_inert (eq_mean h))

end Proof

/-! ## Split the equation into named pieces

`spin`: bracket used in both the flux and the oscillatory equation.
`cross`: interaction with integrated lower fluxes.
`kick`: oscillatory forcing (before multiplying by cutoff).
`rest`: fault minus the diagonal linear term; strictly triangular
in generator degree.
-/

namespace Proof

variable {i σ : Type} [Finite i] [Finite σ]

section

variable (d : Device i) (H : Series σ (OP i)) (G : ℕ → Series σ (OP i))
variable (ℓ : ℕ)

def spin : Series σ (OP i) := brS (oscS H) (diff G ℓ)

def kick : Series σ (OP i) :=
  (if ℓ = 0 then oscS H else 0) + oscS (spin H G ℓ)

def cross : Series σ (OP i) :=
  ∑ j ∈ Finset.range ℓ, brS ((flux H G j).map inert) (G (ℓ - 1 - j))

def off {A : Type} [Zero A] (F : Series σ A) : Series σ A := by
  classical
  exact ⟨fun n => if n = 0 then 0 else F n⟩

def rest : Series σ (OP i) :=
  brS ((off (meanS H)).map inert) (G ℓ) + cross H G ℓ +
    (kick H G ℓ).map (fun f => inert d.χ * f)

theorem fault_eq : d.fault H G ℓ =
    brS ((meanS H).map inert) (G ℓ) + cross H G ℓ +
      (kick H G ℓ).map (fun f => inert d.χ * f) := rfl

theorem flux_eq : flux H G ℓ = ((ℓ : KC) + 1)⁻¹ • meanS (spin H G ℓ) := rfl

theorem flux_apply (n) :
    flux H G ℓ n = ((ℓ : KC) + 1)⁻¹ • Clock.mean (spin H G ℓ n) := rfl

theorem gain_apply (n) :
    gain H G n = ∑ j ∈ Finset.range n.size, flux H G j n := rfl

theorem result_zero : d.result H G 0 = meanS H 0 := by
  rw [Device.result, Series.mul_apply_zero, Series.sub_apply, Series.one_apply_zero,
    Series.add_apply, Series.map_apply, gain_apply, MI.size_zero, Finset.range_zero,
    Finset.sum_empty, trace_zero, sub_zero, one_mul, add_zero]

end

section

variable {A : Type} [Zero A] (F : Series σ A)
omit [Zoom] [Finite σ]

theorem off_zero : off F 0 = 0 := ite_eq_left rfl

theorem off_pos {n} (h : n ≠ 0) : off F n = F n := ite_eq_right h

end

variable {H H' : Series σ (OP i)} {G G' : ℕ → Series σ (OP i)}
variable {d d' : Device i} {Q : OH} {n : MI σ}

theorem fault_split (ℓ : ℕ) :
    d.fault H G ℓ n = br (inert (meanS H 0)) (G ℓ n) + rest d H G ℓ n := by
  rw [fault_eq, rest]
  simp only [Series.add_apply, ← add_assoc]
  refine congrArg (fun a => a + _ + _) ?_
  classical
  have hm : (0, n) ∈ n.split := MI.mem_split.mpr (zero_add n)
  rw [brS_apply, brS_apply]
  simp only [Series.map_apply, ← Finset.add_sum_erase _ _ hm, off_zero]
  rw [show (inert 0 : OP i) = 0 from rfl, br_zero_left, zero_add]
  refine congrArg (_ + ·) (Finset.sum_congr rfl ?_)
  rintro ⟨a, b⟩ e
  obtain ⟨hne, he⟩ := Finset.mem_erase.mp e
  have ha : a ≠ 0 := by
    rintro rfl
    have : b = n := (zero_add b).symm.trans (MI.mem_split.mp he)
    exact hne (by rw [this])
  rw [off_pos _ ha]

omit [Finite σ] in
theorem mean_lead (h : EqOn (H 0) (inert Q) (over Ω)) : EqOn (meanS H 0) Q Ω :=
  (eq_mean h).trans fun _ _ => congrFun (Clock.mean_inert _) _

omit [Finite σ] in
theorem osc_lead (h : EqOn (H 0) (inert Q) (over Ω)) :
    EqOn (oscS H 0) 0 (over Ω) :=
  (eq_osc h).trans fun _ _ => congrFun (Clock.osc_inert _) _

/-! ## Triangularity in generator degree; uniqueness -/

section

variable (hw : Wide w Ω)
include hw

theorem br_eq_zero_left {a b : OP i} (ha : EqOn a 0 (over Ω)) :
    EqOn (br a b) 0 (over Ω) :=
  (hw.br_congr ha (fun _ _ => rfl)).trans fun _ _ => congrFun (br_zero_left _) _

theorem br_eq_zero_right {a b : OP i} (hb : EqOn b 0 (over Ω)) :
    EqOn (br a b) 0 (over Ω) :=
  (hw.br_congr (fun _ _ => rfl) hb).trans fun _ _ => congrFun (br_zero_right _) _

private theorem brS_congr_lower {a a' b b' : Series σ (OP i)}
    (hz : EqOn (a 0) 0 (over Ω)) (ha : ∀ m ≤ n, EqOn (a m) (a' m) (over Ω))
    (hb : ∀ m < n, EqOn (b m) (b' m) (over Ω)) :
    EqOn (brS a b n) (brS a' b' n) (over Ω) := by
  rw [brS_apply, brS_apply]
  refine eq_sum fun e he => ?_
  rcases (MI.snd_le he).lt_or_eq with h|h
  · exact hw.br_congr (ha _ (MI.fst_le he)) (hb _ h)
  · have : e.1 = 0 := add_right_cancel
      ((MI.mem_split.mp he).trans (h.symm.trans (zero_add e.2).symm))
    rw [this]
    exact (br_eq_zero_left hw hz).trans
      (br_eq_zero_left hw ((ha 0 (by rw [← this]; exact MI.fst_le he)).symm.trans hz)).symm

theorem flux_zero (h : EqOn (H 0) (inert Q) (over Ω)) (ℓ) :
    EqOn (flux H G ℓ 0) 0 Ω := by
  rw [flux_apply, spin, brS_apply, MI.split_zero, Finset.sum_singleton]
  refine (eq_smul (eq_mean (br_eq_zero_left hw (osc_lead h))) _).trans ?_
  rw [Clock.mean_zero, smul_zero]
  exact fun _ _ => rfl

variable (hlead : EqOn (H 0) (inert Q) (over Ω))
variable (h : ∀ m ≤ n, EqOn (H m) (H' m) (over Ω))
variable (g : ∀ ℓ, ∀ m < n, EqOn (G ℓ m) (G' ℓ m) (over Ω))
include hlead h g

private theorem spin_congr (ℓ) :
    EqOn (spin H G ℓ n) (spin H' G' ℓ n) (over Ω) := by
  refine brS_congr_lower hw (osc_lead hlead) (fun m hm => eq_osc (h m hm)) ?_
  intro m hm
  cases ℓ with
  | zero => exact g _ _ hm
  | succ _ => exact eq_sub (g _ _ hm) (g _ _ hm)

private theorem flux_congr (ℓ) :
    EqOn (flux H G ℓ n) (flux H' G' ℓ n) Ω := by
  rw [flux_apply, flux_apply]
  exact eq_smul (eq_mean (spin_congr hw hlead h g ℓ)) _

private theorem rest_congr (hχ : EqOn d.χ d'.χ Ω) (ℓ) :
    EqOn (rest d H G ℓ n) (rest d' H' G' ℓ n) (over Ω) := by
  simp only [rest, Series.add_apply, cross, Series.sum_apply, Series.map_apply]
  refine eq_add (eq_add ?_ (eq_sum fun j _ => ?_)) (eq_mul (eq_inert hχ) ?_)
  · refine brS_congr_lower hw ?_ (fun m hm => ?_) (g _)
    · rw [Series.map_apply, off_zero]
      exact fun _ _ => rfl
    · rw [Series.map_apply, Series.map_apply]
      by_cases e : m = 0
      · rw [e, off_zero, off_zero]; exact fun _ _ => rfl
      rw [off_pos _ e, off_pos _ e]
      exact eq_inert (eq_mean (h _ hm))
  · refine brS_congr_lower hw (eq_inert (flux_zero hw hlead j)) (fun m hm => ?_) (g _)
    exact eq_inert (flux_congr hw hlead (fun _ le => h _ (le.trans hm))
      (fun _ _ lt => g _ _ (lt.trans_le hm)) j)
  · rw [kick, kick, Series.add_apply, Series.add_apply]
    refine eq_add ?_ (eq_osc (spin_congr hw hlead h g ℓ))
    split
    · exact eq_osc (h _ le_rfl)
    · exact fun _ _ => rfl

end

variable {D : Set (MI σ)} {B : Guard i} {ε : ℝ}

private theorem br_diagonal (s : d.Equation D Ω H G)
    (hw : Wide w Ω) (hlead : EqOn (H 0) (inert Q) (over Ω))
    (hn : n ∈ D) (ℓ) {x} (hx : x ∈ over Ω) :
    br (inert Q) (G ℓ n) x = -rest d H G ℓ n x := by
  have e := s.fault ℓ n hn hx
  rw [fault_split, Pi.add_apply,
    hw.br_congr (eq_inert (mean_lead hlead)) (fun _ _ => rfl) hx] at e
  exact eq_neg_of_add_eq_zero_left e

theorem unique [ArcTheory] (s : d.Equation D Ω H G) (s' : d'.Equation D Ω H' G')
    (hd : MI.Down D) (hw : Wide w Ω) (hε : 0 < ε) (sec : B.Secures Ω w ε d Q)
    (lead : EqOn (H 0) (inert Q) (over Ω))
    (hχ : EqOn d.χ d'.χ Ω) (hM : ∀ j k, EqOn (d.M j k) (d'.M j k) Ω)
    (h : ∀ n ∈ D, EqOn (H n) (H' n) (over Ω))
    (adm : ∀ ℓ, ∀ n ∈ D, B.Admit Ω (G ℓ n))
    (adm' : ∀ ℓ, ∀ n ∈ D, B.Admit Ω (G' ℓ n)) :
    d.Matches D Ω H G d' H' G' := by
  have lead' := (h 0 hd.zero).symm.trans lead
  have gen : ∀ n ∈ D, ∀ ℓ, EqOn (G ℓ n) (G' ℓ n) (over Ω) := by
    intro n
    induction n using MI.strong_induction with
    | _ n ih =>
      intro hn ℓ
      have restEq := rest_congr hw lead (fun _ hm => h _ (hd.mem hn hm))
        (fun j _ hm => ih _ hm (hd.mem hn hm.le) j) hχ ℓ
      have brEq : EqOn (br (inert Q) (G ℓ n - G' ℓ n)) 0 (over Ω) := by
        obtain ⟨_, a⟩ := s.wellG ℓ n hn
        obtain ⟨_, a'⟩ := s'.wellG ℓ n hn
        refine (a.deep.br_sub a'.deep _).trans ?_
        intro x hx
        rw [Pi.sub_apply, br_diagonal s hw lead hn ℓ hx,
          br_diagonal s' hw lead' hn ℓ hx, restEq hx, sub_self]
        rfl
      have bd : ∃ p, Above Ω p (G ℓ n - G' ℓ n) := by
        obtain ⟨_, a⟩ := s.boundG ℓ n hn
        obtain ⟨_, a'⟩ := s'.boundG ℓ n hn
        exact ⟨_, (a.mono (min_le_left ..)).sub (a'.mono (min_le_right ..))⟩
      intro x hx
      refine sub_eq_zero.mp (zero_of_price fun p => ?_)
      have t := sec.inverse (p := p + w + w) hε
        (sec.admit_sub (adm ℓ n hn) (adm' ℓ n hn)) bd (.congr .zero brEq.symm) x hx
      rw [add_sub_cancel_right, add_sub_cancel_right] at t
      exact t
  have fl (ℓ) (n) (hn : n ∈ D) : EqOn (flux H G ℓ n) (flux H' G' ℓ n) Ω :=
    flux_congr hw lead (fun _ hm => h _ (hd.mem hn hm))
      (fun j _ hm => gen _ (hd.mem hn hm.le) j) ℓ
  have gn (n) (hn : n ∈ D) : EqOn (gain H G n) (gain H' G' n) Ω := by
    rw [gain_apply, gain_apply]
    exact eq_sum fun j _ => fl j n hn
  refine ⟨fun ℓ n hn => gen n hn ℓ, fl, fun n hn => ?_⟩
  rw [Device.result, Device.result, Series.mul_apply, Series.mul_apply]
  refine eq_sum fun e he => eq_mul ?_ ?_
  · rw [Series.sub_apply, Series.sub_apply, Series.map_apply, Series.map_apply]
    exact eq_sub (fun _ _ => rfl) (hw.trace_congr hM (gn _ (hd.mem hn (MI.fst_le he))))
  · have hm := hd.mem hn (MI.snd_le he)
    rw [Series.add_apply, Series.add_apply]
    exact eq_add (eq_mean (h _ hm)) (gn _ hm)

/-! ## Homotopy time tail

In generator degree `n` the flux, generator and residual all truncate
at time degree `n.size` (exclusive). This relies on a positive-degree
oscillatory input, wide phase domains and preservation of zero by
the primitive on admitted data.
-/

def Order {X : Type} (D : Set (MI σ)) (U : Set X) (k : ℕ) (F : Series σ (X → KC)) : Prop :=
  ∀ n ∈ D, n.size < k → EqOn (F n) 0 U

section

variable {X : Type} {U : Set X} {k k' : ℕ} {F F' : Series σ (X → KC)}

theorem Order.zero : Order D U k 0 := fun _ _ _ _ _ => rfl

theorem Order.any : Order D U 0 F := fun _ _ h => False.elim (Nat.not_lt_zero _ h)

theorem Order.add (h : Order D U k F) (h' : Order D U k F') : Order D U k (F + F') := by
  intro n hn l x hx
  rw [Series.add_apply, Pi.add_apply, h n hn l hx, h' n hn l hx]
  exact add_zero _

theorem Order.sum {ι : Type} {s : Finset ι} {F : ι → Series σ (X → KC)}
    (h : ∀ j ∈ s, Order D U k (F j)) :
    Order D U k (∑ j ∈ s, F j) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

theorem Order.le (h : Order D U k F) (hk : k' ≤ k) : Order D U k' F :=
  fun _ hn l => h _ hn (l.trans_le hk)

variable {A : Series σ OH}

theorem Order.inert (h : Order D Ω k A) :
    Order D (over Ω) k (A.map inert : Series σ (Wave Θ)) :=
  fun n hn l => eq_inert (h n hn l)

theorem Order.osc (h : Order D (over Ω) k H) :
    Order D (over Ω) k (oscS H) :=
  fun n hn l => (eq_osc (h n hn l)).trans fun _ _ => congrFun Clock.osc_zero _

theorem Order.brS (h : Order D (over Ω) k H) (h' : Order D (over Ω) k' H')
    (hd : MI.Down D) (hw : Wide w Ω) :
    Order D (over Ω) (k + k') (brS H H') := by
  intro n hn l x hx
  rw [brS_apply, Finset.sum_apply]
  refine Finset.sum_eq_zero fun e he => ?_
  rw [← MI.mem_split.mp he, MI.size_add] at l
  by_cases lt : e.1.size < k
  · exact br_eq_zero_left hw (h _ (hd.mem hn (MI.fst_le he)) lt) hx
  · exact br_eq_zero_right hw (h' _ (hd.mem hn (MI.snd_le he)) (by omega)) hx

end

def Tail (D : Set (MI σ)) (Ω : Port) (G : ℕ → Series σ (OP i)) : Prop :=
  ∀ ℓ, Order D (over Ω) (ℓ + 1) (G ℓ)

theorem valid_tail (h : d.Valid D Ω w B H G) : Tail D Ω G :=
  fun ℓ n hn l => h.tailG ℓ n hn (Nat.le_of_lt_succ l)

section

variable (s : d.Prepared D Ω w ε B Q H)
include s

theorem order_osc : Order D (over Ω) 1 (oscS H) := by
  intro n _ l
  have : n = 0 := MI.size_eq_zero.mp (by omega)
  subst n
  exact osc_lead s.lead

variable (t : Tail D Ω G)
include t

theorem order_spin (ℓ) : Order D (over Ω) (ℓ + 1) (spin H G ℓ) := by
  rw [Nat.add_comm]
  refine (order_osc s).brS ?_ s.down s.wide
  cases ℓ with
  | zero => exact .any
  | succ ℓ =>
    intro n hn l x hx
    rw [diff, Series.sub_apply, Pi.sub_apply, t ℓ n hn l hx, t (ℓ+1) n hn (by omega) hx]
    exact sub_self _

theorem order_flux (ℓ) : Order D Ω (ℓ + 1) (flux H G ℓ) := by
  intro n hn l
  rw [flux_apply]
  refine (eq_smul (eq_mean (order_spin s t ℓ n hn l)) _).trans ?_
  rw [Clock.mean_zero, smul_zero]
  exact fun _ _ => rfl

theorem order_fault (ℓ) : Order D (over Ω) (ℓ + 1) (d.fault H G ℓ) := by
  rw [fault_eq]
  refine Order.add (Order.add ?_ ?_) ?_
  · exact (Order.any.brS (t ℓ) s.down s.wide).le (by omega)
  · refine Order.sum fun j hj => ?_
    have := Finset.mem_range.mp hj
    exact ((order_flux s t j).inert.brS (t _) s.down s.wide).le (by omega)
  · have k : Order D (over Ω) (ℓ + 1) (kick H G ℓ) := by
      refine Order.add ?_ (order_spin s t ℓ).osc
      split
      · subst ℓ; exact order_osc s
      · exact .zero
    intro n hn l x hx
    rw [Series.map_apply, Pi.mul_apply, k n hn l hx]
    exact mul_zero _

end

/-- One-input form of guard improvement, removing `J 0`. -/
theorem improve_one (s : B.Secures Ω w ε d Q) {F A}
    (hf : B.Admit Ω F) (ha : B.Admit Ω A)
    (hp : B.wt p F) (hg : Above Ω (p + ε + w) (A - br (inert Q) F)) :
    B.wt (p + ε) (F - d.J A) := by
  refine s.wt_congr (s.improve hf ha s.admit_zero hp ?_) ?_
  · rw [sub_zero]
    exact hg
  · intro x hx
    rw [Pi.add_apply, s.zero hx]
    exact add_zero _

theorem update_tail (s : d.Prepared D Ω w ε B Q H) (v : d.Valid D Ω w B H G) :
    Tail D Ω (d.update H G) := by
  intro ℓ n hn l
  rw [Device.update, Series.sub_apply, Series.map_apply]
  have t := valid_tail v
  intro x hx
  apply zero_of_price
  intro p
  have fz := t ℓ n hn l
  have u := improve_one (p := p + w - ε) s.secure (v.admitG ℓ n hn) (v.admit_fault ℓ n hn)
    (s.secure.wt_congr s.secure.wt_zero fz.symm)
    (.sub (.congr .zero (order_fault s t ℓ n hn l).symm)
      (.congr .zero (br_eq_zero_right s.wide fz).symm))
  have h := s.secure.of_wt u x hx
  rw [sub_add_cancel, add_sub_cancel_right] at h
  exact h

end Proof

/-! ## Means and oscillatory support -/

section

variable {i : Type} [Finite i] {f : OP i}

omit [Finite i] in
private theorem slice (h : LiftsOn f (over Ω)) {z} (hz : z ∈ Ω) {S} :
    LiftsOn (fun t => f (t, z)) S :=
  h.comp (LiftsOn.id.pair (.const z)) fun _ _ => hz

variable [IntegrationTheory] [GenericTheory]

theorem Well.mean (h : Well w (over Ω) f) (hw : Wide w Ω) :
    Well w Ω (Clock.mean f) where
  lifts := LiftsOn.integralZ_finite (h.lifts.comp
    (LiftsOn.id.snd.pair LiftsOn.id.fst) (fun _ hz => hz.1))
  hol z hz := hol_integralZ (fun t _ => (h.freeze t).hol z hz)
    (fun _ hy => (slice h.lifts (hw z hz hy)).integrableZ)

theorem Proof.pay_mean (h : LiftsOn f (over Ω)) (hp : Above Ω p f) :
    PriceOn Ω p (Clock.mean f) := by
  intro z hz
  rw [← zero_add p]
  exact price_integralZ_finite (by rw [unitZ_mass]; exact .one)
    (slice h hz) (fun _ _ => hp _ hz)

omit [GenericTheory] in
theorem Well.mean_dir (h : Well w (over Ω) f) (hw : Wide w Ω) (v : Phase 4) :
    EqOn (Clock.mean (Avg.dir (0, v) f)) (Avg.dir v (Clock.mean f)) Ω := by
  intro z hz
  have e := hasDifZ_integralZ_finite_hol (μ := unitZ) (f := fun z t => f (t, z))
    (fun t _ => (h.freeze t).hol z hz) (fun _ hy => slice h.lifts (hw z hz hy))
    (.disc w z) v
  refine Eq.trans ?_ e.difZ.symm
  exact integralZ_congr fun t _ => congrFun (freeze_dir v f t) z

theorem Well.osc (h : Well w (over Ω) f) (hw : Wide w Ω) :
    Well w (over Ω) (Clock.osc f) :=
  h.sub (h.mean hw).inert

end

namespace Proof

variable {i : Type} [Finite i] {B : Guard i} {f g : OP i}

theorem hard_add (a : B.Hard Ω f) (b : B.Hard Ω g) : B.Hard Ω (f + g) := by
  simpa only [zero_sub, sub_neg_eq_add] using a.sub (Guard.Hard.zero.sub b)

theorem hard_sum {α : Type} {s : Finset α} {f : α → OP i} (h : ∀ j ∈ s, B.Hard Ω (f j)) :
    B.Hard Ω (∑ j ∈ s, f j) :=
  Finset.sum_induction _ _ (fun _ _ => hard_add) .zero h

omit [Finite i] in
theorem dir_inert (A : OH) (v : Phase 4) :
    dir (0, v) (inert A : OP i) = inert (dir v A) := by
  funext x
  exact congrFun (freeze_dir v _ x.1) x.2

variable [IntegrationTheory]

/-- The bracket of a stationary profile against a hard input is hard,
including zero mean: differentiation commutes with mean on the
working discs. -/
theorem hard_br (h : B.Hard Ω f) (r : Well w (over Ω) f)
    (hw : Wide w Ω) (hz : Wide w (Ω \ B.zone)) (A : OH) :
    B.Hard Ω (br (inert A) f) where
  support := br_eq_zero_right hz h.support
  mean := by
    rw [br_dir, Clock.mean_sum]
    intro z zm
    have e (v : Phase 4) : Clock.mean (dir (0, v) f) z = 0 := by
      rw [r.mean_dir hw v zm, hw.dir_congr h.mean v zm, dir_zero]; rfl
    rw [Finset.sum_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Clock.mean_sub, dir_inert, dir_inert, mean_mul, mean_mul, Pi.sub_apply, Pi.mul_apply,
      Pi.mul_apply, e, e, mul_zero, mul_zero, sub_self]

variable {σ : Type} [Finite σ] {D : Set (MI σ)} {ε : ℝ} {d : Device i} {Q : OH}
variable {H : Series σ (OP i)} {G : ℕ → Series σ (OP i)}

theorem hard_fault (s : d.Prepared D Ω w ε B Q H)
    (r : ∀ ℓ, ∀ n ∈ D, Well w (over Ω) (G ℓ n))
    (h : ∀ ℓ, ∀ n ∈ D, B.Hard Ω (G ℓ n))
    (ℓ) {n} (hn : n ∈ D) : B.Hard Ω (d.fault H G ℓ n) := by
  have brs (T : Series σ OH) (j) : B.Hard Ω (brS (T.map inert) (G j) n) := by
    rw [brS_apply]
    refine hard_sum fun e he => ?_
    have hd := s.down.mem hn (MI.snd_le he)
    exact hard_br (h j _ hd) (r j _ hd) s.wide s.secure.wide _
  rw [fault_eq, Series.add_apply, Series.add_apply, cross, Series.sum_apply, Series.map_apply]
  refine hard_add (hard_add (brs _ _) (hard_sum fun _ _ => brs _ _)) ⟨?_, ?_⟩
  · have km : Clock.mean (kick H G ℓ n) = 0 := by
      rw [kick, Series.add_apply, Clock.mean_add]
      change _ + Clock.mean (Clock.osc _) = 0
      rw [Clock.mean_osc, add_zero]
      split
      · exact Clock.mean_osc _
      · exact Clock.mean_zero
    rw [mean_mul, km, mul_zero]
    exact fun _ _ => rfl
  · intro x hx
    rw [Pi.mul_apply, inert, s.secure.χ hx]
    exact zero_mul _

end Proof

end

namespace Proof
open scoped RealArith

open Set ZoomCalc
open Raw (PriceOn Above)

attribute [local irreducible] difZ

variable [Zoom]

variable {p q w δ : ℝ}

/-- Two inputs priced `p`; their difference priced `p + δ`. Also remembers
well-behavedness to take derivatives, means, etc. -/
structure Pair {X R : Type} [Sub X] [Prices X] [Arcs X] [Reps X R]
    (w : ℝ) (S : Set X) (δ p : ℝ) (f f' : X → KC) : Prop where
  well : Well w S f
  well' : Well w S f'
  left : PriceOn S p f
  right : PriceOn S p f'
  sub_price : PriceOn S (p + δ) (f - f')

namespace Pair

section

variable {X R : Type} [Sub X] [Prices X] [Arcs X] [Reps X R]
variable {S : Set X} {f f' g g' : X → KC}

theorem mono (h : Pair w S δ p f f') (l : q ≤ p) : Pair w S δ q f f' :=
  ⟨h.well, h.well', h.left.mono l, h.right.mono l, h.sub_price.mono (by gcongr)⟩

theorem diag (h : Well w S f) (hp : PriceOn S p f) : Pair w S δ p f f :=
  ⟨h, h, hp, hp, by rw [sub_self]; exact .zero⟩

theorem zero : Pair w S δ p 0 0 := diag .zero .zero

theorem of_eq_zero (h : Well w S f) (h' : Well w S f') (e : EqOn f 0 S) (e' : EqOn f' 0 S) :
    Pair w S δ p f f' where
  well := h
  well' := h'
  left := .congr .zero e.symm
  right := .congr .zero e'.symm
  sub_price := .sub (.congr .zero e.symm) (.congr .zero e'.symm)

theorem add (h : Pair w S δ p f f') (k : Pair w S δ p g g') :
    Pair w S δ p (f + g) (f' + g') :=
  ⟨h.well.add k.well, h.well'.add k.well', h.left.add k.left, h.right.add k.right, by
    rw [add_sub_add_comm]
    exact h.sub_price.add k.sub_price⟩

theorem sub (h : Pair w S δ p f f') (k : Pair w S δ p g g') :
    Pair w S δ p (f - g) (f' - g') :=
  ⟨h.well.sub k.well, h.well'.sub k.well', h.left.sub k.left, h.right.sub k.right, by
    rw [sub_sub_sub_comm]
    exact h.sub_price.sub k.sub_price⟩

theorem mul (h : Pair w S δ p f f') (k : Pair w S δ q g g') :
    Pair w S δ (p + q) (f * g) (f' * g') :=
  ⟨h.well.mul k.well, h.well'.mul k.well', pay_mul h.left k.left, pay_mul h.right k.right, by
    rw [show f * g - f' * g' = (f - f') * g + f' * (g - g') by
      rw [sub_mul, mul_sub, sub_add_sub_cancel]]
    exact .add ((pay_mul h.sub_price k.left).mono (by rarith))
      ((pay_mul h.right k.sub_price).mono (by rarith))⟩

theorem smul (h : Pair w S δ p f f') {c : KC} (hc : Price 0 c) :
    Pair w S δ p (c • f) (c • f') :=
  ((diag (.const c) (fun _ _ => hc)).mul h).mono (zero_add p).ge

theorem sum {ι : Type} {s : Finset ι} {f f' : ι → X → KC}
    (h : ∀ j ∈ s, Pair w S δ p (f j) (f' j)) :
    Pair w S δ p (∑ j ∈ s, f j) (∑ j ∈ s, f' j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end

variable {i : Type} [Finite i] {Ω : Port} {f f' : OP i}

omit [Finite i] in
theorem inert {f f' : OH} (h : Pair w Ω δ p f f') :
    Pair w (over Ω) δ p (inert f : OP i) (inert f') :=
  ⟨h.well.inert, h.well'.inert, h.left.inert, h.right.inert, h.sub_price.inert⟩

variable [ArcTheory] [TransferTheory] [FilterTheory]

theorem dir {X R : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
    [AddCommGroup R] [Module ℝ R] [Reps X R] [RepsCart X R]
    {S : Set X} {f f'} (h : Pair w S δ p f f') (hw : Wide w S) {v} (hv : Price 0 v) :
    Pair w S δ (p - w) (dir v f) (dir v f') where
  well := h.well.dir hw _
  well' := h.well'.dir hw _
  left := h.well.deep.price_dir hw h.left hv
  right := h.well'.deep.price_dir hw h.right hv
  sub_price :=
    (((h.well.sub h.well').deep.price_dir hw h.sub_price hv).mono (by rarith)).congr
      (h.well.deep.dir_sub h.well'.deep _)

theorem br (h : Pair w (over Ω) δ p f f') {g g'}
    (k : Pair w (over Ω) δ q g g') (hw : Wide w Ω) :
    Pair w (over Ω) δ ((p - w) + (q - w)) (br f g) (br f' g') := by
  rw [br_dir, br_dir]
  refine sum fun j _ => sub ?_ ?_
  · exact mul (h.dir hw.over ⟨.zero, price_ep j⟩) (k.dir hw.over ⟨.zero, price_ex j⟩)
  · exact mul (h.dir hw.over ⟨.zero, price_ex j⟩) (k.dir hw.over ⟨.zero, price_ep j⟩)

theorem trace {f f' : OH} (h : Pair w Ω δ p f f') {M}
    (k : ∀ j l, Pair w Ω δ q (M j l) (M j l)) (hw : Wide w Ω) :
    Pair w Ω δ (q + (p - w - w)) (trace M f) (trace M f') := by
  rw [trace_dir, trace_dir]
  exact (sum fun j _ => sum fun l _ => (k j l).mul
    ((h.dir hw (price_ep _)).dir hw (price_ep _))).smul eighth

variable [IntegrationTheory] [GenericTheory]

omit [ArcTheory] [TransferTheory] [FilterTheory]

theorem mean (h : Pair w (over Ω) δ p f f') (hw : Wide w Ω) :
    Pair w Ω δ p (Clock.mean f) (Clock.mean f') where
  well := h.well.mean hw
  well' := h.well'.mean hw
  left := pay_mean h.well.lifts h.left
  right := pay_mean h.well'.lifts h.right
  sub_price := by
    rw [← Clock.mean_sub]
    exact pay_mean (h.well.sub h.well').lifts h.sub_price

theorem osc (h : Pair w (over Ω) δ p f f') (hw : Wide w Ω) :
    Pair w (over Ω) δ p (Clock.osc f) (Clock.osc f') :=
  h.sub (h.mean hw).inert

end Pair

variable {σ : Type}

/-- Remove one reserve on positive degree. Then the tariff is
subadditive on all splits, including those with a zero input degree. -/
def base (T : PayScale σ) (n : MI σ) : ℝ := by
  classical
  exact if n = 0 then 0 else T.fee n - T.reserve

variable {T : PayScale σ} {D : Set (MI σ)}

section

omit [Zoom]

theorem base_zero : base T 0 = 0 := ite_eq_left rfl

theorem base_pos {n : MI σ} (h : n ≠ 0) : base T n = T.fee n - T.reserve := ite_eq_right h

theorem base_split [Finite σ] (t : T.Fits D w) {n} (hn : n ∈ T.degrees) {e} (he : e ∈ n.split) :
    base T n ≤ base T e.1 + base T e.2 := by
  obtain rfl := MI.mem_split.mp he
  by_cases h : e.1 = 0
  · rw [h, base_zero, zero_add, zero_add]
  by_cases h' : e.2 = 0
  · rw [h', base_zero, add_zero, add_zero]
  have hs : e.1 + e.2 ≠ 0 := fun eq => h (add_eq_zero.mp eq).1
  rw [base_pos hs, base_pos h, base_pos h']
  rarith [t.split h h' hn]

end

/-- Series pair estimate at base tariff plus `p`. -/
def Bond {X R : Type} [Sub X] [Prices X] [Arcs X] [Reps X R]
    (T : PayScale σ) (S : Set X) (δ p : ℝ) (F F' : Series σ (X → KC)) : Prop :=
  ∀ n ∈ T.degrees, Pair T.w S δ (base T n + p) (F n) (F' n)

namespace Bond

section

variable {X R : Type} [Sub X] [Prices X] [Arcs X] [Reps X R]
variable {S : Set X} {F F' G G' : Series σ (X → KC)}

theorem mono (h : Bond T S δ p F F') (l : q ≤ p) : Bond T S δ q F F' :=
  fun n hn => (h n hn).mono (by gcongr)

theorem pos (h : Bond T S δ p F F') {n} (hn : n ∈ T.degrees) (hne : n ≠ 0) :
    Pair T.w S δ (T.fee n - T.reserve + p) (F n) (F' n) :=
  base_pos hne ▸ h n hn

theorem add (h : Bond T S δ p F F') (k : Bond T S δ p G G') :
    Bond T S δ p (F + G) (F' + G') :=
  fun n hn => (h n hn).add (k n hn)

theorem sub (h : Bond T S δ p F F') (k : Bond T S δ p G G') :
    Bond T S δ p (F - G) (F' - G') :=
  fun n hn => (h n hn).sub (k n hn)

theorem mul [Finite σ] (h : Bond T S δ p F F') (k : Bond T S δ q G G') (t : T.Fits D w) :
    Bond T S δ (p + q) (F * G) (F' * G') := by
  intro n hn
  rw [Series.mul_apply, Series.mul_apply]
  refine Pair.sum fun e he => ?_
  exact ((h _ (t.down.mem hn (MI.fst_le he))).mul
    (k _ (t.down.mem hn (MI.snd_le he)))).mono (by rarith [base_split t hn he])

end

variable {i : Type} {Ω : Port} {F F' G G' : Series σ (OP i)}

theorem inert {F F' : Series σ OH} (h : Bond T Ω δ p F F') :
    Bond T (over Ω) δ p (F.map inert : Series σ (OP i)) (F'.map inert) :=
  fun n hn => (h n hn).inert

variable [ArcTheory] [TransferTheory] [FilterTheory] [Finite i]

theorem br [Finite σ] (h : Bond T (over Ω) δ p F F') (k : Bond T (over Ω) δ q G G')
    (t : T.Fits D w) (hw : Wide T.w Ω) :
    Bond T (over Ω) δ (p + q - 2 * T.w) (brS F G) (brS F' G') := by
  intro n hn
  rw [brS_apply, brS_apply]
  refine Pair.sum fun e he => ?_
  exact ((h _ (t.down.mem hn (MI.fst_le he))).br
    (k _ (t.down.mem hn (MI.snd_le he))) hw).mono (by rarith [base_split t hn he])

end Bond

/-! ## One-step estimates

Two simultaneous valid inputs, compared with increment `δ`.
The inductive hypothesis on generators uses guard weight
rather than price. We start at positive degrees only; degree
zero is handled qualitatively by vanishing.
-/

variable {i : Type}

def Strong (T : PayScale σ) (B : Guard i) (p : ℝ) (G : ℕ → Series σ (OP i)) : Prop :=
  ∀ ℓ, ∀ n ∈ T.degrees, n ≠ 0 → B.wt (T.fee n - 5 * T.w + p) (G ℓ n)

variable [Finite σ] [Finite i]

structure Step (d : Device i) (D : Set (MI σ)) (Ω : Port) (w ε : ℝ)
    (B : Guard i) (Q Q' : OH) (T : PayScale σ) (δ : ℝ)
    (H H' : Series σ (OP i)) (G G' : ℕ → Series σ (OP i)) : Prop where
  prep : d.Prepared D Ω w ε B Q H
  prep' : d.Prepared D Ω w ε B Q' H'
  valid : d.Valid D Ω w B H G
  valid' : d.Valid D Ω w B H' G'
  fits : T.Fits D w
  delta : T.Delta (over Ω) δ H H'
  cash : Strong T B 0 G
  cash' : Strong T B 0 G'
  bridge : Strong T B δ (G - G')

variable {d : Device i} {Ω : Port} {ε : ℝ} {B : Guard i} {Q Q' : OH}
variable {H H' : Series σ (OP i)} {G G' : ℕ → Series σ (OP i)} {n : MI σ}

omit [Finite σ] in
theorem Strong.price (h : Strong T B p G)
    (sec : B.Secures Ω w ε d Q) (hw : w ≤ T.w)
    (ℓ) (hn : n ∈ T.degrees) (hne : n ≠ 0) :
    Above Ω (T.fee n - 6 * T.w + p) (G ℓ n) :=
  (sec.of_wt (h ℓ n hn hne)).mono (by rarith [hw])

namespace Step

variable (s : Step d D Ω w ε B Q Q' T δ H H' G G')
include s

theorem wide : Wide T.w Ω := s.prep.wide.weaken s.fits.cost

theorem pos : 0 < T.w :=
  s.prep.ε_pos.trans_le (s.prep.ε_le.trans s.fits.cost)

theorem reserve : 100 * T.w ≤ T.reserve := s.fits.reserve

theorem pair_pos (hn : n ∈ T.degrees) (hne : n ≠ 0) :
    Pair T.w (over Ω) δ (T.fee n) (H n) (H' n) :=
  ⟨(s.prep.well _ (s.fits.subset hn)).weaken s.fits.cost,
    (s.prep'.well _ (s.fits.subset hn)).weaken s.fits.cost,
    s.delta.left _ hn hne, s.delta.right _ hn hne, s.delta.pos _ hn hne⟩

theorem pair_head : Pair T.w (over Ω) δ (-T.w) (H 0) (H' 0) where
  well := (s.prep.well _ s.prep.down.zero).weaken s.fits.cost
  well' := (s.prep'.well _ s.prep.down.zero).weaken s.fits.cost
  left := (s.prep.price.inert.congr s.prep.lead.symm).mono (neg_le_neg s.fits.cost)
  right := (s.prep'.price.inert.congr s.prep'.lead.symm).mono (neg_le_neg s.fits.cost)
  sub_price := s.delta.head.mono (by rarith [s.pos])

theorem generator (ℓ) : Bond T (over Ω) δ (T.reserve - 6 * T.w) (G ℓ) (G' ℓ) := by
  intro n hn
  have m := s.fits.subset hn
  have w1 := (s.valid.wellG ℓ n m).weaken s.fits.cost
  have w2 := (s.valid'.wellG ℓ n m).weaken s.fits.cost
  by_cases e : n = 0
  · subst n
    exact .of_eq_zero w1 w2 (s.valid.tailG ℓ _ m (by simp)) (s.valid'.tailG ℓ _ m (by simp))
  rw [base_pos e]
  exact ⟨w1, w2,
    (s.cash.price s.prep.secure s.fits.cost ℓ hn e).mono (by rarith),
    (s.cash'.price s.prep.secure s.fits.cost ℓ hn e).mono (by rarith),
    (s.bridge.price s.prep.secure s.fits.cost ℓ hn e).mono (by rarith)⟩

variable [IntegrationTheory] [GenericTheory]

theorem osc : Bond T (over Ω) δ T.reserve (oscS H) (oscS H') := by
  intro n hn
  by_cases e : n = 0
  · subst n
    have a := s.pair_head.osc s.wide
    exact .of_eq_zero a.well a.well' (osc_lead s.prep.lead) (osc_lead s.prep'.lead)
  rw [base_pos e, sub_add_cancel]
  exact (s.pair_pos hn e).osc s.wide

theorem stationary : Bond T Ω δ (-T.w) (meanS H) (meanS H') := by
  intro n hn
  by_cases e : n = 0
  · subst n
    rw [base_zero, zero_add]
    exact s.pair_head.mean s.wide
  rw [base_pos e]
  exact ((s.pair_pos hn e).mean s.wide).mono (by rarith [s.pos, s.reserve])

theorem stationary_off : Bond T Ω δ T.reserve (off (meanS H)) (off (meanS H')) := by
  intro n hn
  by_cases e : n = 0
  · subst n
    rw [off_zero, off_zero]
    exact .zero
  rw [off_pos _ e, off_pos _ e, base_pos e, sub_add_cancel]
  exact (s.pair_pos hn e).mean s.wide

variable [ArcTheory] [TransferTheory] [FilterTheory]

theorem spins (ℓ) :
    Bond T (over Ω) δ (2 * T.reserve - 8 * T.w) (spin H G ℓ) (spin H' G' ℓ) := by
  have u : Bond T (over Ω) δ (T.reserve - 6 * T.w) (diff G ℓ) (diff G' ℓ) := by
    cases ℓ with
    | zero => exact s.generator _
    | succ _ => exact (s.generator _).sub (s.generator _)
  exact (s.osc.br u s.fits s.wide).mono (by rarith)

theorem fluxes (ℓ) :
    Bond T Ω δ (2 * T.reserve - 8 * T.w) (flux H G ℓ) (flux H' G' ℓ) := by
  intro n hn
  rw [flux_apply, flux_apply]
  exact ((s.spins ℓ n hn).mean s.wide).smul (time_price _)

theorem gains :
    Bond T Ω δ (2 * T.reserve - 8 * T.w) (gain H G) (gain H' G') := by
  intro n hn
  rw [gain_apply, gain_apply]
  exact Pair.sum fun j _ => s.fluxes j n hn

theorem kicks (ℓ) : Bond T (over Ω) δ T.reserve (kick H G ℓ) (kick H' G' ℓ) := by
  refine Bond.add ?_ ?_
  · split
    · exact s.osc
    · exact fun _ _ => Pair.zero
  · exact fun n hn =>
      ((s.spins ℓ n hn).osc s.wide).mono (by rarith [s.reserve, s.pos])

theorem remainder (ℓ) :
    Bond T (over Ω) δ (T.reserve - T.w) (rest d H G ℓ) (rest d H' G' ℓ) := by
  refine Bond.add (Bond.add ?_ ?_) ?_
  · exact (s.stationary_off.inert.br (s.generator ℓ) s.fits s.wide).mono
      (by rarith [s.reserve, s.pos])
  · intro n hn
    rw [cross, cross, Series.sum_apply, Series.sum_apply]
    exact Pair.sum fun j _ => ((s.fluxes j).inert.br (s.generator _) s.fits s.wide n hn).mono
      (by rarith [s.reserve, s.pos])
  · intro n hn
    have cut : Pair T.w Ω δ (-w) d.χ d.χ :=
      .diag (s.prep.well_χ.weaken s.fits.cost) s.prep.secure.χ_price
    exact (cut.inert.mul (s.kicks ℓ n hn)).mono (by rarith [s.fits.cost])

theorem tax :
    Bond T Ω δ (2 * T.reserve - 11 * T.w)
      ((gain H G).map (trace d.M)) ((gain H' G').map (trace d.M)) := by
  intro n hn
  have m (j k) : Pair T.w Ω δ (-w) (d.M j k) (d.M j k) :=
    .diag ((s.prep.well_M j k).weaken s.fits.cost) (s.prep.secure.m_price j k)
  exact ((s.gains n hn).trace m s.wide).mono (by rarith [s.fits.cost])

theorem correction :
    Bond T Ω δ (2 * T.reserve - 12 * T.w)
      (d.result H G - meanS H) (d.result H' G' - meanS H') := by
  have e (H : Series σ (OP i)) G : d.result H G - meanS H =
      gain H G - (gain H G).map (trace d.M) * (meanS H + gain H G) := by
    rw [Device.result, sub_mul, one_mul, sub_right_comm, add_sub_cancel_left]
  rw [e, e]
  exact (s.gains.mono (by rarith [s.pos])).sub
    ((s.tax.mul (s.stationary.add (s.gains.mono (by rarith [s.reserve, s.pos]))) s.fits).mono
      (by rarith))

theorem result_pos (hn : n ∈ T.degrees) (hne : n ≠ 0) :
    Pair T.w Ω δ (T.fee n) (d.result H G n) (d.result H' G' n) := by
  have c : Pair T.w Ω δ (T.fee n) _ _ :=
    (s.correction.pos hn hne).mono (by rarith [s.reserve, s.pos])
  have a : Pair T.w Ω δ (T.fee n) (meanS H n) (meanS H' n) :=
    (s.pair_pos hn hne).mean s.wide
  simpa only [Series.sub_apply, sub_add_cancel] using c.add a

omit [ArcTheory] [TransferTheory] [FilterTheory] in
theorem mean_head :
    PriceOn Ω (δ + 100 * T.w) (meanS H 0 - meanS H' 0) := by
  change PriceOn _ _ (Clock.mean _ - Clock.mean _)
  rw [← Clock.mean_sub]
  exact pay_mean (s.pair_head.well.sub s.pair_head.well').lifts s.delta.head

theorem result : T.Delta Ω δ (d.result H G) (d.result H' G') where
  left _ hn hne := (s.result_pos hn hne).left
  right _ hn hne := (s.result_pos hn hne).right
  head := by rw [result_zero, result_zero]; exact s.mean_head
  pos _ hn hne := (s.result_pos hn hne).sub_price

/-- Absolute within the price envelope: the diagonal part is exactly
the background bracket locally; the remainder starts high enough at
positive order. -/
theorem advance_cash : Strong T B 0 (d.update H G) := by
  intro ℓ n hn hne
  have hd := s.fits.subset hn
  have gain := improve_one s.prep.secure (s.valid.admitG ℓ n hd)
    (s.valid.admit_fault ℓ n hd) (s.cash ℓ n hn hne)
  refine s.prep.secure.wt_mono (le_add_of_nonneg_right s.prep.ε_pos.le) (gain ?_)
  refine (((s.remainder ℓ).pos hn hne).left.mono ?_).congr ?_
  · rarith [s.prep.ε_le, s.fits.cost, s.pos]
  · intro x hx
    rw [Pi.sub_apply, fault_split, Pi.add_apply,
      s.wide.br_congr (eq_inert (mean_lead s.prep.lead)) (fun _ _ => rfl) hx,
      add_sub_cancel_left]

/-- In the difference comparison, the secondary diagonal term due to
change in the background is particularly high price. -/
theorem residual (ℓ) (hn : n ∈ T.degrees) (hne : n ≠ 0) :
    Above Ω (T.fee n - T.w + δ)
      (d.fault H G ℓ n - d.fault H' G' ℓ n - br (inert Q) (G ℓ n - G' ℓ n)) := by
  have g := (s.generator ℓ).pos hn hne
  have a : Deep T.w (over Ω) (inert (meanS H 0) : OP i) :=
    (s.stationary 0 s.fits.down.zero).well.deep.inert
  have a' : Deep T.w (over Ω) (inert (meanS H' 0) : OP i) :=
    (s.stationary 0 s.fits.down.zero).well'.deep.inert
  have secondary := (a.sub a').price_br g.well'.deep s.wide s.wide s.mean_head.inert g.right
  have rem := ((s.remainder ℓ).pos hn hne).sub_price
  refine Raw.PriceOn.congr (.add (secondary.mono ?_) (rem.mono ?_)) ?_
  · rarith [s.pos]
  · rarith
  · intro x hx
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [fault_split, fault_split, Pi.add_apply, Pi.add_apply, a.sub_br a' _ hx,
      ← s.wide.br_congr (eq_inert (mean_lead s.prep.lead)) (fun _ _ => rfl) hx,
      g.well.deep.br_sub g.well'.deep _ hx, Pi.sub_apply, Pi.sub_apply, add_sub_add_comm]
    abel

theorem advance : Strong T B (δ + ε) (d.update H G - d.update H' G') := by
  intro ℓ n hn hne
  have hd := s.fits.subset hn
  have v := s.prep.secure.improve
    (s.prep.secure.admit_sub (s.valid.admitG ℓ n hd) (s.valid'.admitG ℓ n hd))
    (s.valid.admit_fault ℓ n hd) (s.valid'.admit_fault ℓ n hd)
    (s.bridge ℓ n hn hne)
    ((s.residual ℓ hn hne).mono (by rarith [s.prep.ε_le, s.fits.cost, s.pos]))
  simp only [Device.update, Pi.sub_apply, Series.sub_apply, Series.map_apply]
  rw [← add_assoc, sub_sub_sub_comm, ← sub_add]
  exact v

end Step

/-! ## Picard iteration -/

section

omit [Finite σ]

variable (sec : B.Secures Ω w ε d Q)
include sec

theorem strong_zero : Strong T B p 0 := fun _ _ _ _ => sec.wt_zero

theorem Strong.sub (a : Strong T B p G) (b : Strong T B p G') : Strong T B p (G - G') :=
  fun ℓ n hn he => sec.wt_sub (a ℓ n hn he) (b ℓ n hn he)

theorem Strong.mono (a : Strong T B p G) (l : q ≤ p) : Strong T B q G :=
  fun ℓ n hn he => sec.wt_mono (add_le_add (le_refl _) l) (a ℓ n hn he)

theorem Strong.trans {G''} (a : Strong T B p (G - G')) (b : Strong T B p (G' - G'')) :
    Strong T B p (G - G'') := by
  rw [← sub_add_sub_cancel G G' G'']
  exact fun ℓ n hn he => sec.wt_add (a ℓ n hn he) (b ℓ n hn he)

theorem Strong.symm (a : Strong T B p (G - G')) : Strong T B p (G' - G) := by
  simpa only [zero_sub, neg_sub] using (strong_zero sec).sub sec a

end

structure Run (d : Device i) (D : Set (MI σ)) (Ω : Port) (w ε : ℝ)
    (B : Guard i) (Q : OH) (T : PayScale σ) (H : Series σ (OP i)) : Prop where
  prep : d.Prepared D Ω w ε B Q H
  trial (k) : d.Valid D Ω w B H (d.trial H k)
  fits : T.Fits D w
  pays : T.Pays (over Ω) H

open Filter

omit [Zoom] in
theorem grow (he : 0 < ε) (p : ℝ) : ∀ᶠ k : ℕ in atTop, p ≤ k * ε := by
  obtain ⟨k, hk⟩ := exists_nat_gt (p / ε)
  filter_upwards [eventually_ge_atTop k] with l hl
  exact (div_le_iff₀ he).mp (hk.le.trans (by exact_mod_cast hl))

namespace Run

variable (r : Run d D Ω w ε B Q T H)
include r

theorem diagonal : T.Delta (over Ω) δ H H :=
  ⟨r.pays, r.pays, by rw [sub_self]; exact .zero,
    fun _ _ _ => by rw [sub_self]; exact .zero⟩

theorem diag_step (v : d.Valid D Ω w B H G) (cash : Strong T B 0 G) :
    Step d D Ω w ε B Q Q T 0 H H G G :=
  ⟨r.prep, r.prep, v, v, r.fits, r.diagonal, cash, cash, cash.sub r.prep.secure cash⟩

variable [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory] [GenericTheory]

theorem cash (k) : Strong T B 0 (d.trial H k) := by
  induction k with
  | zero =>
    rw [Device.trial_zero]
    exact strong_zero r.prep.secure
  | succ k ih =>
    rw [Device.trial_succ]
    exact (r.diag_step (r.trial k) ih).advance_cash

theorem bridge (r' : Run d D Ω w ε B Q' T H') (h : T.Delta (over Ω) δ H H') (k) :
    Strong T B δ (d.trial H k - d.trial H' k) := by
  induction k with
  | zero =>
    rw [Device.trial_zero, Device.trial_zero, sub_self]
    exact strong_zero r.prep.secure
  | succ k ih =>
    rw [Device.trial_succ, Device.trial_succ]
    have s : Step d D Ω w ε B Q Q' T δ H H' _ _ :=
      ⟨r.prep, r'.prep, r.trial k, r'.trial k, r.fits, h, r.cash k, r'.cash k, ih⟩
    exact s.advance.mono r.prep.secure (le_add_of_nonneg_right r.prep.ε_pos.le)

theorem progress {k l : ℕ} (h : k ≤ l) :
    Strong T B (k * ε) (d.trial H k - d.trial H l) := by
  induction k generalizing l with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    exact (r.cash _).sub r.prep.secure (r.cash _)
  | succ k ih =>
    cases l with
    | zero => simp at h
    | succ l =>
      rw [Device.trial_succ, Device.trial_succ, Nat.cast_succ, add_mul, one_mul]
      have s : Step d D Ω w ε B Q Q T (k * ε) H H _ _ :=
        ⟨r.prep, r.prep, r.trial k, r.trial l, r.fits, r.diagonal,
          r.cash k, r.cash l, ih (Nat.le_of_succ_le_succ h)⟩
      exact s.advance

theorem cauchy {k l : ℕ} (h : k ≤ l) (ℓ) (hn : n ∈ T.degrees) :
    Above Ω (T.fee n - 6 * T.w + k * ε) (d.trial H k ℓ n - d.trial H l ℓ n) := by
  by_cases e : n = 0
  · subst n
    exact .sub (.congr .zero ((r.trial k).tailG ℓ _ r.prep.down.zero (by simp)).symm)
      (.congr .zero ((r.trial l).tailG ℓ _ r.prep.down.zero (by simp)).symm)
  exact (r.progress h).price r.prep.secure r.fits.cost ℓ hn e

theorem limit (ℓ) (hn : n ∈ T.degrees) {x} (hx : x ∈ over Ω) :
    Convs (fun k => d.trial H k ℓ n x) (d.gen H ℓ n x) := by
  rw [Device.gen_at]
  apply Classical.epsilon_spec
  apply PriceCauchy.complete
  intro p
  obtain ⟨k, hk⟩ := (grow r.prep.ε_pos (p - (T.fee n - 6 * T.w))).exists
  exact ⟨k, fun l hl m hm =>
    ((r.cauchy hl ℓ hn _ hx).sub_symm.sub_trans (r.cauchy hm ℓ hn _ hx)).mono (by rarith [hk])⟩

theorem rate (k ℓ : ℕ) (hn : n ∈ T.degrees) :
    Above Ω (T.fee n - 6 * T.w + k * ε) (d.trial H k ℓ n - d.gen H ℓ n) := by
  intro x hx
  obtain ⟨l, h, hp⟩ := ((eventually_ge_atTop k).and
    (r.limit ℓ hn hx (T.fee n - 6 * T.w + k * ε))).exists
  exact Price.sub_trans (r.cauchy h ℓ hn x hx) hp

theorem finish (k : ℕ) : Strong T B (k * ε) (d.trial H k - d.gen H) := by
  obtain ⟨l, h, hp⟩ := ((eventually_ge_atTop k).and
    (grow r.prep.ε_pos (k * ε + T.w))).exists
  refine (r.progress h).trans r.prep.secure ?_
  intro ℓ n hn _
  exact r.prep.secure.wt_of ((r.rate l ℓ hn).mono (by rarith [hp]))

theorem gen_cash : Strong T B 0 (d.gen H) := by
  simpa only [Device.trial_zero, sub_zero, Nat.cast_zero, zero_mul] using
    (r.finish 0).symm r.prep.secure

theorem gen_bridge (r' : Run d D Ω w ε B Q' T H') (h : T.Delta (over Ω) δ H H') :
    Strong T B δ (d.gen H - d.gen H') := by
  obtain ⟨k, hk⟩ := (grow r.prep.ε_pos δ).exists
  have sec := r.prep.secure
  exact (((r.finish k).mono sec hk).symm sec).trans sec
    ((r.bridge r' h k).trans sec ((r'.finish k).mono sec hk))

/-- Compare to one last would-be step. The preconditioned residual
vanishes, so by detection the residual vanishes. -/
theorem solve (v : d.Valid D Ω w B H (d.gen H)) (ℓ) (hn : n ∈ T.degrees) :
    EqOn (d.fault H (d.gen H) ℓ n) 0 (over Ω) := by
  by_cases e : n = 0
  · subst n
    exact order_fault r.prep (valid_tail v) ℓ _ r.prep.down.zero (by simp)
  have sec := r.prep.secure
  refine sec.detects (v.admit_fault ℓ n (r.fits.subset hn)) ?_
  intro x hx
  apply zero_of_price
  intro p
  obtain ⟨k, hk⟩ := (grow r.prep.ε_pos (p - (T.fee n - 6 * T.w))).exists
  have s : Step d D Ω w ε B Q Q T (k * ε) H H _ _ :=
    ⟨r.prep, r.prep, r.trial k, v, r.fits, r.diagonal, r.cash k, r.gen_cash, r.finish k⟩
  have h := (r.finish (k+1)).symm sec
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, Device.trial_succ] at h
  have a := ((h.trans sec s.advance).price sec r.fits.cost ℓ hn e).mono
    (show p ≤ _ by rarith [hk, r.prep.ε_pos])
  rw [Pi.sub_apply, Device.update, Series.sub_apply, Series.sub_apply, sub_sub_cancel] at a
  exact a _ hx

end Run

/-! ## Payoff -/

section

variable [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory] [GenericTheory]

theorem lip (a : d.Session D Ω w ε B Q H) (a' : d.Session D Ω w ε B Q' H')
    (t : T.Fits D w) (h : T.Delta (over Ω) δ H H') : d.PaidLip Ω T δ H H' := by
  have r : Run d D Ω w ε B Q T H := ⟨a.toPrepared, a.trial, t, h.left⟩
  have r' : Run d D Ω w ε B Q' T H' := ⟨a'.toPrepared, a'.trial, t, h.right⟩
  have s : Step d D Ω w ε B Q Q' T δ H H' (d.gen H) (d.gen H') :=
    ⟨r.prep, r'.prep, a.gen, a'.gen, t, h, r.gen_cash, r'.gen_cash, r.gen_bridge r' h⟩
  exact {
    turn := by rw [Device.turn_eq, Device.turn_eq]; exact s.result
    gen ℓ _ hn he := ((s.generator ℓ).pos hn he).sub_price.mono (by rarith [s.pos])
    flux ℓ _ hn he := ((s.fluxes ℓ).pos hn he).sub_price.mono (by rarith [s.pos])
    correction _ hn he := by
      rw [Device.turn_eq, Device.turn_eq]
      exact (s.correction.pos hn he).sub_price.mono (by rarith [s.pos]) }

theorem pay (a : d.Session D Ω w ε B Q H) (t : T.Fits D w) (h : T.Pays (over Ω) H) :
    d.Paid Ω T ε H := by
  have r : Run d D Ω w ε B Q T H := ⟨a.toPrepared, a.trial, t, h⟩
  have s := r.diag_step a.gen r.gen_cash
  exact {
    turn := by rw [Device.turn_eq]; exact s.result.left
    gen ℓ _ hn he := ((s.generator ℓ).pos hn he).left.mono (by rarith [s.pos])
    flux ℓ _ hn he := ((s.fluxes ℓ).pos hn he).left.mono (by rarith [s.pos])
    correction _ hn he := by
      rw [Device.turn_eq]
      exact (s.correction.pos hn he).left.mono (by rarith [s.pos])
    rate k ℓ _ hn _ := (r.rate k ℓ hn).mono (by rarith [s.pos]) }

end

omit [Finite i] in
/-- There is no growth restriction implicit in the tariff business:
to get convergence through any fixed degree one can always fit
a sufficiently steep tariff, even for a family. -/
theorem tariff {β : Type} {Ω : β → Port} {H : β → Series σ (OP i)}
    (hd : MI.Down D) (hn : n ∈ D)
    (bd : ∀ m ∈ D, ∃ p, ∀ b, Above (Ω b) p (H b m)) (w : ℝ) :
    ∃ T : PayScale σ, T.Fits D w ∧ n ∈ T.degrees ∧ ∀ b, T.Pays (over (Ω b)) (H b) := by
  let S := {m | m ≤ n}
  have fin : S.Finite := (MI.cap n.size).finite_toSet.subset
    fun _ h => MI.mem_cap.mpr (MI.size_mono h)
  let := fin.fintype
  choose p hp using fun m : S => bd m.val (hd.mem hn m.property)
  obtain ⟨c, hc⟩ := (finite_range p).bddBelow
  let r := 100 * w
  let slope := min (c - r) 0
  let T : PayScale σ := ⟨S, fun m => slope * m.size + r, r, w⟩
  have fits : T.Fits D w :=
    ⟨MI.down_le n, fun _ h => hd.mem hn h, le_rfl, le_rfl, by
      intro m m' _ _ _
      dsimp only [T]
      rw [MI.size_add, Nat.cast_add, mul_add]
      rarith⟩
  refine ⟨T, fits, show n ≤ n from le_rfl, fun b m hm he => (hp ⟨m, hm⟩ b).mono ?_⟩
  refine le_trans ?_ (hc (mem_range_self (f := p) _))
  have hms : (1 : ℝ) ≤ m.size := by exact_mod_cast (MI.size_pos.mpr he)
  have h0 : slope ≤ 0 := min_le_right ..
  have h1 : slope ≤ c - r := min_le_left ..
  change slope * m.size + r ≤ c
  rarith [mul_le_mul_of_nonpos_left hms h0, h1]

end Proof

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Avg
