module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.SolverCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Item
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab.EchoRaysMarkDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab.Sync
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseNormal

/-!
# Filling theorem (regular)

Interface of `SolverTheory`. ADS qecho. We use compact tensors on the whole closed
cylinder. Thus e.g. a vanishing-equation statement need only refer to vanishing
on the cylinder (`SameT`). Recall `toll k` (a price budget for working with these
solutions).

The settings for a solver run include a tiny speed (see `Plan.Run`). Then:

* Given a small enough momentum signal, `solve` gives a solution with that
  momentum.
* At **any** solution (close enough to background), `jac` gives a field with
  prescribed linearized momentum and prescribed linearized bulk defect.
  As required by Bianchi the latter must satisfy compatibility (`divB`).
  We also have an estimate: if compatibility is only approximately satisfied,
  we still attain exact linearized momentum; the error in the linearized field
  equation is bounded in terms of the compatibility error.
* These solvers preserve families and have agreement properties (making them
  consistent for phase shifts etc.).
* The kernel of the linearized fill problem (Jacobi fields with zero linearized
  momentum) consists of gauge variations.
* The actual drive starts at least quadratically (around exact background at zero speed).
* Also included: FG-jet correction (`snap`) results and a linearized secular
  response result (`deltaW`), all compatible with our palettes.

For instance, given `hr : P.Run k σ`:

* Palette and price for the solution: `hr.solver.solve`.
* Momentum and equation: `hr.solver.solve_eqs`.
* Drive price: `hr.solver.drive`, `hr.solver.drive_vac_price`.

For families the palette and price use `hr.solver.solve` with `hr` from the family
setting; for the equation use `solve_eqs` pointwise.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Lab

variable [Request] [Design] [Block] [Loom]

open scoped Matrix in
/-- Gauge generators: same palette; vanish in the collar. -/
structure Plan.Gauge (P : Plan) (k w : ℝ) (Y : TField (KV 4)) : Prop where
  bulk : P.Bulk k Y
  price : PriceT w Y
  collar (θ x) : x ∈ kTube → P.s.Collar x → Y θ x = 0
  deck : DeckT Y kTube
  invt (θ t v) : ktx t v ∈ kTube →
    Y θ (ktx t (-v)) = mirDisk *ᵥ Y θ (ktx t v)

section

variable [SolverOps]

/-! ## Palette and price -/

namespace Family

variable {X R : Type} [Reps X R]

/-- The fill theorem for families. -/
structure Protocol (F : Family X) (σ : X → Speed) : Prop where
  bg_bulk : F.Bulk 0 (bg σ)
  bg_metric (w) : F.Metric σ w (bg σ)

  metric_add {w g h} : F.Metric σ w g → F.Variation σ w h → 0 < w → F.Metric σ w (g + h)

  drive {w g} : F.Metric σ w g →
    F.Signal w (fun x => Lab.drive (σ x) (g x))

  dDrive {w h} : F.Variation σ w h →
    F.Signal w (fun x => Lab.dDrive (σ x) (h x))

  mom {w g} : toll F.k ≤ w → F.Metric σ w g →
    F.Signal (w - toll F.k) (fun x => Lab.mom (σ x) (g x))

  dmom {w g h} : F.Metric σ (toll F.k) g → F.Variation σ w h →
    F.Signal (w - toll F.k) (fun x => Lab.dmom (σ x) (g x) (h x))

  snap {w g} : toll F.k ≤ w → F.Metric σ w g →
    F.Metric σ (w - toll F.k / 10) (F.snap σ g)

  dsnap {w g h} : F.Metric σ (toll F.k) g → F.Variation σ w h →
    F.Variation σ (w - toll F.k / 10) (F.dsnap σ g h)

  res {w g} : toll F.k ≤ w → F.Metric σ w g →
    (∀ x ∈ F.dom, Clean (σ x).ν (g x)) →
    F.Source (w - toll F.k) (fun x => Lab.res (σ x).ν (g x))

  linRes {w g h} : F.Metric σ (toll F.k) g →
    (∀ x ∈ F.dom, Clean (σ x).ν (g x)) →
    F.Variation σ w h →
    (∀ x ∈ F.dom, CleanVar (σ x).ν (g x) (h x)) →
    F.Source (w - toll F.k) (fun x => Lab.linRes (σ x).ν (g x) (h x))

  solve {w p} : 2 * toll F.k ≤ w → F.Signal w p →
    F.Metric σ (w - toll F.k) (F.solve σ p)

  jac {g w f p} : F.Metric σ (2 * toll F.k) g →
    (∀ x ∈ F.dom, Vac (σ x) (g x)) →
    F.Source w f → F.Signal w p →
    F.Variation σ (w - toll F.k) (F.jac σ g f p)

end Family

/-! ## Equations and further estimates -/

namespace Plan

/-- Taylor estimates at metrics allowed in a solver run. Here `τ` is
the budget (also an input threshold); `cost` is the price test at the output,
e.g. `PriceT` (only measuring on the closed cylinder). -/
structure Taylor (P : Plan) (k : ℝ) (σ : Speed) (τ : ℝ) {A : Type} [Sub A]
    (cost : ℝ → A → Prop) (L : LabTen → A) (D : LabTen → LabTen → A) : Prop where
  lip {g j w} :
    P.Metric k σ τ g → P.Metric k σ τ j → PriceT w (g - j) →
    cost (w - τ) (L g - L j)
  dlip {g j w v h} :
    P.Metric k σ τ g → P.Metric k σ τ j → PriceT w (g - j) →
    P.Variation k σ v h → cost (v + w - τ) (D g h - D j h)
  sec {g j w v h} :
    P.Metric k σ τ g → P.Metric k σ τ j → PriceT w (g - j) →
    P.Variation k σ v h → τ ≤ v → w ≤ v →
    cost (v + w - τ) (L (g + h) - L g - D j h)

omit [SolverOps] in
theorem Taylor.quad {P : Plan} {k : ℝ} {σ : Speed} {τ} {A : Type} [Sub A]
    {cost} {L : LabTen → A} {D} (H : P.Taylor k σ τ cost L D)
    {g v h} (hg : P.Metric k σ τ g) (hh : P.Variation k σ v h) (hv : τ ≤ v) :
    cost (2 * v - τ) (L (g + h) - L g - D g h) := by
  rw [two_mul]
  exact H.sec hg hg (by rw [sub_self]; exact PriceT.zero) hh hv le_rfl

/-- The fill theorem at one plan (combined below with the palette and price results). -/
structure Laws (P : Plan) (k : ℝ) (σ : Speed) : Prop where
  bg_vac : Vac σ (bgT σ)
  bg_drive : drive σ (bgT σ) = 0
  bg_mom : mom σ (bgT σ) = 0

  solve_eqs {p} : P.Signal k (2 * toll k) p →
    Vac σ (solve P.s σ p) ∧ mom σ (solve P.s σ p) = p

  solve_zero : solve P.s σ 0 = bgT σ

  jac_eqs {g w f p} : P.Metric k σ (2 * toll k) g → Vac σ g →
    P.Source k w f → P.Signal k w p →
    CleanVar σ.ν g (jac P.s σ g f p) ∧ dmom σ g (jac P.s σ g f p) = p

  jac_price {g w f p e} : P.Metric k σ (2 * toll k) g → Vac σ g →
    P.Source k w f → P.Signal k w p → PriceT e (divB σ.ν g f) →
    PriceT (e - toll k) (linRes σ.ν g (jac P.s σ g f p) - f)

  kernel {g w h} : P.Metric k σ (2 * toll k) g → Vac σ g →
    P.Variation k σ w h → Jacobi σ g h → dmom σ g h = 0 →
    dDrive σ h = 0 ∧ ∃ Y, P.Gauge k (w - toll k) Y ∧ SameT (shift σ.ν g Y) h

  drive_vac_price {w g} : 2 * toll k ≤ w → Price w σ → P.Metric k σ w g → Vac σ g →
    ∀ θ x, Price (2*w - toll k) (drive σ g θ x)

  dDrive_bg {w h} : σ = 0 → P.Variation k σ w h → Jacobi σ (bgT σ) h → dDrive σ h = 0

  snap_clean {g} : P.Metric k σ (toll k) g → Clean σ.ν (snap P.s σ g)

  snap_drive {g} : P.Metric k σ (toll k) g → drive σ (snap P.s σ g) = drive σ g

  dsnap_clean {g w h} : P.Metric k σ (toll k) g → P.Variation k σ w h →
    CleanVar σ.ν (snap P.s σ g) (dsnap P.s σ g h)

  dsnap_drive {g w h} : P.Metric k σ (toll k) g → P.Variation k σ w h →
    dDrive σ (dsnap P.s σ g h) = dDrive σ h

  snap_taylor :
    P.Taylor k σ (toll k) PriceT (snap P.s σ) (dsnap P.s σ)

  mom_taylor :
    P.Taylor k σ (toll k) Price (mom σ) (dmom σ)

  snap_mom_taylor :
    P.Taylor k σ (toll k) Price
      (fun g => mom σ (snap P.s σ g))
      (fun g h => dmom σ (snap P.s σ g) (dsnap P.s σ g h))

  snap_res_taylor :
    P.Taylor k σ (toll k) PriceT
      (fun g => res σ.ν (snap P.s σ g))
      (fun g h => linRes σ.ν (snap P.s σ g) (dsnap P.s σ g h))

/-- Full fill theorem at one plan. -/
structure Protocol (P : Plan) (k : ℝ) (σ : Speed) : Prop extends Laws P k σ where
  single : (Family.singleton P k).Protocol (fun _ => σ)

/-- Comparing two solver runs, at possibly different speeds. -/
structure Paired (P : Plan) (k : ℝ) (σ : Speed) (Q : Plan) (l : ℝ) (τ : Speed)
    (r : Phase → Phase → Prop) : Prop where
  solve {p p'} :
    P.Signal k (2 * toll k) p → Q.Signal l (2 * toll l) p' → AgreeW r p p' →
    AgreeT r (solve P.s σ p) (solve Q.s τ p') kTube

  jac {g w f p g' w' f' p'} :
    P.Metric k σ (2 * toll k) g → Vac σ g → P.Source k w f → P.Signal k w p →
    Q.Metric l τ (2 * toll l) g' → Vac τ g' → Q.Source l w' f' → Q.Signal l w' p' →
    AgreeT r g g' kTube → AgreeT r f f' kTube → AgreeW r p p' →
    AgreeT r (jac P.s σ g f p) (jac Q.s τ g' f' p') kTube

end Plan

/-! ## Full theorem -/

end

class SolverTheory [SecNorm] [SolverOps] : Prop where
  fam {X R : Type} [Reps X R] {F : Family X} {σ} :
    F.Run σ → F.Protocol σ

  laws {P : Plan} {k σ} : P.Run k σ → P.Laws k σ

  fam_deltaW {X R : Type} [Reps X R] {F : Family X} {w Λ} :
    F.Valid → F.Signal w Λ → F.Signal (w - toll F.k) (F.deltaW Λ)

  deltaW_match {P : Plan} {k w Λ} {ν : Phase} :
    P.Valid k → P.Signal k w Λ → ν.Label →
    Pack.DriveMatch qDrive (signalCoeff ν Λ) (signalCoeff ν (deltaW P.s Λ))

  sync {P Q : Plan} {k l σ τ r} :
    P.Run k σ → Q.Run l τ → P.s = Q.s → Lab.Relation σ τ r → P.Paired k σ Q l τ r

  sync_deltaW {P Q : Plan} {k w Λ l w' Λ' r} :
    P.Valid k → Q.Valid l → P.Signal k w Λ → Q.Signal l w' Λ' → AgreeW r Λ Λ' →
    AgreeW r (deltaW P.s Λ) (deltaW Q.s Λ')

section

variable [SecNorm] [SolverOps] [SolverTheory]

theorem Family.Run.solver {X R : Type} [Reps X R] {F : Family X} {σ}
    (h : F.Run σ) : F.Protocol σ := SolverTheory.fam h

theorem Plan.Run.solver {P : Plan} {k σ} (h : P.Run k σ) : P.Protocol k σ where
  toLaws := SolverTheory.laws h
  single := h.single.solver

theorem SolverTheory.plan_deltaW {P : Plan} {k w Λ}
    (hp : P.Valid k) (h : P.Signal k w Λ) :
    P.Signal k (w - toll k) (deltaW P.s Λ) :=
  (fam_deltaW (Family.valid_singleton.mpr hp) h.single).eval () (Set.mem_univ _)

end

/-! ## Pointwise conveniences -/

namespace Plan.Protocol

variable [SolverOps] {P : Plan} {k : ℝ} {σ : Speed} {w : ℝ} {g h : LabTen}

theorem jac_linRes (s : P.Protocol k σ) {f : LabTen} {p : WallTen}
    (hg : P.Metric k σ (2 * toll k) g) (vac : Vac σ g)
    (hf : P.Source k w f) (hp : P.Signal k w p)
    (hc : SameT (divB σ.ν g f) 0) :
    SameT (linRes σ.ν g (jac P.s σ g f p)) f := by
  refine PriceT.same fun e => ?_
  have he : PriceT (e + toll k) (divB σ.ν g f) :=
    fun θ x hx => (hc θ x hx).symm ▸ Price.zero
  simpa only [add_sub_cancel_right] using s.jac_price hg vac hf hp he

theorem bg_bulk (s : P.Protocol k σ) : P.Bulk k (bgT σ) :=
  s.single.bg_bulk.bulk () (Set.mem_univ _)

theorem bg_metric (s : P.Protocol k σ) (w) : P.Metric k σ w (bgT σ) :=
  (s.single.bg_metric w).eval () (Set.mem_univ _)

theorem metric_add (s : P.Protocol k σ) (hg : P.Metric k σ w g)
    (hh : P.Variation k σ w h) (hw : 0 < w) : P.Metric k σ w (g + h) :=
  (s.single.metric_add hg.single hh.single hw).eval () (Set.mem_univ _)

theorem drive (s : P.Protocol k σ) (hg : P.Metric k σ w g) :
    P.Signal k w (Lab.drive σ g) :=
  (s.single.drive hg.single).eval () (Set.mem_univ _)

theorem dDrive (s : P.Protocol k σ) (hh : P.Variation k σ w h) :
    P.Signal k w (Lab.dDrive σ h) :=
  (s.single.dDrive hh.single).eval () (Set.mem_univ _)

theorem mom (s : P.Protocol k σ) (hw : toll k ≤ w) (hg : P.Metric k σ w g) :
    P.Signal k (w - toll k) (Lab.mom σ g) :=
  (s.single.mom hw hg.single).eval () (Set.mem_univ _)

theorem dmom (s : P.Protocol k σ) (hg : P.Metric k σ (toll k) g)
    (hh : P.Variation k σ w h) :
    P.Signal k (w - toll k) (Lab.dmom σ g h) :=
  (s.single.dmom hg.single hh.single).eval () (Set.mem_univ _)

theorem snap (s : P.Protocol k σ) (hw : toll k ≤ w) (hg : P.Metric k σ w g) :
    P.Metric k σ (w - toll k / 10) (Echo.snap P.s σ g) :=
  (s.single.snap hw hg.single).eval () (Set.mem_univ _)

theorem dsnap (s : P.Protocol k σ) (hg : P.Metric k σ (toll k) g)
    (hh : P.Variation k σ w h) :
    P.Variation k σ (w - toll k / 10) (Echo.dsnap P.s σ g h) :=
  (s.single.dsnap hg.single hh.single).eval () (Set.mem_univ _)

theorem res (s : P.Protocol k σ) (hw : toll k ≤ w) (hg : P.Metric k σ w g)
    (clean : Clean σ.ν g) :
    P.Source k (w - toll k) (Lab.res σ.ν g) :=
  (s.single.res hw hg.single (fun _ _ => clean)).eval () (Set.mem_univ _)

theorem linRes (s : P.Protocol k σ) (hg : P.Metric k σ (toll k) g)
    (clean : Clean σ.ν g) (hh : P.Variation k σ w h) (cleanVar : CleanVar σ.ν g h) :
    P.Source k (w - toll k) (Lab.linRes σ.ν g h) :=
  (s.single.linRes hg.single (fun _ _ => clean) hh.single (fun _ _ => cleanVar)).eval
    () (Set.mem_univ _)

theorem solve (s : P.Protocol k σ) {p : WallTen}
    (hw : 2 * toll k ≤ w) (hp : P.Signal k w p) :
    P.Metric k σ (w - toll k) (Echo.solve P.s σ p) :=
  (s.single.solve hw hp.single).eval () (Set.mem_univ _)

theorem jac (s : P.Protocol k σ) {f : LabTen} {p : WallTen}
    (hg : P.Metric k σ (2 * toll k) g) (vac : Vac σ g)
    (hf : P.Source k w f) (hp : P.Signal k w p) :
    P.Variation k σ (w - toll k) (Echo.jac P.s σ g f p) :=
  (s.single.jac hg.single (fun _ _ => vac) hf.single hp.single).eval () (Set.mem_univ _)

end Plan.Protocol

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo
