module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabPhiCloth
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Sensor
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabWorkshopSync
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubeOps
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab

open scoped Names

open_stabilization_methods

/-!
# Estimates for the shrinking chamber machines

`Cloth` specifies trial settings (in particular, compactness controls
for the feedback); we give a contract for what follows about the
coefficients and channels, and then lemmas on using this with
`Report`, the finite-time and renewal wave estimates.
See `Stab.Phi.Cloth`, `Stab.Report`, and the Workshop theory.

* With `[CabinetAPI]`, `Cloth.cabinet` gives the general estimates;
  `.stock` in the conclusion upgrades coefficients/regularity on a
  slab given higher field bounds there (not requiring higher
  second-time-derivative bounds).
* `CabinetAPI` also: consistency with the unclipped system in the
  chamber; ordinary, qualitative regularity conclusions given `Live`.
* Lemmas under `PulseBoard`: `Planned`, `Mild`, `Chill`.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching

open Set Branching.Ha SmoothBranching.Ha Branching.EAlg SmoothBranching.EAlg Branching.Micro SmoothBranching.Micro Branching.Ground SmoothBranching.Ground SmoothBranching.Ultra
open scoped ENat Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "Film" => Ground (Ten ℝ)

/-! ### Bounds and regularity -/

variable {θ : Turf}

namespace Almanac

/-- Regularity within budget, uniform on all vertices. -/
def Discount (b : Budget) (B : Hy Box) (l : HC (Machine SymIx))
    (r : ℝ) (T : Hy (Set ℝ)) : Prop :=
  ∃ C : Hy ℝ, C ≲[b] 1 ∧ Ev (B.At (l.Regular shopI r T C))

/-- Coefficient and channel estimates on a slab. -/
structure Stock (b : Budget) (B : Hy Box) (p : Hy Props)
    (τ : HC (Take θ)) (r : ℝ) (j : ℕ) (T : Hy (Set ℝ)) : Prop where
  lc : (τ.real p).lc ≲g[b, (WS r j T).box B] 1
  feed : ((clip p.γ).duty τ.scene τ.u).feed ≲g[b, (WS r j T).box B] 1
  recv : ((clip p.γ).duty τ.scene τ.u).recv ≲g[b, (WS r j T).box B] 1
  sensor (i : Hy ℕ) : Ev (B.At (i < (τ.real p).delay.count)) →
    (τ.real p).delay.sensor i ≲g[b, (WS r j T).box B] 1
  sender (i : Hy ℕ) : Ev (B.At (i < (τ.real p).delay.count)) →
    (τ.real p).delay.sender i ≲g[b, (WS r j T).box B] 1
  sync : Machine.SyncActual b B (τ.real p) shopI r T
  real : Machine.threshold ≤ r → Discount b B (τ.real p) r T
  para : Machine.threshold ≤ r → Discount b B (τ.mach p) r T

structure Operational (τ : Take θ) (p : Props) : Prop where
  period_real : (τ.real p).Periodic τ.P
  period_para : (τ.mach p).Periodic τ.P
  real : (τ.real p).Ready shopI 200000 univ
  para : (τ.mach p).Ready shopI 200000 univ
  operates : (p.drum τ).Open (τ.mach p) shopI

structure Storage (b : Budget) (B : Hy Box) (p : Hy Props) (k : ℕ)
    (τ : HC (Take θ)) : Prop where
  env : (clip p.γ).env τ.scene τ.u ≲g[b, (Iso (k - 1) univ).box B] 1
  env_per : Ev (B.At (((clip p.γ).env τ.scene τ.u).Per univ))
  env_finite (s : Hy (Finset ℕ)) : Ev (s ⊆ B.axes) →
    (clip p.γ).env (vertex s τ).scene (vertex s τ).u ≲g[Iso (k - 1) univ] 1
  denv {T : Hy (Set ℝ)} {v : HC Film} {a : Hy ℝ} (hT : Ev (Span T))
      (hl : Ev (B.At (Listens τ.setup.span T)))
      (hc : Ev (B.At (v.Class 1 T)))
      (hv : v ≲g[b, (Iso 1 T).box B] a) :
    (clip p.γ).denv τ.scene τ.u v ≲g[b, (Iso (k - 1) T).box B] a ∧
      Ev (B.At (((clip p.γ).denv τ.scene τ.u v).Per T))
  stock {r : ℝ} {j : ℕ} {T : Hy (Set ℝ)} (hT : Ev (Span T))
      (hr : 8 ≤ r) (hk : r + j + 20 ≤ k)
      (hu : τ.u.j2x ≲g[b, (WS r j T).box B] 1) :
    Stock b B p τ r j T
  low : Stock b B p τ (θ.xlo - 2) (θ.xt - 1) univ
  sync : Machine.Sync b B (τ.mach p) shopI univ
  real : Discount b B (τ.real p) 200000 univ
  para : Discount b B (τ.mach p) 200000 univ
  operational : Ev (B.At (Function.Periodic τ.u τ.P → Operational τ p))

structure Matches (τ : Take θ) (p : Props) : Prop where
  env : (clip p.γ).env τ.scene τ.u = τ.scene.env τ.u
  denv : (clip p.γ).denv τ.scene τ.u = τ.scene.denv τ.u
  cF (t : ℝ) : EqOn (τ.cF p t) (τ.F t) ki
  clinF (feedback : Bool) (v : Film) (t : ℝ) :
    EqOn (τ.clinF p feedback v t) (τ.linF feedback v t) ki
  lc (t : ℝ) : EqOn ((τ.real p).lc t) (τ.scene.lc τ.u t) ki

end Almanac

open Almanac

class CabinetAPI : Prop where
  cabinet {θ : Turf} {b : Budget} {B : Hy Box} {p : Hy Props}
      {k : ℕ} {τ : HC (Take θ)} (h : Cloth b B p k τ) :
    Storage b B p k τ
  operational [Cusp.Engine] {θ : Turf} {τ : Take θ} (h : τ.Live 500000)
      {p : Props} (hr : Ready p.γ ki τ.u) :
    Operational τ p
  ready_eventually [Cusp.Engine] {θ : Turf} {τ : Take θ} {k : ℕ∞} (h : τ.Live k) :
    ∀ᶠ γ in Filter.atTop, Ready γ ki τ.u
  machine_classes [Cusp.Engine] {θ : Turf} {τ : Take θ} (h : τ.Basic) (p : Props) :
    (τ.real p).lc.Class (θ.xt / 100) univ ∧
    ∀ i < (τ.real p).delay.count,
      ((τ.real p).delay.sensor i).Class (θ.xt / 100) univ ∧
      ((τ.real p).delay.sender i).Class (θ.xt / 100) univ
  match_clip {θ : Turf} {τ : Take θ} {k : ℕ∞}
      (h : StudioI τ.scene τ.damp τ.k τ.u k τ.P)
      {p : Props} (hr : Ready p.γ ki τ.u) :
    Matches τ p
  real_raw {θ : Turf} (τ : Take θ) (p : Props) (v : Film) :
    (τ.real p).raw v = τ.clinF p true v
  free_raw {θ : Turf} (τ : Take θ) (p : Props) (v : Film) :
    (τ.real p).free.raw v = τ.clinF p false v

namespace Cloth

export CabinetAPI (cabinet)
end Cloth

namespace Take.Live

export CabinetAPI (operational ready_eventually)
end Take.Live

namespace Take.Basic

export CabinetAPI (machine_classes)
end Take.Basic

namespace Take

export CabinetAPI (real_raw free_raw)

theorem mach_para (τ : Take θ) (p : Props) : (τ.mach p).Para :=
  ⟨by simp [mach, Scene.mach, Props.choice], rfl⟩

theorem real_not_para (τ : Take θ) (p : Props) : ¬ (τ.real p).Para := fun h => h.1 rfl

end Take

variable {b : Budget} {B : Hy Box} {p : Hy Props}
  {r : ℝ} {a z : Hy ℝ} {s : Hy (Finset ℕ)}

namespace Almanac.Discount

variable {l : HC (Machine SymIx)} {T : Hy (Set ℝ)}

theorem vertex (h : Discount b B l r T) (hs : Ev (s ⊆ B.axes)) :
    ∃ C : Hy ℝ, C ≲[b] 1 ∧ Ev ((vertex s l).Regular shopI r T C) := by
  obtain ⟨C, hc, h⟩ := h
  exact ⟨C, hc, ev_at.mp h s hs⟩

theorem ready (h : Discount b B l r T) :
    Ev (B.At (l.Ready shopI r T)) := by
  obtain ⟨_, _, h⟩ := h
  filter_upwards [h] with _ h _ hs using (h hs).ready

theorem free (h : Discount b B l r T) : Discount b B l.free r T := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, ?_⟩
  filter_upwards [h] with _ h _ hs using (h hs).free

end Almanac.Discount

/-! ### Operating under Report and PulseBoard -/

namespace Report

variable {τ : Hy (Take θ)}

theorem drum_chill (h : Report b p τ) (hv : θ.Valid) {j : ℝ} (hj : checkLevel θ j) :
    Drum.Chill b (p.drum τ) (τ.mach p) shopI j (j - 0.01) := by
  obtain ⟨C, hc, hg⟩ := h.check
  refine ⟨checkRate θ, neg_lt_zero.mpr ?_, C, hc, hg.mono fun hh => hh.decay j hj⟩
  have : 0 < θ.S := hv.oddS.pos
  positivity

theorem plan_para (h : Report b p τ)
    (hr : Ev ((τ.mach p).Ready shopI r (Icc a z)))
    (haz : Ev (a < z)) (hw : z - a ≲ 1) :
    Machine.Plan b (τ.mach p) shopI r a z := by
  have ha : Ev ((τ.mach p).Aligned a) :=
    .of_forall ((τ.mach_para p).2.aligned)
  exact ⟨haz, ha, b.of_bound hw, hr, fun j hj _ => h.para j hj a z haz ha hw⟩

theorem plan_real (h : Report b p τ)
    (hr : ∃ C : Hy ℝ, C ≲[b] 1 ∧ Ev ((τ.real p).Regular shopI r univ C))
    (haz : Ev (a < z)) (ha : Ev ((τ.real p).Aligned a)) (hw : z - a ≲ 1) :
    Machine.Plan b (τ.real p) shopI r a z := by
  obtain ⟨C, hc, hr⟩ := hr
  refine ⟨haz, ha, b.of_bound hw, hr.mono fun hh => hh.ready.mono (subset_univ _),
    fun j hj hj' => ?_⟩
  have hjr : j ≤ r + 1 := by
    obtain ⟨_, h⟩ := hj'.exists
    exact h.resolve_right (Take.real_not_para _ _)
  exact (h.real j r hj hjr C hc hr).1 a z haz ha hw

theorem plan_free (h : Report b p τ)
    (hr : ∃ C : Hy ℝ, C ≲[b] 1 ∧ Ev ((τ.real p).Regular shopI r univ C))
    (haz : Ev (a < z)) (hw : z - a ≲ 1) :
    Machine.Plan b (τ.real p).free shopI r a z := by
  obtain ⟨C, hc, hr⟩ := hr
  have ha : Ev ((τ.real p).free.Aligned a) := .of_forall Machine.free_aligned
  refine ⟨haz, ha, b.of_bound hw, hr.mono fun hh => hh.ready.free.mono (subset_univ _),
    fun j hj hj' => ?_⟩
  have hjr : j ≤ r + 1 := by
    obtain ⟨_, h⟩ := hj'.exists
    exact h.resolve_right fun g => g.1 rfl
  exact (h.real j r hj hjr C hc hr).2 a z haz ha hw

theorem drum_mild (h : Report b p τ)
    (hg : Machine.Gentle b (τ.mach p) shopI univ)
    (ho : Ev ((p.drum τ).Open (τ.mach p) shopI))
    {P : ℝ} (hp : Ev (τ.P = P)) :
    Drum.Mild b (p.drum τ) (τ.mach p) shopI := by
  have hw : τ.P - 0 ≲ 1 := (Bound.const P).congr
    (hp.mono fun h => by rw [h, sub_zero]) (.of_forall rfl)
  refine ⟨ho, hg, ⟨_, .of_forall rfl⟩, ?_, ⟨P, hp⟩, h.plan_para
    (ho.mono fun h => h.ready.mono (subset_univ _)) (ho.mono fun h => h.good.period) hw⟩
  obtain ⟨i, hi⟩ := h.slow.len
  have hi' : (2 : ℝ) ^ p.len ≲ 1 :=
    (Bound.const (2^i)).congr (hi.mono fun h => by rw [h]) (.of_forall rfl)
  change (2 : ℝ) ^ (p.n + p.len) ≲[b] 1
  simpa only [pow_add, mul_one] using h.slow.high.mul (b.of_bound hi')

end Report

namespace PulseBoard

variable {k : ℕ} {τ : HC (Take θ)}

theorem planned_real (h : PulseBoard b B p k τ)
    (hr : Discount b B (τ.real p) r univ)
    (haz : Ev (a < z)) (ha : Ev (B.At ((τ.real p).Aligned a))) (hw : z - a ≲ 1) :
    Machine.Planned b B (τ.real p) shopI r a z :=
  fun s hs => (h.report s hs).plan_real (hr.vertex hs) haz (ev_at.mp ha s hs) hw

theorem planned_free (h : PulseBoard b B p k τ)
    (hr : Discount b B (τ.real p) r univ)
    (haz : Ev (a < z)) (hw : z - a ≲ 1) :
    Machine.Planned b B (τ.real p).free shopI r a z :=
  fun s hs => (h.report s hs).plan_free (hr.vertex hs) haz hw

theorem chill (h : PulseBoard b B p k τ) (hs : Ev (s ⊆ B.axes)) {j : ℝ}
    (hj : checkLevel θ j) :
    Drum.Chill b (p.drum (vertex s τ)) ((vertex s τ).mach p) shopI j (j - 0.01) :=
  (h.report s hs).drum_chill h.valid hj

variable [CabinetAPI]

theorem planned_para (h : PulseBoard b B p k τ)
    (haz : Ev (a < z)) (hw : z - a ≲ 1) :
    Machine.Planned b B (τ.mach p) shopI 200000 a z :=
  fun s hs => (h.report s hs).plan_para
    ((ev_at.mp h.cabinet.para.ready s hs).mono fun g => g.mono (subset_univ _)) haz hw

theorem operational (h : PulseBoard b B p k τ) :
    Ev (B.At (Operational τ p)) := by
  filter_upwards [h.cabinet.operational, h.periodic] with _ f g _ hs using f hs (g hs)

theorem mild (h : PulseBoard b B p k τ) (hs : Ev (s ⊆ B.axes)) :
    Drum.Mild b (p.drum (vertex s τ)) ((vertex s τ).mach p) shopI := by
  obtain ⟨P, _, hp⟩ := h.period
  exact (h.report s hs).drum_mild (h.cabinet.sync.vertex hs)
    ((ev_at.mp h.operational s hs).mono fun g => g.operates) (ev_at.mp hp s hs)

end PulseBoard

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab
