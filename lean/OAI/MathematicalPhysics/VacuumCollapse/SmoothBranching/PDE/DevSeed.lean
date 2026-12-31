module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.CauchyDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalSeed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorEinstein
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Data.LaunchVacLambda
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricNatural
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManGlueGerms
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX

/-!
# Development near a spacelike slice

For smooth constrained data, choose smooth lapse-shift data so the metric
is sliced; the second fundamental form and gauge condition determine the
velocity. Solve locally and glue by uniqueness, then propagate the constraints
in a neighborhood. This gives, in particular, seed developments for the
global Cauchy theory.

Provides `devSeed : Cau.DevSeed`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE

set_option autoImplicit false

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix
sb_fix_matrix

section
open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

namespace Ein

@[expose] public section
open SmoothBranching.Extensions

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Extend value and velocity off a slice. -/
def extendData (t : ℝ) (d e : V 3 → E) (x : V 4) : E :=
  d (sp x) + (x 0 - t) • e (sp x)

lemma extendData_tx (t) (d e : V 3 → E) (x) :
    extendData t d e (tx t x) = d x := by
  rw [extendData, sp_tx, tx_zero, sub_self, zero_smul, add_zero]

lemma contDiffAt_extendData {d e : V 3 → E} {k : ℕ∞ω} {x : V 4}
    (hd : ContDiffAt ℝ k d (sp x)) (he : ContDiffAt ℝ k e (sp x)) (t) :
    ContDiffAt ℝ k (extendData t d e) x :=
  (hd.comp x contDiff_sp.contDiffAt).add
    (((contDiff_apply ℝ ℝ 0).contDiffAt.sub contDiffAt_const).smul
      (he.comp x contDiff_sp.contDiffAt))

lemma pd_extendData {d e : V 3 → E} {t x}
    (hd : DifferentiableAt ℝ (extendData t d e) (tx t x)) :
    pd 0 (extendData t d e) (tx t x) = e x := by
  apply (hasDerivAt_tx_left hd).unique
  simp only [extendData, sp_tx, tx_zero]
  simpa only [one_smul] using
    (((hasDerivAt_id' t).sub_const t).smul_const (e x)).const_add (d x)

end

variable {Λ : ℝ} {S : V 4 → Settings} {g : V 4 → Mat 4 4} {t : ℝ} {x : V 3}

/-- Propagate gauge and obtain Einstein's equation near the data surface. -/
lemma vanish_germ [FinitePropagation] [Evolution] [CauchyAPI]
    (hS : ContDiffAt ℝ 2 S (tx t x))
    (hg : ContDiffAt ℝ 3 g (tx t x))
    (hs : ∀ᶠ y in 𝓝 (tx t x), Sliced (g y))
    (hF : FΛ Λ S g =ᶠ[𝓝 (tx t x)] 0)
    (hc : ∀ᶠ y in 𝓝 x, ConstrainedAtΛ Λ (slice S t) (slice g t) (slice (pd 0 g) t) y) :
    ∀ᶠ y in 𝓝 (tx t x), C S g y = 0 ∧ Coord.ricci g y = Λ • g y := by
  have ht : Tendsto sp (𝓝 (tx t x)) (𝓝 x) := by
    simpa only [sp_tx] using continuous_sp.tendsto (tx t x)
  obtain ⟨K, hn, hK, hdep⟩ := Depends.germ hg.continuousAt hs.self_of_nhds
    ((hS.eventually (by decide)).and ((hg.eventually (by decide)).and
      (hs.eventually_nhds.and (hF.eventually_nhds.and (ht.eventually hc.eventually_nhds)))))
  rw [tx_zero] at hdep
  have hb : ∀ y ∈ K ∩ {y | y 0 = t}, C S g y = 0 ∧ grad (C S g) y = 0 := by
    rintro y ⟨hy, hyt⟩
    obtain ⟨sy, gy, gs, fy, cy⟩ := hK hy
    have e : tx t (sp y) = y := by rw [← show y 0 = t from hyt, tx_sp]
    have v := CauchyAPI.vanish_of_constrainedAtΛ (g := g) (S := S) (Λ := Λ) (t := t) (x := sp y)
    rw [e] at v
    have ys := gs.self_of_nhds
    exact v ⟨gy.of_le (by decide), gs.mono fun _ h => h.isSymm, ys.det_ne⟩ ys
      (sy.of_le (by decide)) fy.self_of_nhds cy
  filter_upwards [hn] with y hy
  obtain ⟨c, -, r⟩ := Evolution.vanish Λ
    (fun _ h => (hK h).1) (fun _ h => (hK h).2.1)
    (fun _ h => (hK h).2.2.1) (fun _ h => (hK h).2.2.2.1) hdep hb y hy
  exact ⟨c, r⟩

variable {d : Data} {G : V 3 → Mat 4 4}

lemma constrained_velocity [CauchyAPI] (s : V 3 → Settings)
    (hd : ∀ x, d.VacAtΛ Λ x)
    (hs : ∀ x, Sliced (G x))
    (he : dataH G = d.h) (x) :
    ConstrainedAtΛ Λ s G (velocity s G d.k 0) x := by
  have hk : dataK G (velocity s G d.k 0) = d.k :=
    funext fun y => CauchyAPI.dataK_velocity _ _ _ (hs y)
  rw [ConstrainedAtΛ, he, hk]
  exact ⟨CauchyAPI.dataC_velocity _ _ _ (hs x), (hd x).ham, (hd x).mom⟩

lemma data_ofSlice [CauchyAPI] [SurfaceAPI] [SecondAPI]
    (hg : Coord.IsMetricAt 1 g (tx t x))
    (hs : Sliced (g (tx t x))) :
    (Lor.ofSlice g).data (tx t) x =
      (dataH (slice g t) x, dataK (slice g t) (slice (pd 0 g) t) x) := by
  rw [Lor.data, Lor.flat_first, Lor.dataK, Lor.flat_second, Lor.ofSlice_normal_tx _ _ _ hs,
    CauchyAPI.dataK_slice hg, SecondAPI.slice_pullback]
  rfl

/-- Glue germs solving the reduced equations along a slice. -/
theorem solve_slice [Evolution] {n : ℕ∞ω} (hn : 10 ≤ n) (hn' : n ≤ ∞)
    (Λ : ℝ) (t : ℝ)
    (hS : ContDiff ℝ (n + 10 + 1) S)
    (hg : ContDiff ℝ (n + 12) g)
    (hsym : ∀ x, (g x).IsSymm)
    (hs : ∀ x, Sliced (g (tx t x))) :
    ∃ u : V 4 → Mat 4 4, slice u t = slice g t ∧ slice (pd 0 u) t = slice (pd 0 g) t ∧
      ∀ x, ∀ᶠ y in 𝓝 (tx t x), ContDiffAt ℝ n u y ∧ Sliced (u y) ∧ FΛ Λ S u y = 0 := by
  let P (x : V 4) (u : V 4 → Mat 4 4) := ∀ᶠ y in 𝓝 x,
    ContDiffAt ℝ n u y ∧ Sliced (u y) ∧ FΛ Λ S u y = 0 ∧
      (y 0 = t → u y = g y ∧ grad u y = grad g y)
  have hex : ∀ x ∈ range (tx t), ∃ u, ∀ᶠ y in 𝓝 x, y ∈ range (tx t) → P y u := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨u, hu⟩ := Evolution.solve_local Λ hn hn' (.of_forall fun _ => hS.contDiffAt)
      (.of_forall fun _ => hg.contDiffAt) (.of_forall hsym) (hs x)
    rw [tx_zero] at hu
    exact ⟨u, hu.eventually_nhds.mono fun _ h _ => h⟩
  have hun : ∀ x ∈ range (tx t), ∀ u v, P x u → P x v → u =ᶠ[𝓝 x] v := by
    rintro _ ⟨x, rfl⟩ u v hu hv
    dsimp only [P] at hu hv
    have cont : Continuous (tx t : V 3 → _) := continuous_const.tx continuous_id
    have atSlice : ∀ᶠ y in 𝓝 x,
        u (tx t y) = v (tx t y) ∧ grad u (tx t y) = grad v (tx t y) :=
      ((cont.tendsto x).eventually (hu.and hv)).mono fun y hy => by
        have e := hy.1.2.2.2 (tx_zero t y)
        have f := hy.2.2.2.2 (tx_zero t y)
        exact ⟨e.1.trans f.1.symm, e.2.trans f.2.symm⟩
    have hn2 : 2 ≤ n := le_trans (by decide) hn
    exact Evolution.unique_germ Λ
      (hS.contDiffAt.of_le ((hn2.trans le_self_add).trans le_self_add))
      (hu.self_of_nhds.1.of_le hn2) (hv.self_of_nhds.1.of_le hn2)
      (hu.mono fun _ h => h.2.1) (hv.mono fun _ h => h.2.1)
      ((hu.and hv).mono fun _ h => h.1.2.2.1.trans h.2.2.2.1.symm)
      (atSlice.mono fun _ h => h.1) (atSlice.mono fun _ h => congrFun h.2 0)
  obtain ⟨u, hu⟩ := glue_germs P hex hun
  have hv (x) : P (tx t x) u := by
    obtain ⟨v, hv, he⟩ := hu _ (mem_range_self x)
    unfold P at *
    filter_upwards [he.eventually_nhds, hv] with y e h
    change u =ᶠ[𝓝 y] v at e
    rw [e.eq_of_nhds, grad_congr e, FΛ_congr Λ .rfl e]
    exact ⟨h.1.congr_of_eventuallyEq e, h.2⟩
  dsimp only [P] at hv
  have eq (x) := (hv x).self_of_nhds.2.2.2 (tx_zero t x)
  exact ⟨u, funext fun x => (eq x).1, funext fun x => congrFun (eq x).2 0,
    fun x => (hv x).mono fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩⟩

/-- Smooth local existence on a (possibly nonuniform) collar. -/
theorem exists_collar [Evolution] [FinitePropagation] [CauchyAPI] [SurfaceAPI] [SecondAPI]
    (hd : d.SmoothVacΛ Λ) :
    ∃ g : Lor (flat 4), ∃ U, g.Einstein Λ ∞ U ∧ range (tx 0) ⊆ U ∧
      g.data (tx 0) = d ∧ g.TemporalOn (fun x : V 4 => x 0) U := by
  let S : V 4 → Settings := fun _ => target 0
  let G := fun x => assemble (fun _ => -1) (d.h x)
  have hH : dataH G = d.h := funext fun _ => CauchyAPI.sliceMetric_assemble _ _
  have hs (x) : Sliced (G x) := by
    have hx := (hd.vac x).pos
    refine sliced_of_sliceMetric (CauchyAPI.isSymm_assemble _ hx.isSymm) ?_
      (u := Pi.single 0 1) ?_
    · rwa [CauchyAPI.sliceMetric_assemble]
    · rw [bil_single]
      change (assemble _ _ 0 : V 4) 0 < 0
      rw [CauchyAPI.assemble_zero]
      exact neg_neg_of_pos zero_lt_one
  have cG : ContDiff ℝ ∞ G :=
    CauchyAPI.contDiff_assemble.comp (contDiff_const.prodMk hd.cd.fst)
  let v := velocity (slice S 0) G d.k 0
  have cv (x) : ContDiffAt ℝ ∞ v x := by
    have gg : ContDiffAt ℝ ∞ G x := cG.contDiffAt
    let s₀ := S 0
    exact (CauchyAPI.contDiffAt_velocityJet (hs x)).comp x
      ((contDiffAt_const (c := s₀)).prodMk <| gg.prodMk <|
        (gg.grad le_rfl).prodMk (hd.cd.snd.contDiffAt.prodMk contDiffAt_const))
  let g := extendData 0 G v
  have cg : ContDiff ℝ ∞ g := contDiff_iff_contDiffAt.mpr fun _ =>
    contDiffAt_extendData cG.contDiffAt (cv _) _
  have sym (x) : (g x).IsSymm :=
    (hs _).isSymm.add ((CauchyAPI.isSymm_velocity _ _ _ (hd.vac _).symm).smul _)
  have gx (x) : g (tx 0 x) = G x := extendData_tx ..
  obtain ⟨u, huG, huv, hu⟩ := solve_slice (n := ∞) (by decide) le_rfl Λ 0 (S := S)
    contDiff_const cg sym (fun x => (gx x).symm ▸ hs x)
  have hG : slice u 0 = G := huG.trans (funext gx)
  have hv : slice (pd 0 u) 0 = v :=
    huv.trans (funext fun _ => pd_extendData (cg.contDiffAt.differentiableAt (by decide)))
  let U := interior {x | ContDiffAt ℝ ∞ u x ∧ Sliced (u x) ∧ Coord.ricci u x = Λ • u x}
  have hx (x) : tx 0 x ∈ U := by
    have van := vanish_germ (S := S) (Λ := Λ) contDiffAt_const
      ((hu x).self_of_nhds.1.of_le (by decide))
      ((hu x).mono fun _ h => h.2.1) ((hu x).mono fun _ h => h.2.2) (by
        rw [hG, hv]
        exact .of_forall (constrained_velocity _ hd.vac hs hH))
    exact mem_interior_iff_mem_nhds.mpr (((hu x).and van).mono fun _ h =>
      ⟨h.1.1, h.1.2.1, h.2.2⟩)
  have s (x) (h : x ∈ U) := (interior_subset h).2.1
  have r : (Lor.ofSlice u).Regular ∞ U :=
    Lor.regular_ofSlice s isOpen_interior
      (fun _ h => (interior_subset h).1.contDiffWithinAt)
  refine ⟨_, _, ⟨r, ?_⟩, range_subset_iff.mpr hx, ?_, Lor.temporalOn_ofSlice s⟩
  · rw [Mfd.ricci_flat]
    exact fun _ h => (interior_subset h).2.2
  · funext x
    have hg : Coord.IsMetricAt 1 u (tx 0 x) :=
      (r.of_le (show 1 ≤ ∞ by decide)).isMetricAt_flat (hx x)
    rw [data_ofSlice hg (s _ (hx x)), hG, hv, hH]
    exact Prod.ext rfl (CauchyAPI.dataK_velocity _ _ _ (hs x))

end

end Ein

public theorem devSeed [Lor.PathTheory] [Lor.LimitAPI]
    [Ein.Evolution] [FinitePropagation] [Ein.CauchyAPI] [SurfaceAPI] [SecondAPI] :
    Cau.DevSeed := by
  refine Cau.DevSeed.of_solution fun d hd => ?_
  obtain ⟨g, U, hg, h⟩ := Ein.exists_collar (Data.smoothVacΛ_zero.mpr hd)
  exact ⟨g, U, hg.ricciFlat, h⟩

end

public section

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.PDE.devSeed

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE
