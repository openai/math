module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Scope.Flicker
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraDominated
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Smooth
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Scope

/-!
# Grid differences after demodulation

To handle possibly very short differencing steps, we differentiate
the already-demodulated action in the parameters. Interpolation
and cube calculus yield the required uniform estimate. We also record
the underlying low-order difference control for the undemodulated
receive field.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port

open Set Filter Topology SmoothBranching.Ultra Cal SmoothBranching.Geometry SmoothBranching.Bichar Branching.Frame SmoothBranching.Ultra.Frame SmoothBranching.Frame Branching.Stab.Port.Bell SmoothBranching.Stab.Port.Bell Branching.EAlg SmoothBranching.EAlg SmoothBranching.Stab.Port.Beat SmoothBranching.Generic SmoothBranching.Distr MeasureTheory
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

open scoped ContDiff

variable {θ : Turf} {e : Env} {n : ℕ} {b : Scope e n}

attribute [local instance] sky_haar

open SmoothBranching.Stab.Port.Grid (axes)

lemma mark_reg (s) (m i) : SmoothBranching.Generic.Regular s (mark m i) := by
  refine SmoothBranching.Generic.Regular.subset (s := insert i (s.erase i)) ?_
    (fun j h => by by_cases e : j = i <;> simp [e,h])
  refine (regular_insert (Finset.notMem_erase _ _)).mpr ⟨?_,?_⟩
  · refine (SmoothBranching.Generic.Regular.const (0:ℝ)).congr (.of_forall (fun hd => ?_))
    exact (ite_eq_right (show i ∉ bits from fun h => Finset.notMem_erase _ _ (hd h))).symm
  · have g : Modest (K^m) := by
      change ‖_‖ ≲[poly] 1
      ugrow [K_poly.pow m]
    refine (SmoothBranching.Generic.Regular.of_modest g).congr (.of_forall (fun hd => ?_))
    have no : i ∉ bits := fun h => Finset.notMem_erase _ _ (hd h)
    simp [delta,mark,no,cshift,vertex]
    field_simp [step_pos.ne']

lemma node_reg (m) : SmoothBranching.Generic.Regular axes (node m) := (mark_reg _ _ _).pair (mark_reg _ _ _)

section
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] {f : Hy (E → F)} {x : E} {p : HC E}

lemma tc_grid {g} {k : ℕ} (le : 2 ≤ k) (h : TC k f g x)
    (r : SmoothBranching.Generic.Regular axes p) (n : Near (𝓝 x) (vertex ∅ p)) :
    SmoothBranching.Generic.Regular axes (f p) := by
  refine r.apply (LocalJ.const fun y e => ?_)
  have j := ((h.of_le (Nat.cast_le.mpr (show axes.card ≤ k from le))).jetAt
    (near_rapid n e)).mono_budget poly.base_le
  exact ⟨j.cd,j.bound,False.elim⟩

lemma deriv_grid (r : SmoothBranching.Generic.Regular axes p) (n : Near (𝓝 x) (vertex ∅ p))
    (h : ∀ y : Hy E, Near (𝓝 x) y → ‖f y‖ ≺[poly] 1 ∧ JetAt poly five 1 f y) (u : E) :
    ‖coef axes (fderiv ℝ f p u)‖ ≺[poly] 1 := by
  have l : LocalJ True axes (axes.card+1) f (vertex ∅ p) := by
    refine .const fun y e => ?_
    have ny := near_rapid n e
    have b := rapid_interp h (j := axes.card+1) (by decide) ny
    exact ⟨(h _ ny).2.cd.mono (fun c => c.of_le (by decide)),by ugrow [b],fun _ => b⟩
  exact ((l.deriv.eval r).app (.const u) axes le_rfl).2 trivial
end

/-- Rapidly vanishing integral. -/
structure Ashes (b : Hy (Sky → ℂ)) : Prop where
  integrable : Ev (Integrable b)
  rapid : Rapid sunspot (∫ y, b y)

lemma ash_coef {d : HC ℂ} (r : Rapid sunspot (coef axes d))
    {f : HC (Sky → ℂ)} (e : Ev (OnCube axes (d = (∫ y, f y) ∧ Integrable f))) :
    Ashes (fun y => coef axes (f y)) where
  integrable := e.mono fun g => by
    simp only [coef_eq]
    exact (integrable_cdif (fun _ m => (g m).2)).smul _
  rapid := Rapid.of_eq (e.mono fun g => by
    rw [coef_congr (fun _ m => (g m).1)]
    simp only [coef_eq]
    rw [integral_smul,cdif_integral (fun _ m => (g m).2)]) r

namespace Spots
open SmoothBranching.Extensions

variable {z : Sky} {ψ : V 4 → ℝ} {a : Hy (Sky → ℂ)}
variable (t : Spots z ψ a)
include t

variable {f : Hy (Arg × Sky → ℝ)} {g} (h : TC five f g (0,z))
include h

lemma load {x : Hy Arg} (nx : Near (𝓝 0) x) :
    JetLoad .base five 1 MeasureTheory.volume (fun y p => f (p,y) • stipple ψ a y) x := by
  obtain ⟨C,c,m⟩ := exists_compact_mem_nhds z
  let r : Hy (Set Arg) := Metric.ball x K⁻¹
  have b : Ev (r ∈ 𝓝 x) := .of_forall (Metric.ball_mem_nhds _ (inv_pos.mpr K_pos))
  have near (p : Hy Arg) (u : Ev (p ∈ r)) : Near (𝓝 0) p :=
    nx.trans_dist (near_zero_iff.mpr <| (Bound.of_le (.of_forall dist_nonneg)
      (u.mono fun g => dist_comm p x ▸ g.le)).trans_strict huge_inv)
  refine (JetLoad.of_local (g := C.indicator fun _ => 1) (t := univ) ?_ b
    (.of_forall (.of_forall (fun _ => trivial))) ?_ ?_).mono (by ugrow [])
  · have meas : Ev (∀ p ∈ r, Integrable (fun y => f (p,y) • stipple ψ a y)) :=
      ev_forall.mpr fun p => ev_imp.mpr fun u => t.integrable fun y ny =>
        (h.ev_contDiffAt ((near p u).prodMk ny) (by decide)).mono fun c =>
          c.continuousAt.comp (continuousAt_const.prodMk_nhds continuousAt_id)
    filter_upwards [meas,b] with _ g m
    exact mem_of_superset m fun p u => (g p u).aestronglyMeasurable
  · exact .of_forall ((integrable_indicator_iff c.measurableSet).mpr
      (integrableOn_const c.measure_lt_top.ne))
  · intro y p _ u
    by_cases e : Ev (stipple ψ a y ≠ 0)
    · have n := t.spark y e
      have g := (contDiffAt_id.tendsCAt.prodMk (tendsCAt_const n.tendsto)).andThen h
      refine ((g.jetAt (near p u)).smul (JetAt.const (Budget.bound_base.mpr (t.bound y)))
        (.const _)).mono ?_
      exact .of_ev_eq ((n.mem m).mono fun m => by rw [indicator_of_mem m,mul_one])
    refine JetAt.zero.congr ((ev_not.mpr e).mono fun e => .of_forall fun _ => ?_)
    simp only [not_ne_iff.mp e,smul_zero]

lemma extract {p : Hy Param} (np : Near (𝓝 0) p) {v : Hy (Sky → ℝ)}
    (eq : ∀ y : Hy Sky, Near (𝓝 z) y → Ev (deriv (fun d => f ((p,d),y)) 0 = v y)) :
    Ev (fderiv ℝ (fun q => tapout ψ a (fun y => f (q,y))) (p,0) (0,1) =
      tapout ψ a v ∧ Integrable (fun y => v y • stipple ψ a y)) := by
  have n := np.prodMk (.const (0:ℝ))
  have e : Ev (∀ y, fderiv ℝ (fun q => f (q,y) • stipple ψ a y) (p,0) (0,1) =
      v y • stipple ψ a y) := by
    refine ev_forall.mpr fun y => ?_
    by_cases m : Ev (stipple ψ a y ≠ 0)
    · have ny := t.spark y m
      filter_upwards [h.ev_contDiffAt (n.prodMk ny) (by decide),eq y ny] with _ c l
      have d := (via (contDiffAt_id.prodMk contDiffAt_const)
        c).differentiableAt (by decide) |>.hasFDerivAt
      have i := (hasDerivAt_const (0:ℝ) p).prodMk (hasDerivAt_id _)
      simp only [Function.comp_def,id_eq] at d
      have s := (d.comp_hasDerivAt _ i).deriv
      simp only [Function.comp_def] at s
      rw [← l,s,(d.smul_const _).fderiv]
      rfl
    filter_upwards [ev_not.mpr m] with _ n
    simp [not_ne_iff.mp n]
  filter_upwards [(t.load h n).dom,e] with _ j k
  unfold tapout
  rw [j.hasFDerivAt.fderiv, ContinuousLinearMap.integral_apply j.fderiv.integrable]
  simp_rw [← k]
  exact ⟨trivial,j.fderiv.integrable.apply_continuousLinearMap _⟩

lemma ash (rf : ∀ q : Hy Arg, Near (𝓝 0) q → Rapid sunspot (tapout ψ a (fun y => f (q,y))))
    {m} {v : HC (Sky → ℝ)}
    (eq : ∀ y : Hy Sky, Near (𝓝 z) y →
      Ev (OnCube axes (deriv (fun d => f ((node m,d),y)) 0 = v y))) :
    Ashes (fun y => coef axes (v y • stipple ψ a y)) := by
  let F : Hy (Arg → ℂ) := fun q => tapout ψ a (fun y => f (q,y))
  have r := deriv_grid (f := F) ((node_reg m).pair (.const (0:ℝ)))
    ((node_near m ∅).prodMk (.const 0))
    (fun y n => ⟨rf y n, (t.load h n).integral.mono_budget poly.base_le⟩) (0,1)
  refine ash_coef (f := fun y => v y • stipple ψ a y) r ?_
  simp only [onCube_iff,← Finset.mem_powerset]
  exact (eventually_all_finset _).mpr fun d hd =>
    t.extract h (node_near m d) (v := vertex d v) (fun y n => (eq y n).mono
      fun e => e.vertex (Finset.mem_powerset.mp hd))

end Spots

lemma listen_d (b : Scope e n) (f T r p y) :
    deriv (fun d => b.listen f T r ((p,d),y)) 0 =
      f.hear b.dimRate T (p,flow b.g r y) := by
  rw [Film.hear]
  rfl

variable [SiteCore] [Tracks] [Cusp.Engine]

namespace Strip

variable {v : V n} {T : ℝ} {Y : HC (Sky → ℝ)} {G : Hy (Grid Met)}
    {f : Hy (Film e.θ)} {m : ℕ} (h : Strip b v T Y G f m)
    {z : Sky} (hz : z ∈ b.recv) (lt : z.t < T)
include h hz lt

lemma reg (y : Hy Sky) (ny : Near (𝓝 z) y) :
    SmoothBranching.Generic.Regular axes (Y y) := by
  have a : Modest y := by
    change ‖_‖ ≲[poly] 1
    ugrow [real_cost ny.norm]
  exact (tc_grid (by decide : 2 ≤ four) (h.tc_hear hz lt)
    ((node_reg m).pair (.of_modest a)) ((node_near m ∅).prodMk ny)).congr (h.hear hz lt ny)

theorem ash [ZoomAPI] [InstantAPI] {r} (neg : r < 0) (quiet : b.Seal G z r)
    {ψ} (sweep : b.Sweeps ψ z r) {a : Hy (Sky → ℂ)} (t : HaloTest a z) :
    Ashes (fun y => coef axes (Y (flow b.g r y) • stipple ψ a y)) := by
  have t : Spots z ψ a := ⟨sweep.sm,t⟩
  have s : Canvas b T r z := ⟨h.spire,hz,lt,neg⟩
  refine t.ash (m := m) (v := fun y => Y (flow b.g r y)) (h.tc_listen s)
    (fun q n => (h.evening hz lt neg quiet n.fst).listen_flash n sweep t) ?_
  intro y ny
  simp_rw [listen_d]
  exact (h.hear s.cut s.cut_lt (ny.map s.cut_cd.continuousAt) :)

end Strip

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Scope
