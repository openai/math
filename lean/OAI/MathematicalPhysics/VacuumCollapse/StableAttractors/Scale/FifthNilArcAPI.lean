module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthNilLedger
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthNilLift
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotPd -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotLinear

-- internal

/-!
# Velocity on arcs

This is a differential rate link from the algebra of paths of jets to
the dual numbers over jets. At degree zero it relates a path which is a
plot at each coefficient to its value and velocity at parameter zero.
Velocity here means the parameter derivative in the plotting sense
(stencil coefficient), multiplied by a
given gain factor. At degree a we also subtract a times a given "reset"
factor times the value. This allows, for instance, varying a scale but
undoing a change of units depending on homogeneity.

* First build velocity on paths of asymptotic scalars (`AV`), then
  apply it coefficientwise on paths of jets (`velocity`).
* Show this link does in fact get field-level velocities right (compute
  the derivative on fields, then lift to jets). See `scalar_vel` for one
  complex component; `velocity_ej` extends this to a common format covering
  both real and complex arrays, for `velocity_cj`/`velocity_rj`.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale

set_option autoImplicit false
open scoped Reckon.DualCache

open DualNumber ER

variable (K : Scale)

abbrev Param (m : PlotKind) := { t : ℋ ℝ // K.PlotDom m t }
abbrev ArcJet := K.Param .arc → K.J4

@[expose] def origin : K.Param .arc := ⟨0, Bd.zero⟩

/-- Path is a plot in asymptotic scalars. -/
@[expose] def APlot (m : PlotKind) (x : K.Param m → K.A ℂ) : Prop :=
  ∃ f : ℋ (ℝ → ℂ), K.Plot m f ∧ ∀ t : K.Param m, K.asc (f t.val) = x t

@[expose] def JPlot (m : PlotKind) (x : K.Param m → K.J4) : Prop :=
  ∀ w, K.APlot m (fun t => (x t).coeff w)

-- begin internal

section
variable {K}

private structure Rep {m : PlotKind} (x : K.Param m → K.A ℂ) (f : ℋ (ℝ → ℂ)) : Prop where
  plot : K.Plot m f
  asc (t : K.Param m) : K.asc (f t.val) = x t

variable {m : PlotKind} {f g : ℋ (ℝ → ℂ)} {x y : K.Param m → K.A ℂ}

namespace Rep

private theorem modt (h : Rep x f) (t : K.Param m) : K.Modt (f t.val) := h.plot.modt t.2

private theorem pmod (h : Rep x f) : K.Modt (K.pcoeff m f 1) :=
  let ⟨_, h⟩ := h.plot.bound
  (pcoeff_bd h 1).modt

private theorem add (h : Rep x f) (i : Rep y g) :
    Rep (x+y) (fun t => f t + g t) :=
  ⟨h.plot.add i.plot, fun t => by rw [asc_add (h.modt t) (i.modt t), h.asc, i.asc]; rfl⟩

private theorem mul (h : Rep x f) (i : Rep y g) :
    Rep (x*y) (fun t => f t * g t) :=
  ⟨h.plot.mul i.plot, fun t => by rw [asc_mul (h.modt t) (i.modt t), h.asc, i.asc]; rfl⟩

private theorem scalar (c : ℂ) :
    Rep (fun _ : K.Param m => A.const c) (fun _ => c) :=
  ⟨Plot.const (K.const_bd c).modt, fun _ => rfl⟩

private theorem p_unique (h : Rep x f) (i : Rep x g) :
    K.asc (K.pcoeff m f 1) = K.asc (K.pcoeff m g 1) :=
  (asc_eq h.pmod i.pmod).mpr fun a =>
    pcoeff_sub_bd (fun t ht =>
      (asc_eq (h.modt ⟨t, ht⟩) (i.modt ⟨t, ht⟩)).mp (by rw [h.asc, i.asc]) a) 1

end Rep

private theorem rep_iff (hm : ∀ t : K.Param m, K.Modt (f t.val))
    (he : ∀ t : K.Param m, K.asc (f t.val) = x t) :
    K.APlot m x ↔ K.Plot m f := by
  refine ⟨?_, fun h => ⟨f, h, he⟩⟩
  rintro ⟨g, p, e⟩
  exact p.congr_negl fun t ht => (asc_eq (p.modt ht) (hm ⟨t, ht⟩)).mp
    ((e ⟨t, ht⟩).trans (he ⟨t, ht⟩).symm)

end

section
variable {K}

private abbrev realA (K : Scale) : ℝ →+* K.A ℂ :=
  A.const.comp Complex.ofRealHom

private def AV (gain reset : K.A ℂ) (a : ℝ) (x : K.Param .arc → K.A ℂ) (u v : K.A ℂ) : Prop :=
  u = x K.origin ∧ ∃ f : ℋ (ℝ → ℂ), Rep x f ∧
    v = gain * K.asc (K.pcoeff .arc f 1) - (K.realA a * reset) * u

namespace AV

variable {gain reset : K.A ℂ} {a b : ℝ} {x y : K.Param .arc → K.A ℂ} {u v z w : K.A ℂ}

private theorem unique (h : AV gain reset a x u v) (i : AV gain reset a x z w) :
    u = z ∧ v = w := by
  obtain ⟨rfl, _, h, rfl⟩ := h
  obtain ⟨rfl, _, i, rfl⟩ := i
  rw [h.p_unique i]
  exact ⟨rfl, rfl⟩

private theorem plot (h : AV gain reset a x u v) : K.APlot .arc x :=
  let ⟨_, f, r, _⟩ := h
  ⟨f, r.plot, r.asc⟩

private theorem exists_AV (h : K.APlot .arc x) :
    ∃ v, AV gain reset a x (x K.origin) v :=
  let ⟨f, p, e⟩ := h
  ⟨_, rfl, f, ⟨p, e⟩, rfl⟩

private theorem zero : AV gain reset a 0 0 0 := by
  refine ⟨rfl, fun _ => 0, ⟨.zero, fun _ => K.asc_zero⟩, ?_⟩
  simp only [pcoeff_zero, asc_zero, mul_zero, sub_zero]

private theorem scalar (c : ℂ) :
    AV gain reset 0 (fun _ => A.const c) (A.const c) 0 := by
  refine ⟨rfl, _, Rep.scalar _, ?_⟩
  simp [pcoeff_const]

private theorem add (h : AV gain reset a x u v) (i : AV gain reset a y z w) :
    AV gain reset a (x+y) (u+z) (v+w) := by
  obtain ⟨rfl, _, h, rfl⟩ := h
  obtain ⟨rfl, _, i, rfl⟩ := i
  refine ⟨rfl, _, h.add i, ?_⟩
  simp only [pcoeff_add]
  rw [asc_add h.pmod i.pmod]
  ring

private theorem mul (h : AV gain reset a x u v) (i : AV gain reset b y z w) :
    AV gain reset (a+b) (x*y) (u*z) (u*w+v*z) := by
  obtain ⟨rfl, _, h, rfl⟩ := h
  obtain ⟨rfl, _, i, rfl⟩ := i
  refine ⟨rfl, _, h.mul i, ?_⟩
  have hu := h.modt K.origin
  have hz := i.modt K.origin
  rw [(asc_eq (h.mul i).pmod ((h.pmod.mul hz).add (hu.mul i.pmod))).mpr
        (h.plot.pcoeff_one_mul i.plot),
    asc_add (h.pmod.mul hz) (hu.mul i.pmod), asc_mul h.pmod hz, asc_mul hu i.pmod,
    h.asc, i.asc, map_add]
  ring

private theorem list {ι : Type} (s : List ι) {x : K.Param .arc → ι → K.A ℂ}
    {u v w : ι → K.A ℂ}
    (h : ∀ i, AV gain reset a (fun t => x t i) (u i) (v i + w i)) :
    AV gain reset a (fun t => (s.map (x t)).sum) (s.map u).sum
      ((s.map v).sum + (s.map w).sum) := by
  induction s with
  | nil =>
    simp only [List.map_nil, List.sum_nil, add_zero]
    exact zero
  | cons i s ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [add_add_add_comm]
    exact (h i).add ih

end AV

private def vel (gain reset : K.A ℂ) :
    RateLink 0 (K.diff4.pi (σ := K.Param .arc)) K.diff4.onDual where
  rel a x y := ∀ w, AV gain reset a (fun t => (x t).coeff w) (y.fst.coeff w) (y.snd.coeff w)
  zero' _ := AV.zero
  add' h i w := (h w).add (i w)
  mul' h i w := by
    simp only [Pi.mul_apply, TrivSqZeroExt.fst_mul, DualNumber.snd_mul,
      Jet.coeff_add, Jet.coeff_mul]
    exact AV.list _ fun _ => (h _).mul (i _)
  rat' q w := by
    have c : algebraMap ℚ (K.A ℂ) q = A.const (algebraMap ℚ ℂ q) :=
      DFunLike.congr_fun (Subsingleton.elim _ (A.const.comp (algebraMap ℚ ℂ))) q
    let j : K.J4 := Jet.const (algebraMap ℚ (K.A ℂ) q)
    change AV gain reset 0 (fun _ => j.coeff w) (j.coeff w) 0
    cases w
    · unfold j
      rw [c]
      exact AV.scalar _
    · unfold j
      rw [Jet.coeff_const_ne _ (List.cons_ne_nil _ _)]
      exact AV.zero
  diff' i h w := by rw [add_zero]; exact h _

private theorem vel_domain {g r : K.A ℂ} {a : ℝ} {x : K.ArcJet} (h : K.JPlot .arc x) :
    ∃ y, (vel g r).rel a x y := by
  choose c hc using fun w => AV.exists_AV (gain := g) (reset := r) (a := a) (h w)
  have perm {u v} (e : List.Perm u v) : c u = c v := by
    have p := hc u
    simp only [fun t => (x t).perm e] at p
    exact (p.unique (hc v)).2
  exact ⟨⟨x K.origin, ⟨c, perm⟩⟩, hc⟩

end

private def complexAsc (K : Scale) (g : ℋ ℝ) : K.A ℂ :=
  K.asc (fun [Cur] => (g : ℂ))

-- end internal

/-- Degree a applies a reset with factor a. See `velocity_cj`/`velocity_rj`. -/
def velocity (gain reset : ℋ ℝ) :
    RateLink 0 (K.diff4.pi (σ := K.Param .arc)) K.diff4.onDual := /-impl-/
  vel (K.complexAsc gain) (K.complexAsc reset)

variable {K}
variable {gain reset : ℋ ℝ} {a : ℝ}

theorem velocity_unique : (K.velocity gain reset).Unique := /-impl-/ by
  intro a x y z h i
  exact TrivSqZeroExt.ext (Jet.ext fun w => ((h w).unique (i w)).1)
    (Jet.ext fun w => ((h w).unique (i w)).2)

theorem velocity_domain {x : K.ArcJet} :
    (∃ y, (K.velocity gain reset).rel a x y) ↔ K.JPlot .arc x := /-impl-/
  ⟨fun ⟨_, h⟩ w => (h w).plot, vel_domain⟩

theorem velocity_fst {x : K.ArcJet} {y : K.J4[ε]}
    (h : (K.velocity gain reset).rel a x y) :
    y.fst = x K.origin := /-impl-/
  Jet.ext fun w => (h w).1

variable {x : ℋ (X 4)} {ι : Type} [Fintype ι]

-- begin internal

private theorem scalar_plot {m : PlotKind} {f : ℋ (ℝ → X 4 → ℂ)} {z : K.Param m → K.J4}
    (j : ∀ t : K.Param m, K.HasJet x (f t.val) (z t)) :
    K.JPlot m z ↔ ∀ w : List (Fin 4), K.Plot m (fun t => pds w (f t) x) :=
  forall_congr' fun w => rep_iff (fun t => (j t).modt w) (fun t => (j t).asc w)

/-- The velocity's second projection has the jet of the recovered field. -/
private theorem scalar_vel (hg : K.Modt gain) (hr : K.Modt reset)
    {f : ℋ (ℝ → X 4 → ℂ)} {z : K.ArcJet} {y : K.J4[ε]}
    (j : ∀ t : K.Param .arc, K.HasJet x (f t.val) (z t))
    (v : (K.velocity gain reset).rel a z y) :
    K.HasJet x (gain • K.pcoeff .arc f 1 - (a*reset) • f 0) y.snd := by
  have c (t : ℋ ℝ) (ht : K.PlotDom .arc t) := (j ⟨t, ht⟩).uc
  have r (w : List (Fin 4)) : Rep (fun t => (z t).coeff w) (fun t => pds w (f t) x) :=
    ⟨(scalar_plot j).mp (velocity_domain.mp ⟨_, v⟩) w, fun t => (j t).asc w⟩
  have d := fun w => pds_pcoeff c 1 w le_top
  have p := K.hasJet (ucAt_pcoeff c 1) (fun w => (r w).pmod.congr ((d w).mono Eq.symm))
  have cast (u : ℋ ℝ) (hu : K.Modt u) : K.Modt (Complex.ofReal u) := by
    obtain ⟨_, h⟩ := hu
    exact (Bd.of_norm (h.norm.congr (Ev.all (Complex.norm_real _).symm))).modt
  let c : ℋ ℂ := (a : ℂ) * reset
  have hc := (K.const_bd (a : ℂ)).modt
  have e : K.asc c = K.realA a * K.complexAsc reset :=
    asc_mul hc (cast _ hr)
  have h := ((HasJet.const (cast _ hg)).mul p).sub
    ((HasJet.const (hc.mul (cast _ hr))).mul (j K.origin))
  rw [Jet.const_mul, Jet.const_mul, e] at h
  have field : (fun [Cur] => gain • K.pcoeff .arc f 1 - (a*reset) • f 0) =
      (fun [Cur] s => (gain : ℂ) * K.pcoeff .arc f 1 s - c * f 0 s) := by
    funext _ s
    simp only [Pi.sub_apply, Pi.smul_apply, Complex.real_smul, Complex.ofReal_mul]
    rfl
  rw [field]
  refine Eq.mp (congrArg (K.HasJet x _) ?_) h
  apply Jet.ext
  intro w
  rw [Jet.coeff_sub, Jet.coeff_smul, Jet.coeff_smul, ← p.asc, asc_congr (d w)]
  exact ((v w).unique ⟨rfl, _, r w, rfl⟩).2.symm

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def EJ (L : E →L[ℝ] ℂ) (x : ℋ (X 4)) (f : ℋ (X 4 → ι → E))
    (j : ι → K.J4) : Prop :=
  ∀ i, K.HasJet x (fun y => L (f y i)) (j i)

private theorem plot_ej (L : E →L[ℝ] ℂ) (S : ℂ →L[ℝ] E) (inv : Function.LeftInverse S L)
    {m : PlotKind} {z : ι → K.Param m → K.J4} {f : ℋ (ℝ → X 4 → ι → E)}
    (jet : ∀ t : K.Param m, EJ L x (f t.val) (evalPi z t)) :
    (∀ i, K.JPlot m (z i)) ↔
      ∀ w : List (Fin 4), K.Plot m (fun t => pds w (f t) x) := by
  let p (i : ι) : (ι → E) →L[ℝ] ℂ := L.comp (ContinuousLinearMap.proj i)
  have uc (t : K.Param m) : UCAt ⊤ (f t.val) x := by
    refine UCAt.pi fun i => ?_
    simpa only [inv _] using (jet t i).uc.clm S
  have e (i : ι) (w) (t : K.Param m) :
      Ev (pds w (fun y => p i (f t.val y)) x = p i (pds w (f t.val) x)) :=
    (uc t _ le_top).mono (pds_clm _ _)
  have link (i : ι) := scalar_plot (x := x) (f := fun t y => p i (f t y))
    (z := z i) (fun t => jet t i)
  constructor
  · intro h w
    refine Plot.pi (f := fun i t => pds w (f t) x i) (fun i => ?_)
    exact (((link i).mp (h i) w).map S).congr fun t ht =>
      (e i w ⟨t, ht⟩).mono fun e => (congrArg S e).trans (inv _)
  · intro h i
    exact (link i).mpr fun w =>
      ((h w).map (p i)).congr fun t ht => (e i w ⟨t, ht⟩).mono Eq.symm

private theorem velocity_ej (L : E →L[ℝ] ℂ) (S : ℂ →L[ℝ] E) (inv : Function.LeftInverse S L)
    (hg : K.Modt gain) (hr : K.Modt reset)
    {z : ι → K.ArcJet} {y : ι → K.J4[ε]} {f : ℋ (ℝ → X 4 → ι → E)}
    (jet : ∀ t : K.Param .arc, EJ L x (f t.val) (evalPi z t)) :
    (K.velocity gain reset).vec a z y ↔
      (∀ w : List (Fin 4), K.Plot .arc (fun t => pds w (f t) x)) ∧
      EJ L x (f 0) (fstV y) ∧
      EJ L x (gain • K.pcoeff .arc f 1 - (a*reset) • f 0) (sndV y) := by
  rw [← plot_ej L S inv jet]
  have go i {y} (h : (K.velocity gain reset).rel a (z i) y) :
      K.HasJet x (fun s => L (f 0 s i)) y.fst ∧
      K.HasJet x (fun s =>
        L ((gain • K.pcoeff .arc f 1 - (a*reset) • f 0) s i)) y.snd := by
    constructor
    · rw [velocity_fst h]
      exact jet K.origin i
    · have p := scalar_vel hg hr (x := x) (f := fun t s => L (f t s i))
        (fun t => jet t i) h
      refine Eq.mp (congrArg (fun u => K.HasJet x u y.snd) ?_) p
      funext _ s
      simp only [Pi.sub_apply, Pi.smul_apply, map_sub, map_smul, pcoeff_apply, pcoeff_map]
  constructor
  · intro h
    exact ⟨fun i => velocity_domain.mp ⟨_, h i⟩,
      fun i => (go i (h i)).1, fun i => (go i (h i)).2⟩
  · rintro ⟨hp, hu, hv⟩ i
    obtain ⟨b, hb⟩ := (velocity_domain (gain := gain) (reset := reset) (a := a)).mpr (hp i)
    have t := go i hb
    have e : b = y i := TrivSqZeroExt.ext (t.1.unique (hu i)) (t.2.unique (hv i))
    exact e ▸ hb

end

-- end internal

/-- Velocity on fields. At grade one this applies a reset with factor 1. -/
theorem velocity_cj (hg : K.Modt gain) (hr : K.Modt reset)
    {z : ι → K.ArcJet} {y : ι → K.J4[ε]} {f : ℋ (ℝ → X 4 → ι → ℂ)}
    (jet : ∀ t : K.Param .arc, K.CJ x (f t.val) (evalPi z t)) :
    (K.velocity gain reset).vec a z y ↔
      (∀ w : List (Fin 4), K.Plot .arc (fun t => pds w (f t) x)) ∧
      K.CJ x (f 0) (fstV y) ∧
      K.CJ x (gain • K.pcoeff .arc f 1 - (a*reset) • f 0) (sndV y) := /-impl-/
  velocity_ej (.id _ _) (.id _ _) (fun _ => rfl) hg hr jet

theorem velocity_rj (hg : K.Modt gain) (hr : K.Modt reset)
    {z : ι → K.ArcJet} {y : ι → K.J4[ε]} {f : ℋ (ℝ → X 4 → ι → ℝ)}
    (jet : ∀ t : K.Param .arc, K.RJ x (f t.val) (evalPi z t)) :
    (K.velocity gain reset).vec a z y ↔
      (∀ w : List (Fin 4), K.Plot .arc (fun t => pds w (f t) x)) ∧
      K.RJ x (f 0) (fstV y) ∧
      K.RJ x (gain • K.pcoeff .arc f 1 - (a*reset) • f 0) (sndV y) := /-impl-/
  velocity_ej Complex.ofRealCLM Complex.reCLM (fun _ => rfl) hg hr jet

theorem plot_cj {m : PlotKind} {z : ι → K.Param m → K.J4} {f : ℋ (ℝ → X 4 → ι → ℂ)}
    (jet : ∀ t : K.Param m, K.CJ x (f t.val) (evalPi z t)) :
    (∀ i, K.JPlot m (z i)) ↔
      ∀ w : List (Fin 4), K.Plot m (fun t => pds w (f t) x) := /-impl-/
  plot_ej (.id _ _) (.id _ _) (fun _ => rfl) jet

theorem plot_rj {m : PlotKind} {z : ι → K.Param m → K.J4} {f : ℋ (ℝ → X 4 → ι → ℝ)}
    (jet : ∀ t : K.Param m, K.RJ x (f t.val) (evalPi z t)) :
    (∀ i, K.JPlot m (z i)) ↔
      ∀ w : List (Fin 4), K.Plot m (fun t => pds w (f t) x) := /-impl-/
  plot_ej Complex.ofRealCLM Complex.reCLM (fun _ => rfl) jet

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale
