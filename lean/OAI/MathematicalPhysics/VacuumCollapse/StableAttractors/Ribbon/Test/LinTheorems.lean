module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LinConditions
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LinAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyc.ThirdRibbonCyc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LinAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LImpl.Para.LinInhomogeneous -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LinStage -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LImpl.LinApprox -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LImpl.Edge.LinResolution

-- internal

/-!
# Ribbon linear estimates

Results on `Lin.step`, `Lead.solve`, `Lead.chief`.
Assumes `Test.Valid` and coefficient conditions (`Lin.Conditions`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Test

set_option autoImplicit false

public noncomputable section

open Filter
open scoped Topology

variable {ι P E F : Type} {T : Test ι}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [fι : Fintype ι]
  {p : ℋ P} {L : ℋ (P → Lin E)} {A : ℋ (X 4 → ℝ)}

/-! ## Edge parametrix -/

section
open scoped Dominance
include fι

/-- A single Edge step gains on the new RHS. `m` is the response, `q` the slow
remainder, `e` the new RHS. The (possibly large) d-loss here does **not**
appear in the gain on `e`. -/
theorem Wave.step [FiniteDimensional ℝ E]
    (hL : T.Wave p L) (hT : T.Valid) {g : Grades E} (ht : T.Tangential p g L)
    (hA : T.EdgeSize A) {f : ℋ (P → X 4 → E)} (hf : T.Rhs p g f A) :
    let m : ℋ (P → X 4 → E) := fun v ↦ ((L v).step T.s g (f v)).1
    let q : ℋ (P → X 4 → E) := fun v ↦ ((L v).step T.s g (f v)).2.1
    let e : ℋ (P → X 4 → E) := fun v ↦ ((L v).step T.s g (f v)).2.2
    let soft : ℋ (X 4 → ℝ) := fun x ↦ A x * (T.R / T.s.d (x 3)) ^ 100
    (∀ i, T.Edg p (fun v x ↦ g.cut i (m v x))
      (fun x ↦ soft x / T.s.W T.R x ^ i.val)) ∧
    T.Slow p q soft ∧
    T.Rhs p g e (fun x ↦ A x * T.s.R0 ^ (-0.5 : ℝ)) ∧
    ∀ n : ℕ, T.Edg p (fun v x ↦
        (L v).apply (m v) x - f v x - q v x - e v x)
      (fun x ↦ A x / T.s.d (x 3) * T.K.val ^ (-(n : ℤ))) := /-impl-/
  ⟨fun i _ hx n ↦ LImpl.Edge.step_field hL hT hA hf hx n i,
   fun _ hx n ↦ LImpl.Edge.step_slow hL hT hA hf hx n,
   fun j _ hx n ↦ LImpl.Edge.step_error hL hT ht hA hf hx n j,
   fun k _ hx n ↦ LImpl.Edge.step_equation hL hT hA hf hx n k⟩

/-- Transverse Taylor gain at edge costs under germwise vanishing on axis. -/
theorem Valid.transverse_gain (v : T.Valid) {x : ℋ (X 4)} (hx : T.In x)
    {u : ℋ (P → X 4 → E)} {a : ℋ ℝ} (n : ℕ) (hn : n ≤ 1)
    (h : ∀ y : ℋ (X 4), T.In y → ∀ w : List (Fin 4), w.length ≤ n+1 →
      T.J p (fun q ↦ pds w (u q)) y (y 3) (T.s.edge T.R y) a)
    (hz : Ev (∀ᶠ z : P × X 4 in 𝓝 (p, x),
      let c := axisPt (axisKey z.2)
      u z.1 c = 0 ∧ (n = 1 → ∀ i, pd (tx i) (u z.1) c = 0))) :
    T.J p u x (x 3) (T.s.edge T.R x) ((T.R / T.s.W T.R x)^(n+1) * a) := /-impl-/ by
  apply (LImpl.Edge.rim_taylor (p := p) (u := u) (n := n) v hx (by omega)
    (fun _ _ hy ↦ h _ hy)).congr
  evt [hz]
  filter_upwards [hz] with z hz
  interval_cases n
  · simp [LImpl.poly, LImpl.center, hz.1]
  · simp [LImpl.poly, LImpl.slope, LImpl.center, hz.1, hz.2 rfl]

/-! ## Paraxial approximation -/

open LImpl LImpl.Approx -- internal

/-- Paraxial approximation with one ℓ gain on carrier inputs. -/
theorem Wave.parax
    (hL : T.Wave p L) (hT : T.Valid)
    {f : ℋ (P → X 4 × ℝ → E)} (hf : T.H p f A) :
    T.H p (fun v ↦ (L v).circle T.s (f v))
      (fun x ↦ A x * T.R ^ 100 / T.s.ℓ ^ 2) ∧
    T.H p (fun v z ↦ (L v).circle T.s (f v) z - (L v).lead.apply T.s (f v) z)
      (fun x ↦ A x * T.R ^ 100 / T.s.ℓ) := /-impl-/ by
  simp only [H, ← forall_and]
  intro y hy η n
  have S := ang_sample (p := p) hT hy η
  have d := offset_sym (p := p) (x := y) hT η
  have r := rad_lo (x := y) hT
  have g := hf y hy η (n+3)
  have near := (root T p (y 3)).near_slice 2 (ang (T.s.core T.R)) g.uc
  have fact := And.intro (rad_hi (x := y) hT) (And.intro (hT.rc hy) (hT.rh hy))
  constructor
  · refine (((S.full_bound hL d r).apply g).mono (by dominance only [hT.sep, fact])).congr ?_
    evt [S.symm hL, near] with hs hf
    exact (hf.and hs).mono fun _ h ↦ full_apply _ _ _ _ h.1 h.2
  · refine (((S.error_bound hL d r).apply g).mono (by dominance only [hT.sep, fact])).congr ?_
    evt [S.symm hL, near, S.nz hL] with hs hf hn
    filter_upwards [hs, hf, hn] with z hs hf hn
    rw [Form.minus_apply, full_apply _ _ _ _ hf hs, pred_apply _ _ _ _ hn]

/-- The extracted lead satisfies the ray and coefficient hypotheses. -/
theorem Wave.ready
    (hL : T.Wave p L) (hT : T.Valid) :
    T.Ready p (fun v ↦ (L v).lead) := /-impl-/
  ⟨rayJet hT fun _ h ↦ ((spine_sample hT h).denom hL).mono (by dominance only [hT.sep]),
    rayJet hT fun _ h ↦ ((spine_sample hT h).lead_matrices hL).1,
    rayJet hT fun _ h ↦ ((spine_sample hT h).lead_matrices hL).2.1,
    rayJet hT fun _ h ↦ ((spine_sample hT h).lead_matrices hL).2.2,
    rayJet hT fun _ h ↦ (spine_sample hT h).lead_D hL,
    hL.principal.lower, fun _ h ↦ (spine_sample hT h).lead_symm hL, hL.principal.ray⟩

omit fι in
theorem Ready.block {H : ℋ (P → Lead E)}
    (h : T.Ready p H) (pr : E →L[ℝ] F) (inj : F →L[ℝ] E) :
    T.Ready p (fun v ↦ (H v).block pr inj) := /-impl-/
  let L := (ContinuousLinearMap.compL ℝ F E F pr).comp
    ((ContinuousLinearMap.compL ℝ F E E).flip inj)
  ⟨h.a, h.M, h.L, h.N, h.D.clm L, h.lower, h.symm, h.ray⟩

end

/-! ## Inhomogeneous solve -/

open LImpl.Para -- internal

/-- Exact properties of the representative: periodic and mean-free. The equation
itself is only up to errors; see `Ready.solve`. -/
theorem solve_exact [FiniteDimensional ℝ E] (H : Lead E) (s : Span)
    (h0 : X 3 × ℝ → E) (f : X 4 × ℝ → E) :
    Cyc.Per (H.solve s h0 f) ∧ ∀ x, Cyc.mean (H.solve s h0 f) x = 0 := /-impl-/
  Datum.solve_osc ⟨H, s, h0, f⟩

include fι

/-- Paraxial solve with rapidly small errors, in the carrier class. Only needs
forward control of polarized transport against the axial size envelope. -/
theorem Ready.solve [FiniteDimensional ℝ E] {H : ℋ (P → Lead E)}
    (h : T.Ready p H) (hT : T.Valid)
    (hA : Axial A) (hw : T.Forward (H p) A)
    {h0 : ℋ (P → X 3 × ℝ → E)} {f : ℋ (P → X 4 × ℝ → E)}
    (p0 : Ev (∀ᶠ v in 𝓝 p, Cyc.Per (h0 v))) (pf : Ev (∀ᶠ v in 𝓝 p, Cyc.Per (f v)))
    (d0 : T.BdryAng p h0 T.s.lo A)
    (df : T.H p f (fun x ↦ A x / T.s.ℓ ^ 2)) :
    let y : ℋ (P → X 4 × ℝ → E) := fun v ↦ (H v).solve T.s (h0 v) (f v)
    T.H p y (fun x ↦ A x * T.R ^ 100) ∧
    (∀ n : ℕ, T.BdryAng p (fun v z ↦ y v (Fin.snoc z.1 T.s.lo, z.2) - Cyc.osc (h0 v) z)
      T.s.lo (fun x ↦ A x * T.K.val ^ (-(n : ℤ)))) ∧
    ∀ n : ℕ, T.H p (fun v z ↦ (H v).apply T.s (y v) z - Cyc.osc (f v) z)
      (fun x ↦ A x * T.K.val ^ (-(n : ℤ))) := /-impl-/ by
  intro _
  let PDE : Problem T p H A := ⟨⟨hT, h, hA, hw⟩, h0, f, p0, pf, d0, df⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x hx ψ m
    obtain ⟨S, d⟩ := (PDE.has hx m).angular ψ
    exact PDE.solution_sym S d
  · intro n y hy ψ m
    have hx := boundary_in PDE.v.lo hy
    obtain ⟨S, d⟩ := (PDE.has hx m).bdryAng ψ
    have k := PDE.solution_initial S d (Ev.all fun _ ↦ rfl)
    simp only [Fin.init_snoc] at k
    exact S.toHere.negl k n
  · intro n x hx ψ m
    obtain ⟨S, d⟩ := (PDE.has hx m).angular ψ
    exact S.toHere.negl (PDE.residual S d) n

/-! ## Fundamental mode -/

variable {H : ℋ (P → Lead ℂ)} {b : ℋ (P → X 3 → ℂ)} {r : ℋ ℝ}

/-- Propagate a single fundamental harmonic (data at a specified cut).
Exact equation on germs; data attained up to rapid errors. The alternative
transport hypothesis allows a cut other than lo, at uniform parameter costs. -/
theorem Ready.chief
    (h : T.Ready p H) (hT : T.Valid) (hc : T.Circular p H)
    (hr : T.At r) (hA : Axial A)
    (hw : (Ev (r = T.s.lo) ∧ T.Forward (H p) A) ∨
      (T.UniformCosts ∧ T.BothWays (H p) A))
    (db : T.Bdry p b r A) :
    let y : ℋ (P → X 4 → ℂ) := fun v ↦ (H v).chief T.s r (b v)
    T.Mode p y (fun x ↦ A x * T.R ^ 100) ∧
    (∀ n : ℕ, T.Bdry p (fun v z ↦ y v (Fin.snoc z r) - b v z) r
      (fun x ↦ A x * T.K.val ^ (-(n : ℤ)))) ∧
    ∀ x : ℋ (X 4), T.In x →
      Ev (∀ᶠ z : P × X 4 in 𝓝 (p, x), ∀ ψ : ℝ,
        (H z.1).apply T.s (fun v ↦ Complex.exp (Complex.I * v.2) * y z.1 v.1)
          (z.2, ψ) = 0) := /-impl-/ by
  intro _
  have k : Kit T p H A := ⟨hT, h, hA,
    hw.elim (fun g ↦ g.2) (fun g a b _ ↦ g.2 a b)⟩
  have g (C : Stage T p H A) := C.start hr (hw.imp And.left id)
  refine ⟨?_, ?_, ?_⟩
  · intro x hx m
    let C := k.here hx m
    have S := (k.has hx m).fresh (C.base C.clock).refl
    exact (bdry_input C _ _ (g C).1 db).chief_sym S (g C).2
  · intro n y hy m
    have hx := boundary_in hr hy
    let C := k.here hx m
    let B := C.base C.clock
    have S := (k.has hx m).boundary (B.drop y _) (B.fresh _ _)
    have d := (bdry_input C _ _ (g C).1 db).chief_initial S (.all fun _ ↦ rfl)
    simp only [Fin.init_snoc] at d
    exact S.toHere.negl d n
  · intro x hx
    let C := k.here hx 0
    let B := C.base C.clock
    have S := (k.has hx 0).fresh B.refl
    have a := bdry_input C (B.more x (T.s.core T.R)) Prod.fst (g C).1 db
    have e := a.emit_apply S (g C).2 (.id ℝ ℂ) (j := 1) (.all one_ne_zero) (.all (div_one _))
    have q := B.near_more x _ (S.place.trans_rotates a.time S.time hc)
    exact (q.and e).imp (.all fun _ h ↦ chief_harm h.1 h.2)

/-- In the latter regime, replay from lo reconstructs the wave up to rapid errors. -/
theorem Ready.chief_replay
    (h : T.Ready p H) (hT : T.Valid) (hc : T.Circular p H)
    (hr : T.At r) (hA : Axial A)
    (hu : T.UniformCosts) (hw : T.BothWays (H p) A)
    (db : T.Bdry p b r A) (n : ℕ) :
    let y : ℋ (P → X 4 → ℂ) := fun v ↦ (H v).chief T.s r (b v)
    T.Mode p (fun v x ↦
        (H v).chief T.s T.s.lo (fun z ↦ y v (Fin.snoc z T.s.lo)) x - y v x)
      (fun x ↦ A x * T.K.val ^ (-(n : ℤ))) := /-impl-/ by
  have k : Kit T p H A := ⟨hT, h, hA, fun a b _ ↦ hw a b⟩
  intro _ x hx m
  let C := k.here hx m
  obtain ⟨g, g'⟩ := C.start hr (.inr ⟨hu, hw⟩)
  have S := (k.has hx m).fresh (C.base C.clock).refl
  exact S.toHere.negl ((bdry_input C _ _ g db).replay S g' hc) n

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Test
