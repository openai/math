module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.IVRenderFace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Probe.Sleeve

/-!
# Probing on the other face

`CanProbe` is a second-variation test on a projected sleeve, with
a C² error estimate in terms of the equation residual. It is invariant
under turning when the equation region is full. Conjugate projection,
correction and finite-rank witnesses by the linear actions on unknown
and residual fields.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Probe

set_option autoImplicit false

open Filter Cyl Render PRS
open scoped Topology FastInstances

private lemma Stationary.compose {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (L : E →L[ℝ] E)
    (h : Stationary f (L x)) (cd : ContDiffAt ℝ 2 f (L x)) :
    Stationary (f ∘ L) x := by
  let A : (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) := L.precomp ℝ
  have d : fderiv ℝ (f ∘ L) =ᶠ[𝓝 x] A ∘ fderiv ℝ f ∘ L := by
    filter_upwards [L.continuous.continuousAt.eventually (cd.eventually (by decide))]
      with y hy
    exact ((hy.differentiableAt (by decide)).hasFDerivAt.comp y L.hasFDerivAt).fderiv
  constructor
  · rw [d.eq_of_nhds, Function.comp_apply, Function.comp_apply, h.1, map_zero]
  · have d₁ := ((cd.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
    rw [d.fderiv_eq, (A.hasFDerivAt.comp x (d₁.comp x L.hasFDerivAt)).fderiv]
    have := h.2
    refine Submodule.finiteDimensional_of_le (S₂ :=
      (fderiv ℝ (fderiv ℝ f) (L x)).range.map A.toLinearMap) ?_
    rintro _ ⟨u, rfl⟩
    exact ⟨_, ⟨L u, rfl⟩, rfl⟩

variable [EAlg.CovarianceAPI] {α : ℝ} {p n : ℕ} {b : Bool}

private lemma stress_lift (hα : 1 < α) (hp : 0 < p) (g : Cell p (n + toll))
    (hg : Good g.val) :
    ∃ L : Cell p (n + toll - 2) →L[ℝ] Cell p (n + toll - 2),
      ∀ᶠ x in 𝓝 g, ∀ r : Cell p (n + toll - 2), Cap α (grav x.val - r.val) →
        Cap α (grav (faceCLM hp b x).val - (L r).val) := by
  obtain ⟨L, hl⟩ := face_stress hp b (n + toll - 2)
  refine ⟨L, ?_⟩
  filter_upwards [Cyc.eventually_good hp hg] with x hx
  intro r hc
  have e := sub_eq_zero.mp (hc.eq_zero_full hα (by simp [grav]))
  have cd : IsCd 2 x.val := x.isCd.of_le (by
    exact_mod_cast (show 2 ≤ n + toll from
      (le_trans (by decide) (Render.min_loss 4)).trans (Nat.le_add_left ..)))
  rw [faceCLM_val, hl _ _ hx cd e, sub_self]
  exact fun _ _ => rfl

public lemma CanProbe.face {F : Cell p n → ℝ} {g : Fabric}
    (h : CanProbe α p n F g) (hα : 1 < α) (hp : 0 < p)
    (hb : Good (face b g)) :
    CanProbe α p n (F ∘ faceCLM hp b) (face b g) := by
  obtain ⟨cdF, g, rfl, P, Pg, cdP, stat, Δ, cdΔ, Δ0, Δerr⟩ := h
  have eq : Cyc.lift p n g.val = P g := by
    rw [← Pg, Cyc.lift_val]
  rw [eq] at cdF
  let A : Cell p n →L[ℝ] Cell p n := faceCLM hp b
  let T : Cell p (n + toll) →L[ℝ] Cell p (n + toll) := faceCLM hp b
  have ia (y) : A (A y) = y := faceCLM_faceCLM ..
  have it : T (T g) = g := faceCLM_faceCLM ..
  have pg : (A (P g)).val = PRS.face b g.val := by rw [faceCLM_val hp b, Pg]
  constructor
  · rw [← pg, Cyc.lift_val]
    exact ContDiffAt.comp (f := A) _ (by rw [ia]; exact cdF) A.contDiff.contDiffAt
  refine ⟨T g, faceCLM_val .., A ∘ P ∘ T, ?_, ?_, ?_, ?_⟩
  · rw [Function.comp_apply, Function.comp_apply, it, pg]
  · exact A.contDiff.contDiffAt.comp _
      (ContDiffAt.comp _ (by rw [it]; exact cdP) T.contDiff.contDiffAt)
  · have eqn : (F ∘ faceCLM hp b) ∘ (A ∘ P ∘ T) = (F ∘ P) ∘ T :=
      funext fun x => congrArg F (ia _)
    rw [eqn]
    exact Stationary.compose _ (by rw [it]; exact stat)
      (by rw [it]; exact cdF.comp _ cdP)
  · obtain ⟨L, hl⟩ := stress_lift (b := b) hα hp (T g)
      (by simpa [T])
    let S := T.prodMap L
    have z : S (T g, 0) = (g, 0) :=
      Prod.ext it (map_zero L)
    refine ⟨A ∘ Δ ∘ S, ?_, ?_, ?_⟩
    · exact A.contDiff.contDiffAt.comp _
        (ContDiffAt.comp _ (by rw [z]; exact cdΔ) S.contDiff.contDiffAt)
    · have e : Tendsto (fun x => T x) (𝓝 (T g)) (𝓝 g) := by
        simpa only [it] using T.continuous.tendsto (T g)
      filter_upwards [e.eventually Δ0] with x hx
      change A (Δ (T x, L 0)) = 0
      rw [map_zero, hx, map_zero]
    · have e := S.continuous.tendsto (T g, 0)
      rw [z] at e
      filter_upwards [e.eventually Δerr, continuousAt_fst.eventually hl]
        with ⟨x,r⟩ hd hr hc
      change (A (P (T x))).val = x.val + (A (Δ (S (x,r)))).val
      have h := hd (hr _ hc)
      change (P (T x)).val = (T x).val + _ at h
      simp only [A, faceCLM_val, h, T, face_add, face_face]

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Probe
