module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.WaveAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.CBall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDESlabAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX

/-! A quantitative small-data corollary, for smooth continuation in classical spaces. -/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE

set_option autoImplicit false

noncomputable section

open scoped ContDiff Topology
open Set Filter

variable {P E : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

public section
open SmoothBranching.Extensions

/-- Classical solution regularity on a periodic slab. -/
structure SmoothSlab (k : ℕ) (I : Set ℝ) (u : V 4 → E) (B : ℝ) : Prop where
  per : PerOn I u
  smooth : ContDiffOn ℝ ∞ u (slab I)
  bound : CBall k (slab I) u B

/-- Classical data regularity on a periodic slice. -/
structure SmoothData (k : ℕ) (d : V 3 → E) (B : ℝ) : Prop where
  per : IsPeriodic d
  smooth : ContDiff ℝ ∞ d
  bound : CBall k univ d B

variable {k j : ℕ} {I I' : Set ℝ} {u : V 4 → E} {B C : ℝ}

lemma SmoothSlab.restrict (h : SmoothSlab k I u B) (hI : I' ⊆ I) :
    SmoothSlab k I' u B :=
  ⟨h.per.mono hI, h.smooth.mono (slab_mono hI), h.bound.restrict (slab_mono hI)⟩

lemma SmoothSlab.mono (h : SmoothSlab k I u B) (hB : B ≤ C) :
    SmoothSlab k I u C :=
  ⟨h.per, h.smooth, h.bound.mono hB⟩

lemma SmoothSlab.lower (h : SmoothSlab k I u B) (hk : j ≤ k) :
    SmoothSlab j I u B :=
  ⟨h.per, h.smooth, h.bound.lower hk⟩

lemma SmoothSlab.slice (h : SmoothSlab k I u B) {t} (ht : t ∈ I) :
    SmoothData k (slice u t) B :=
  ⟨h.per t ht, contDiffOn_univ.mp (h.smooth.comp (contDiffOn_const.tx contDiffOn_id)
    (fun _ _ => ht)), h.bound.slice ht⟩

lemma SmoothSlab.pd (h : SmoothSlab (k + 1) I u B) (hI : IsOpen I) (i) :
    SmoothSlab k I (pd i u) B :=
  ⟨h.per.pd hI i,
    fun _ hx => ((h.smooth.contDiffAt ((isOpen_slab hI).mem_nhds hx)).pd i le_rfl).contDiffWithinAt,
    h.bound.pd i⟩

lemma SmoothSlab.translate (h : SmoothSlab k I u B) (a : V 4)
    (hI : MapsTo (· + a) (slab I') (slab I)) :
    SmoothSlab k I' (fun x => u (x + a)) B := by
  refine ⟨PerOn.mk fun x hx n => ?_, h.smooth.comp
    (contDiffOn_id.add contDiffOn_const) hI, (h.bound.comp_add_right a).restrict hI⟩
  rw [add_right_comm]
  exact h.per.add_latt4 (hI hx) n

end

namespace Wave

private theorem pd_zero' : pd 0 (0 : V 4 → E) = 0 :=
  funext fun _ => pd_zero

/-- Zero-state residual, with the hypothesis on the nonlinearity at that point. -/
public theorem zero_resid (W : Wave P E) {p : V 4 → P} {x : V 4}
    (h : W.F ((p x, 0), 0) = 0) :
    W.resid p 0 x = 0 := by
  have hg : grad (0 : V 4 → E) x = 0 := funext fun _ => pd_zero
  have hd (i) : pd i (0 : V 4 → E) = 0 := funext fun _ => pd_zero
  simp only [resid, Pi.zero_apply, hg, h, sub_zero, wavePrincipal, hd, smul_zero,
    Finset.sum_const_zero]

-- Bundle the inputs to extract a uniform threshold via `from_tendsto`.

set_option genInjectivity false in
set_option genSizeOf false in
private structure Input (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set P) (I : Set ℝ) (B : ℝ) where
  p : V 4 → P
  r : V 4 → E
  d : V 3 → E
  e : V 3 → E
  δ : ℝ
  range : MapsTo p (slab I) K
  hp : SmoothSlab 24 I p B
  hr : SmoothSlab 24 I r δ
  hd : SmoothData 24 d δ
  he : SmoothData 24 e δ

private def CanSolve (W : Wave P E) {K : Set P} {I : Set ℝ} {B : ℝ} (τ : ℝ)
    (i : Input E K I B) (C : ℝ) : Prop :=
  ∃ u, SmoothSlab 10 I u (C * i.δ) ∧
    (∀ x ∈ slab I, (i.p x, u x) ∈ W.dom) ∧ slice u τ = i.d ∧ slice (pd 0 u) τ = i.e ∧
    EqOn (W.resid i.p u) i.r (slab I)

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ E]

variable [WaveAPI] {K : Set P} {a b τ : ℝ}

private theorem eventually_solve (W : Wave P E) (hK : IsCompact K)
    (hK' : ∀ z ∈ K, (z, 0) ∈ W.dom ∧ W.F ((z, 0), 0) = 0)
    (hτ : τ ∈ Ioo a b) {B : ℝ} (l : Filter (Input E K (Ioo a b) B))
    (hδ : Tendsto Input.δ l (𝓝 0)) :
    ∃ C > 0, ∀ᶠ i in l, CanSolve W τ i C := by
  let I := Ioo a b
  have hI : IsOpen I := isOpen_Ioo
  have hm : 10 ≤ 15 := by decide
  -- Apply around the zero solution.
  have hK₀ : IsCompact (K ×ˢ ({0} : Set E)) := hK.prod isCompact_singleton
  have hK₀' : K ×ˢ {0} ⊆ W.dom := by
    rintro ⟨z, y⟩ ⟨hz, hy⟩
    change y = 0 at hy
    subst y
    exact (hK' _ hz).1
  have hp : Good (HFull 16 I) l Input.p :=
    OK.c_hFull
      (OK.of_bound (Eventually.of_forall fun i => i.hp.bound.lower (by decide)))
      hI (Eventually.of_forall fun i => i.hp.per)
  have hv : Good (HFull 17 I) l (fun _ => (0 : V 4 → E)) :=
    OK.c_hFull (OK.of_bound (Eventually.of_forall fun _ => CBall.zero))
      hI (Eventually.of_forall fun _ => PerOn.const 0)
  have hd : OK (HBall 16) l Input.d Input.δ :=
    OK.c_hBall
      (OK.of_eventually (Eventually.of_forall fun i => i.hd.bound.lower (by decide)))
      (Eventually.of_forall fun i => i.hd.per)
  have he : OK (HBall 15) l Input.e Input.δ :=
    OK.c_hBall
      (OK.of_eventually (Eventually.of_forall fun i => i.he.bound.lower (by decide)))
      (Eventually.of_forall fun i => i.he.per)
  have hr : OK (HFull 15 I) l Input.r Input.δ :=
    OK.c_hFull
      (OK.of_eventually (Eventually.of_forall fun i => i.hr.bound.lower (by decide)))
      hI (Eventually.of_forall fun i => i.hr.per)
  have hs : slice (0 : V 4 → E) τ = 0 := rfl
  obtain ⟨u, hu, heq⟩ := WaveAPI.solve W hm hτ (r := Input.r) (d := Input.d) (e := Input.e)
    hK₀ hK₀' hp hv (Eventually.of_forall fun i _ hx => ⟨i.range hx, rfl⟩) hδ
    (by simpa only [hs, sub_zero] using hd) (by simpa only [pd_zero', hs, sub_zero] using he)
    (by
      refine hr.imp (Eventually.of_forall fun i _ hb => hb.congr hI fun x hx => ?_)
      rw [Pi.sub_apply, zero_resid W (hK' _ (i.range hx)).2, sub_zero])
  simp only [sub_zero] at hu
  obtain ⟨C, hC, hb⟩ := hu.f_cBall hI (k := 10) le_rfl
  obtain ⟨_, _, hpe⟩ := hp
  obtain ⟨_, _, hue⟩ := hu
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb, hpe, hue, heq] with i hbi hpi hui hi
  obtain ⟨hdm, hdi, hei, hri⟩ := hi
  refine ⟨u i, ⟨hui.perOn, ?_, hbi⟩, hdm, hdi, hei, hri⟩
  exact WaveAPI.smooth W hm hτ hpi hui hdm i.hp.smooth
    (hdi.symm ▸ i.hd.smooth) (hei.symm ▸ i.he.smooth)
    (i.hr.smooth.congr hri)

/-- Smooth small-data corollary on a fixed open time interval. Periodic parameters
are uniformly bounded and the zero state solves in the absence of forcing. -/
public theorem solve_small (W : Wave P E) (hK : IsCompact K)
    (hK' : ∀ z ∈ K, (z, 0) ∈ W.dom ∧ W.F ((z, 0), 0) = 0) (B : ℝ) (hτ : τ ∈ Ioo a b) :
    ∃ ε > 0, ∃ C > 0, ∀ {p : V 4 → P} {r : V 4 → E} {d e : V 3 → E} {δ : ℝ},
      δ ≤ ε → MapsTo p (slab (Ioo a b)) K →
      SmoothSlab 24 (Ioo a b) p B → SmoothSlab 24 (Ioo a b) r δ →
      SmoothData 24 d δ → SmoothData 24 e δ →
      ∃ u, SmoothSlab 10 (Ioo a b) u (C * δ) ∧
        (∀ x ∈ slab (Ioo a b), (p x, u x) ∈ W.dom) ∧ slice u τ = d ∧
        slice (pd 0 u) τ = e ∧ EqOn (W.resid p u) r (slab (Ioo a b)) := by
  obtain ⟨ε, hε, C, hC, h⟩ := from_tendsto (ι := Input E K (Ioo a b) B)
    Input.δ (fun _ => True) (0 < ·) (CanSolve W τ)
    (fun l hδ _ => eventually_solve W hK hK' hτ l hδ)
  refine ⟨ε, hε, C, hC, ?_⟩
  intro p r d e δ hδ hKp hp hr hd he
  exact h ⟨p, r, d, e, δ, hKp, hp, hr, hd, he⟩
    trivial ((abs_of_nonneg hd.bound.nonneg).le.trans hδ)

/-- Same, uniformly in translates of a centered time interval. -/
public theorem solve_small_any (W : Wave P E) (hK : IsCompact K)
    (hK' : ∀ z ∈ K, (z, 0) ∈ W.dom ∧ W.F ((z, 0), 0) = 0) (B : ℝ) {L : ℝ} (hL : 0 < L) :
    ∃ ε > 0, ∃ C > 0, ∀ τ : ℝ,
      let I := Ioo (τ - L) (τ + L)
      ∀ {p : V 4 → P} {r : V 4 → E} {d e : V 3 → E} {δ : ℝ},
      δ ≤ ε → MapsTo p (slab I) K →
      SmoothSlab 24 I p B → SmoothSlab 24 I r δ →
      SmoothData 24 d δ → SmoothData 24 e δ →
      ∃ u, SmoothSlab 10 I u (C * δ) ∧
        (∀ x ∈ slab I, (p x, u x) ∈ W.dom) ∧ slice u τ = d ∧
        slice (pd 0 u) τ = e ∧ EqOn (W.resid p u) r (slab I) := by
  obtain ⟨ε, hε, C, hC, h⟩ :=
    W.solve_small hK hK' B (show 0 ∈ Ioo (-L) L from ⟨neg_neg_of_pos hL, hL⟩)
  refine ⟨ε, hε, C, hC, ?_⟩
  intro τ I p r d e δ hδ hKp hp hr hd he
  let a : V 4 := tx τ 0
  have hf : MapsTo (· + a) (slab (Ioo (-L) L)) (slab I) := by
    intro x hx
    obtain ⟨h₁, h₂⟩ := mem_slab.mp hx
    change τ - L < x 0 + τ ∧ x 0 + τ < τ + L
    constructor <;> linarith only [h₁, h₂]
  have hb : MapsTo (· + -a) (slab I) (slab (Ioo (-L) L)) := by
    intro x hx
    obtain ⟨h₁, h₂⟩ := mem_slab.mp hx
    change -L < x 0 + -τ ∧ x 0 + -τ < L
    constructor <;> linarith only [h₁, h₂]
  obtain ⟨u, hu, hdm, hud, hue, hur⟩ := h hδ (fun _ hx => hKp (hf hx))
    (hp.translate a hf) (hr.translate a hf) hd he
  have ht (x : V 3) : tx τ x + -a = tx 0 x := by
    rw [← sub_eq_add_neg, ← tx_sub, sub_self, sub_zero]
  refine ⟨_, hu.translate (-a) hb, fun x hx => ?_, ?_, ?_, fun x hx => ?_⟩
  · simpa only [neg_add_cancel_right] using hdm _ (hb hx)
  · rw [← hud]
    funext x
    rw [slice_apply, ht, slice_apply]
  · rw [← hue]
    funext x
    simpa only [slice_apply, grad, ht] using congrFun (grad_translate u (-a) (tx τ x)) 0
  · rw [resid, metric, grad_translate, wavePrincipal_translate]
    simpa only [resid, metric, neg_add_cancel_right] using hur (hb hx)

end Wave

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE
