module

public import OAI.AlgebraicGeometry.Langlands.Betti.L.Split
public import OAI.AlgebraicGeometry.Langlands.Betti.L.Curl

/-!
# Potentials with logarithmic change of gauge

Think of `p : X → Y` as projection from the total space of frames to the
base and `r` as the ratio between frames in the same fiber.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti.L

open Form Filter Topology

variable {X Y Z : Type} [TopologicalSpace X] [PlotSpace X]
  [TopologicalSpace Y] [PlotSpace Y]
  [TopologicalSpace Z] [PlotSpace Z] {n : ℕ}

structure Jump (u : X → ℂ) (a : Form X) : Prop where
  smooth : PSmooth u
  eq : c smooth * a = d (c smooth)

structure Potential (p : X → Y) (r : X → X → ℂ) (θ : Form X) : Prop where
  degree : θ ∈ grade X 1
  law {Z : Type} [TopologicalSpace Z] [PlotSpace Z]
    {j k : Z → X} (hj : Holo j) (hk : Holo k) :
    p ∘ j = p ∘ k → Jump (fun z => r (j z) (k z)) (pull hk θ - pull hj θ)

/-- Basic geometric inputs; smoothness of ratios instead established by
local construction of potentials. -/
structure Gauge (p : X → Y) (r : X → X → ℂ) : Prop where
  holo : Holo p
  split : Split p
  ne {x x' : X} (e : p x = p x') : r x x' ≠ 0

structure Realizes (p : X → Y) (r : X → X → ℂ) (θ : Form X) (ω : Form Y) : Prop
    extends Potential p r θ where
  degree' : ω ∈ grade Y 2
  closed : d ω = 0
  pull (hp : Holo p) : Form.pull hp ω = curl θ

lemma Jump.closed {u : X → ℂ} {a : Form X} (h : Jump u a)
    (hu : ∀ x, u x ≠ 0) : d a = 0 := by
  have eq : d (c h.smooth) * a + c h.smooth * d a = 0 := by
    rw [← d_c_mul, h.eq, d_d]
  apply Form.ext
  intro _ p x hp
  have v := congrArg (fun b => b.ev p x) h.eq
  have w := congrArg (fun b => b.ev p x) eq
  rw [ev_c_mul, ev_d_c _ hp] at v
  rw [ev_add, ev_mul, ev_d_c _ hp, ev_c_mul, ev_zero] at w
  rw [← smul_right_inj (hu (p x))]
  rw [ev_zero, smul_zero, eq_neg_of_add_eq_zero_left ((add_comm ..).trans w)]
  rw [← smul_right_inj (hu (p x))]
  rw [smul_zero, smul_neg, ← mul_smul_comm, v, Blade.cov_sq, neg_zero]

variable {p : X → Y} {r : X → X → ℂ} {θ : Form X}

lemma Potential.realizes (g : Gauge p r) (h : Potential p r θ) :
    ∃ ω, Realizes p r θ ω := by
  have s : Simply p (curl θ) := by
    intro _ _ _ _ _ hj hk e
    have w := (h.law hj hk e).closed (fun z => g.ne (congrFun e z))
    rw [map_sub, sub_eq_zero] at w
    rw [pull_curl, pull_curl, curl, curl, w]
  obtain ⟨ω, e⟩ := g.split.descend g.holo s
  exact ⟨ω, h, g.split.mem_grade g.holo (e.symm ▸ Submodule.smul_mem _ _ (d_mem_grade h.degree)),
    g.split.injective g.holo (by rw [pull_d, e, curl]; simp), fun _ => e⟩

variable {k : ℕ}

open scoped ComplexOrder

lemma Beam.psmooth_factor (a b : Beam X k) {u : X → ℂ}
    (h : ∀ x, a.z x = u x • b.z x) : PSmooth u := by
  have eq : u = fun x => (b.t x)⁻¹ * ∑ i, starRingEnd ℂ (b.z x i) * a.z x i := by
    funext x
    rw [eq_inv_mul_iff_mul_eq₀ (b.t_pos x).ne', h, Beam.t, size_eq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by simp; ring
  rw [eq]
  exact b.sm_inv.mul (PSmooth.sum fun i _ =>
    ((b.holo i).psmooth.post Complex.conjCLE.contDiff).mul (a.holo i).psmooth)

def Beam.along (b : Beam X k) {j : Z → X} (hj : Holo j) : Beam Z k :=
  ⟨b.z ∘ j, fun i => (b.holo i).comp hj, fun _ => b.ne _⟩

omit [TopologicalSpace Y] [PlotSpace Y] in
theorem Beam.potential (b : Beam X k)
    (h : ∀ x x', p x = p x' → b.z x = r x x' • b.z x') :
    Potential p r (-b.alpha) where
  degree := Submodule.neg_mem _ b.degree
  law hj hk e := by
    have hu := Beam.psmooth_factor (b.along hj) (b.along hk)
      (fun z => h _ _ (congrFun e z))
    refine ⟨hu, ?_⟩
    rw [map_neg, map_neg, neg_sub_neg, b.natural hj (b.along hj) rfl,
      b.natural hk (b.along hk) rfl, mul_sub,
      Beam.gauge (b.along hk) _ hu (fun z => h _ _ (congrFun e z)), add_sub_cancel_right]

lemma Beam.pull_zero (b : Beam X k) {j : Z → X} (hj : Holo j)
    (v : V k) (e : ∀ x, b.z (j x) = v) :
    pull hj (-b.alpha) = 0 := by
  have ee i : d ((b.along hj).Z i) = 0 := by
    rw [Beam.Z, c_congr _ (psmooth_const (v i)) (by funext x; exact congrFun (e x) i), c_const,
      Algebra.algebraMap_eq_smul_one]
    simp
  rw [map_neg, b.natural hj (b.along hj) rfl, alpha]
  simp [ee]

lemma reverse {x : X} (h : IsoAt p x) :
    ∃ q, q (p x) = x ∧ IsoAt q (p x) ∧ p ∘ q =ᶠ[𝓝 (p x)] id := by
  obtain ⟨e, hx, he⟩ := h
  have eq : p x = e x := he.eq_of_nhds
  have hy := e.map_source hx
  rw [eq]
  refine ⟨e.symm, e.left_inv hx, e.flip.isoAt hy, ?_⟩
  have hg : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa [e.left_inv hx] using (e.holoAt_symm hy).continuousAt.tendsto
  filter_upwards [he.comp_tendsto hg, e.open_target.mem_nhds hy] with _ h₁ h₂
  exact h₁.trans (e.right_inv h₂)

structure Display (p : X → Y) (b : Beam X k) : Prop where
  chart (y : Y) :
    ∃ (U : Type) (_ : TopologicalSpace U) (_ : PlotSpace U) (q : U → X)
      (_hq : Holo q) (z : U),
      p (q z) = y ∧ IsoAt (p ∘ q) z ∧ Kaehler (curl (-(b.along _hq).alpha))

lemma Beam.positive (g : Gauge p r) (b : Beam X k)
    {ω : Form Y} (h : Realizes p r (-b.alpha) ω) (t : Display p b) :
    Kaehler ω where
  closed := h.closed
  real := by
    apply g.split.injective g.holo
    rw [pull_cc, h.pull]
    exact ext fun _ _ _ hp => by rw [ev_cc, curvature _ hp, Tang.real]
  mixed := by
    intro _ _ _ hp
    obtain ⟨q, hq, e⟩ := g.split.from_plot hp
    rw [ω.ev_congr hp e, ← ev_pull g.holo _ hq, h.pull, curvature _ hq]
    exact Tang.mixed' _
  pos e x hx := by
    obtain ⟨U, _, _, q, hq, z, hz, i, hk⟩ := t.chart (e x)
    have kk : Kaehler (pull (g.holo.comp hq) ω) := by
      rw [pull_comp g.holo hq, h.pull, pull_curl, map_neg, b.natural hq (b.along hq) rfl]
      exact hk
    change (p ∘ q) z = _ at hz
    obtain ⟨m, -, im, em⟩ := reverse i
    rw [hz] at im em
    rw [ω.ev_congr (e.plot hx) (q := (p ∘ q) ∘ m ∘ e)
        (em.comp_tendsto (e.plot hx).continuousAt).symm,
      ← ev_pull (g.holo.comp hq) _ (im.holoAt.plot (e.plot hx))]
    exact (kk.positive_iso (im.comp (e.isoAt hx))).pos

end OAI.AlgebraicGeometry.Langlands.Betti.L
