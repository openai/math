module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Repair.Seam
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Solver
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.SobolevNonlinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Repair.Solve
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Repair.BarrierAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.ReduceSmooth

/-!
# Constraint repair at a single seam

Resetting at one seam of Al2 uses two constraint-solving tools:
* residual approximation with support advanced,
* constraint correction preserving support (directed solver).

First we need to pass from constraint tools for ADM data to
correction of the whole reduced-equation Cauchy data, also keeping
track of gauge violation. This is essentially direct: velocity and
second form/gauge data are pointwise equivalent once the metric is
fixed. When correcting ADM data and prescribing the gauge change,
we choose not to change the first row of the metric tensor. Since we
keep reference data throughout and make small changes, we needn't
take special precautions to ensure the slices remain spacelike.

Both tools require allowable support sets from a fixed cone family;
we use the family of exteriors of *all* possible fronts (common
Lipschitz and clearance bounds). We prepare the fixed smooth mask
used to ignore the inner ball.

We use the constraint tools with a particularly simple prescription of
the desired changes (see `via_defect`): replace the masked defect by a
suitable approximate reference defect supported to the future. The solver
provides the prescribed increment not necessarily everywhere but throughout
a sufficient region. This leads directly to the two quantifier orders
of `ResetAPI`. Around data with an existing validity width we
also obtain a single locally Lipschitz patch; this strengthening
is useful for the export argument. In particular one can vary
the cosmological constant slightly and get Lipschitz control.
This uses the simultaneous form of the directed solver: the
output does not explicitly depend on the front; if the source is
supported to the future of the front then so is the correction,
and the constraints are corrected through a fixed width beyond
the front.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Repair.Reset

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false

sb_fix_matrix

noncomputable section

open Filter Set
open scoped NNReal Topology ContDiff

section
open SmoothBranching.Extensions

open PDE

open PDE.Ein Constraint
open scoped Matrix.Norms.Elementwise

/-! ## Wave data and constraint data -/

/-- Violations of, respectively, modified constraints and gauge. -/
abbrev Defect := V 3 → (ℝ × V 3) × V 4

def DBall (m : ℕ) (f : Defect) (r : ℝ) : Prop :=
  HBall (m - 2) (fun x => (f x).1) r ∧ HBall (m - 1) (fun x => (f x).2) r

def induced (y : Data) : Pair := fun x => (dataH y.1 x, dataK y.1 y.2 x)

def defect (Λ : ℝ) (S : V 3 → Settings) (y : Data) : Defect :=
  fun x => (Res Λ (induced y) x, dataC S y.1 y.2 x)

def masked (Λ : ℝ) (χ : V 3 → ℝ) (S : V 3 → Settings) (y : Data) : Defect :=
  fun x => χ x • defect Λ S y x

def Sound (y : Data) : Prop := DataSymm y ∧ DataTemporal y

def assembleG (y : Data) (v : Pair) (x : V 3) := assemble (y.1 x 0) (fst v x)

/-- Rebuild the wave data with new induced pair and gauge, keeping
the first row of the metric tensor unchanged. -/
def rebuild (S : V 3 → Settings) (y : Data) (v : Pair) (c : V 3 → V 4) : Data :=
  (assembleG y v, velocity S (assembleG y v) (snd v) c)

section
variable {Λ : ℝ} [CauchyAPI] {S : V 3 → Settings} {y : Data} {v : Pair} {c : V 3 → V 4}

lemma Sound.valid (hy : Sound y) : Valid (induced y) :=
  ⟨fun x => ⟨(hy.2 x).sliceMetric_posDef.isSymm,
    CauchyAPI.isSymm_dataK _ (hy.1 x).2⟩, fun x => (hy.2 x).sliceMetric_posDef⟩

lemma defect_zero (hy : Sound y) {x} :
    defect Λ S y x = 0 ↔ ConstrainedAtΛ Λ S y.1 y.2 x := by
  change (_, _) = (0, 0) ↔ _
  rw [Prod.mk.injEq, res_zero Λ hy.valid, and_comm]
  rfl

lemma rebuild_local (hy : Sound y) {x} (hv : v =ᶠ[𝓝 x] induced y)
    (hc : c x = dataC S y.1 y.2 x) :
    (rebuild S y v c).1 x = y.1 x ∧ (rebuild S y v c).2 x = y.2 x := by
  have hg : assembleG y v =ᶠ[𝓝 x] y.1 := hv.mono fun u hu => by
    unfold assembleG fst
    rw [hu]
    exact CauchyAPI.assemble_sliceMetric (hy.1 u).1
  refine ⟨hg.eq_of_nhds, Eq.trans ?_ (CauchyAPI.velocity_data S (hy.2 x) (hy.1 x).2)⟩
  exact CauchyAPI.velocity_congr rfl hg (congrArg Prod.snd hv.eq_of_nhds) hc

lemma rebuild_symm (hv : Valid v) : DataSymm (rebuild S y v c) :=
  fun x => ⟨CauchyAPI.isSymm_assemble _ (hv.1 x).1,
    CauchyAPI.isSymm_velocity _ _ _ (hv.1 x).2⟩

lemma defect_rebuild (ht : DataTemporal (rebuild S y v c)) (x) :
    defect Λ S (rebuild S y v c) x = (Res Λ v x, c x) := by
  have hi : induced (rebuild S y v c) = v := by
    funext x
    exact Prod.ext (CauchyAPI.sliceMetric_assemble ..) (CauchyAPI.dataK_velocity _ _ _ (ht x))
  rw [defect, hi]
  exact Prod.ext rfl (CauchyAPI.dataC_velocity _ _ _ (ht x))

end

/-!
## Local Lipschitz estimates at high Sobolev order

We package regularity and estimates for maps of the patch parameters
by working with the germ near fixed reference data. This lets us
compose the constraint solver, residual, gauge and smooth profiles
without explicitly managing the constants and patch radii.
-/

structure Args where
  Λ : ℝ
  y : Data
  /-- Allowed perturbation of target defect. -/
  B : Defect

structure Chart where
  n : ℕ
  Λ : ℝ
  y : Data
  S : V 3 → Settings
  order : 6 ≤ n
  settings : ∃ r, HBall (n + 2) S r
  reg : ∃ r, DataBall (n + 2) y r
  sound : Sound y

namespace Chart

variable (l : Chart)
abbrev m := l.n + 2
def ref : Args := ⟨l.Λ, l.y, 0⟩

structure Near (i j : Args) (r : ℝ) : Prop where
  lam : |i.Λ - j.Λ| ≤ r
  data : DataBall l.m (i.y - j.y) r
  dev : DBall l.m (i.B - j.B) r
  sym : DataSymm i.y

lemma Near.mono {l : Chart} {i j} {r s} (h : l.Near i j r) (hrs : r ≤ s) :
    l.Near i j s :=
  ⟨h.lam.trans hrs, h.data.mono hrs, ⟨h.dev.1.mono hrs, h.dev.2.mono hrs⟩, h.sym⟩

def germ : Filter Args where
  sets := {P | ∃ r > 0, ∀ i, l.Near i l.ref r → i ∈ P}
  univ_sets := ⟨1, zero_lt_one, fun _ _ => trivial⟩
  sets_of_superset := fun ⟨_, h, h'⟩ hs => ⟨_, h, fun i hi => hs (h' i hi)⟩
  inter_sets := fun ⟨_, hr, h⟩ ⟨_, hs, k⟩ =>
    ⟨_, lt_min hr hs, fun i hi =>
      ⟨h i (hi.mono (min_le_left ..)), k i (hi.mono (min_le_right ..))⟩⟩

lemma self_near {r} (hr : 0 < r) : l.Near l.ref l.ref r :=
  ⟨by simpa using hr.le, by rw [sub_self]; exact DataBall.zero hr.le,
   by rw [sub_self]; exact ⟨HBall.zero.mono hr.le, HBall.zero.mono hr.le⟩, l.sound.1⟩

lemma center {P : Args → Prop} (h : ∀ᶠ i in l.germ, P i) : P l.ref :=
  let ⟨_, hr, h'⟩ := h
  h' _ (l.self_near hr)

lemma often {r} (hr : 0 < r) : ∀ᶠ i in l.germ, l.Near i l.ref r :=
  ⟨_, hr, fun _ hi => hi⟩

def Lip (P : Args → Args → ℝ → Prop) : Prop :=
  ∃ K > 0, ∃ r > 0, ∀ {i j a b}, l.Near i l.ref r → l.Near j l.ref r →
    l.Near i j a → K * a ≤ b → P i j b

lemma lip_id : l.Lip l.Near :=
  ⟨1, zero_lt_one, 1, zero_lt_one, fun _ _ h h' => h.mono (by simpa using h')⟩

variable {l} {P Q : Args → Args → ℝ → Prop}

lemma Lip.mono (h : l.Lip P) (g : ∀ i j r, 0 ≤ r → P i j r → Q i j r) :
    l.Lip Q :=
  let ⟨_, hK, _, hr, h'⟩ := h
  ⟨_, hK, _, hr, fun hi hj ha hb =>
    g _ _ _ ((mul_nonneg hK.le ((abs_nonneg _).trans ha.lam)).trans hb) (h' hi hj ha hb)⟩

lemma Lip.and (hp : l.Lip P) (hq : l.Lip Q) : l.Lip (fun i j r => P i j r ∧ Q i j r) := by
  obtain ⟨_, hK, _, hr, h⟩ := hp
  obtain ⟨L, _hL, _, hs, g⟩ := hq
  refine ⟨_, hK.trans_le (le_max_left _ L), _, lt_min hr hs, fun hi hj ha hb => ?_⟩
  have ha' := (abs_nonneg _).trans ha.lam
  exact ⟨h (hi.mono (min_le_left ..)) (hj.mono (min_le_left ..)) ha
      ((mul_le_mul_of_nonneg_right (le_max_left ..) ha').trans hb),
    g (hi.mono (min_le_right ..)) (hj.mono (min_le_right ..)) ha
      ((mul_le_mul_of_nonneg_right (le_max_right ..) ha').trans hb)⟩

lemma Lip.scale (h : l.Lip P) (C : ℝ) {A : Args → Prop} (hs : ∀ᶠ i in l.germ, A i)
    (g : ∀ i j, A i → A j → ∀ r s, P i j r → C * r ≤ s → Q i j s) : l.Lip Q := by
  obtain ⟨K, hK, _, hr, h⟩ := h
  obtain ⟨_, hs, hs'⟩ := hs
  refine ⟨_, zero_lt_one.trans_le (le_max_left 1 (C * K)), _, lt_min hr hs, ?_⟩
  intro i j a b hi hj ha hb
  apply g _ _ (hs' _ (hi.mono (min_le_right ..))) (hs' _ (hj.mono (min_le_right ..))) (K*a)
  · exact h (hi.mono (min_le_left ..)) (hj.mono (min_le_left ..)) ha le_rfl
  · rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (le_max_right ..) ((abs_nonneg _).trans ha.lam)).trans hb

lemma Lip.small (h : l.Lip P) {ε : ℝ} (he : 0 < ε) : ∀ᶠ i in l.germ, P i l.ref ε :=
  let ⟨_, hK, _, hr, h'⟩ := h
  ((l.often hr).and (l.often (div_pos he hK))).mono fun _ hi =>
    h' hi.1 (l.self_near hr) hi.2 (mul_div_cancel₀ _ hK.ne').le

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {m n : ℕ} {r : ℝ}

variable {f g : Args → V 3 → E}

structure HMap (l : Chart) (m : ℕ) (f : Args → V 3 → E) : Prop where
  lim : ∃ r, HBall m (f l.ref) r
  lip : l.Lip (fun i j => HBall m (f i - f j))

namespace HMap

lemma const {f₀ : V 3 → E} (hf : ∃ r, HBall m f₀ r) : l.HMap m (fun _ => f₀) :=
  ⟨hf, l.lip_id.mono fun _ _ _ hr _ => by rw [sub_self]; exact HBall.zero.mono hr⟩

lemma lower (hf : l.HMap m f) (hn : n ≤ m) : l.HMap n f :=
  ⟨hf.lim.imp (fun _ h => h.lower hn), hf.lip.mono fun _ _ _ _ h => h.lower hn⟩

lemma bound (hf : l.HMap m f) :
    ∃ r, HBall m (f l.ref) r ∧ ∀ᶠ i in l.germ, HBall m (f i) r := by
  obtain ⟨r, hr⟩ := hf.lim
  refine ⟨1 + r, hr.mono (le_add_of_nonneg_left zero_le_one), ?_⟩
  exact (hf.lip.small zero_lt_one).mono fun i hi => by
    rw [← sub_add_cancel (f i) (f l.ref)]
    exact hi.add hr

lemma prodMk (hf : l.HMap m f) {g : Args → V 3 → F} (hg : l.HMap m g) :
    l.HMap m (fun i x => (f i x, g i x)) where
  lim :=
    let ⟨_, h⟩ := hf.lim
    let ⟨_, h'⟩ := hg.lim
    ⟨_, h.prodMk h'⟩
  lip := (hf.lip.and hg.lip).mono fun _ _ _ _ h => h.1.prodMk_same h.2

lemma near (hf : l.HMap m f) (hm : 2 ≤ m) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in l.germ, ∀ x, dist (f i x) (f l.ref x) < ε := by
  refine (hf.lip.small (div_pos (half_pos he) embConst_pos)).mono fun i hi x => ?_
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (hi.norm_le hm x) ?_
  rwa [mul_div_cancel₀ _ embConst_pos.ne', half_lt_self_iff]

lemma eval (hf : l.HMap m f) (hm : 2 ≤ m) (x) :
    Tendsto (fun i => f i x) l.germ (𝓝 (f l.ref x)) :=
  Metric.tendsto_nhds.mpr fun _ he => (hf.near hm he).mono fun _ h => h x

variable [FiniteDimensional ℝ E]

lemma compact_eventually (hf : l.HMap m f) (hm : 2 ≤ m)
    {P : E → Prop} (h : ∀ x, ∀ᶠ y in 𝓝 (f l.ref x), P y) :
    ∃ K : Set E, IsCompact K ∧ (∀ y ∈ K, P y) ∧ (∀ x, f l.ref x ∈ K) ∧
      ∀ᶠ i in l.germ, ∀ x, f i x ∈ K := by
  obtain ⟨_, h₀⟩ := hf.lim
  have hK := isCompact_cube.image h₀.continuous
  have hsub : (f l.ref) '' cube ⊆ interior {y | P y} :=
    forall_mem_image.mpr fun x _ => mem_interior_iff_mem_nhds.mpr (h x)
  obtain ⟨δ, hd, hδ⟩ := hK.exists_cthickening_subset_open isOpen_interior hsub
  have hmem (x) : f l.ref x ∈ (f l.ref) '' cube := h₀.periodic.exists_mem_cube x
  exact ⟨_, hK.cthickening, fun _ hy => interior_subset (hδ hy),
    fun x => Metric.self_subset_cthickening _ (hmem x),
    (hf.near hm hd).mono fun i hi x =>
      Metric.mem_cthickening_of_dist_le _ _ _ _ (hmem x) (hi x).le⟩

lemma eventually (hf : l.HMap m f) (hm : 2 ≤ m)
    {P : E → Prop} (h : ∀ x, ∀ᶠ y in 𝓝 (f l.ref x), P y) :
    ∀ᶠ i in l.germ, ∀ x, P (f i x) :=
  let ⟨_, _, hp, _, hf'⟩ := hf.compact_eventually hm h
  hf'.mono fun _ hi x => hp _ (hi x)

/-- Smooth pointwise profiles preserve Lipschitz estimates. Only smoothness
at values of the limiting map is required; the compact range and
uniform convergence take care of localizing the estimates. -/
lemma comp [FiniteDimensional ℝ F] (hf : l.HMap m f) (hm : 4 ≤ m)
    (Φ : E → F) (hΦ : ∀ x, ContDiffAt ℝ ∞ Φ (f l.ref x)) :
    l.HMap m (fun i x => Φ (f i x)) := by
  have hlt : (m : ℕ∞ω) + 1 < ∞ := by
    rw [← Nat.cast_add_one, ← WithTop.coe_natCast]
    exact WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top _)
  obtain ⟨K, hc, hΦ', h₀, hf'⟩ := hf.compact_eventually (by omega)
    (fun x => ((hΦ x).of_le hlt.le).eventually hlt.ne)
  obtain ⟨r, hr, hb⟩ := hf.bound
  constructor
  · obtain ⟨_, _, h⟩ := comp_compact_estimate hm hc
      (fun y hy => (hΦ' y hy).of_le le_self_add) r
    exact ⟨_, h hr h₀⟩
  · obtain ⟨C, _hC, h⟩ := comp_lip_estimate hm hc hΦ' r
    apply hf.lip.scale C (hb.and hf')
    intro i j hi hj _ _ hd le
    exact (h hi.1 hj.1 hi.2 hj.2 hd).mono le

lemma grad (hf : l.HMap m f) (hm : 3 ≤ m) (hn : n + 1 ≤ m) :
    l.HMap n (fun i x j => pd j (f i) x) := by
  obtain ⟨r, hr, h⟩ := hf.bound
  have diff {g : V 3 → E} (hg : HBall m g r) : Differentiable ℝ g :=
    (hg.contDiff_one hm).differentiable one_ne_zero
  refine ⟨⟨_, HBall.pi (fun j => hr.pd hm hn j)⟩, ?_⟩
  apply hf.lip.scale 1 h
  intro i k hi hk _ _ hd le
  apply HBall.pi
  intro j
  have hgrad : pd j (f i - f k) = fun x => pd j (f i) x - pd j (f k) x := by
    funext x
    rw [pd, fderiv_sub (diff hi x) (diff hk x)]
    rfl
  have hg := hd.pd hm hn j
  rw [hgrad] at hg
  exact hg.mono (by simpa using le)

lemma add (hf : l.HMap m f) (hg : l.HMap m g) (hm : 4 ≤ m) :
    l.HMap m (fun i => f i + g i) :=
  (hf.prodMk hg).comp hm (fun x => x.1 + x.2) (by intro; fun_prop)

lemma sub (hf : l.HMap m f) (hg : l.HMap m g) (hm : 4 ≤ m) :
    l.HMap m (fun i => f i - g i) :=
  (hf.prodMk hg).comp hm (fun x => x.1 - x.2) (by intro; fun_prop)

lemma smul (hf : l.HMap m f) {χ : V 3 → ℝ} (hχ : HBall m χ r) (hm : 4 ≤ m) :
    l.HMap m (fun i x => χ x • f i x) :=
  ((const ⟨_, hχ⟩).prodMk hf).comp hm (fun x => x.1 • x.2) (by intro; fun_prop)

end HMap
end

/-! ## Incoming data and defect -/

variable (l)

lemma settingsMap : l.HMap (l.n + 1) (fun _ => l.S) :=
  (HMap.const l.settings).lower (by omega)

lemma g : l.HMap (l.n + 2) (fun i => i.y.1) :=
  ⟨l.reg.imp (fun _ h => h.1), l.lip_id.mono fun _ _ _ _ h => h.data.1⟩

lemma v : l.HMap (l.n + 1) (fun i => i.y.2) :=
  ⟨l.reg.imp (fun _ h => h.2), l.lip_id.mono fun _ _ _ _ h => h.data.2⟩

lemma eventual : ∀ᶠ i in l.germ, Sound i.y :=
  let h := l.g.eventually (by omega) (fun x => (l.sound.2 x).eventually_symm)
  ((l.often zero_lt_one).and h).mono fun _ hi =>
    ⟨hi.1.sym, fun x => hi.2 x (hi.1.sym x).1⟩

lemma gaugeJetSmooth {s} {g : Mat 4 4} {p : Fin 3 → Mat 4 4} {v : Mat 4 4}
    (hg : Sliced g) :
    ContDiffAt ℝ ∞ (fun z => gauge z.1 z.2.1 (Fin.cons z.2.2.2 z.2.2.1)) (s, g, p, v) := by
  refine gauge_cd contDiffAt_fst contDiffAt_snd.fst (contDiffAt_pi.mpr ?_) hg.det_ne
  refine Fin.cases ?_ (fun _ => ?_) <;> simp only [Fin.cons_zero, Fin.cons_succ] <;> fun_prop

lemma gaugeMap : l.HMap (l.n + 1) (fun i => dataC l.S i.y.1 i.y.2) := by
  have := l.order
  have hd := l.g.grad (by omega) le_rfl
  have jet := (l.g.lower (by omega)).prodMk (hd.prodMk l.v)
  exact (l.settingsMap.prodMk jet).comp (by omega)
    (fun z => gauge z.1 z.2.1 (Fin.cons z.2.2.2 z.2.2.1))
    (fun x => gaugeJetSmooth (l.sound.2 x))

variable [CauchyAPI]

lemma inducedMap :
    l.HMap (l.n + 2) (fun i => fst (induced i.y)) ∧
    l.HMap (l.n + 1) (fun i => snd (induced i.y)) := by
  have := l.order
  refine ⟨l.g.comp (by omega) sliceMetric (fun _ => ?_), ?_⟩
  · exact contDiffAt_id.sliceMetric
  · have hd := l.g.grad (by omega) le_rfl
    exact ((l.g.lower (by omega)).prodMk (hd.prodMk l.v)).comp (by omega)
      (fun z => kJet z.1 z.2.1 z.2.2)
      (fun x => CauchyAPI.contDiffAt_kJet (l.sound.2 x))

lemma inducedLip :
    l.Lip (fun i j => PairBall (l.n + 1) (induced i.y - induced j.y)) :=
  l.inducedMap.1.lip.and l.inducedMap.2.lip

lemma inducedBound :
    ∃ r, ∀ᶠ i in l.germ, PairBall (l.n + 1) (induced i.y) r :=
  let ⟨p, _, h⟩ := l.inducedMap.1.bound
  let ⟨q, _, k⟩ := l.inducedMap.2.bound
  ⟨max p q, (h.and k).mono fun _ hi =>
    ⟨hi.1.mono (le_max_left ..), hi.2.mono (le_max_right ..)⟩⟩

lemma residual [Residual.API] : l.HMap l.n (fun i => Res i.Λ (induced i.y)) := by
  have := l.order
  obtain ⟨p, hb⟩ := l.inducedBound
  refine ⟨Residual.API.regular _ l.order l.sound.valid (l.center hb), ?_⟩
  obtain ⟨_, hδ, h⟩ := Residual.API.estimate l.Λ _ l.sound.valid
    ⟨_, (l.center hb).lower (by omega)⟩
  obtain ⟨C, hC⟩ := h _ l.order
  apply (l.lip_id.and l.inducedLip).scale (C p)
    ((l.often hδ).and (l.eventual.and ((l.inducedLip.small hδ).and hb)))
  rintro i j ⟨ni, si, di, bi⟩ ⟨nj, sj, dj, bj⟩ _ _ ⟨n, d⟩ le
  exact (hC.lip ni.lam nj.lam si.valid.1 sj.valid.1
    (di.lower (by omega)) (dj.lower (by omega)) bi bj n.lam d).mono le

/-! ## Correcting wave data near the reference -/

structure Out (z : Args → Data) : Prop where
  fix : z l.ref = l.y
  lip : l.Lip (fun i j => DataBall l.m (z i - z j))
  sound : ∀ᶠ i in l.germ, Sound (z i)

lemma rebuild_out
    {v : Args → Pair} (hv₀ : v l.ref = induced l.y)
    (hv : l.Lip (fun i j => PairBall (l.n + 1) (v i - v j)))
    (hs : ∀ᶠ i in l.germ, Valid (v i))
    {c : Args → V 3 → V 4} (hc : l.HMap (l.n + 1) c)
    (hc₀ : c l.ref = dataC l.S l.y.1 l.y.2) :
    l.Out (fun i => rebuild l.S i.y (v i) (c i)) := by
  let z i := rebuild l.S i.y (v i) (c i)
  have eq : z l.ref = l.y := by
    have h := fun (x : V 3) => rebuild_local l.sound
      (EventuallyEq.of_eq hv₀) (congrFun hc₀ x)
    exact Prod.ext (funext fun x => (h x).1) (funext fun x => (h x).2)
  have slice : ∀ x, Sliced ((z l.ref).1 x) := by rw [eq]; exact l.sound.2
  have := l.order
  have h₁ : l.HMap (l.n + 2) (fun i => fst (v i)) :=
    ⟨by rw [hv₀]; exact l.inducedMap.1.lim, hv.mono fun _ _ _ _ h => h.1⟩
  have h₂ : l.HMap (l.n + 1) (fun i => snd (v i)) :=
    ⟨by rw [hv₀]; exact l.inducedMap.2.lim, hv.mono fun _ _ _ _ h => h.2⟩
  have hg : l.HMap (l.n + 2) (fun i => (z i).1) := by
    have r := l.g.comp (by omega) (fun g => g 0) (fun _ => by fun_prop)
    exact (r.prodMk h₁).comp (by omega) (Function.uncurry assemble)
      (fun _ => CauchyAPI.contDiff_assemble.contDiffAt)
  have hw : l.HMap (l.n + 1) (fun i => (z i).2) := by
    have grad := hg.grad (by omega) le_rfl
    have inp := (hg.lower (by omega)).prodMk (grad.prodMk (h₂.prodMk hc))
    exact (l.settingsMap.prodMk inp).comp (by omega)
      (fun a => velocityJet a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2)
      (fun x => CauchyAPI.contDiffAt_velocityJet (slice x))
  refine ⟨eq, hg.lip.and hw.lip, ?_⟩
  filter_upwards [hs, hg.eventually (by omega) (fun x => (slice x).eventually_symm)]
    with i hs ht
  have symm : DataSymm (z i) := rebuild_symm hs
  exact ⟨symm, fun x => ht x (symm x).1⟩

/-- Use the directed solver on a requested defect increment which is
zero at reference and locally Lipschitz in the patch parameters. We
include `univ` in the support family in order to have estimates even
for parameters for which we don't have interesting support bounds. -/
lemma correct
    {𝒟 : Set (Set (V 3))} {E : Set (V 3) → Set (V 3)}
    (hu : univ ∈ 𝒟) (solver : HasSolver l.Λ (induced l.y) 𝒟 E)
    (f : Args → Defect) (hf₀ : f l.ref = 0)
    (hf : l.HMap l.n (fun i x => (f i x).1))
    (hc : l.HMap (l.n + 1) (fun i x => (f i x).2)) :
    ∃ z, l.Out z ∧ ∀ᶠ i in l.germ, IsPeriodic (f i) ∧
      ∀ D ∈ 𝒟, Function.support (f i) ⊆ D →
      EqOn (defect i.Λ l.S (z i)) (defect i.Λ l.S i.y + f i) (E D) ∧
      (∀ x ∈ interior Dᶜ, (z i).1 x = i.y.1 x ∧ (z i).2 x = i.y.2 x) := by
  obtain ⟨δ, hδ, solve, sol⟩ := solver
  have := l.order
  let g (i : Args) : Source := fun x => (f i x).1
  let c (i : Args) := dataC l.S i.y.1 i.y.2 + fun x => (f i x).2
  let v (i : Args) := solve i.Λ (induced i.y) (g i)
  have hg₀ : g l.ref = 0 := by unfold g; rw [hf₀]; rfl
  obtain ⟨p₀, hb⟩ := l.inducedBound
  let p := max p₀ δ
  have hin : ∀ᶠ i in l.germ, |i.Λ - l.Λ| ≤ δ ∧
      Input (induced l.y) univ δ (induced i.y) (g i) ∧
      PairBall (l.n + 1) (induced i.y) p ∧ HBall l.n (g i) p := by
    filter_upwards [l.often hδ, l.eventual, l.inducedLip.small hδ, hb, hf.lip.small hδ]
      with i hi sy hsmall hb hd
    change HBall _ (g i - g l.ref) _ at hd
    rw [hg₀, sub_zero] at hd
    exact ⟨hi.lam, ⟨sy.valid, hsmall.lower (by omega), hd.lower (by omega), subset_univ _⟩,
      hb.mono (le_max_left ..), hd.mono (le_max_right ..)⟩
  obtain ⟨C, est⟩ := sol.estimate _ l.order
  have hv₀ : v l.ref = induced l.y := by
    obtain ⟨hl, hi, hb, hg⟩ := l.center hin
    have h := est.bound hu hl hi hb hg (by rw [hg₀]; exact HBall.zero)
    rw [mul_zero] at h
    exact sub_eq_zero.mp (show v l.ref - induced l.y = 0 from
      funext fun x => Prod.ext (congrFun h.1.eq_zero x) (congrFun h.2.eq_zero x))
  have hv : l.Lip (fun i j => PairBall (l.n + 1) (v i - v j)) := by
    apply (l.lip_id.and (l.inducedLip.and hf.lip)).scale (C p) hin
    rintro i j ⟨li, hi, bi, gi⟩ ⟨lj, hj, bj, gj⟩ _ _ ⟨n, d, dg⟩ le
    exact (est.lip hu lj li hj hi bj gj bi gi n.lam d dg).mono le
  let z (i : Args) := rebuild l.S i.y (v i) (c i)
  have out : l.Out z := by
    refine l.rebuild_out hv₀ hv (hin.mono fun _ hi => sol.valid hu hi.1 hi.2.1)
      (l.gaugeMap.add hc (by omega)) ?_
    unfold c
    rw [hf₀]
    exact add_zero _
  refine ⟨z, out, ?_⟩
  obtain ⟨_, _, bc⟩ := hc.bound
  filter_upwards [hin, bc, l.eventual, out.sound] with i hi bc sy sz
  obtain ⟨hl, hi, _, hg⟩ := hi
  refine ⟨hg.periodic.prodMk bc.periodic, fun D hD hs => ?_⟩
  have hD' : Input (induced l.y) D δ (induced i.y) (g i) :=
    { hi with support := fun x hx => hs (fun h0 => hx (congrArg Prod.fst h0)) }
  constructor
  · intro x hx
    exact (defect_rebuild sz.2 x).trans (Prod.ext (sol.res hD hl hD' hx) rfl)
  · intro x hx
    apply rebuild_local sy
    · filter_upwards [mem_interior_iff_mem_nhds.mp hx] with u hu
      apply sub_eq_zero.mp
      exact not_not.mp (fun h => hu (sol.support hD hl hD' h))
    · have hz : f i x = 0 := not_not.mp (fun h => interior_subset hx (hs h))
      change _ + (f i x).2 = _
      rw [hz]
      exact add_zero _

end Chart

def pack (Λ : ℝ) (y : Data) : Args := ⟨Λ, y, 0⟩

lemma Chart.near {Λ Λ' a : ℝ} {y y' : Data} (l : Chart)
    (hΛ : |Λ - Λ'| ≤ a) (hy : DataBall l.m (y - y') a) (hs : DataSymm y) :
    l.Near (pack Λ y) (pack Λ' y') a := by
  have ha := (abs_nonneg _).trans hΛ
  refine ⟨hΛ, hy, ?_, hs⟩
  change DBall _ (0 - 0) _
  rw [sub_self]
  exact ⟨HBall.zero.mono ha, HBall.zero.mono ha⟩

/-! ## Closedness of validity -/

lemma Chart.lim [CauchyAPI] [Residual.API] (h : Chart) (x) :
    Tendsto (fun i => defect i.Λ h.S i.y x) h.germ (𝓝 (defect h.Λ h.S h.y x)) := by
  have := h.order
  exact (h.residual.eval (by omega) x).prodMk_nhds (h.gaugeMap.eval (by omega) x)

-- Inline composition for defeq performance.

lemma tendstoVia {α β γ : Type} {f : α → β} {g : β → γ}
    {a : Filter α} {b : Filter β} {c : Filter γ}
    (hf : Tendsto f a b) (hg : Tendsto g b c) :
    Tendsto (fun i => g (f i)) a c :=
  hg.comp hf

lemma stableValid [CauchyAPI] [Residual.API] {Λ : ℝ} {m : ℕ}
    {ι : Type} {l : Filter ι} [NeBot l] {X : ι → Data} {y : Data}
    {S : V 3 → Settings} {R K d : ℝ} {b : V 3 → ℝ}
    (hm : 10 ≤ m) (hS : HBall m S R) (hc : Tendsto X l (𝓝 y))
    (hb : ∀ᶠ i in l, DataBall m (X i) K ∧ DataSymm (X i) ∧
      DataTemporal (X i) ∧ DataValid Λ S b d (X i))
    (hs : DataSymm y) (ht : DataTemporal y) : DataValid Λ S b d y := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 3 := ⟨m - 3, by omega⟩
  have hy : Sound y := ⟨hs, ht⟩
  have sound := hb.mono fun i hi => show Sound (X i) from ⟨hi.2.1, hi.2.2.1⟩
  have hg := hb.mono fun _ hi => hi.1.1
  have hv := hb.mono fun _ hi => hi.1.2
  let h : Chart := ⟨n, Λ, y, S, by omega, ⟨_, hS.lower (by omega)⟩, ⟨K,
    (HBall.of_tendsto (by omega) hg hc.fst_nhds).lower (by omega),
    (HBall.of_tendsto (by omega) hv hc.snd_nhds).lower (by omega)⟩, hy⟩
  have lim : Tendsto (fun i => pack Λ (X i)) l h.germ := by
    rintro s ⟨a, ha, h'⟩
    change ∀ᶠ i in l, pack Λ (X i) ∈ s
    filter_upwards [HBall.tendsto_lower (by omega) hg hc.fst_nhds
        (k := n + 2) (by omega) a ha,
      HBall.tendsto_lower (by omega) hv hc.snd_nhds
        (k := n + 1) (by omega) a ha, sound] with i hg hv hs
    exact h' _ (h.near (Λ' := Λ) (by simpa using ha.le) ⟨hg, hv⟩ hs.1)
  intro x hx hr
  have hd : Tendsto (fun i => defect Λ S (X i) x) l (𝓝 (defect Λ S y x)) :=
    have tt := tendstoVia lim (h.lim x); tt
  apply (defect_zero hy).mp
  apply tendsto_nhds_unique_of_eventuallyEq hd (tendsto_const_nhds (x := 0))
  exact (hb.and sound).mono fun _ hi => (defect_zero hi.2).mpr (hi.1.2.2.2 x hx hr)

end

section
open World PDE PDE.Ein Constraint
open scoped Matrix.Norms.Elementwise

/-! ## Cone geometry and mask -/

variable {lo : ℝ} {L : ℝ≥0} {b : V 3 → ℝ} {w : ℝ}

/-- The fixed mask ignoring constraint/gauge violation in the
inner ball, and exactly one where new validity is needed. -/
structure IsMask (lo : ℝ) (χ : V 3 → ℝ) : Prop where
  periodic : IsPeriodic χ
  smooth : ContDiff ℝ ∞ χ
  zero {x} : rad x ≤ rim → χ x = 0
  one {x} : lo ≤ rad x → rad x ≤ 1 / 4 → χ x = 1

lemma mask_exists (hlo : rim < lo) : ∃ χ, IsMask lo χ := by
  let s := {x : V 3 | rad x ≤ 1 / 4} ∩ {x | lo ≤ rad x}
  let t := {x : V 3 | rad x ≤ rim}
  have hs : IsCompact s := (isCompact_rad_le _).inter_right
    (isClosed_le continuous_const continuous_rad)
  have hd : Disjoint (copies s) (copies t) := by
    refine disjoint_left.mpr ?_
    rintro x ⟨n, hn, hn'⟩ ⟨m, hm⟩
    change rad _ ≤ _ at hn hm
    change lo ≤ rad _ at hn'
    have h : x + latt n = x + latt m :=
      unique_copy (((norm_le_rad _).trans hn).trans_lt (by norm_num))
        (((norm_le_rad _).trans hm).trans_lt (by norm_num [rim]))
    rw [h] at hn'
    exact hlo.not_ge (hn'.trans hm)
  obtain ⟨χ, hp, hc, -, h1, h0⟩ := exists_contDiff_cutoff _ _
    (isPeriodicSet_copies s) (isClosed_copies hs)
    (isPeriodicSet_copies t) (isClosed_copies (isCompact_rad_le _)) hd
  exact ⟨χ, hp, hc,
    fun hx => subset_of_mem_nhdsSet h0 (subset_copies _ hx),
    fun hl hu => subset_of_mem_nhdsSet h1 (subset_copies _ ⟨hu, hl⟩)⟩

/-! ## Resetting the validity width -/

variable {m : ℕ} {S : V 3 → Settings} {y : Data} {χ : V 3 → ℝ}
variable {Λ : ℝ}

lemma masked_zero [CauchyAPI] (hχ : IsMask lo χ) (hy : Sound y) (hv : DataValid Λ S b w y) :
    EqOn (masked Λ χ S y) 0 (zone b w) := by
  intro x hx
  change χ x • defect Λ S y x = 0
  rcases le_or_gt (rad x) rim with hr | hr
  · rw [hχ.zero hr, zero_smul]
  · rw [(defect_zero hy).mpr (hv x hx hr), smul_zero]

lemma coneFamily_univ : ConeFamily (insert univ (family lo L)) where
  closed := by
    rintro D (rfl | h)
    · exact isClosed_univ
    · exact coneFamily.closed h
  periodic := by
    rintro D (rfl | h)
    · exact fun _ _ => Iff.rfl
    · exact coneFamily.periodic h
  cone x := by
    obtain ⟨r, hr, v, h⟩ := (coneFamily (lo := lo) (L := L)).cone x
    refine ⟨r, hr, v, ?_⟩
    rintro D (rfl | hD)
    · exact fun _ _ _ _ _ => subset_univ _
    · exact h _ hD

namespace Chart

variable [CauchyAPI] [Constraint.API] [Residual.API]

/-- Sufficient condition to reset at any front in the family:
approximate the fixed masked reference defect by a defect `A`
vanishing through the desired new width. The tolerance is fixed
independently of the width and front. -/
lemma via_defect (l : Chart) (hχ : IsMask lo χ) (L : ℝ≥0) :
    let M := masked l.Λ χ l.S l.y
    (∃ r, DBall l.m M r) ∧
    ∃ a > 0, ∃ z, l.Out z ∧ ∀ᶠ i in l.germ,
      ∀ {b d w}, Front lo L b → d ∈ Icc (0 : ℝ) (1 / 16) → d < a →
        EqOn (i.B + M) 0 (zone b d) →
        w ∈ Icc 0 d → DataValid i.Λ l.S b w i.y →
        DataValid i.Λ l.S b d (z i) ∧ Match b w (z i) i.y := by
  intro M
  have := l.order
  obtain ⟨_, h⟩ : ∃ r, HBall (l.n + 1) χ r := hχ.periodic.exists_hBall (hχ.smooth.of_le (by
    rw [← WithTop.coe_natCast]
    exact WithTop.coe_le_coe.mpr le_top))
  have r := l.residual.smul (h.lower (by omega)) (by omega)
  have c := l.gaugeMap.smul h (by omega)
  constructor
  · obtain ⟨p, hp⟩ := r.lim
    obtain ⟨q, hq⟩ := c.lim
    exact ⟨max p q, hp.mono (le_max_left ..), hq.mono (le_max_right ..)⟩
  obtain ⟨_, hb⟩ := l.inducedBound
  obtain ⟨a, ha, sol⟩ := Constraint.API.directed l.Λ _ _ l.sound.valid
    ⟨_, (l.center hb).lower (by omega)⟩ (coneFamily_univ (lo := lo) (L := L))
  have b₁ : l.HMap l.n (fun i x => (i.B x).1) :=
    ⟨⟨_, HBall.zero⟩, l.lip_id.mono fun _ _ _ _ h => h.dev.1⟩
  have b₂ : l.HMap (l.n + 1) (fun i x => (i.B x).2) :=
    ⟨⟨_, HBall.zero⟩, l.lip_id.mono fun _ _ _ _ h => h.dev.2⟩
  let f (i : Args) := i.B + M - masked i.Λ χ l.S i.y
  obtain ⟨z, out, hz⟩ := l.correct (mem_insert _ _) sol f
    (show 0 + M - M = 0 by rw [zero_add, sub_self])
    ((b₁.add (.const r.lim) (by omega)).sub r (by omega))
    ((b₂.add (.const c.lim) (by omega)).sub c (by omega))
  refine ⟨a, ha, z, out, ?_⟩
  filter_upwards [hz, l.eventual, out.sound] with i hz sound sz
  intro b d w hb hd hda hAz hw hv
  let A := i.B + M
  have supp : Function.support (f i) ⊆ exterior b w := by
    apply support_exterior hz.1
    intro x hx
    exact sub_eq_zero.mpr ((hAz (lt_of_lt_of_le hx hw.2)).trans
      (masked_zero hχ sound hv hx).symm)
  obtain ⟨eqn, same⟩ := hz.2 _ (.inr (exterior_mem hb ⟨hw.1, hw.2.trans hd.2⟩)) supp
  constructor
  · intro x hx hr
    apply (defect_zero sz).mp
    rw [eqn (zone_front hb hw.1 hd hda hx)]
    change defect i.Λ l.S i.y x + (A x - χ x • defect i.Λ l.S i.y x) = 0
    have hxA : A x = 0 := hAz hx
    rw [hxA]
    by_cases hwx : x ∈ zone b w
    · rw [(defect_zero sound).mpr (hv x hwx hr), smul_zero, sub_zero, add_zero]
    · -- On the new part of the zone the mask is exactly 1.
      rw [hχ.one (rad_outside hb hw.1 hwx) (rad_inside hb hd.2 hx), one_smul,
        zero_sub, add_neg_cancel]
  · have hsub : zone b w ⊆ interior (exterior b w)ᶜ :=
      interior_maximal (fun _ hx => notMem_exterior hx) (hb.zone_isOpen hw.1)
    exact fun x hx => same x (hsub hx)

end Chart

lemma choose_width {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∃ d ∈ Ioc (0 : ℝ) (1 / 16), d < a ∧ d < r :=
  ⟨min (1 / 16) (min (a / 2) (r / 2)), ⟨by positivity, min_le_left ..⟩,
    lt_of_le_of_lt (min_le_right ..) (lt_of_le_of_lt (min_le_left ..) (half_lt_self ha)),
    lt_of_le_of_lt (min_le_right ..) (lt_of_le_of_lt (min_le_right ..) (half_lt_self hr))⟩

/-- Approximate an exterior-supported defect in both norms by one
supported strictly further post. -/
lemma advance_defect [Advance.API] (hm : 10 ≤ m) (hb : Front lo L b) {a δ r : ℝ}
    {f : Defect} (hf : DBall m f r) (hz : EqOn f 0 (zone b 0))
    (ha : 0 < a) (hδ : 0 < δ) :
    ∃ d ∈ Ioc (0 : ℝ) (1 / 16), d < a ∧
      ∃ A, DBall m (A - f) δ ∧ EqOn A 0 (zone b d) := by
  have hD := exterior_mem hb (show 0 ∈ Icc (0 : ℝ) (1 / 16) from ⟨le_rfl, by norm_num⟩)
  obtain ⟨u, hu, g₁, hb₁, hz₁⟩ := Advance.API.advance coneFamily hD
    (by omega) hf.1 (support_exterior hf.1.periodic (fun _ hx => congrArg Prod.fst (hz hx))) hδ
  obtain ⟨v, hv, g₂, hb₂, hz₂⟩ := Advance.API.advance coneFamily hD
    (by omega) hf.2 (support_exterior hf.2.periodic (fun _ hx => congrArg Prod.snd (hz hx))) hδ
  obtain ⟨d, hd, hda, hd'⟩ := choose_width ha (lt_min hu hv)
  refine ⟨d, hd, hda, (fun x => (g₁ x, g₂ x)), ⟨hb₁, hb₂⟩, fun x hx => Prod.ext ?_ ?_⟩
  · exact hz₁ (zone_front hb le_rfl ⟨hd.1.le, hd.2⟩ (lt_min_iff.mp hd').1 hx)
  · exact hz₂ (zone_front hb le_rfl ⟨hd.1.le, hd.2⟩ (lt_min_iff.mp hd').2 hx)

public theorem makeResetAPI [CauchyAPI] [Constraint.API] [Residual.API] [Advance.API] :
    ResetAPI where
  regular {Λ m S _ _ y lo L b} hm hS hy hs ht hb hv {ε} he := by
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
    let l : Chart := ⟨n, Λ, y, S, by omega, ⟨_, hS⟩, ⟨_, hy⟩, hs, ht⟩
    obtain ⟨χ, hχ⟩ := mask_exists hb.rim_lt
    obtain ⟨⟨_, reg⟩, a, ha, z, out, hz⟩ := l.via_defect hχ L
    obtain ⟨δ, hδ, hz⟩ := (out.lip.small he).and (out.sound.and hz)
    obtain ⟨d, hd, hda, A, hA, hAz⟩ :=
      advance_defect hm hb reg (masked_zero hχ l.sound hv) ha hδ
    refine ⟨d, hd.1, δ, hδ, ?_⟩
    intro w y' hw hy' hs' _ hv'
    let M := masked Λ χ S y
    let i : Args := ⟨Λ, y', A - M⟩
    have near : l.Near i l.ref δ :=
      ⟨show |Λ - Λ| ≤ _ by simpa using hδ.le, hy',
        show DBall _ (_ - 0) _ by rw [sub_zero]; exact hA, hs'⟩
    obtain ⟨ball, sound, hz⟩ := hz i near
    rw [out.fix] at ball
    refine ⟨z i, ball, sound.1, sound.2, hz hb ⟨hd.1.le, hd.2⟩ hda ?_ hw hv'⟩
    change EqOn (A - M + M) _ _
    rwa [sub_add_cancel]
  uniform Λ {m S _ _ y} hm hS hy hs ht lo L {D} hD := by
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
    let l : Chart := ⟨n, Λ, y, S, by omega, ⟨_, hS⟩, ⟨_, hy⟩, hs, ht⟩
    obtain ⟨lo', hlo, hb'⟩ : ∃ lo' > rim, ∀ b, Front lo L b → Front lo' L b := by
      by_cases h : rim < lo
      · exact ⟨lo, h, fun _ hb => hb⟩
      · obtain ⟨lo', hlo⟩ := exists_gt rim
        exact ⟨lo', hlo, fun _ hb => (h hb.rim_lt).elim⟩
    obtain ⟨χ, hχ⟩ := mask_exists hlo
    obtain ⟨-, a, ha, z, out, hz⟩ := l.via_defect hχ L
    obtain ⟨d, hd, hda, hdD⟩ := choose_width ha hD
    obtain ⟨K, hK, r, hr, lip⟩ := out.lip
    obtain ⟨δ, hδ, hz⟩ := (l.often hr).and (out.sound.and hz)
    refine ⟨d, hd.1, δ, hδ, (fun Λ' y' => z (pack Λ' y')), ⟨out.fix, ?_, K, hK, ?_⟩, ?_⟩
    · exact fun h₁ h₂ h₃ => (hz _ (l.near h₁ h₂ h₃)).2.1
    · intro _ _ _ _ h₁ h₂ h₃ h₁' h₂' h₃' _ hΛ hy
      exact lip (hz _ (l.near h₁ h₂ h₃)).1 (hz _ (l.near h₁' h₂' h₃')).1
        (l.near hΛ hy h₃) le_rfl
    · intro b hb hv w Λ' y' hw h₁ h₂ h₃ hv'
      refine (hz _ (l.near h₁ h₂ h₃)).2.2 (hb' _ hb) ⟨hd.1.le, hd.2⟩ hda ?_ hw hv'
      change EqOn (0 + _) _ _
      rw [zero_add]
      exact masked_zero hχ l.sound (hv.mono hdD.le)
  stableValid := stableValid

end

public section

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Repair.Reset.makeResetAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Repair.Reset
