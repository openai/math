module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.APISlab
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanInitialAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps

/-!
# Patterns in the reference cap

Our seed construction (cf. ADS seed, probe and tube) first makes a
particular *pattern* over ℝ, a fixed smooth solution with special
properties. Later this pattern is used in perturbations. The
(nonstandard) small parameters of the exterior or the probe have
not entered at this point.

* `Pattern`, with fields including a rectangle metric (port coordinates)
  and its completion to a solution on the compact slab.
* Some of the conditions on the pattern, e.g. parity: at this stage
  we have full antipodal symmetry (`turn`).
* `TrueAt` etc.: conventions for fields and families.

When saying e.g. exact *through* the slab we mean in a neighborhood,
though the width doesn't have to be specified. In families, the
neighborhood will typically be uniform in the parameter.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Matrix CEFE
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-! ## Smooth fields through sets

Useful neighborhood API:

* `eventually_nhdsSet_iff_forall`, `eventually_nhdsSet_iff_exists`.
* `Filter.Eventually.self_of_nhdsSet`, `.eventually_nhdsSet`, `.union`.

We use families varying continuously in a parameter, in smooth
topology. `Runs` asserts this through a set.
-/

section Through
open SmoothBranching.Extensions

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {P : Type} [TopologicalSpace P]

def Runs (f : P → E → F) (s : Set E) : Prop :=
  ∀ᶠ x in 𝓝ˢ s, ∀ p, TendsCAt ∞ (𝓝 p) f (f p) x

variable {s : Set E} {f : P → E → F} {x : E}

lemma Runs.here (hf : Runs f s) (hx : x ∈ s) (p : P) :
    TendsCAt ∞ (𝓝 p) f (f p) x :=
  Eventually.self_of_nhdsSet hf _ hx p

lemma Runs.mono {t : Set E} (hf : Runs f s) (ht : t ⊆ s) : Runs f t :=
  Eventually.filter_mono (nhdsSet_mono ht) hf

lemma Runs.congr {g : P → E → F} (hf : Runs f s)
    (he : ∀ᶠ x in 𝓝ˢ s, ∀ p, f p x = g p x) : Runs g s := by
  filter_upwards [hf, he.eventually_nhdsSet] with x hr he
  intro p
  exact (hr p).congr ((tendsto_snd.eventually he).mono fun _ h => h _)
    (he.mono fun _ h => h p)

lemma Runs.reindex {Q : Type} [TopologicalSpace Q] {a : Q → P}
    (hf : Runs f s) (ha : Continuous a) : Runs (fun q => f (a q)) s :=
  Eventually.mono hf fun _ h q => (h (a q)).reindex ha.continuousAt

lemma runs_const {g : E → F} (h : ∀ᶠ x in 𝓝ˢ s, ContDiffAt ℝ ∞ g x) :
    Runs (fun _ : P => g) s :=
  h.mono fun _ hx _ => hx.tendsCAt

lemma runs_param {c : P → F} (hc : Continuous c) :
    Runs (fun p (_ : E) => c p) s :=
  Eventually.of_forall fun _ _ => tendsCAt_const hc.continuousAt

lemma Runs.add {g : P → E → F} (hf : Runs f s) (hg : Runs g s) :
    Runs (fun p x => f p x + g p x) s := by
  filter_upwards [hf, hg] with _ hu hv
  exact fun p => (hu p).add (hv p)

lemma Runs.sub {g : P → E → F} (hf : Runs f s) (hg : Runs g s) :
    Runs (fun p x => f p x - g p x) s := by
  filter_upwards [hf, hg] with _ hu hv
  exact fun p => (hu p).sub (hv p)

lemma Runs.prodMk {g : P → E → G} (hf : Runs f s) (hg : Runs g s) :
    Runs (fun p x => (f p x, g p x)) s := by
  filter_upwards [hf, hg] with _ hu hv
  exact fun p => (hu p).prodMk (hv p)

lemma Runs.smul {a : P → E → ℝ} (ha : Runs a s) (hf : Runs f s) :
    Runs (fun p x => a p x • f p x) s := by
  filter_upwards [ha, hf] with _ hu hv
  exact fun p => (hu p).smul (hv p)

lemma Runs.post {g : F → G} (hf : Runs f s) (hg : ContDiff ℝ ∞ g) :
    Runs (fun p x => g (f p x)) s :=
  Eventually.mono hf fun _ hx p => (hx p).andThen hg.contDiffAt.tendsCAt

lemma Runs.fderiv (hf : Runs f s) :
    Runs (fun p => fderiv ℝ (f p)) s :=
  Eventually.mono hf fun _ hx p => (hx p).fderiv_right (by simp)

/-- Through a set, uniformly in a compact parameter, from joint neighborhoods. -/
lemma through_family {X : Type} [TopologicalSpace X]
    {s : Set X} {Q : X → P → Prop} [CompactSpace P]
    (h : ∀ x ∈ s, ∀ p, ∀ᶠ z in 𝓝 p ×ˢ 𝓝 x, Q z.2 z.1) :
    ∀ᶠ x in 𝓝ˢ s, ∀ p, Q x p := by
  refine eventually_nhdsSet_iff_forall.mpr fun x hx => ?_
  have hh : ∀ᶠ z in 𝓝ˢ ((univ : Set P) ×ˢ {x}), Q z.2 z.1 := by
    apply eventually_nhdsSet_iff_forall.mpr
    rintro ⟨p, y⟩ hy
    obtain rfl : y = x := hy.2
    rw [nhds_prod_eq]
    exact h _ hx p
  rw [isCompact_univ.nhdsSet_prod_eq isCompact_singleton, nhdsSet_univ,
      nhdsSet_singleton, eventually_prod_iff] at hh
  obtain ⟨_, ha, _, hb, hc⟩ := hh
  exact hb.mono fun _ h₁ p => hc (eventually_top.mp ha p) h₁

lemma Runs.andThen [CompactSpace P]
    {t : Set F} {g : P → F → G}
    (hf : Runs f s) (hg : Runs g t) (hm : ∀ p, MapsTo (f p) s t) :
    Runs (fun p x => g p (f p x)) s := by
  refine through_family fun x hx p => ?_
  filter_upwards [
    tendsto_snd.eventually (Eventually.filter_mono (nhds_le_nhdsSet hx) hf),
    (hf.here hx p).tendsto.eventually
      (Eventually.filter_mono (nhds_le_nhdsSet (hm p hx)) hg)] with z hu hv
  exact (hu z.1).andThen (hv z.1)

end Through

/-! ## CEFE fields -/

/-- Smooth with good threading and slicing. -/
structure FineAt (u : V 4 → Raw) (x : V 4) : Prop where
  cd : ContDiffAt ℝ ∞ u x
  thread : Thread (u x).cof 0

/-- Also solves the true equations, cosmological constant `-3κ`. -/
structure TrueAt (κ : ℝ) (u : V 4 → Raw) (x : V 4) : Prop extends FineAt u x where
  exact : Exact u κ x 0

lemma FineAt.congr {u v : V 4 → Raw} {x : V 4} (hu : FineAt u x)
    (he : v =ᶠ[𝓝 x] u) : FineAt v x :=
  ⟨hu.cd.congr_of_eventuallyEq he, he.eq_of_nhds.symm ▸ hu.thread⟩

lemma TrueAt.congr {κ : ℝ} {u v : V 4 → Raw} {x : V 4} (hu : TrueAt κ u x)
    (he : v =ᶠ[𝓝 x] u) : TrueAt κ v x :=
  ⟨hu.toFineAt.congr he, hu.exact.congr he⟩

/-! ## Antipodal parity -/

/-- Antipodal involution, in slab coordinates (or any of the charts
`base`, `native`, `port`). -/
def turn (x : V 4) : V 4 := parityQ *ᵥ x

/-- Mirror a field, with frame parity gauge. -/
def twist (u : V 4 → Raw) (x : V 4) : Raw :=
  parityRaw (u (turn x))

lemma parityQ_sq : parityQ * parityQ = 1 := by
  simp [parityQ, eta_mul_eta]

lemma turn_turn (x : V 4) : turn (turn x) = x := by
  rw [turn, turn, mulVec_mulVec, parityQ_sq, one_mulVec]

lemma cd_turn : ContDiff ℝ ∞ turn :=
  parityQ.mulVecLin.toContinuousLinearMap.contDiff

lemma turn_tx (t : ℝ) (y : V 3) : turn (tx t y) = tx t (-y) :=
  parityQ_tx ..

lemma turn_eq (x : V 4) : turn x = tx (x 0) (-sp x) := by
  simpa only [tx_sp] using turn_tx (x 0) (sp x)

lemma turn_zero (x : V 4) : turn x 0 = x 0 := by rw [turn_eq]; simp
lemma sp_turn (x : V 4) : sp (turn x) = -sp x := by rw [turn_eq]; simp
lemma R_turn (x : V 4) : R (turn x) = R x := by rw [R, sp_turn, rad_neg]; rfl

lemma turn_mem_slab (x : V 4) : turn x ∈ slab ↔ x ∈ slab := by
  simp only [slab, mem_ofPred_eq, turn_zero, R_turn]

lemma v_turn (x : V 4) : Align.v (turn x) = Align.v x := by
  rw [Align.v, sp_turn, rad_neg]; rfl

lemma turn_mem_harbor (x : V 4) (u : ℝ) : turn x ∈ harbor u ↔ x ∈ harbor u := by
  simp only [harbor, mem_ofPred_eq, turn_zero, v_turn]

namespace Deck

variable (D : Deck) (x : V 4)

lemma T_turn : D.T (turn x) = D.T x := by
  rw [T, R_turn, turn_zero]; rfl

lemma phase_turn : D.phase (turn x) = D.phase x := by
  rw [phase, T_turn, R_turn]; rfl

lemma gate_turn (k : ℝ) : D.gate k (turn x) = D.gate k x := by
  rw [gate, phase_turn, R_turn]; rfl

lemma omg_turn : D.omg (turn x) = D.omg x := by
  rw [omg, T_turn, R_turn]; rfl

lemma factor_turn : D.factor (turn x) = D.factor x := by
  rw [factor, omg_turn]; rfl

lemma defining_turn : D.defining (turn x) = D.defining x := by
  rw [defining, factor_turn, omg_turn]; rfl

lemma base_turn : D.base (turn x) = turn (D.base x) := by
  rw [base, base, turn_tx, T_turn, sp_turn]

lemma native_turn : D.native (turn x) = turn (D.native x) := by
  rw [native, native, turn_tx, T_turn, omg_turn, sp_turn, smul_neg]

lemma port_turn : D.port (turn x) = turn (D.port x) := by
  rw [port, port, turn_tx]
  simp only [ret, p, depth, T_turn, R_turn, omg_turn, sp_turn, dir_neg, smul_neg]

end Deck

lemma timelike_turn {v : V 4} (h : timelike v) : timelike (turn v) := by
  rw [timelike, turn_zero, mdot_eq_bil, turn, ← bil_pull, parityQ_iso, ← mdot_eq_bil]
  exact h

private lemma row_parity (m : Mat 4 4) : (parityQ * m * parityQ) 0 = turn (m 0) := by
  have e : (parityQ * m) 0 = m 0 := by
    funext i; simp [Matrix.mul_apply, parityQ, eta_apply]
  have es : parityQ.IsSymm := (isSymm_eta _).neg
  funext i
  rw [Matrix.mul_apply, e, turn]
  simp only [mulVec, dotProduct]
  exact Finset.sum_congr rfl fun j _ => by rw [mul_comm, es.apply]

lemma thread_turn {m : Mat 4 4} (h : Thread m 0) :
    Thread (parityQ * m * parityQ) 0 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have hd : parityQ.det ≠ 0 := by
      intro hz
      simpa [det_mul, hz] using congrArg Matrix.det parityQ_sq
    rw [det_mul, det_mul]
    exact mul_ne_zero (mul_ne_zero hd h.det) hd
  · rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_right_inv parityQ_sq,
        ← mul_assoc, row_parity]
    exact timelike_turn h.dt
  · rw [← mulVec_mulVec, ← mulVec_mulVec]
    have e : parityQ *ᵥ join 1 0 = join 1 0 := by rw [join_eq_tx, parityQ_tx, neg_zero]
    rw [e]
    exact timelike_turn h.time

lemma omega_parity (a : Raw) : (parityRaw a).I.Ω = a.I.Ω := by
  rw [parityRaw_I, gaugeI_Ω _ parityGauge, parityH, Cartan.parabolic_factor, one_mul]

lemma temporal_parity (a : Raw) :
    (parityRaw a).A 0 = gaugeA parityH 0 (a.A 0) := by
  change gaugeA _ _ (pull₁ parityQ a.A 0) = _
  simp [pull₁, push, parityQ, eta_apply, sum4_eq]

section
variable [InitialAPI]

lemma twist_twist (u : V 4 → Raw) : twist (twist u) = u := by
  funext x; rw [twist, twist, turn_turn, parity_involutive]

lemma twist_metric (u : V 4 → Raw) (x : V 4) :
    (twist u x).metric = pull (u (turn x)).metric parityQ :=
  parityRaw_metric _

lemma cutSp_twist (u : V 4 → Raw) (t : ℝ) (y : V 3) :
    cutSp (twist u) t y = paritySp (cutSp u t (-y)) := by
  rw [cutSp, twist, turn_tx, spatial_parity]; rfl

lemma cd_parity : ContDiff ℝ ∞ parityRaw :=
  (IsLinearMap.mk' _ linear_parityRaw).toContinuousLinearMap.contDiff

lemma FineAt.twist {u : V 4 → Raw} {x : V 4} (hu : FineAt u (turn x)) :
    FineAt (twist u) x where
  cd := cd_parity.comp_contDiffAt x (hu.cd.comp x cd_turn.contDiffAt)
  thread := by rw [Seed.twist, parity_cof]; exact thread_turn hu.thread

lemma TrueAt.twist {κ : ℝ} {u : V 4 → Raw} {x : V 4}
    (hu : TrueAt κ u (turn x)) : TrueAt κ (twist u) x := by
  refine ⟨hu.toFineAt.twist, ?_⟩
  rw [← parityY_zero]
  exact hu.exact.parity (hu.cd.differentiableAt (by decide))

end

/-! ## Carriers

From a rectangle metric, the canonical lift in slab coordinates.
We fix a formula locality-compatible even on scri.
-/

/-- Candidate for the divided Weyl tensor of a compact end metric. -/
def rescaled (g : V 4 → Mat 4 4) (z : V 4) : T4 4 :=
  if Align.v z = 0 then
    fderiv ℝ (Coord.weyl g) z (tx 0 (dir (sp z)))
  else
    (Align.v z)⁻¹ • Coord.weyl g z

namespace Deck

variable (D : Deck)

def rectCap (g : V 4 → Mat 4 4) : Cartan.Cap where
  g := D.fromEnd g
  Ω := D.defining
  d x := (D.factor x * R x) • pull4 (rescaled g (D.port x)) (jacmat D.port x)

def rectRaw (g : V 4 → Mat 4 4) : V 4 → Raw := makeVac (D.rectCap g)

def minkCap : Cartan.Cap where
  g := D.flat
  Ω := D.defining
  d := 0

def mink : V 4 → Raw := makeVac D.minkCap

/-- Sector up to retarded time u. -/
def sector (u : ℝ) : Set (V 4) := {x ∈ slab | D.phase x ≤ label u}

/-- Remaining sector from u on (through the center and tip). -/
def late (u : ℝ) : Set (V 4) := {x ∈ slab | label u ≤ D.phase x}

/-- Spacelike gate level condition, given a compact metric value
(in slab coordinates). Used for `k` small positive, on the early
sector. -/
def Spacelike (k : ℝ) (x : V 4) (g : Mat 4 4) : Prop :=
  bil g⁻¹ (D.dgate k x) (D.dgate k x) < 0

/-- Admissible timescale for the seed. -/
def Span (U : ℝ) : Prop := U ∈ Ioo 0 (D.δ / 24)

end Deck

/-! ## Pattern -/

/-- A potential baseline seed. -/
structure Pattern where
  /-- pulse timescale -/
  U : ℝ
  /-- small pulse parameter -/
  eps : ℝ
  /-- four knobs -/
  p : V 4
  /-- rectangle metric -/
  rect : V 4 → Mat 4 4
  /-- completed solution -/
  W : V 4 → Raw

/-- Some basic conditions: a parity-symmetric slab solution which
includes, in a specific gauge, the sector of the rectangle through
retarded time `6 U`. -/
structure Pattern.Basic (D : Deck) (b : Pattern) : Prop where
  span : D.Span b.U
  eps : b.eps ∈ Ioo 0 1
  norm_le : ‖b.p‖ ≤ 1
  solves : ∀ᶠ x in 𝓝ˢ slab, TrueAt 0 b.W x
  parity : twist b.W =ᶠ[𝓝ˢ slab] b.W
  sewn : b.W =ᶠ[𝓝ˢ (D.sector (6 * b.U))] D.rectRaw b.rect
  made : ∀ᶠ x in 𝓝ˢ (D.sector (6 * b.U)), Made b.W (D.rectCap b.rect) x
  spacelike : ∀ x ∈ D.sector (6 * b.U), D.Spacelike (b.U / 100) x (b.W x).metric

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed
