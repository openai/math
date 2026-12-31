module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.AlgebraOfSoftBall
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Berth
public import OAI.Analysis.VectorCalculus.Adjugate
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Data
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Zones
import OAI.Analysis.Calculus.JetBounds.VectorCalculus
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.TransferringQCEstimates

/-!
# Raw upgrade I: determinant pricing and quiet inverse

Starting from `Staff.Primed`, we estimate the nominal frames.
Here we work on the *flat* side (the `y` variables); see `Frames`
for charts and wall variables. We bank low-probe-degree packet
prices for the determinant and for the *muted* inverse frame,
which is actually probe-free (quiet). These help solve the thermal problem.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ChamberPackets

open Set Filter

namespace Staff.Primed

open scoped FastNormed FastVector FastPacket ContDiff Topology

/-! ## Some fixed low-cost bilinear operations -/

abbrev M₃ := Mat 3 3

/-- A bilinear rule with norm controlled. -/
structure Recipe (E F G : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] where
  form : E →L[ℝ] F →L[ℝ] G
  small : ‖form‖ ≤ 100

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

namespace Recipe

open ContinuousLinearMap

def smul : Recipe ℝ E E :=
  ⟨lsmul ℝ ℝ, opNorm_lsmul_le.trans (by norm_num)⟩

def comp : Recipe (F →L[ℝ] G) (E →L[ℝ] F) (E →L[ℝ] G) :=
  ⟨compL ℝ E F G, (norm_compL_le ..).trans (by norm_num)⟩

def apply : Recipe (E →L[ℝ] F) E F :=
  ⟨.id .., norm_id_le.trans (by norm_num)⟩

def adj : Recipe M₃ M₃ M₃ := ⟨adjug₃CLM ℝ, norm_adjug₃CLM_le.trans (by norm_num)⟩

@[simp] lemma adj_self (A) : adj.form A A = adjug A := adjug₃CLM_self A

/-- Last product for the determinant: pair the input with its adjugate. -/
def finish : Recipe M₃ M₃ ℝ where
  form := (compL ℝ M₃ M₃ ℝ (mentryCLM ℝ 0 0)).comp comp.form
  small := by
    refine (opNorm_le_bound₂ _ zero_le_one (fun A B => ?_)).trans (by norm_num)
    rw [one_mul]
    exact (norm_mentry_le (A * B) 0 0).trans (norm_mul_le ..)

@[simp] lemma finish_adj (A : M₃) : finish.form A (adjug A) = A.det := by
  change mentry (A * adjug A) 0 0 = _
  simp [mul_adjug]

variable (r : Recipe E F G)

def flip : Recipe F E G := ⟨r.form.flip, by simpa using r.small⟩

/-- Lift for differentiating in the second argument. -/
def right : Recipe E (R3 →L[ℝ] F) (R3 →L[ℝ] G) where
  form := (compL ℝ R3 F G).comp r.form
  small := (opNorm_comp_le ..).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (norm_compL_le ..)).trans r.small)

def left : Recipe (R3 →L[ℝ] E) F (R3 →L[ℝ] G) := r.flip.right.flip

/-- Differentiated recipe as two recipe terms. -/
lemma has_jet {u : R3 → E} {v : R3 → F} {x}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    HasFDerivAt (fun y => r.form (u y) (v y))
      (r.right.form (u x) (fderiv ℝ v x) + r.left.form (fderiv ℝ u x) (v x)) x :=
  ((r.form.hasFDerivAt.comp _ hu.hasFDerivAt).clm_apply hv.hasFDerivAt)

end Recipe

/-! ## Fixed-order spatial estimates through masks -/

section

variable {x : R3} {U : Set R3} {k : ℕ} {r A B : ℝ} {p : CostBounds} [p.Ready]
variable {f : R3 → E} {g : R3 → F}

lemma Recipe.jet (R : Recipe E F G)
    (hf : JetBoundAt k 1 r f x A) (hg : JetBoundAt k 1 r g x B) :
    JetBoundAt k 1 r (fun y => R.form (f y) (g y)) x (100 * (A * B)) := by
  refine (hf.bilin R.form hg).weaken ?_
  exact mul_le_mul_of_nonneg_right R.small (mul_nonneg hf.nonneg hg.nonneg)

/-- Local unscaled inverse bound. -/
lemma inverseJet {h : R3 → M₃}
    (hh : JetBoundAt 401 1 1 h x (p.a 879.1))
    (hd : (h x).det ≠ 0) (h₀ : ‖(h x).inverse‖ ≤ p.a 879) :
    JetBoundAt 401 1 1 (fun y => (h y).inverse) x (p.a 879.3) := by
  have c := ((JetBoundAt.const (k := 0) (σ := 1) (r := 1) (x := x) _).weaken h₀).det3.norm_le
  rw [det_inverse, norm_inv] at c
  have b : (p.a 879.1)⁻¹ ≤ ‖(h x).det‖ := by
    spend [c, norm_pos_iff.mpr hd]
  have e := hh.det3.inv_shrink (by spend []) b
  have v := (e.scale (a := p.a 879.2) (by spend [])).shrink (s := 1) (by spend [])
  simp_rw [inverse_eq_adjug]
  exact (v.smul hh.adjug3).weaken (by spend [])

/-- A cutoff priced through 400 additional orders *also* for its first derivative,
at scaled radius. -/
structure Seal (p : CostBounds) (μ : R3 → ℝ) (U : Set R3) : Prop where
  small (x : R3) : ‖μ x‖ ≤ 1
  support : tsupport μ ⊆ U
  smooth : ContDiff ℝ ∞ μ
  jet : JetBoundOn 400 1 p.V⁻¹ μ univ (p.a 850)
  grad : JetBoundOn 400 1 p.V⁻¹ (fderiv ℝ μ) univ (p.a 850)

variable {μ : R3 → ℝ}

lemma Seal.gradJet (s : Seal p μ U) (hf : JetBoundOn 401 1 1 f U A) (ha : 0 ≤ A) :
    JetBoundOn 400 1 p.V⁻¹ (fderiv ℝ (μ • f)) univ (p.a 851 * A) := by
  refine JetBoundOn.global ?_ ((tsupport_fderiv_subset ℝ).trans
    ((tsupport_smul_subset_left μ f).trans s.support)) (by spend [ha])
  intro x hx
  have v : p.V⁻¹ ≤ 1 := by spend []
  have h := hf x hx
  have d := (JetBoundAt.fderiv (k := 400) h zero_lt_one).shrink v
  have a := Recipe.smul.right.jet (s.jet.everywhere x) d
  have b := Recipe.smul.left.jet (s.grad.everywhere x) ((h.shrink v).order (by decide : 400 ≤ 401))
  refine ((a.add b).weaken ?_).congr ?_
  · norm_num
    spend [ha]
  · filter_upwards [h.smooth.eventually (by decide)] with y hy
    exact (Recipe.smul.has_jet (s.smooth.differentiable (by decide) y)
      (hy.differentiableAt (by decide))).fderiv

lemma Seal.gradSharp (s : Seal p μ U) (hf : JetBoundOn 401 1 1 f U A) (ha : 0 ≤ A) :
    Sharp p 399 (fderiv ℝ (μ • f)) (p.a 852 * A) :=
  (JetBoundOn.holder (k := 399) (s.gradJet hf ha) (convex_univ)
    (by constructor <;> norm_num) (by spend [])).weaken (by norm_num; spend [ha])

/-- Sharpen using the pointwise value. The velocity estimates use this
at a tight budget where a bound such as `Seal.sharp` would not suffice. -/
lemma Seal.tight (s : Seal p μ U) (hf : JetBoundOn 401 1 1 f U A) (ha : 0 ≤ A)
    (hv : ∀ x ∈ U, ‖f x‖ ≤ B) (hb : 0 ≤ B) :
    Sharp p 400 (μ • f) (402 * (B + p.V⁻¹ * (p.a 851 * A))) := by
  rw [show (402 : ℝ) = ((400 : ℕ) : ℝ) + 2 by norm_num]
  refine JetBoundOn.holder ?_ convex_univ (by constructor <;> norm_num) (by spend [])
  refine JetBoundOn.global ?_ ((tsupport_smul_subset_left μ f).trans s.support) (by spend [ha, hb])
  intro x hx
  refine (((s.gradJet hf ha).everywhere x).of_fderiv
    ((s.smooth.contDiffAt.of_le (by decide)).smul (hf x hx).smooth)).weaken ?_
  rw [max_eq_right (by spend [])]
  refine add_le_add ?_ le_rfl
  exact (norm_smul_le ..).trans ((mul_le_mul_of_nonneg_right (s.small x) (norm_nonneg _)).trans
    (by simpa using hv x hx))

lemma Seal.sharp (s : Seal p μ U) (hf : JetBoundOn 401 1 1 f U A) (ha : 0 ≤ A) :
    Sharp p 400 (μ • f) (100000 * A) :=
  (s.tight hf ha (fun x hx => (hf x hx).norm_le) ha).weaken (by spend [ha])

end

variable {p : CostBounds} {c : Camera p} {f : Staff}

/-! ## Flat coefficients with low probe degree -/

section

/-- Cheap through the full QC bank. The index `d` measures degree
in units of the nominal cutoff `minor`. Here `d ≤ 100` suffices. -/
structure Cheap (c : Camera p) (d : ℕ) (u : ℝ → World → E) (A : ℝ) : Prop where
  ok : c.Ok
  zone (t) : Zoned (u t) (c.A 0)
  pack : Packet c 400 (c.w 0) (d * p.minor) u A A

lemma degree [p.Ready] {d : ℕ} (hd : d ≤ 100) : d * p.minor ≤ p.M := by
  have s : (p.minor : ℝ) ≤ p.S ^ (0.001 : ℝ) + 1 :=
    (Nat.ceil_lt_add_one (by spend [])).le
  refine (Nat.mul_le_mul_right _ hd).trans ?_
  rw [← Nat.cast_le (α := ℝ)]
  push_cast
  spend [s, Nat.cast_nonneg (α := ℝ) p.minor]

lemma sleeve [p.Ready] {d : ℕ} (hd : d ≤ 100) : d * p.minor ≤ 1000 * p.M :=
  (degree hd).trans (by omega)

namespace Cheap

variable {u u' : ℝ → World → E} {v : ℝ → World → F}
  {m n : ℕ} {A B : ℝ}

lemma weaken (hu : Cheap c m u A) (h : A ≤ B) : Cheap c m u B :=
  ⟨hu.ok, hu.zone, hu.pack.weaken (hu.ok.weights.law _) h h⟩

lemma nonneg (hu : Cheap c m u A) : 0 ≤ A := hu.pack.nonneg

lemma congr (hu : Cheap c m u A) (h : ∀ t z, u' t z = u t z) : Cheap c m u' A :=
  (show u' = u from funext₂ h) ▸ hu

lemma rise [CompleteSpace E] (hu : Cheap c 0 u A) (d) : Cheap c d u A :=
  ⟨hu.ok, hu.zone, hu.pack.raise (by simp)⟩

variable [CompleteSpace E]

lemma add (hu : Cheap c m u A) (hv : Cheap c m u' B) : Cheap c m (u + u') (A + B) :=
  ⟨hu.ok, fun t => (hu.zone t).add (hv.zone t), hu.pack.add hv.pack⟩

lemma sub (hu : Cheap c m u A) (hv : Cheap c m u' B) : Cheap c m (u - u') (A + B) :=
  ⟨hu.ok, fun t => (hu.zone t).sub (hv.zone t), hu.pack.sub hv.pack (hu.ok.weights.law _)⟩

lemma const (hc : c.Ok) (x : E) : Cheap c m (fun _ _ => x) ‖x‖ :=
  ⟨hc, fun _ _ _ _ _ => rfl, Packet.const (hc.weights.law _) x⟩

/-- Probe-independent: QC pays the weight charges as well. -/
lemma fixed (hc : c.Ok) (hg : Good u) (hz : ∀ t, Zoned (u t) (c.A 0))
    (hy : ∀ t, Cyclic (u t)) (hq : ∀ t s z, u t (probeShift s z) = u t z)
    (ha : ∀ t, Ultra c 400 (u t) A) :
    Cheap c 0 u A :=
  ⟨hc, hz, Packet.no_probe (hc.weights.law _) hg hy hq ha⟩

lemma quiet (hu : Cheap c 0 u A) (t) : ∀ s z, u t (probeShift s z) = u t z :=
  (hu.pack.raise (by simp)).quiet t

lemma cut (hc : c.Ok) {b : Nest} (hb : b.Ok c) {r} (hr : r ∈ levels) :
    Cheap c 0 (fun _ => blank (b.cut r)) (p.a 815) :=
  ⟨hc, fun _ _ _ _ _ => rfl, hb.packet hr (hc.weights.law _) le_rfl⟩

omit [CompleteSpace E] in
lemma initial (hu : Cheap c m u A) (h : f.Primed c) :
    Cheap c m (fun _ => u f.a) A := by
  refine ⟨hu.ok, fun _ => hu.zone _, hu.nonneg, .of_contDiff (hu.pack.smooth _),
    fun _ => hu.pack.cyclic _, fun _ => hu.pack.through _, fun t => ?_, fun _ => hu.pack.ultra _⟩
  rw [← h.toll.clamp]
  exact (hu.pack.priced f.a).later (hu.ok.weights.law _) hu.nonneg left_le_clip

variable [CompleteSpace F] [CompleteSpace G] [p.Ready]

/-- Product rule at degrees totaling at most `100`. -/
lemma pair (hu : Cheap c m u A) (R : Recipe E F G) (hv : Cheap c n v B)
    (hd : m + n ≤ 100 := by decide) :
    Cheap c (m + n) (fun t z => R.form (u t z) (v t z)) (p.S ^ 600 * (A * B)) := by
  refine ⟨hu.ok, fun t => (hu.zone t).bilin _ (hv.zone t), ?_⟩
  rw [add_mul]
  refine (hu.pack.bilin_le _ hv.pack (hu.ok.weights.law _) (sleeve (by omega))
    (sleeve (by omega)) R.small).weaken (hu.ok.weights.law _) ?_ ?_ <;>
    spend [hu.nonneg, hv.nonneg]

lemma smul {r : ℝ → World → ℝ} (hr : Cheap c m r A) (hu : Cheap c n u B)
    (hd : m + n ≤ 100 := by decide) :
    Cheap c (m + n) (r • u) (p.S ^ 600 * (A * B)) := hr.pair .smul hu hd

lemma adjug {M : ℝ → World → M₃} (h : Cheap c m M A) (hd : m + m ≤ 100 := by decide) :
    Cheap c (m + m) (fun t z => adjug (M t z)) (p.S ^ 600 * (A * A)) := by
  simpa using h.pair .adj h hd

lemma det {M : ℝ → World → M₃} (h : Cheap c m M A) (hd : m + (m + m) ≤ 100 := by decide) :
    Cheap c (m + (m + m)) (fun t z => (M t z).det)
      (p.S ^ 600 * (A * (p.S ^ 600 * (A * A)))) := by
  simpa using h.pair .finish (h.adjug (by omega)) hd

lemma pair_sub {v' : ℝ → World → F} {a b : ℝ} (R : Recipe E F G)
    (hu : Cheap c m u A) (hv : Cheap c n v' B)
    (h₁ : Cheap c m (u - u') a) (h₂ : Cheap c n (v - v') b)
    (hd : m + n ≤ 100 := by decide) :
    Cheap c (m + n) (fun t z => R.form (u t z) (v t z) - R.form (u' t z) (v' t z))
      (p.S ^ 600 * (A * b) + p.S ^ 600 * (a * B)) := by
  refine ((hu.pair R h₂ hd).add (h₁.pair R hv hd)).congr (fun t z => ?_)
  simp only [Pi.sub_apply, Pi.add_apply, map_sub, sub_apply]
  rw [sub_add_sub_cancel]

end Cheap

end

/-! ## Pricing the nominal probe tail -/

section

open scoped Real

variable [p.Ready] (h : f.Primed c)
variable [CompleteSpace E]
variable {u v : ℝ → World → E}

/-- In returning to normal QC radius and order, can tighten up to
the actual sharp cost (given enough slack). -/
lemma contract {g : World → E} {A B} (hs : Super c 400 g A)
    (hb : ∀ b, Sharp p 400 (slice g b) B) (ha : A ≤ p.x 300 * B) :
    Ultra c 400 g B :=
  fun z => (hs z).shrink (by decide) p.double_T (by spend []) ha
    (fun b => (hb b).subset (subset_univ _))

include h

private lemma discount (t z) {m : ℕ} (hm : m ≠ 0) :
    p.G ^ (0.043 : ℝ) * c.w 0 t z m ≤ Entry.carat p m := by
  rw [Entry.carat, ite_eq_right hm]
  have w := (h.toll.law 0).pos t z m
  by_cases e : m = 1
  · subst m; exact le_max_of_le_right (by spend [w, h.toll.first 0 t z])
  refine le_max_of_le_left ((mul_le_mul (le_self_pow₀ (by spend []) hm)
    (h.toll.higher 0 t z (by omega)) w.le (pow_nonneg (by spend []) _)).trans ?_)
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by spend []) (by spend []) _

lemma carat (t z m) : c.w 0 t z m ≤ Entry.carat p m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [Entry.carat, (h.toll.law 0).zero]
  spend [h.discount t z hm, (h.toll.law 0).pos t z m]

omit [CompleteSpace E] in
lemma rich (g : Tender c u) : Cheap c 1 u (p.a 878.3) :=
  ⟨h.ok, g.zoned, by spend [], g.good, g.cyclic, by rw [one_mul]; exact g.through,
    fun t => (g.priced t).lower_rate (by spend []) (h.carat t) ((h.toll.law 0).pos t),
    fun t z => ((g.wide t z).depth (Nat.le_self_pow (by decide) _)).unscale (by spend [])⟩

lemma thin (g : Duplex c u v) : Cheap c 0 v (p.a 878.3) := by
  have r := h.rich g.thin
  refine { r with pack := { r.pack with through := ?_ } }
  intro t
  rw [zero_mul, ← g.mean, ← lowPass_zero]
  exact through_lowPass (g.rich.good.smooth t).continuous (g.rich.cyclic t) _

/-- After subtracting the quiet view we save even with probe weights.
This saving then extends through QC by `contract`. -/
lemma peel (g : Duplex c u v) : Cheap c 1 (u - v) (p.G ^ (-0.03 : ℝ)) := by
  have r := h.toll.law 0
  have b := ((h.rich g.rich).sub (h.rich g.thin)).pack
  have ep (t) : Priced p 400 (c.w 0 t) ((u - v) t) (p.G ^ (-0.04 : ℝ)) := by
    intro z m b
    have cu := (g.rich.good.smooth t).continuous
    rw [Pi.sub_apply, Pi.sub_def, mode_sub _ cu (g.thin.good.smooth t).continuous,
      ← g.mean, mode_mode _ _ cu (g.rich.cyclic t)]
    by_cases a : m = 0
    · subst m
      simp only [↓reduceIte, sub_self]
      exact HolderJetOn.zero.weaken (by spend [r.pos t z 0])
    simp only [ite_eq_right a, sub_zero]
    refine (g.rich.priced t z m b).weaken ?_
    unfold Entry.caratW
    spend [r.pos t z m, h.discount t z a]
  refine ⟨h.ok, fun t => (g.rich.zoned t).sub (g.thin.zoned t), by spend [],
    b.good, b.cyclic, b.through, fun t => (ep t).weaken r (by spend []), fun t => ?_⟩
  refine contract (fun z => (g.rich.wide t z).sub (g.thin.wide t z)) ?_ (by spend [])
  have d := degree (p := p) (d := 1) (by decide)
  replace d := (Nat.cast_le (α := ℝ)).mpr d
  exact fun v => ((ep t).sharp p.V_pos r (b.through t) (by spend []) v).weaken
    (by spend [d, Nat.cast_nonneg (α := ℝ) (1 * p.minor)])

end

/-! ## Core and active cutoffs -/

section

variable [p.Ready] {b : Nest} {r s : ℝ}

open Cargo (cabins)

lemma sealUltra {μ : R3 → ℝ} {U : Set R3}
    (v : ∀ x, μ x ∈ Icc (0 : ℝ) 1) (s : Function.support μ ⊆ U) (t : IsClosed U)
    (g : Ultra c 400 (blank μ) (p.a 820))
    (j : Ultra c 400 (blank (fderiv ℝ μ)) (p.a 820)) :
    Seal p μ U :=
  ⟨fun x => (Real.norm_of_nonneg (v x).1).trans_le (v x).2, closure_minimal s t,
    smooth_slice g.smooth 0, (g.sharp p.V_pos 0).jetOn.weaken (by spend []),
    (j.sharp p.V_pos 0).jetOn.weaken (by spend [])⟩

lemma sealNest (g : b.Ok c) (hr : r ∈ levels) (hrs : r + 0.0001 ≤ s) :
    Seal p (b.cut r) (b s) :=
  sealUltra (g.mem hr) (g.support hr (p.tick_room hrs)) (g.closed _)
    ((g.ultra hr).weaken (by spend [])) ((g.grad hr).weaken (by spend []))

/-- Active mask; one through both A and B at 300. -/
def active (c : Camera p) : R3 → ℝ := c.cabinCut 300

private lemma level300 : 300 ∈ Icc (0 : ℝ) 999 := by constructor <;> norm_num

variable (h : f.Primed c)
include h

lemma breath (hr : r ∈ levels) (hrs : r + 0.0001 ≤ s) :
    cabins c r ⊆ interior (cabins c s) :=
  (union_subset_union (h.ok.A.inner hr hrs) (h.ok.B.inner hr hrs)).trans
    (union_subset (interior_mono subset_union_left) (interior_mono subset_union_right))

lemma active_one {x} (hx : x ∈ cabins c 300) : active c x = 1 :=
  h.ok.cabinCut_one level300 hx

lemma active_seal : Seal p (active c) (cabins c 500) := by
  have r : 300 ∈ levels := by constructor <;> norm_num
  have a := h.ok.A.ultra r
  have b := h.ok.B.ultra r
  refine sealUltra (h.ok.cabinCut_mem level300)
    (h.ok.cabinCut_supp level300 (p.tick_room (by norm_num))) (h.ok.cabins_closed _)
    ((a.add b).weaken (by spend [])) ?_
  rw [show fderiv ℝ (active c) = fderiv ℝ (c.A.cut 300) + fderiv ℝ (c.B.cut 300) from
    funext fun x => fderiv_add ((smooth_slice a.smooth 0).differentiable (by decide) x)
      ((smooth_slice b.smooth 0).differentiable (by decide) x)]
  exact ((h.ok.A.grad r).add (h.ok.B.grad r)).weaken (by spend [])

lemma active_cheap : Cheap c 0 (fun _ => blank (active c)) (p.a 820) :=
  let r : 300 ∈ levels := by constructor <;> norm_num
  ((Cheap.cut h.ok h.ok.A r).add (Cheap.cut h.ok h.ok.B r)).weaken (by spend [])

end

/-! ## Determinant defects

Price the localized defect of `F`. Its probe-dependent part can be
paid by the probes of `F`; the defect itself is already tiny in
actual evaluation. Horizontal interpolation combines this tiny bound
with a large-radius QC estimate to make the normal QC tariff tiny too.
Consequently *all* prices on the muted defect are tiny. Then one can
invert that determinant cheaply *even in QC*. -/

section

/-- Core-localized determinant error in flat coordinates. -/
def defect (c : Camera p) (v : StaffView) (t : ℝ) (z : World) :=
  c.C.cut 950 z.1 • ((v.F t z).det - 1)

private lemma level : 950 ∈ levels := by constructor <;> norm_num

variable [p.Ready] (h : f.Primed c)

include h

omit [p.Ready] in
lemma denominator {v : StaffView} {t} {z : World} (hx : z.1 ∈ c.C 950) :
    1 + defect c v t z = (v.F t z).det := by
  rw [defect, (h.ok.C.one level hx).self_of_nhds, one_smul, add_sub_cancel]

private lemma defect_diff :
    Cheap c 3 (defect c f.toStaffView - defect c f.o) (p.G ^ (-0.025 : ℝ)) := by
  have g := h.slate.F
  have a := h.rich g.rich
  have b := h.rich g.thin
  have d := h.peel g
  have v := Cheap.pair_sub .adj a b d d
  simp only [Recipe.adj_self] at v
  have w := Cheap.pair_sub .finish a b.adjug d v
  simp only [Recipe.finish_adj] at w
  refine (((Cheap.cut h.ok h.ok.C level).smul w).weaken (by spend [])).congr ?_
  simp [defect, blank, ← mul_sub]

private lemma defect_ultra (t) :
    Ultra c 400 (defect c f.toStaffView t) (p.G ^ (-1 : ℝ)) := by
  apply contract (A := p.a 879) _ _ (by spend [])
  · intro z
    have j := h.slate.F.rich.wide t z
    have d := j.bilin Recipe.finish.form (j.bilin Recipe.adj.form j)
    simp only [Recipe.adj_self, Recipe.finish_adj] at d
    refine ((h.slate.mask z).smul (d.sub (QC.const (1 : ℝ)))).weaken ?_
    rw [norm_one, Nat.cast_pow]
    spend [Recipe.finish.small, Recipe.adj.small, norm_nonneg Recipe.finish.form,
      norm_nonneg Recipe.adj.form]
  · intro b
    have s := sealNest h.ok.C level (s := 1000) (by norm_num)
    exact (s.sharp ((h.woven.flat_det t b).order (by decide)) (by spend [])).weaken (by spend [])

/-- By difference from true: cheap QC. Then recover full price
thanks to probe independence. -/
lemma defect_thin : Cheap c 0 (defect c f.o) (p.G ^ (-0.02 : ℝ)) := by
  have w := (Cheap.cut h.ok h.ok.C level).smul
    ((h.thin h.slate.F).det.sub (Cheap.const h.ok (1 : ℝ)))
  change Cheap c 0 (defect c f.o) _ at w
  refine Cheap.fixed h.ok w.pack.good w.zone w.pack.cyclic w.quiet (fun t z => ?_)
  rw [← sub_sub_cancel (defect c f.toStaffView) (defect c f.o)]
  exact ((h.defect_ultra t z).sub (h.defect_diff.pack.ultra t z)).weaken (by spend [])

/-- By difference back from quiet: recover the weighted price as well. -/
lemma defect_rich : Cheap c 3 (defect c f.toStaffView) (p.G ^ (-0.01 : ℝ)) := by
  rw [← sub_add_cancel (defect c f.toStaffView) (defect c f.o)]
  exact (h.defect_diff.add (h.defect_thin.rise 3)).weaken (by spend [])

end

/-! ## The quiet inverse matrix -/

/-- Flat quiescent inverse, using localized determinant in the
denominator to function globally (only identified as inverse in core). -/
def ice (c : Camera p) (f : Staff) (t : ℝ) (z : World) :=
  (1 + defect c f.o t z)⁻¹ • adjug (f.o.F t z)

variable [p.Ready]

lemma Cheap.norm {u : ℝ → World → E} {m A} (h : Cheap c m u A) (t z) :
    ‖u t z‖ ≤ 2 * A :=
  (((h.pack.ultra t).sharp p.V_pos z.2).jetOn.everywhere z.1).norm_le

lemma Cheap.base {u : ℝ → World → ℝ} (g : Cheap c 0 u (p.G ^ (-0.02 : ℝ))) (t z) :
    1 / 2 ≤ 1 + u t z := by
  have a := abs_le.mp ((g.norm t z).trans (show _ ≤ 1 / 2 by spend []))
  linarith

lemma Cheap.recip {u : ℝ → World → ℝ} (g : Cheap c 0 u (p.G ^ (-0.02 : ℝ))) :
    Cheap c 0 (fun t z => (1 + u t z)⁻¹) 3 := by
  refine fixed g.ok (((Good.const (1 : ℝ)).add g.pack.good).inv (c := 1 / 2) (by norm_num)
      (fun t z => (g.base t z).trans (le_abs_self _)))
    (fun t x hx b b' => ?_) (fun t x b b' hb => ?_) (fun t s z => ?_) (fun t z => ?_)
  · rw [g.zone t x hx b b']
  · rw [g.pack.cyclic t x b b' hb]
  · rw [g.quiet]
  exact (g.pack.ultra t z).invSmall (by spend [])
    (fun z => lt_of_lt_of_le (by norm_num) (g.base t z))

variable (h : f.Primed c)
include h

lemma ice_cheap : Cheap c 0 (ice c f) (p.a 879) :=
  (h.defect_thin.recip.smul (h.thin h.slate.F).adjug).weaken (by spend [])

omit [p.Ready] in
lemma ice_eq (t) {z : World} (hx : z.1 ∈ c.C 950) :
    ice c f t z = (f.o.F t z).inverse := by
  rw [ice, h.denominator hx, inverse_eq_adjug]

end Staff.Primed

end PressureFeedback.ChamberPackets

end

end OAI.MathematicalPhysics.NavierStokes
