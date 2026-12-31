module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.FourthRaysJacobi
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.WaistIncoming
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.SolverInterface
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LinValid -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.SolverFrame -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Ixt -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcOnFiber -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Moll -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.ThirdLensTurn -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Entries -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra

-- internal

/-!
# Diffraction estimate on the ray force

In tube coordinates (ERays.1).
We exploit the dispersed profile of the carrier and the mean
equation, viewing the latter as elliptic in both transverse
variables with the carrier intensity as source.

The key gain is that the edge gradient is power small unless the
transverse Jacobi matrix is tiny. Also the second derivative along
a crossing is integrable in non-focal regions.

* `Study` bundles what we use around one axis point (`cut`).
* `root` L at that point gives good transverse coordinates:
  write `F x z` for the longitudinal edge at transverse position x + Lz.
  The change and its inverse have low cost after allowing powers of depth.
* `source`, `lap_bd`: the frozen elliptic operator is ∆ in z,
  estimated by 1/(r ℓ D) times a decaying profile on the diffracted
  transverse ellipse (area scale D in ℓ units) + harmless error.
* `gradF`: an interior estimate on a √ℓ disk, using the thin
  projection of that profile to get the √D improvement over 1/r.
* `hessF` in the saturated case D ≍ B² only:
  a second interior estimate, with disk radius adapted so the
  gradient information suffices, and ∆ is uniformly small enough
  by the radial decay of the profile.
* Both interior estimates are by mollification with log losses.
  See `Moll` for the generic arguments (`Crude.stripe`, `Crude.hessian`).
* `easy`, `split`: crude symbol bounds direct from the ribbon theorem
  cover other components/derivative slots and large transverse radii.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon

set_option autoImplicit false

namespace Test
open scoped Dominance EvRW

variable {ι : Type} (T : Test ι)

@[expose] public section

/-- Gradient and Hessian estimates for the edge in a tape. -/
structure Force (g : ℋ Tube) (q : ℋ Fields) : Prop where
  /-- Easy bounds with the standard edge costs (`R` in slots 0, 3). -/
  easy (x : ℋ (X 4)) (hx : T.In x) :
    T.K.g.Sym ⊤ q.p x (T.s.edge T.R x)
      (T.s.d (x 3) ^ 300 * T.s.ℓ ^ (0.999 : ℝ))
  /-- Shutter bound. -/
  first (x : ℋ (X 4)) (hx : T.In x) (i : Fin 4) :
    T.K.g.Dom (pd i q.p x) ((T.s.d (x 3)) ^ 100 / T.s.r)
  /-- Off waists. -/
  calm (x : ℋ (X 4)) (hx : T.In x)
      (hc : Ev (T.s.ℓ ^ (0.995 : ℝ) ≤ ‖xx x‖ ∨
        T.s.B ^ (-0.3 : ℝ) ≤ ‖g.transfer T.s (x 0) (x 3)‖))
      (i : Fin 4) :
    T.K.g.Dom (pd i q.p x) ((T.s.d (x 3)) ^ 100 * T.s.B ^ (-0.1 : ℝ))
  /-- Second derivatives for crossing. -/
  hessian (x : ℋ (X 4)) (hx : T.In x)
      (hr : T.K.Lo 0 (g.transfer T.s (x 0) (x 3)).det)
      (i j : Fin 4) :
    T.K.g.Dom (pd i (pd j q.p) x)
      (T.s.B ^ (-0.1 : ℝ) / (T.s.ℓ + ‖xx x‖))

end

/-! ## Geometric helpers (also for rendering) -/

/-- Comparing to axis, given transverse gradient bounds. -/
public lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.dom_axial {G : Gauge} {f : ℋ (X 4 → ℝ)}
    {u t m w : ℋ ℝ} {x : ℋ (X 2)} (hx : Ev (‖x‖ ≤ w))
    (hf : ∀ y : ℋ (X 2), Ev (‖y‖ ≤ w) →
      Ev (DifferentiableAt ℝ f (ixt u y t)) ∧
      ∀ i, G.Dom (pd (tx i) f (ixt u y t)) m) :
    G.Dom (f (ixt u 0 t) - f (ixt u x t)) (m * ‖x‖) := /-impl-/ by
  refine (G.dom_segment (x := x) (y := 0) (f := fun y => f (ixt u y t))
    (s := m) (fun y hy => ?_)).congr_right (.all (by simp))
  have h : Ev (‖y‖ ≤ w) := by
    evt [hx, hy]
    rw [segment_symm] at hy
    exact le_trans (by simpa using norm_sub_le_of_mem_segment hy) hx
  have d : Ev (DifferentiableAt ℝ (fun z => ixt u z t) y) :=
    .all ((contDiff_ixt (n := 1) contDiff_const contDiff_id contDiff_const).differentiable
      (by simp) _)
  obtain ⟨df, bd⟩ := hf y h
  refine ⟨?_, fun i => (bd i).congr ?_⟩
  · evt [df, d]; exact df.comp y d
  · evt [df, d]
    rw [pd_chain _ (f := fun z => ixt u z t) df d, pd_ixt_tx]
    rfl

namespace Valid

variable {T} (v : T.Valid)
include v

public lemma W_tube {x : ℋ (X 4)} (hx : Ev (‖xx x‖ ≤ T.s.width)) :
    T.K.g.Dom (T.s.W T.R x) (T.R / (T.s.ℓ + ‖xx x‖)) := /-impl-/ by
  unfold Span.width at hx
  unfold Span.W
  dominance only [hx, v.sep]

public lemma edge_vs_W {x : ℋ (X 4)} (ht : T.At (x 3)) (i) :
    T.K.g.Dom T.R (T.s.edge T.R x i) ∧
    T.K.g.Dom (T.s.edge T.R x i) (T.s.W T.R x / T.s.d (x 3)) := /-impl-/ by
  constructor <;> dominance only [v.caps ht i, v.par ht i, v.d_size ht]

public lemma force_taper (u : ℋ ℝ) : T.K.g.Dom (T.taper u) 1 := /-impl-/ by
  refine Gauge.Dom.of_le ?_
  evt [v.taper_mag] with h
  simpa [abs_of_nonneg (le_trans (by positivity) (h u).1)] using (h u).2

public lemma force_depth {t : ℋ ℝ} (ht : T.At t) :
    Ev (0 < T.s.d t ^ T.s.m) ∧ T.K.g.Dom (T.s.d t ^ T.s.m) (T.s.d t ^ (10 ^ 10 : ℝ)) := /-impl-/
  v.good.d_m (by dominance only [v.d_size ht])

end Valid

-- begin internal

namespace InnerForce
open scoped Entries

open scoped Accelerate FastAdditive

open ER Filter Topology

/-! ## Affine slice calculus -/

attribute [local simp] ixt_zero ixt_tx ixt_last xx_ixt

def liftM (L : Mat 2) : Mat 4 2 := ixt 0 L 0

def slice (u t : ℝ) (L : Mat 2) (x z : X 2) : X 4 :=
  ixt u (x + L.mv z) t

def res (u t : ℝ) (L : Mat 2) (x : X 2) (f : X 4 → ℝ) : X 2 → ℝ :=
  fun z => f (slice u t L x z)

section
variable {u t : ℝ} {L : Mat 2} {x z : X 2} {f : X 4 → ℝ}

lemma affine : slice u t L x = fun z => ixt u x t + (liftM L).clm z := by
  funext z i
  cases i using tx_cases <;> simp [slice, liftM, Mat.mv]

lemma slice_c {k : ℕ∞} : CAt k (slice u t L x) z := by
  rw [affine]
  exact contDiffAt_const.add (liftM L).clm.contDiff.contDiffAt

lemma pd_slice (i j) :
    pd i (slice u t L x) z j = liftM L j i := by
  rw [affine, pd_of i ((liftM L).clm.hasFDerivAt.const_add _)]
  exact Mat.mv_axis_apply ..

lemma res_c {k : ℕ∞} (hf : CAt k f (slice u t L x z)) :
    CAt k (res u t L x f) z :=
  hf.chain slice_c

lemma res_d (hf : CAt 1 f (slice u t L x z)) (i) :
    pd i (res u t L x f) z = ∑ j, L j i * res u t L x (pd (tx j) f) z := by
  unfold res
  rw [pd_comp i hf.diff1 slice_c.diff1, sum_tx]
  simp [pd_slice, liftM]

lemma res_next (w : List (Fin 2)) (hf : CAt (↑w.length + 1) f (slice u t L x z)) (i) :
    pds w (pd i (res u t L x f)) z =
      ∑ j, L j i * pds w (res u t L x (pd (tx j) f)) z := by
  let g (j : Fin 2) := res u t L x (pd (tx j) f)
  let M (j : Fin 2) := ContinuousLinearMap.mul ℝ ℝ (L j i)
  have he : pd i (res u t L x f) =ᶠ[𝓝 z] fun y => ∑ j, M j (g j y) := by
    have h : CAt 1 (slice u t L x) z := slice_c
    filter_upwards [h.continuousAt.eventually (hf.ev (by simp))] with y hy
    exact res_d (hy.lower (by simp)) i
  have hg j : CAt ↑w.length (g j) z := res_c (hf.pd _ le_rfl)
  rw [pds_congr w he, pds_sum w (fun j _ => (hg j).clm _)]
  exact Finset.sum_congr rfl fun j _ => pds_clm (M j) w (hg j)

lemma res_dd (hf : CAt 2 f (slice u t L x z)) (i j) :
    pd i (pd j (res u t L x f)) z =
      ∑ k, L k j * pd i (res u t L x (pd (tx k) f)) z :=
  res_next [i] hf j

lemma lap (hf : CAt 2 f (slice u t L x z)) :
    Moll.lap (res u t L x f) z =
      ∑ i, ∑ j, L.mm L.tp i j * res u t L x (pd (tx i) (pd (tx j) f)) z := by
  simp only [Moll.lap, res_dd hf, res_d (hf.pd _ (by decide))]
  entries

end

/-! ## A square root of the transverse principal matrix -/

def root (s : Span) (g : Tube) (x : X 4) : Mat 2 :=
  fun i j => g.djFrame s x (tx i) (tx j) / Real.sqrt (s.d (x 3))

section
variable {s : Span} {g : Tube} {x : X 4} (p : Tube.PointOK s g x)
include p

lemma gram (i j) :
    nullGram.bil (g.djFrame s x i) (g.djFrame s x j) = s.d (x 3) * g.A s x i j := by
  have e i : g.djFrame s x i = (g.frm x).tp.mv (g.dj s x i) := by
    funext k; exact dotProduct_comm ..
  rw [← unpack_nullTen, ← p.inFrame_inv, e, e]
  trans Mat.bil (unpack (g.inv x)) (g.dj s x i) (g.dj s x j)
  · exact bil_dual_inFrame p.frame_det _ _ _
  · simp only [Tube.dj, Pi.smul_apply, Mat.bil_smul_left, Mat.bil_smul_right]
    rfl

lemma root_mm (i j) :
    (root s g x).mm (root s g x).tp i j = g.A s x (tx i) (tx j) := by
  have hp : 0 < s.d (x 3) := Real.exp_pos _
  apply mul_left_cancel₀ hp.ne'
  rw [← gram p]
  conv_lhs => arg 1; rw [← Real.sq_sqrt hp.le]
  entries (defs := [root, nullGram]) [p.n_tangent i, p.n_tangent j, (Real.sqrt_pos.2 hp).ne']

lemma root_sq (i j) :
    (root s g x i j) ^ 2 ≤ g.A s x (tx i) (tx i) := by
  rw [← root_mm p]
  rw [sq]
  exact Finset.single_le_sum (f := fun j => root s g x i j * root s g x i j)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ j)

lemma root_bil (v : X 2) :
    ellipticForm s x (g.A s x) (fun i => s.ti (x 3) i * v i) =
      (root s g x).tp.mv v ⬝ᵥ (root s g x).tp.mv v := by
  have e (i) : s.ti (x 3) i ≠ 0 := (Real.rpow_pos_of_pos (Real.exp_pos _) _).ne'
  unfold ellipticForm
  simp only [mul_div_cancel_left₀ _ (e _)]
  entries (defs := [ixt]) (rw := [fun i j => (root_mm p i j).symm])

end

/-! ## Work on one slice -/

def fld (q : Fields) (k : IdS) (y : X 4) : ℝ := q.p y k

def stripe (ℓ : ℝ) (n x : X 2) : ℝ := n ⬝ᵥ (ℓ⁻¹ • x)

lemma stripe_pd (ℓ : ℝ) (n x : X 2) (L : Mat 2) (j) (z) :
    CAt 1 (fun z => stripe ℓ n (x + L.mv z)) z ∧
      pd j (fun z => stripe ℓ n (x + L.mv z)) z = ℓ⁻¹ * L.tp.mv n j := by
  let A : Mat 2 := fun _ i => ℓ⁻¹ * L.tp.mv n i
  let B := (ContinuousLinearMap.proj (0 : Fin 2)).comp A.clm
  have e : (fun z => stripe ℓ n (x + L.mv z)) = fun z => B z + stripe ℓ n x := by
    funext z
    change _ = A.mv z 0 + _
    entries (defs := [A, stripe])
  rw [e]
  exact ⟨B.contDiff.contDiffAt.add contDiffAt_const, by
    rw [pd_of j (B.hasFDerivAt.add_const _)]
    exact A.mv_axis_apply j 0⟩

lemma pick (v : ℋ (X 2)) : ∃ j, Ev (‖v‖ ≤ |v j|) := by
  rcases Ev.or_iff.mp (Ev.all (le_total |v 0| |v 1|)) with h | h
  · exact ⟨1, h.mono fun h => (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
      (by intro i; fin_cases i; exact h; exact le_rfl)⟩
  · exact ⟨0, h.mono fun h => (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
      (by intro i; fin_cases i; exact le_rfl; exact h)⟩

section
variable (u t : ℋ ℝ) (g : ℋ Tube) (b : ℋ Incoming) (q : ℋ Fields)
  (D : ℋ ℝ) (n : ℋ (X 2))

local notation "d" => T.s.d t
local notation "ℓ" => T.s.ℓ
local notation "B" => T.s.B
local notation "r" => T.s.r
local notation "M" => (g.transfer T.s u t)
local notation "L" => (root T.s g (ixt u 0 t))
local notation "P" => (fld q s(0, 0))

/-- Input at the chosen cut: frame geometry and ellipticity;
soft estimates and freezing error; Poisson equation budget;
diffracted stripe. Hypotheses on a whole transverse disk. -/
structure Study : Prop where
  valid : T.Valid
  time : T.At t
  point : Ev (Tube.PointOK T.s g (ixt u 0 t))
  frame (x : ℋ (X 2)) (hx : Ev (‖x‖ ≤ T.s.width)) :
    T.K.g.Dom (g.djFrame T.s (ixt u x t)) 1
  elliptic (v : ℋ (X 2)) :
    T.K.g.Dom (‖v‖ ^ 2) (ellipticForm T.s (ixt u 0 t) (g.A T.s (ixt u 0 t)) v)
  val (i) :
    T.K.g.Dom (g.A T.s (ixt u 0 t) (tx i) (tx i)) 1
  freeze (x : ℋ (X 2)) (hx : Ev (‖x‖ ≤ T.s.width)) (i j) :
    T.K.g.Dom (g.A T.s (ixt u 0 t) (tx i) (tx j) - g.A T.s (ixt u x t) (tx i) (tx j)) (T.R * ‖x‖)
  field (x : ℋ (X 2)) (hx : Ev (‖x‖ ≤ T.s.width)) (k) :
    T.K.g.Sym ⊤ (fld q k) (ixt u x t) (T.s.edge T.R (ixt u x t))
      (d ^ 300 * ℓ ^ (0.999 : ℝ) / T.s.W T.R (ixt u x t) ^ band k)
  poisson (x : ℋ (X 2)) (hx : Ev (‖x‖ ≤ T.s.width)) :
    T.K.g.Dom (g.poisson T.s b q (ixt u x t)) (d ^ 300 * ℓ ^ (-0.001 : ℝ))
  area : Ev (0 < D)
  lo : T.K.g.Dom (1 + B * ‖M‖ + B ^ 2 * |(M).det|) D
  hi : T.K.g.Dom D (B ^ 2)
  thin : T.K.g.Dom (1 : ℋ ℝ) (D * ‖n‖ ^ 2)
  disp (x : ℋ (X 2)) (hx : Ev (‖x‖ ≤ T.s.width)) :
    T.K.g.Dom (‖g.chief T.s b (ixt u x t)‖ ^ 2)
      ((T.s.dt t * T.s.lam / Real.sqrt ℓ / Real.sqrt r) ^ 2 / D /
        (1 + (stripe ℓ n x) ^ 2 + (‖ℓ⁻¹ • x‖ / B) ^ 2))

namespace Study
variable {T u t g b q D n}
  (h : Study T u t g b q D n)
include h

lemma dep : Ev (0 < d) ∧ T.K.g.Dom d 1 :=
  h.valid.d_size h.time

lemma root_entry (i j) : T.K.g.Dom (L i j) 1 := by
  dominance only [h.point.mono (fun p => root_sq p i j), h.val i]

lemma root_bd : T.K.g.Dom L 1 :=
  .pi fun i => .pi (h.root_entry i)

lemma recover (v : ℋ (X 2)) : T.K.g.Dom v (‖(L).tp.mv v‖ / d) := by
  let w : ℋ (X 2) := fun i => T.s.ti t i * v i
  have e : Ev (ellipticForm T.s (ixt u 0 t) (g.A T.s (ixt u 0 t)) w = (L).tp.mv v ⬝ᵥ (L).tp.mv v) :=
    h.point.mono fun p => root_bil p v
  have sq (a : ℋ (X 2)) : T.K.g.Dom (a ⬝ᵥ a) (‖a‖ * ‖a‖) := by
    have bd i : T.K.g.Dom (a i) ‖a‖ := (Gauge.Dom.self_norm (x := a)).clm (.proj i)
    exact Gauge.Dom.sum _ (fun i _ => (bd i).mul (bd i))
  have hw : T.K.g.Dom w ‖(L).tp.mv v‖ := by
    dominance only [h.elliptic w, e, sq ((L).tp.mv v)]
  refine Gauge.Dom.pi fun i => ?_
  have hi : T.K.g.Dom (T.s.ti t i * v i) ‖(L).tp.mv v‖ := hw.clm (.proj i)
  dominance only [hi, h.valid.ti_size h.time i, h.dep]

/-! ## The crude edge bound -/

lemma cost (x : ℋ (X 2)) (i) : T.K.g.Dom (T.s.edge T.R (ixt u x t) i) (T.s.W T.R (ixt u x t) / d) :=
  (h.valid.edge_vs_W (x := ixt u x t) h.time i).2

section
variable {x : ℋ (X 2)} (hx : Ev (‖x‖ ≤ T.s.width))
include hx

lemma wbd : T.K.g.Dom T.R (T.s.W T.R (ixt u x t)) ∧
    T.K.g.Dom (T.s.W T.R (ixt u x t)) (T.R / (ℓ + ‖x‖)) := by
  refine ⟨(h.valid.W _).2.1, ?_⟩
  simpa only [xx_ixt] using h.valid.W_tube (x := ixt u x t) (by simpa)

lemma easy :
    T.K.g.Sym ⊤ q.p (ixt u x t) (T.s.edge T.R (ixt u x t)) (d ^ 300 * ℓ ^ (0.999 : ℝ)) := by
  refine Gauge.Sym.pi fun k => (h.field x hx k).mono ?_
  have lo : Ev (1 ≤ T.s.W T.R (ixt u x t) ^ band k) :=
    h.valid.good.pos.mono fun p => one_le_pow₀ (le_max_of_le_left p.2.2.2.1.le)
  dominance only [lo]

lemma fieldP :
    T.K.g.Sym ⊤ P (ixt u x t) (T.s.edge T.R (ixt u x t)) (d ^ 300 * ℓ ^ (0.999 : ℝ)) :=
  (h.easy hx).apply _

lemma smooth : Ev (CAt 3 P (ixt u x t)) := (h.fieldP hx).uc 3 le_top

/-! ## Estimated Laplacian with frozen coefficients -/

lemma source (a : ℋ ℝ)
    (err : T.K.g.Dom (d ^ 200 * ℓ ^ (-0.1 : ℝ)) a)
    (src : T.K.g.Dom (d ^ 200 / (r * D * ℓ) /
      (1 + (stripe ℓ n x) ^ 2 + (‖ℓ⁻¹ • x‖ / B) ^ 2)) a) :
    T.K.g.Dom
      (∑ i, ∑ j, g.A T.s (ixt u 0 t) (tx i) (tx j) * pd (tx i) (pd (tx j) P) (ixt u x t)) a := by
  have fr : T.K.g.Dom
      (∑ i, ∑ j, (g.A T.s (ixt u 0 t) (tx i) (tx j) - g.A T.s (ixt u x t) (tx i) (tx j)) *
        pd (tx i) (pd (tx j) P) (ixt u x t)) a := by
    refine Gauge.Dom.sum _ (fun i _ => Gauge.Dom.sum _ fun j _ => ?_)
    refine ((h.freeze x hx i j).mul
      (((h.fieldP hx).pd (tx j) (l := ⊤) le_top).pd (tx i) (l := ⊤) le_top).val).trans
        (Gauge.Dom.trans ?_ err)
    dominance only [h.dep, h.valid.sep, (h.wbd hx).2, h.cost x (tx i), h.cost x (tx j)]
  have rhs : T.K.g.Dom ((g.djFrame T.s (ixt u x t) 0 0 / T.s.lam) ^ 2 / d *
      Complex.normSq (g.chief T.s b (ixt u x t))) a := by
    have hd := h.disp _ hx
    unfold Span.dt at hd
    simp_rw [Complex.normSq_eq_norm_sq]
    have bound : T.K.g.Dom (g.djFrame T.s (ixt u x t) 0 0) 1 :=
      ((h.frame x hx).clm (.proj 0)).clm (.proj 0)
    dominance only [src, hd, bound, h.dep, h.valid.force_depth h.time,
      h.valid.r_pos, h.valid.ℓ_pos]
  have hp : T.K.g.Dom (g.poisson T.s b q (ixt u x t)) a := by
    dominance only [err, h.valid.sep, h.dep, h.poisson x hx]
  exact (fr.add (hp.sub rhs)).congr (Ev.all (by
    intro
    simp only [Tube.poisson, ixt_last, add_sub_cancel_right, sub_mul, Finset.sum_sub_distrib]
    exact sub_add_cancel _ _))

end

local notation "F" => fun x => res u t L x P

lemma lap_bd (x z : ℋ (X 2)) (hx : Ev (‖x + (L).mv z‖ ≤ T.s.width)) {a : ℋ ℝ}
    (err : T.K.g.Dom (d ^ 200 * ℓ ^ (-0.1 : ℝ)) a)
    (src : T.K.g.Dom (d ^ 200 / (r * D * ℓ) /
      (1 + (stripe ℓ n (x + (L).mv z)) ^ 2 + (‖ℓ⁻¹ • (x + (L).mv z)‖ / B) ^ 2)) a) :
    T.K.g.Dom (Moll.lap (F x) z) a := by
  refine (h.source hx _ err src).congr ?_
  evt [h.point, h.smooth hx] with p c
  have ca : CAt 2 P (slice u t L x z) := c.lower (by decide)
  rw [lap ca]
  simp only [root_mm p]
  rfl

lemma smoothF {x z : ℋ (X 2)} (hx : Ev (‖x + (L).mv z‖ ≤ T.s.width)) :
    Ev (CAt 3 (F x) z) :=
  (h.smooth hx).mono fun c => res_c c

lemma move (z : ℋ (X 2)) : T.K.g.Dom ((L).mv z) ‖z‖ :=
  (h.root_bd.mv Gauge.Dom.self_norm).congr_right (Ev.all (one_mul _))

lemma area_rate : T.K.g.Dom (1 : ℋ ℝ) D ∧ T.K.g.Dom D (B ^ 2) ∧ Ev (0 < D) :=
  ⟨by dominance only [h.valid.B_pos, h.lo], h.hi, h.area⟩

/-! ## Gradient bound

The Laplacian lives on an elliptical region of area scale D (in ℓ units).
Use the thin projection, writing its majorant as a derivative
of a bounded function, times the width cost √D.
Thus the effective price of that majorant improves over a diameter bound.
-/

local notation "ρ" => ℓ ^ (0.5 : ℝ)
local notation "mg" => d ^ 190 / (r * Real.sqrt D)

lemma inside {x : ℋ (X 2)} (hx : T.K.g.Dom x ρ) : Ev (‖x‖ ≤ T.s.width) := by
  unfold Span.width
  dominance only [h.valid.sep, hx]

lemma gradF {x : ℋ (X 2)} (hx : T.K.g.Dom x ρ) (i) : T.K.g.Dom (pd i (F x) 0) mg := by
  have here (z : ℋ (X 2)) (hz : Ev (‖z‖ ≤ ρ)) : Ev (‖x + (L).mv z‖ ≤ T.s.width) := by
    exact h.inside (hx.add ((h.move z).trans (by dominance only [hz])))
  have crude : Moll.Crude T.K (F x) ρ mg (ℓ ^ (-3 : ℝ)) := by
    refine ⟨h.valid.ℓ_pos.mono (fun p => Real.rpow_pos_of_pos p _),
      by dominance only [h.valid.sep], by dominance only [h.valid.ℓ_pos, h.valid.good.ℓ_inv],
      fun z hz => (h.smoothF (here z hz)).mono (fun c => c.lower (by decide)), ?_, ?_⟩
    · intro z hz
      refine (h.fieldP (here z hz)).val.trans ?_
      dominance only [h.valid.sep, h.dep, h.area_rate]
    · intro z hz
      apply h.lap_bd _ _ (here z hz) <;> dominance only [h.valid.sep, h.dep, h.area_rate]
  obtain ⟨j, hj⟩ := pick ((L).tp.mv n)
  have slope : T.K.g.Dom (1 : ℋ ℝ) (Real.sqrt D * ((L).tp.mv n j) / d) := by
    dominance only [h.thin, h.area, h.recover n, hj]
  refine crude.stripe j (Ev.all (stripe_pd ℓ n x L j)) (fun z hz => ?_) i
  refine h.lap_bd _ _ (here z hz) ?_ ?_
  · dominance only [h.valid.sep, h.dep, h.area_rate]
  · dominance only [h.valid.ℓ_pos, h.dep, h.area, slope]

/-- Undo one inner derivative of the restriction (possibly under outer derivatives). -/
lemma undo {x : ℋ (X 2)} {f : ℋ (X 4 → ℝ)} {m : ℋ ℝ} (w : List (Fin 2))
    (c : Ev (CAt (↑w.length + 1) f (ixt u x t)))
    (bd : ∀ i, T.K.g.Dom (pds w (pd i (res u t L x f)) 0) m)
    (k) : T.K.g.Dom (pds w (res u t L x (pd (tx k) f)) 0) (m / d) := by
  let v : ℋ (X 2) := fun i => pds w (res u t L x (pd (tx i) f)) 0
  have bound : T.K.g.Dom ((L).tp.mv v) m := by
    refine Gauge.Dom.pi fun i => (bd i).congr ?_
    evt [c]
    exact res_next w (by simpa [slice]) i
  have : T.K.g.Dom v (m / d) := by dominance only [bound, h.recover v]
  exact this.clm (.proj k)

lemma undo_zero {x : ℋ (X 2)} {f : ℋ (X 4 → ℝ)} {m : ℋ ℝ}
    (c : Ev (CAt 1 f (ixt u x t))) (g' : ∀ i, T.K.g.Dom (pd i (res u t L x f) 0) m)
    (k) : T.K.g.Dom (pd (tx k) f (ixt u x t)) (m / d) := by
  simpa [res, slice] using h.undo [] c g' k

lemma gradient {x : ℋ (X 2)} (hx : T.K.g.Dom x ρ) (k) :
    T.K.g.Dom (pd (tx k) P (ixt u x t)) (mg / d) :=
  h.undo_zero ((h.smooth (h.inside hx)).mono (fun c => c.lower (by decide))) (h.gradF hx) k

/-! ## Hessian bound when D saturates -/

lemma highF {x z : ℋ (X 2)} (hx : Ev (‖x + (L).mv z‖ ≤ T.s.width)) (j) :
    T.K.g.Dom (Moll.lap (pd j (F x)) z) (d ^ 200 * ℓ ^ (-3 : ℝ)) := by
  let m : ℋ ℝ := d * ℓ / T.R
  have drift : T.K.g.Drift ⊤ (slice u t L x) z (fun _ => m⁻¹) m := by
    simp only [affine]
    refine (Gauge.Drift.const _).add (.of_linear _ fun i => Gauge.Dom.pi fun k => ?_)
    simp only [Mat.clm_apply, Mat.mv_axis_apply]
    cases k using tx_cases <;> simp only [liftM, ixt_zero, ixt_tx, ixt_last]
    · exact Gauge.Dom.zero
    · refine (h.root_entry _ _).trans ?_
      unfold m; dominance only [h.dep, h.valid.sep]
    · exact Gauge.Dom.zero
  have high : T.K.g.Sym ⊤ (F x) z (fun _ => m⁻¹) (d ^ 300 * ℓ ^ (0.999 : ℝ)) := by
    refine (h.fieldP hx).comp (f := slice u t L x) (x := z) (drift.fits fun i => ?_)
    unfold m; dominance only [h.wbd hx, h.cost (x + (L).mv z) i, h.valid.ℓ_pos]
  refine Gauge.Dom.sum _ fun i _ => (high.bound [i, i, j] le_top).trans ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, m]
  dominance only [h.dep, h.valid.sep]

lemma grad_shift {x z : ℋ (X 2)} (hz : T.K.g.Dom (x + (L).mv z) ρ) (i) :
    T.K.g.Dom (pd i (F x) z) (mg / d) := by
  have e : Ev (pd i (F x) z =
      ∑ j, L j i * pd (tx j) P (ixt u (x + (L).mv z) t)) :=
    (h.smooth (h.inside hz)).mono (fun c => res_d (c.lower (by decide)) i)
  evrw [e]
  exact Gauge.Dom.sum _ fun j _ =>
    ((h.root_entry j i).mul (h.gradient hz j)).congr_right (Ev.all (one_mul _))

section
variable {x : ℋ (X 2)}
local notation "radX" => ℓ + ‖x‖
local notation "mh" => d ^ 150 * B ^ (-0.1 : ℝ) / radX

lemma hessF (hx : T.K.g.Dom x ρ) (sat : T.K.g.Dom (B ^ 2) D) (i j) :
    T.K.g.Dom (pd i (pd j (F x)) 0) mh := by
  have here (z : ℋ (X 2)) (hz : Ev (‖z‖ ≤ radX * B ^ (-0.1 : ℝ))) :
      T.K.g.Dom (x + (L).mv z) ρ ∧ T.K.g.Dom radX (ℓ + ‖x + (L).mv z‖) := by
    constructor <;> dominance only [hx, hz, h.move z, h.valid.sep]
  have sm (z : ℋ (X 2)) (hz : Ev (‖z‖ ≤ radX * B ^ (-0.1 : ℝ))) :=
    h.smoothF (h.inside (here z hz).1)
  have crude : Moll.Crude T.K (pd j (F x)) (radX * B ^ (-0.1 : ℝ)) mh (ℓ ^ (-4 : ℝ)) := by
    refine ⟨?_, by dominance only [h.valid.sep, hx],
      by dominance only [h.valid.ℓ_pos, h.valid.good.ℓ_inv],
      fun z hz => (sm z hz).mono (fun c => c.pd j (by decide)), ?_, ?_⟩
    · evt [h.valid.B_pos, h.valid.ℓ_pos] with p q; positivity
    · intro z hz; refine (h.grad_shift (here z hz).1 j).trans ?_
      dominance only [sat, h.area, h.dep, h.valid.sep]
    · intro z hz; refine (h.highF (h.inside (here z hz).1) j).trans ?_
      dominance only [h.dep, h.valid.sep, hx]
  refine crude.hessian sm (fun z hz => h.lap_bd _ _ (h.inside (here z hz).1) ?_ ?_) i
  · dominance only [h.dep, h.valid.sep, hx]
  · dominance only [h.dep, h.valid.sep, sat, (here z hz).2]

lemma hess (hx : T.K.g.Dom x ρ) (sat : T.K.g.Dom (B ^ 2) D) (i j) :
    T.K.g.Dom (pd (tx i) (pd (tx j) P) (ixt u x t)) (B ^ (-0.1 : ℝ) / radX) := by
  have c := h.smooth (h.inside hx)
  have aux (k) := h.undo [k]
    (c.mono fun p => p.lower (by change 2 ≤ 3; decide)) (h.hessF hx sat k) j
  refine (h.undo_zero (c.mono (fun p => p.pd (tx j) (by decide))) aux i).trans ?_
  dominance only [h.dep]

end

/-! ## Reassemble -/

variable {x : ℋ (X 2)} (hx : Ev (‖x‖ ≤ T.s.width))
include hx

lemma join (w : List (Fin 4)) {a : ℋ ℝ} (m : ∀ k, T.K.g.Dom (pds w (fld q k) (ixt u x t)) a) :
    T.K.g.Dom (pds w q.p (ixt u x t)) a := by
  have c := (h.easy hx).uc
  exact Gauge.Dom.pi fun k => (m k).congr ((c w.length le_top).mono fun c => pds_apply w c k)

/-- Either soft by symbol bounds, or covered by our interior estimates. -/
lemma split (k i) :
    T.K.g.Sym ⊤ (pd i (fld q k)) (ixt u x t) (T.s.edge T.R (ixt u x t))
      (d ^ 200 * ℓ ^ (0.002 : ℝ)) ∨
    k = s(0, 0) ∧ (∃ j, tx j = i) ∧ T.K.g.Dom x ρ ∧ ¬ Ev (ℓ ^ (0.995 : ℝ) ≤ ‖x‖) := by
  have broad := ((h.easy hx).apply k).pd i (l := ⊤) le_top
  by_cases far : Ev (ℓ ^ (0.995 : ℝ) ≤ ‖x‖)
  · exact .inl (broad.mono (by dominance only [h.dep, h.valid.sep, h.wbd hx, h.cost x i, far]))
  by_cases e : k = s(0, 0)
  · cases i using tx_cases with
    | zero | last =>
      left; apply broad.mono
      simp only [Span.edge, Span.cap, ixt_zero, ixt_last]
      dominance only [h.dep, h.valid.sep]
    | tx j => exact .inr ⟨e, ⟨_, rfl⟩, by dominance only [far, h.valid.sep], far⟩
  left
  refine ((h.field x hx k).pd i le_top).mono ?_
  have p : T.K.g.Dom (T.s.W T.R (ixt u x t)) (T.s.W T.R (ixt u x t) ^ band k) := by
    dominance only [show 1 ≤ band k by unfold band; rw [ite_eq_right e]; split <;> decide,
      (h.wbd hx).1, h.valid.sep]
  dominance only [p, h.dep, h.valid.sep, h.cost x i]

lemma first (i) : T.K.g.Dom (pd i q.p (ixt u x t)) (d ^ 100 / r) := by
  refine h.join hx [i] fun k => ?_
  rcases h.split hx k i with hs | ⟨rfl, ⟨j, rfl⟩, near, _⟩
  · exact hs.val.trans (by dominance only [h.dep, h.valid.sep])
  · exact (h.gradient near j).trans (by dominance only [h.dep, h.area_rate])

lemma calm (hc : Ev (ℓ ^ (0.995 : ℝ) ≤ ‖x‖ ∨ B ^ (-0.3 : ℝ) ≤ ‖M‖)) (i) :
    T.K.g.Dom (pd i q.p (ixt u x t)) (d ^ 100 * B ^ (-0.1 : ℝ)) := by
  refine h.join hx [i] fun k => ?_
  rcases h.split hx k i with hs | ⟨rfl, ⟨j, rfl⟩, near, no⟩
  · exact hs.val.trans (by dominance only [h.dep, h.valid.sep])
  · refine (h.gradient near j).trans ?_
    dominance only [h.dep, h.area, h.lo, h.valid.sep, (Ev.or_iff.mp hc).resolve_left no]

lemma hessian (hr : T.K.Lo 0 (M).det) (i j) :
    T.K.g.Dom (pd i (pd j q.p) (ixt u x t)) (B ^ (-0.1 : ℝ) / (ℓ + ‖x‖)) := by
  refine h.join hx [i, j] fun k => ?_
  have aux (i j) (hs : T.K.g.Sym ⊤ (pd j (fld q k)) (ixt u x t) (T.s.edge T.R (ixt u x t))
      (d ^ 200 * ℓ ^ (0.002 : ℝ))) :
      T.K.g.Dom (pd i (pd j (fld q k)) (ixt u x t)) (B ^ (-0.1 : ℝ) / (ℓ + ‖x‖)) := by
    refine (hs.pd i (l := ⊤) le_top).val.trans ?_
    dominance only [h.dep, h.valid.sep, h.cost x i, (h.wbd hx).2]
  rcases h.split hx k j with hs | ⟨ek, ⟨j, rfl⟩, near, _⟩
  · exact aux _ _ hs
  rcases h.split hx k i with hs | ⟨_, ⟨i, rfl⟩, _⟩
  · exact (aux _ _ hs).congr (((h.field x hx k).uc 2 le_top).mono fun c => pd_comm _ _ c)
  subst k
  exact h.hess near (by dominance only [hr, h.lo, h.valid.B_pos]) _ _

end Study
end

variable {T}

lemma rad (hv : T.Valid) {x : ℋ (X 4)} (hx : T.In x) :
    T.K.g.Dom (T.pRad x) ((T.s.d (x 3)) ^ 300 * T.s.ℓ ^ (0.999 : ℝ)) := by
  unfold pRad Span.dt
  dominance +defeq only [hv.sep, hv.d_size hx.time, hv.force_depth hx.time, hv.force_taper (x 0)]

end InnerForce

-- end internal

/-! ## Apply solver hypotheses -/

variable {T} {P : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι]
  {p : ℋ P} {g : ℋ (P → Tube)}
  {b : ℋ (P → Incoming)} {Q : ℋ (P → Fields)}
  (h : T.Strong p g b Q)
  (hv : T.Valid) (hg : T.Geo p g)
  (hf : ∀ x : ℋ (X 4), T.In x → T.K.g.Dom ((g p).djFrame T.s x) 1)
  (hd : T.Dispersed (g p) ((g p).chief T.s (b p)))

include h hv hg hf hd

-- begin internal

namespace InnerForce

lemma cut {z : ℋ (X 4)} (hz : T.In z) :
    ∃ D n, Study T (z 0) (z 3) (g p) (b p) (Q p) D n := by
  have inc (x : ℋ (X 2)) (hx : Ev (‖x‖ ≤ T.s.width)) :
      T.In (ixt (z 0) x (z 3)) := inTube_ixt hz.label hx hz.time
  have cent : T.In (ixt (z 0) 0 (z 3)) := hv.axis_in hz
  obtain ⟨D, n, pos, lo, hi, thin, _, disp⟩ := hd (u := z 0) (t := z 3) cent
  refine ⟨D, n, hv, hz.time, (hg.point _ cent).mono (fun p => p.self_of_nhds),
    fun x hx => hf _ (inc x hx), hg.principal.elliptic _ cent, ?_, ?_, ?_, ?_,
    pos, lo, hi, thin, ?_⟩
  · intro i
    refine (hg.principal.val (tx i) (tx i) _ cent).trans ?_
    dominance only [hv.par cent.time (tx i)]
  · intro x hx i j
    refine dom_axial (f := fun a => (g p).A T.s a (tx i) (tx j)) hx fun y hy => ?_
    have ha := hg.A (tx i) (tx j) _ (inc y hy)
    refine ⟨(ha [] (by simp)).onFiber.uc.diff le_top, fun k => ?_⟩
    refine (ha [tx k] (by simp)).val.trans ?_
    change T.K.g.Dom _ _
    dominance only [hv.sep, hv.par (inc y hy).time (tx i), hv.par (inc y hy).time (tx j)]
  · intro x hx k
    refine (h.p k _ (inc x hx) 0).onFiber.mono ?_
    have e := rad hv (inc x hx)
    simp only [ixt_last] at e ⊢
    dominance only [e]
  · intro x hx
    refine (h.poisson _ (inc x hx) 0).val.trans ?_
    have e := rad hv (inc x hx)
    simp only [ixt_last] at e ⊢
    dominance only [e, hv.ℓ_pos]
  · intro x hx
    have e : Ev (T.s.ℓ • (T.s.ℓ⁻¹ • x) = x) :=
      hv.ℓ_pos.mono fun p => smul_inv_smul₀ p.ne' _
    specialize disp (T.s.ℓ⁻¹ • x)
    evrw [e] at disp
    exact disp (inc x hx)

end InnerForce

-- end internal

/-- Force estimate from a strong passage with dispersion, in
good ribbon geometry. -/
public theorem Strong.force : T.Force (g p) (Q p) := /-impl-/ by
  constructor <;>
    intro x hx <;>
    obtain ⟨_, _, s⟩ := InnerForce.cut h hv hg hf hd hx
  · simpa only [ixt_xx] using s.easy hx.width
  · simpa only [ixt_xx] using s.first hx.width
  · simpa only [ixt_xx] using s.calm hx.width
  · simpa only [ixt_xx] using s.hessian hx.width

end Test

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon
