module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Roll.Channel.Ripple
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Roll.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency

/-!
# Working in one spatial copy

## First part: One spatial copy

Most of the rough correction can be done with **one** spatial copy
of chamber fields on the cover. Twist persists in time. This part:

* calculus and notation for these strands;
* restriction and periodic extension in space, including how to pay
  for or obtain estimates in the `Iso` gauges;
* conversion of the comparison solver `Gale`.

## Second part: Energy costs and shifts between cells

We use cylinder energies only on actual classical representatives. This part
compares costs, pointwise estimates with majorants, and estimates on larger
time windows. Later we need many simultaneous copies when rolling packets;
we include how to shift majorants for such estimates.

We also give the precision argument to upgrade to internal smoothness
(`Polish`, `Rates.polish`), and put it together with the pair of comparison
waves (`Link.relay`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Roll.Channel

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.Grow

/-! ## First part -/

section

open Filter MeasureTheory
open WJ Stab.Laser Ultra Stab.Laser.Focus
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open Storm

export Inhale (Rim)

variable {E F I : Type} {c : Channel I}
variable [NormedAddCommGroup E] [NormedAddCommGroup F]
variable {T r : ℝ} {z : ℂ} {f g : X → E} {x : X} {n m : ℕ∞ω}

namespace Inhale.Rim

lemma loc (h : Rim r f) (hx : x ∈ tsupport f) : radius x ≤ r :=
  closure_minimal (fun _ hx => h _ hx)
    (isClosed_le (continuous_rad.comp continuous_sp) continuous_const) hx

lemma quiet (h : Rim r f) (hx : ¬radius x ≤ r) : f =ᶠ[𝓝 x] 0 :=
  notMem_tsupport_iff_eventuallyEq.mp (fun hk => hx (h.loc hk))

lemma zero : Rim r (0 : X → E) := fun _ hf => (hf rfl).elim

lemma add (h : Rim r f) (k : Rim r g) : Rim r (f + g) := by
  intro x hf
  by_contra hx
  exact hf (by
    rw [Pi.add_apply, (h.quiet hx).self_of_nhds, (k.quiet hx).self_of_nhds, Pi.zero_apply, add_zero])

lemma over (h : Rim r f) {g : X → F} (k : ∀ x, f x = 0 → g x = 0) :
    Rim r g := fun x hx => h x (mt (k x) hx)

lemma lift (h : Rim r f) {g : X → F} (k : ∀ x, (f =ᶠ[𝓝 x] 0) → g x = 0) :
    Rim r g := fun x hx => of_not_not fun a => hx (k x (h.quiet a))

end Inhale.Rim

section
variable [NormedSpace ℂ E]

def Turn (T : ℝ) (z : ℂ) (f : X → E) := ∀ x, f (x + tx T 0) = z • f x

lemma turn_iff : Turn T z f ↔ Twist T z (Ground.curry f) := by
  have h (x : X) : x + tx T 0 = tx (x 0 + T) (sp x) := by
    simpa only [tx_sp, add_zero] using (tx_add (x 0) T (sp x) (0:V 3)).symm
  constructor
  · intro t a
    funext y
    simpa only [h, tx_zero, sp_tx, Pi.smul_apply, Ground.curry_apply] using t (tx a y)
  · intro t x
    rw [h]
    simpa only [Pi.smul_apply, Ground.curry_apply, tx_sp] using congrFun (t (x 0)) (sp x)

lemma Turn.int (h : Turn T z f) (hz : z ≠ 0) (n : ℤ) : Turn (n*T) (z^n) f :=
  turn_iff.mpr ((turn_iff.mp h).int hz n)

lemma Turn.grad [NormedSpace ℝ E] (h : Turn T z f) : Turn T z (grad f) := by
  intro x
  funext i
  change pds [i] f _ = z • pds [i] f x
  rw [← congrFun (pds_translate (tx T 0) f [i]) x, funext h]
  exact congrFun (pds_complex_smul z f [i]) x

variable [NormedSpace ℝ E]

/-- Spatially confined and with the twist in time. -/
structure Strand (r T : ℝ) (z : ℂ) (n : ℕ∞ω) (f : X → E) : Prop where
  rim : Rim r f
  turn : Turn T z f
  cd : ContDiff ℝ n f

namespace Strand

lemma zero : Strand r T z n (0 : X → E) :=
  ⟨.zero, fun _ => (smul_zero _).symm, contDiff_const⟩

lemma neg (h : Strand r T z n f) : Strand r T z n (-f) :=
  ⟨h.rim.over (by simp), by intro x; simp [h.turn x], h.cd.neg⟩

lemma add (h : Strand r T z n f) (k : Strand r T z n g) : Strand r T z n (f + g) :=
  ⟨h.rim.add k.rim, by intro x; simp [h.turn x, k.turn x], h.cd.add k.cd⟩

lemma sub (h : Strand r T z n f) (k : Strand r T z n g) : Strand r T z n (f - g) := by
  rw [sub_eq_add_neg]; exact h.add k.neg

lemma sum {ι : Type} {s : Finset ι} {F : ι → X → E} (h : ∀ i ∈ s, Strand r T z n (F i)) :
    Strand r T z n (∑ i ∈ s, F i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

lemma lower (h : Strand r T z n f) (le : m ≤ n) : Strand r T z m f :=
  ⟨h.rim, h.turn, h.cd.of_le le⟩

lemma smul (h : Strand r T z n f) (a : ℂ) : Strand r T z n (a • f) :=
  ⟨h.rim.over (by intro x hx; simp [hx]), by intro x; simp [h.turn x, smul_comm a z],
    h.cd.const_smul a⟩

end Strand

abbrev Line (c : Channel I) (z : Hy ℂ) (n : ℕ∞ω) (f : Hy (X → E)) :=
  Ev (Strand c.r c.T z n f)

/-- Line through every standard order (not assuming internal smoothness). -/
abbrev Thread (c : Channel I) (z : Hy ℂ) (f : Hy (X → E)) :=
  ∀ k : ℕ, c.Line z k f

namespace Line
variable {z : Hy ℂ} {f g : Hy (X → E)}

lemma thread (h : c.Line z ∞ f) : c.Thread z f :=
  fun _ => h.mono fun t => t.lower (by rw [← WithTop.coe_natCast]; exact WithTop.coe_le_coe.mpr le_top)

lemma cd (h : c.Line z n f) : Ev (ContDiff ℝ n f) := h.mono fun t => t.cd

lemma cont (h : c.Line z n f) : Ev (Continuous f) := h.cd.mono fun t => t.continuous

lemma turn (h : c.Line z n f) : Ev (Turn c.T z f) := h.mono fun t => t.turn

lemma zero : c.Line z n (0 : Hy (X → E)) := .of_forall Strand.zero

lemma add (h : c.Line z n f) (k : c.Line z n g) : c.Line z n (f + g) :=
  filter_all _ => (¡h).add ¡k

lemma sub (h : c.Line z n f) (k : c.Line z n g) : c.Line z n (f - g) :=
  filter_all _ => (¡h).sub ¡k

lemma lower (h : c.Line z n f) (le : m ≤ n) : c.Line z m f :=
  h.mono fun t => t.lower le

end Line

end

/-! ## Complexified residual -/

section
variable [Fintype I] (L : X → LC I ℝ) {u v : X → I → ℂ}

def chime := wc (toComplexL ∘ L)

lemma chime_uncurry (p : Ground (LC I ℝ)) (g : Ground (I → ℂ)) :
    (wcC p g).uncurry = chime p.uncurry g.uncurry := by
  funext x
  rw [chime, wc, ← Ground.uncurry_j2]
  rfl

lemma chime_pull (g : Ground (I → ℂ)) :
    (wcC (Ground.curry L) g).uncurry = chime L g.uncurry := by
  rw [chime_uncurry, Ground.uncurry_curry]

lemma chime_curry (u : X → I → ℂ) :
    Ground.curry (chime L u) = wcC (Ground.curry L) (Ground.curry u) := by
  rw [← Ground.curry_uncurry (wcC _ _), chime_pull, Ground.uncurry_curry]

lemma chime_congr (h : u =ᶠ[𝓝 x] v) : chime L u =ᶠ[𝓝 x] chime L v := by
  filter_upwards [eventually_eventually_nhds.mpr h] with y hy using wc_congr rfl hy

lemma chime_zero : chime L 0 = 0 := funext fun _ => wc_zero _

lemma chime_add (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) :
    chime L (u + v) = chime L u + chime L v :=
  funext fun _ => wc_add _ hu.contDiffAt hv.contDiffAt

lemma chime_sub (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) :
    chime L (u - v) = chime L u - chime L v :=
  funext fun _ => wc_sub _ hu.contDiffAt hv.contDiffAt

lemma chime_smul (a : ℂ) (u : X → I → ℂ) : chime L (a • u) = a • chime L u := by
  funext x
  have h : j2 (a • u) x = a • j2 u x := Prod.ext
    (Prod.ext rfl (funext fun i => congrFun (pds_complex_smul a u [i]) x))
    (funext fun i => funext fun j => congrFun (pds_complex_smul a u [i,j]) x)
  rw [chime, wc, h, complex_smul_resid]; rfl

lemma chime_sum {ι : Type} {s : Finset ι} {F : ι → X → I → ℂ}
    (h : ∀ i ∈ s, ContDiff ℝ 2 (F i)) :
    chime L (∑ i ∈ s, F i) = ∑ i ∈ s, chime L (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, chime_zero]
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    have cd : ContDiff ℝ 2 (∑ i ∈ s, F i) := by rw [Finset.sum_fn]; exact .sum h.2
    rw [Finset.sum_insert hi, Finset.sum_insert hi, chime_add _ h.1 cd, ih h.2]

lemma project_chime (a : ℂ) (hu : ContDiff ℝ 2 u) (x : X) :
    project a (chime L u x) = wc L (project a ∘ u) x := by
  refine (project_resid a (L x) (j2 u x)).trans (congrArg (L x).resid (Eq.symm ?_))
  exact Prod.ext (Prod.ext rfl
      (funext fun _ => pd_clm_comp (project (I := I) a) (hu.differentiable (by decide) x)))
    (funext fun i => funext fun j =>
      pds_clm_comp (l := [i,j]) (project (I := I) a) hu.contDiffAt)

lemma sub_chime (Q : X → LC I ℝ) (u : X → I → ℂ) :
    chime (L-Q) u = chime L u - chime Q u := by
  funext x
  simp only [chime, wc, Function.comp_apply, Pi.sub_apply, map_sub, ← LC.residL_apply,
    sub_apply]

variable {L}

lemma chime_cd (h : ContDiff ℝ m L) (k : ContDiff ℝ n u) (l : m + 2 ≤ n) :
    ContDiff ℝ m (chime L u) :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    wc_cd (toComplexL.contDiff.comp h).contDiffAt k.contDiffAt l

lemma Strand.chime (hu : Strand r T z n u) (per : Per T L)
    (cd : ContDiff ℝ m L) (l : m + 2 ≤ n) : Strand r T z m (chime L u) := by
  refine ⟨hu.rim.lift fun x e => (chime_congr _ e).self_of_nhds.trans ?_, ?_, chime_cd cd hu.cd l⟩
  · rw [chime_zero]; rfl
  · rw [turn_iff, chime_curry]
    exact (turn_iff.mp hu.turn).wcC per.2

lemma Line.wave {L : Hy (X → LC I ℝ)} {z : Hy ℂ} {u : Hy (X → I → ℂ)}
    (hu : c.Line z ∞ u) (per : Ev (Per c.T L)) (cd : Ev (Continuous L)) :
    c.Line z 0 (chime L u) :=
  filter_all _ => (¡hu).chime ¡per (contDiff_zero.mpr ¡cd) (by decide)

end

/-! ## Cube restriction and extension -/

/-- Agreement around the central cube. -/
def Seam {E : Type} (f g : X → E) :=
  ∀ x, sp x ∈ Ha.cube → f =ᶠ[𝓝 x] g

namespace Seam
open SmoothBranching.Extensions

lemma add {u v : X → E} (h : Seam f g) (k : Seam u v) :
    Seam (f + u) (g + v) :=
  fun x hx => (h x hx).add (k x hx)

lemma sub {u v : X → E} (h : Seam f g) (k : Seam u v) :
    Seam (f - u) (g - v) :=
  fun x hx => (h x hx).sub (k x hx)

lemma smul [NormedSpace ℝ E] (h : Seam f g) (R : X → ℝ) :
    Seam (R • f) (R • g) :=
  fun x hx => (h x hx).mono fun y hy => congrArg (R y • ·) hy

lemma wave [Fintype I] {p : Ground (I → ℂ)} {u : X → I → ℂ}
    (h : Seam p.uncurry u) (L : X → LC I ℝ) :
    Seam (wcC (Ground.curry L) p).uncurry (chime L u) := by
  rw [chime_pull]
  exact fun x hx => chime_congr L (h x hx)

lemma grad [NormedSpace ℝ E] (h : Seam f g) : Seam (grad f) (grad g) :=
  fun x hx => (eventually_eventually_nhds.mpr (h x hx)).mono fun _ k => funext fun _ =>
    Filter.EventuallyEq.pds_eq (l := [_]) k

lemma divg [NormedSpace ℝ E] {f g : X → Fin 4 → E}
    (h : Seam f g) : Seam (divg f) (divg g) :=
  fun x hx => (h.grad x hx).mono fun _ hy => congrArg (fun v : Fin 4 → Fin 4 → E => ∑ i, v i i) hy

variable (T) (R : X → ℝ)

lemma dn (h : Seam f g) : dn (cell T) R f = dn (cell T) R g :=
  by
    unfold Storm.dn
    congr 1
    exact setIntegral_congr_fun (compact_cell T).measurableSet
      (fun x hx => by rw [(h x hx.2).self_of_nhds])

lemma xn (h : Seam f g) : xn (cell T) R f = xn (cell T) R g := h.dn T _

lemma zn [NormedSpace ℝ E] (h : Seam f g) : zn (cell T) R f = zn (cell T) R g :=
  congrArg₂ (· + ·) (h.grad.xn T R) ((h.smul (fun x => (R x)⁻¹)).xn T R)

end Seam

section

open Micro (Λ grid grid_sub grid_zero one_le_norm_grid)

def tag (x : V 3) : Λ 3 := (Ha.exists_grid_cube x).choose

lemma tag_mem (x : V 3) : x + grid (tag x) ∈ Ha.cube := (Ha.exists_grid_cube x).choose_spec

/-- Fill out the other copies, to get a field on the torus. -/
def tile (f : X → E) : Ground E :=
  fun t y => f (tx t (y + grid (tag y)))

namespace Inhale.Rim

variable (h : Rim r f) (d : r ≤ 0.3)
include h d

lemma tile_apply (t : ℝ) (y : V 3) {k : Λ 3} (hk : ‖y + grid k‖ < 0.6) :
    tile f t y = f (tx t (y + grid k)) := by
  by_cases e : tag y = k
  · rw [tile, e]
  have big := one_le_norm_grid (sub_ne_zero.mpr e)
  rw [grid_sub, ← add_sub_add_left_eq_sub _ _ y] at big
  have s := big.trans (norm_sub_le ..)
  have t0 := Ha.mem_cube.mp (tag_mem y)
  have z (p : V 3) (hp : 0.3 < ‖p‖) : f (tx t p) = 0 := by
    by_contra a
    have q := (norm_le_rad _).trans ((h _ a).trans d)
    rw [sp_tx] at q
    exact hp.not_ge q
  exact (z _ (by linarith only [s, hk])).trans (z _ (by linarith only [s, t0])).symm

lemma tile_per : (tile f).Per Set.univ := by
  intro t _ y k
  have eq : y + grid k + grid (tag y - k) = y + grid (tag y) := by rw [grid_sub]; abel
  rw [h.tile_apply d _ _ (k := tag y - k), eq]; swap
  · rw [eq]
    exact (Ha.mem_cube.mp (tag_mem y)).trans_lt (by norm_num)
  · rfl

lemma tile_germ {k : Λ 3} (hx : sp x + grid k ∈ Ha.cube) :
    (tile f).uncurry =ᶠ[𝓝 x] fun y => f (y + tx 0 (grid k)) := by
  have b : ‖sp x + grid k‖ < 0.6 := (Ha.mem_cube.mp hx).trans_lt (by norm_num)
  filter_upwards [(continuous_sp.add continuous_const).norm.continuousAt.eventually
    (gt_mem_nhds b)] with y hy
  have eq : y + tx 0 (grid k) = tx (y 0) (sp y + grid k) := by
    nth_rw 1 [← tx_sp y]; rw [← tx_add, add_zero]
  rw [Ground.uncurry_apply, h.tile_apply d _ _ hy, eq]

lemma seam : Seam (tile f).uncurry f := by
  intro x hx
  simpa using h.tile_germ d (x := x) (k := 0) (by simpa using hx)

omit d in
lemma tile_ball : InBall r (tile f) := by
  intro t y hy
  by_contra e
  have k := h (tx t (y + grid (tag y))) e
  exact hy ⟨tag y, by simpa [radius] using k⟩

end Inhale.Rim

namespace Strand

variable [NormedSpace ℝ E] [NormedSpace ℂ E]

lemma tile_cd (h : Strand r T z n f) (d : r ≤ 0.3) :
    ContDiff ℝ n (tile f).uncurry :=
  contDiff_iff_contDiffAt.mpr fun x =>
    (h.cd.comp (contDiff_id.add contDiff_const)).contDiffAt.congr_of_eventuallyEq
      (h.rim.tile_germ d (tag_mem (sp x)))

lemma tile_class {n : ℕ} (h : Strand r T z n f) (d : r ≤ 0.3) :
    (tile f).Class n Set.univ :=
  fun _ _ _ => (h.tile_cd d).contDiffAt

lemma tile_twist (h : Strand r T z n f) : Twist T z (tile f) :=
  fun t => funext fun y => congrFun (turn_iff.mp h.turn t) (y + grid (tag y))

end Strand

end

/-- Space restriction to a single copy. -/
def solo (p : Ground E) : X → E :=
  {x | sp x ∈ Ha.cube}.indicator p.uncurry

variable {p : Ground E}

lemma solo_rim (b : InBall r p) : Rim r (solo p) := by
  intro x hx
  by_contra e
  refine hx (Set.indicator_apply_eq_zero.mpr fun h => b _ _ (Ha.mem_outer.mpr ?_))
  rw [Ha.torRad_eq h]
  exact lt_of_not_ge e

lemma seam_solo (b : InBall r p) (d : r ≤ 0.3) : Seam p.uncurry (solo p) := by
  intro x hx
  by_cases h : radius x ≤ r
  · have i : ‖sp x‖ < 1/2 := ((norm_le_rad _).trans (h.trans d)).trans_lt (by norm_num)
    filter_upwards [continuous_sp.norm.continuousAt.eventually (gt_mem_nhds i)] with y hy
    exact Eq.symm (Set.indicator_of_mem (show sp y ∈ Ha.cube from Ha.mem_cube.mpr hy.le) _)
  rw [radius, ← Ha.torRad_eq hx] at h
  exact (b.eventually (Ha.mem_outer.mpr (lt_of_not_ge h))).trans
    ((solo_rim b).quiet (by rwa [radius, ← Ha.torRad_eq hx])).symm

lemma solo_strand [NormedSpace ℝ E] [NormedSpace ℂ E] {k : ℕ}
    (b : InBall r p) (d : r ≤ 0.3) (tw : Twist T z p) (cd : p.Class k Set.univ) :
    Strand r T z k (solo p) := by
  have h := solo_rim b
  refine ⟨h, ?_, contDiff_iff_contDiffAt.mpr fun x => ?_⟩
  · intro x
    classical
    simp only [solo, Set.indicator, Set.mem_ofPred_eq, sp_add, sp_tx, add_zero]
    split
    · rw [Ground.uncurry_apply, Pi.add_apply, tx_zero, sp_add, sp_tx, add_zero, tw]
      rfl
    · exact (smul_zero _).symm
  · by_cases hx : sp x ∈ Ha.cube
    · exact (cd.at (Set.mem_univ _)).congr_of_eventuallyEq (seam_solo b d x hx).symm
    · refine contDiffAt_const.congr_of_eventuallyEq (h.quiet fun e => hx ?_)
      exact Ha.mem_cube_of_rad (e.trans (d.trans (by norm_num)))

/-! ## Cell estimates -/

abbrev dc (c : Channel I) : Hy ((X → E) → ℝ) := dn (cell c.T) c.R
abbrev xc (c : Channel I) : Hy ((X → E) → ℝ) := xn (cell c.T) c.R
abbrev zc [NormedSpace ℝ E] (c : Channel I) : Hy ((X → E) → ℝ) := zn (cell c.T) c.R

abbrev Cabin (c : Channel I) (x : Hy X) := Ev (x ∈ cell c.T)

section
variable [NormedSpace ℝ E] {f : Hy (X → E)}
variable {b : Budget} {A : Hy ℝ}

/-- Jet bounds restricted to the cell. -/
abbrev Clear (c : Channel I) (b : Budget) (k : Hy ℕ) (A : Hy ℝ) (f : Hy (X → E)) :=
  ∀ x : Hy X, c.Cabin x → JetAt b k A f x

abbrev Crisp (c : Channel I) (b : Budget) (A : Hy ℝ) (f : Hy (X → E)) :=
  ∀ k : ℕ, c.Clear b k A f

lemma shift_jet {k : Hy ℕ} {x y : Hy X} (h : JetAt b k A f (x+y)) :
    JetAt b k A (fun z => f (z+y)) x :=
  ⟨h.cd.mono fun t => t.comp (f := fun z => z + y) x (contDiffAt_id.add contDiffAt_const),
    by simp only [jnorm_comp_add_right]; exact h.bound⟩

lemma Rates.span (r : c.Rates) : Ev (Ground.Span (Set.Icc 0 c.T)) :=
  r.time.mono fun h => .Icc (zero_lt_one.trans_le h)

lemma Rates.width (r : c.Rates) : Ev (c.r ≤ 0.3) :=
  r.rim.mono fun h => h.2.trans (by norm_num)

lemma Rates.clear_iso (r : c.Rates) {p : Hy (Ground E)} {k : Hy ℕ}
    (h : Ev (Seam p.uncurry f)) (cd : Ev (p.Class k Set.univ))
    (iso : p ≲g[b, Ground.Iso k (Set.Icc 0 c.T)] A) : c.Clear b k A f := by
  intro x hx
  exact (iso.iso_jet_class r.span (cd.mono fun t => t.mono (Set.subset_univ _))
      (hx.mono fun t => t.1)).congr
    (filter_all _ => ((¡h) _ (¡hx).2).symm)

variable [NormedSpace ℂ E] {z : Hy ℂ}

lemma Line.seam (h : c.Line z n f) (r : c.Rates) :
    Ev (Seam (tile f).uncurry f) :=
  filter_all _ => (¡h).rim.seam ¡r.width

lemma Line.iso (h : c.Line z n f) (r : c.Rates) {k : Hy ℕ} (t : c.Clear b k A f) :
    tile f ≲g[b, Ground.Iso k (Set.Icc 0 c.T)] A := by
  refine GBound.iso_of_jet r.span fun x hx => ?_
  have y : c.Cabin (x + tx 0 (Micro.grid (tag (sp x)))) := by
    filter_upwards [hx] with _ hx
    constructor
    · rwa [Pi.add_apply, tx_zero, add_zero]
    · rw [sp_add, sp_tx]; exact tag_mem _
  exact (shift_jet (t _ y)).congr
    (filter_all _ => (¡h).rim.tile_germ ¡r.width (tag_mem (sp x)))

lemma Thread.ballast (h : c.Thread z f) (r : c.Rates) (t : c.Crisp c.W.poly 1 f) :
    Ballast c.W.K c.T (tile f) :=
  fun k => (h k).iso r (t k)

end

variable [Fintype I] {z : Hy ℂ}
local notation "CField" => Hy (X → I → ℂ)

variable {f : Hy (X → I → ℂ)} {p : Hy (Ground (I → ℂ))}

lemma Thread.player (h : c.Thread z f) (r : c.Rates) :
    Player c.r c.T z (tile f) where
  cd k := filter_all _ => (¡(h k)).tile_class ¡r.width
  per := filter_all _ => (¡(h 0)).rim.tile_per ¡r.width
  twist := (h 0).mono fun t => t.tile_twist
  ball := (h 0).mono fun t => t.rim.tile_ball

lemma Rates.thread (r : c.Rates) (h : Player c.r c.T z p) : c.Thread z (solo p) :=
  fun k => filter_all _ => solo_strand ¡h.ball ¡r.width ¡h.twist ¡(h.cd k)

lemma Rates.seam (r : c.Rates) (h : Player c.r c.T z p) :
    Ev (Seam p.uncurry (Channel.solo p)) :=
  filter_all _ => seam_solo ¡h.ball ¡r.width

/-! ## Comparison waves -/

/-- Transferred estimates from a single comparison wave. `mist`: its
residual is tame, i.e., has jet bounds through each standard order at
subpower losses, here even relative to the X estimate. -/
structure Drift (c : Channel I) (z : Hy ℂ) (L : Hy (X → LC I ℝ))
    (f u : CField) : Prop where
  thread : c.Thread z u
  energy : c.zc u ≲[c.W.sub] c.dc f
  short (J : Hy (X → Fin 4 → I → ℂ)) : Ev (Strand 0.3 c.T z 1 J) →
    c.xc u ≲[c.W.sub] c.dc (c.R • (f - divg J)) + c.dc J
  mist : c.Crisp c.W.sub (c.xc u) (chime L u - f)
  poly : c.Crisp c.W.poly 1 f → c.Crisp c.W.poly 1 u

lemma Rates.drift (r : c.Rates) (hf : c.Thread z f) {u : Hy (Ground (I → ℂ))}
    {L : Hy (X → LC I ℝ)}
    (h : Wake c.W.K c.r c.T z c.R (Ground.curry L) (tile f) u) :
    c.Drift z L f (solo u) := by
  have su := r.seam h.toPlayer
  have sf := (hf 0).seam r
  have ex : Ev (xn (cell c.T) c.R u.uncurry = c.xc (solo u)) := su.mono fun t => t.xn ..
  refine ⟨r.thread h.toPlayer, ?_, ?_, ?_, ?_⟩
  · have ez : Ev (zn (cell c.T) c.R u.uncurry = c.zc (solo u)) := su.mono fun t => t.zn ..
    have ed : Ev (dn (cell c.T) c.R (tile f).uncurry = c.dc f) := sf.mono fun t => t.dn ..
    ugrow [h.zn_le, ez, ed]
  · intro J j
    have b := h.short (tile J) (j.mono fun t => t.tile_class (n := 1) le_rfl)
      (j.mono fun t => t.rim.tile_per le_rfl) (j.mono fun t => t.tile_twist)
    have sj : Ev (Seam (tile J).uncurry J) := j.mono fun t => t.rim.seam le_rfl
    have ed : Ev
        (dn (cell c.T) c.R (c.R • ((tile f).uncurry - divg (tile J).uncurry)) +
            dn (cell c.T) c.R (tile J).uncurry =
          c.dc (c.R • (f - divg J)) + c.dc J) :=
      filter_all _ => congrArg₂ (· + ·)
        ((((¡sf).sub (¡sj).divg).smul _).dn ..) ((¡sj).dn ..)
    ugrow [b, ed, ex]
  · intro k x hx
    refine (r.clear_iso ?_ ?_ (h.iso k) x hx).mono (by ugrow [ex])
    · exact filter_all _ => ((¡su).wave L).sub ¡sf
    · have e : (k : ℕ∞ω) ≤ ∞ := by rw [← WithTop.coe_natCast]; exact WithTop.coe_le_coe.mpr le_top
      exact h.smooth.mono fun sm _ _ _ => (sm.of_le e).contDiffAt
  · exact fun pf k => r.clear_iso su (h.cd k) (h.poly (hf.ballast r pf) k)

lemma Link.wind (l : c.Link z) (hf : c.Thread z f) :
    ∃ u v : CField, c.Drift z c.Q f u ∧ c.Drift z c.Q₀ f v ∧
      c.xc (u - v) ≲[c.W.sub] c.W.a^5 * c.dc f := by
  obtain ⟨u, v, hu, hv, g⟩ := l.gale (tile f) (hf.player l.toRates)
  refine ⟨_, _, l.drift hf hu, l.drift hf hv, ?_⟩
  specialize g (c.W.a^5) (fun x hx => ?_)
  · simp only [Ground.uncurry_curry]
    apply l.contrast
    filter_upwards [hx] with _ h
    have k := h.2
    rwa [Ha.mem_outer, Ha.torRad_eq h.1.2, not_lt] at k
  have d : Ev (dn (cell c.T) c.R (tile f).uncurry = c.dc f) :=
    ((hf 0).seam l.toRates).mono fun t => t.dn ..
  have x : Ev (xn (cell c.T) c.R (u - v).uncurry = c.xc (solo u - solo v)) :=
    filter_all _ => ((¡(l.seam hu.toPlayer)).sub ¡(l.seam hv.toPlayer)).xn ..
  ugrow [g, d, x]

/-! ## Returning to the torus -/

lemma Rates.harvest (r : c.Rates)
    (h : ∀ f : CField, c.Thread z f → Ev (c.dc f ≤ 1) →
      ∃ u s : CField, c.Line z ∞ u ∧ c.Line z ∞ s ∧ c.Crisp c.W.sub 1 s ∧
        c.zc u ≲[c.W.poly] 1 ∧
        Ev (c.xc u + c.dc (chime c.P u + s - f) ≤ (Real.log c.W.K)⁻¹)) :
    Rough c.W.K c.T z c.r c.R (Ground.curry c.P) := by
  intro p hp le
  have seam := r.seam hp
  obtain ⟨u, s, tu, ts, crisp, cost, tiny⟩ := h (solo p) (r.thread hp)
    (filter_all _ => ((¡seam).dn c.T c.R).symm.le.trans ¡le)
  have su := tu.seam r
  have ss := ts.seam r
  refine ⟨tile u, tile s, tu.thread.player r, ts.thread.player r,
    filter_all _ => (¡ts).tile_cd ¡r.width, fun k => ts.iso r (crisp k), ?_, ?_⟩
  · have z : Ev (zn (cell c.T) c.R (tile u).uncurry = c.zc u) :=
      su.mono fun t => t.zn ..
    ugrow [z, cost]
  · filter_upwards [seam, su, ss, tiny] with _ seam su ss ht
    exact (congrArg₂ (· + ·) (su.xn c.T c.R)
      ((((su.wave c.P).add ss).sub seam).dn c.T c.R)).le.trans ht

end

/-! ## Second part -/

open Filter MeasureTheory
open WJ Stab.Laser Ultra
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open Storm

variable {E I : Type} {c : Channel I}
variable [NormedAddCommGroup E]

open Stab.Laser.Focus (X radius)

/-! ## Internal costs -/

structure Soil (R : X → ℝ) : Prop where
  cont : Continuous R
  pos (x) : 0 < R x

lemma Rates.soil (r : c.Rates) : Ev (Soil c.R) :=
  filter_all _ => ⟨¡r.cont, ¡r.pos_all⟩

section
variable {R : X → ℝ} {T : ℝ} {f g : X → E}

lemma Soil.inv (h : Soil R) : Soil (fun x => (R x)⁻¹) :=
  ⟨h.cont.inv₀ fun x => (h.pos x).ne', fun x => inv_pos.mpr (h.pos x)⟩

lemma dn_zero : dn (cell T) R (0 : X → E) = 0 := by simp [dn]
lemma xn_zero : xn (cell T) R (0 : X → E) = 0 := dn_zero

section
variable [NormedSpace ℝ E]

lemma zn_zero : zn (cell T) R (0 : X → E) = 0 := by
  have a : grad (0 : X → E) = 0 := funext fun _ => funext fun i => pds_zero (l := [i])
  simp only [zn, a, xn_zero, Pi.zero_apply, smul_zero, zero_add]
  exact xn_zero

lemma Soil.dn_add (h : Soil R) (hf : Continuous f) (hg : Continuous g) :
    dn (cell T) R (f + g) ≤ dn (cell T) R f + dn (cell T) R g :=
  Storm.dn_add (compact_cell _) h.cont.continuousOn (fun _ _ => (h.pos _).le)
    hf.continuousOn hg.continuousOn

lemma Soil.xn_add (h : Soil R) (hf : Continuous f) (hg : Continuous g) :
    xn (cell T) R (f + g) ≤ xn (cell T) R f + xn (cell T) R g :=
  h.inv.dn_add hf hg

def stricter (R : X → ℝ) (f : X → E) := fun x => (R x)⁻¹ • f x

lemma Soil.strict_cont (h : Soil R) (hf : Continuous f) : Continuous (stricter R f) :=
  h.inv.cont.smul hf

lemma Soil.zn_add (h : Soil R) (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    zn (cell T) R (f + g) ≤ zn (cell T) R f + zn (cell T) R g := by
  have a : grad (f + g) = grad f + grad g :=
    funext fun _ => grad_add (hf.differentiable (by decide) _) (hg.differentiable (by decide) _)
  have b : (fun x => (R x)⁻¹ • (f + g) x) = stricter R f + stricter R g :=
    funext fun _ => smul_add ..
  rw [zn, zn, zn, a, b, add_add_add_comm]
  exact add_le_add (h.xn_add (Inhale.grad_cont hf) (Inhale.grad_cont hg))
    (h.xn_add (h.strict_cont hf.continuous) (h.strict_cont hg.continuous))

lemma Soil.price (h : Soil R) (f : X → E) :
    xn (cell T) R f = dn (cell T) R (stricter R f) := by
  have e (x) : (R x)⁻¹ * ‖f x‖ ^ 2 = R x * ‖stricter R f x‖ ^ 2 := by
    rw [stricter, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    field_simp [(h.pos x).ne']
  simp only [xn, dn, e]

end

section
variable [NormedSpace ℂ E] {a : ℂ}

lemma dn_rot (ha : ‖a‖ = 1) (f : X → E) : dn (cell T) R (a • f) = dn (cell T) R f := by
  simp only [dn, Pi.smul_apply, norm_smul, ha, one_mul]

lemma xn_rot (ha : ‖a‖ = 1) (f : X → E) : xn (cell T) R (a • f) = xn (cell T) R f :=
  dn_rot ha _

lemma zn_rot [NormedSpace ℝ E] (ha : ‖a‖ = 1) (f : X → E) :
    zn (cell T) R (a • f) = zn (cell T) R f := by
  have b : grad (a • f) = a • grad f :=
    funext fun _ => funext fun i => congrFun (pds_complex_smul _ _ [i]) _
  have c : (fun x => (R x)⁻¹ • (a • f) x) = a • stricter R f :=
    funext fun _ => smul_comm ..
  rw [zn, b, c, xn_rot ha, xn_rot ha]; rfl

end
end

/-! ## Passing between costs and majorants -/

variable {f g : Hy (X → E)} {A : Hy ℝ}

lemma dc_nonneg (c : Channel I) (f : Hy (X → E)) : Ev (0 ≤ c.dc f) :=
  .of_forall (dn_nonneg ..)
lemma xc_nonneg (c : Channel I) (f : Hy (X → E)) : Ev (0 ≤ c.xc f) :=
  .of_forall (xn_nonneg ..)
lemma zc_nonneg [NormedSpace ℝ E] (c : Channel I) (f : Hy (X → E)) : Ev (0 ≤ c.zc f) :=
  .of_forall (zn_nonneg ..)

lemma cell_meas (c : Channel I) : Ev (MeasurableSet (cell c.T)) :=
  .of_forall (compact_cell _).measurableSet

open Gauge (L1)

namespace Rates

variable (r : c.Rates)
include r

lemma dc_major (hf : Ev (Continuous f)) :
    c.Rings fun x M => c.Cabin x → c.R x ^ 2 * ‖f x‖ ≲ M * c.dc f := by
  apply (Major.restrict_iff c.cell_meas).mp
  have w : (fun x => c.R x * ‖f x‖^2) ≲g[L1 (volume.restrict (cell c.T))] c.dc f ^ 2 := by
    apply GBound.lof_integral
    · exact filter_all _ =>
        ((¡r.cont).mul ((¡hf).norm.pow 2)).norm.continuousOn.integrableOn_compact (compact_cell _)
    · rw [Budget.bound_base]; apply Bound.of_ev_eq
      filter_upwards [r.pos_all] with _ p
      have nn (x) : 0 ≤ c.R x * ‖f x‖^2 := mul_nonneg (p x).le (sq_nonneg _)
      simp only [Real.norm_of_nonneg (nn _), dc, dn, Real.sq_sqrt (integral_nonneg nn)]
  majorize [w.major1] with x M hx
  ugrow [hx, r.pos x]

lemma dc_of
    (h : c.Rings fun x M => c.Cabin x → c.R x ^ 2 * ‖f x‖ ≲[c.W.sub] M * A) :
    c.dc f ≲[c.W.sub] A := by
  have w : (fun x => c.R x * ‖f x‖^2) ≲g[c.W.sub, L1 (volume.restrict (cell c.T))] A ^ 2 := by
    apply gbound_major_one.mpr
    majorize [(Major.restrict_iff c.cell_meas).mpr h] with x M hx
    ugrow [hx, r.pos x]
  unfold dc dn
  ugrow [w.lintegral_real]

lemma dc_little
    (h : c.Rings fun x M => c.Cabin x → c.R x ^ 2 * ‖f x‖ ≺₀[c.W.sub] M * A) :
    c.dc f ≺₀[c.W.sub] A := by
  have w : (fun x => c.R x * ‖f x‖^2) ≺₀g[c.W.sub, L1 (volume.restrict (cell c.T))] A ^ 2 := by
    apply gbound_major_one.mpr
    majorize [(Major.restrict_iff c.cell_meas).mpr h] with x M hx
    ugrow [hx, r.pos x]
  unfold dc dn
  ugrow [w.lintegral_real]

variable [NormedSpace ℝ E]

lemma strict_point (f : Hy (X → E)) (x : Hy X) :
    Ev (‖stricter c.R f x‖ = (c.R x)⁻¹ * ‖f x‖) := by
  filter_upwards [r.pos x] with _ p
  rw [stricter, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr p.le)]

lemma strict_cont (hf : Ev (Continuous f)) : Ev (Continuous (stricter c.R f)) :=
  filter_all _ => (¡r.soil).strict_cont ¡hf

lemma price (f : Hy (X → E)) : Ev (c.xc f = c.dc (stricter c.R f)) :=
  r.soil.mono fun t => t.price _

lemma xc_major (hf : Ev (Continuous f)) :
    c.Rings fun x M => c.Cabin x → c.R x * ‖f x‖ ≲ M * c.xc f := by
  roll_maj [r.dc_major (r.strict_cont hf)] with x M b hx
  ugrow [b hx, r.strict_point f x, r.price f, r.pos x]

lemma xc_of (h : c.Rings fun x M => c.Cabin x → c.R x * ‖f x‖ ≲[c.W.sub] M * A) :
    c.xc f ≲[c.W.sub] A := by
  have k : c.dc (stricter c.R f) ≲[c.W.sub] A := by
    apply r.dc_of
    roll_maj [h] with x M b hx
    ugrow [b hx, r.strict_point f x, r.pos x]
  ugrow [k, r.price f]

lemma zc_major (hf : Ev (ContDiff ℝ 1 f)) :
    c.Rings fun x M => c.Cabin x →
      (‖f x‖ ≲ M * c.zc f) ∧ c.R x * ‖grad f x‖ ≲ M * c.zc f := by
  have a : Ev (Continuous f) := hf.mono fun t => t.continuous
  have b : Ev (Continuous (grad f)) := hf.mono fun t => Inhale.grad_cont t
  roll_maj [r.xc_major (r.strict_cont a), r.xc_major b] with x M p q hx
  have k : Ev (c.zc f = c.xc (grad f) + c.xc (stricter c.R f)) := .of_forall rfl
  ugrow [p hx, q hx, k, r.strict_point f x, r.pos x,
    c.xc_nonneg (grad f), c.xc_nonneg (stricter c.R f)]

lemma zc_of (h : c.Rings fun x M => c.Cabin x →
      (‖f x‖ ≲[c.W.sub] M * A) ∧ c.R x * ‖grad f x‖ ≲[c.W.sub] M * A) :
    c.zc f ≲[c.W.sub] A := by
  have a : c.xc (grad f) ≲[c.W.sub] A := by
    apply r.xc_of
    roll_maj [h] with x M p hx
    exact (p hx).2
  have b : c.xc (stricter c.R f) ≲[c.W.sub] A := by
    apply r.xc_of
    roll_maj [h] with x M p hx
    ugrow [p hx, r.strict_point f x, r.pos x]
  change c.xc (grad f) + c.xc (stricter c.R f) ≲[c.W.sub] A
  ugrow [a, b]

lemma xc_zc (hf : Ev (ContDiff ℝ 1 f)) : c.xc f ≲[c.W.sub] c.zc f := by
  apply r.xc_of
  roll_maj [r.zc_major hf] with x M p hx
  ugrow [p hx, r.bound x]

lemma dc_triangle (hf : Ev (Continuous f)) (hg : Ev (Continuous g)) :
    c.dc (f + g) ≲ c.dc f + c.dc g := by
  have k : Ev (c.dc (f + g) ≤ c.dc f + c.dc g) :=
    filter_all _ => (¡r.soil).dn_add ¡hf ¡hg
  ugrow [k, c.dc_nonneg (f + g)]

lemma xc_triangle (hf : Ev (Continuous f)) (hg : Ev (Continuous g)) :
    c.xc (f + g) ≲ c.xc f + c.xc g := by
  have k : Ev (c.xc (f + g) ≤ c.xc f + c.xc g) :=
    filter_all _ => (¡r.soil).xn_add ¡hf ¡hg
  ugrow [k, c.xc_nonneg (f + g)]

lemma zc_triangle (hf : Ev (ContDiff ℝ 1 f)) (hg : Ev (ContDiff ℝ 1 g)) :
    c.zc (f + g) ≲ c.zc f + c.zc g := by
  have k : Ev (c.zc (f + g) ≤ c.zc f + c.zc g) :=
    filter_all _ => (¡r.soil).zn_add ¡hf ¡hg
  ugrow [k, c.zc_nonneg (f + g)]

end Rates

namespace Rates

variable (r : c.Rates)
include r

lemma cabin_size {x : Hy X} (h : c.Cabin x) : ‖x‖ ≲[c.W.sub] 1 := by
  have t : Ev (‖x‖ ≤ c.T) := by
    filter_upwards [h, r.time] with _ hx ht
    nth_rw 1 [← tx_sp x]
    rw [norm_tx, Real.norm_eq_abs, abs_of_nonneg hx.1.1]
    exact max_le hx.1.2 ((Ha.mem_cube.mp hx.2).trans ((by norm_num : (1:ℝ)/2 ≤ 1).trans ht))
  ugrow [t, r.size]

lemma cabin_unit :
    c.Rings fun x M => c.Cabin x → c.R x ^ 2 ≲[c.W.sub] M := by
  majorize [yard_unit c] with x M k hx
  ugrow [k (r.cabin_size hx), r.pos x, r.bound x]

lemma dc_sup (h : ∀ x : Hy X, c.Cabin x → ‖f x‖ ≲[c.W.sub] A) :
    c.dc f ≲[c.W.sub] A := by
  apply r.dc_of
  roll_maj [r.cabin_unit] with x M p hx
  ugrow [p hx, h x hx]

lemma zc_sup [NormedSpace ℝ E]
    (h : ∀ x : Hy X, c.Cabin x →
      (‖f x‖ ≲[c.W.sub] A) ∧ ‖grad f x‖ ≲[c.W.sub] A) :
    c.zc f ≲[c.W.sub] c.W.K^2 * A := by
  apply r.zc_of
  roll_maj [r.cabin_unit] with x M p hx
  ugrow [p hx, h x hx, r.floor x, r.bound x, c.W.K_pos]

end Rates

/-! ## Time shifts -/

def τ (T : ℝ) (n : ℤ) : X := tx (n*T) 0

lemma τ_add (T : ℝ) (m n : ℤ) : τ T (m+n) = τ T m + τ T n := by
  simp only [τ, ← tx_add, Int.cast_add, add_mul, add_zero]

lemma τ_time (T : ℝ) (n : ℤ) (x : X) : (x + τ T n) 0 = x 0 + n*T := by
  rw [Pi.add_apply, τ, tx_zero]

lemma τ_sp (T : ℝ) (n : ℤ) (x : X) : sp (x + τ T n) = sp x := by
  rw [sp_add, τ, sp_tx, add_zero]

lemma Per.shift {E : Type} {T : ℝ} {f : X → E} (h : Per T f) (n : ℤ) (x : X) :
    f (x + τ T n) = f x := by
  nth_rw 1 [← tx_sp (x + τ T n)]
  rw [τ_time, τ_sp]
  simpa only [zsmul_eq_mul, Ground.curry_apply, tx_sp] using congrFun (h.2.zsmul n (x 0)) (sp x)

lemma Rings.shifts {p : Hy X → Hy ℝ → Prop} (h : c.Rings p)
    (r : c.Rates) (per : Ev (Per c.T c.R))
    {s : Hy (Finset ℤ)} (few : ↑s.card ≲[c.W.sub] 1) :
    c.Rings fun x M => ∀ n : Hy ℤ, Ev (n ∈ s) →
      ∃ N : Hy ℝ, N ≲[c.W.sub] M ∧ p (x + τ c.T n) N := by
  obtain ⟨g, w, hg, hw, hp⟩ := h
  let u : Hy (X → ℝ) := ∑ n ∈ s, fun x => ‖w (x + τ c.T n)‖
  have b : u ≲g[c.W.sub, L1 volume] 1 := by
    refine ⟨↑s.card, ?_, few⟩
    filter_upwards [hw] with _ hw
    rw [show (s.card:ℝ) = ∑ _n ∈ s, (1:ℝ) by simp]
    exact Gauge.L_valid.sum fun _ _ => (hw.lmp (measurePreserving_add_right ..)).lnorm
  have gg : Ev (∀ᵐ x, ∀ n ∈ s, g (x + τ c.T n)) := by
    filter_upwards [hg] with _ hg
    rw [eventually_all_finset]
    exact fun _ _ => (measurePreserving_add_right ..).quasiMeasurePreserving.ae hg
  majorize [b.major1, Major.ae gg] with x M hu good n hn
  have gx : Ev (g (x + τ c.T n)) := filter_all _ => (¡good) _ ¡hn
  refine ⟨_, ?_, hp _ √‖u x‖ gx (.of_forall (Real.sqrt_nonneg _)) ?_⟩
  · have e : Ev (c.R (x + τ c.T n) = c.R x) := per.mono fun t => t.shift ..
    ugrow [hu, e, r.pos x]
  · have a : Ev (‖w (x + τ c.T n)‖ ≤ u x) := by
      filter_upwards [hn] with _ hn
      dsimp only [u]
      rw [Finset.sum_apply]
      exact Finset.single_le_sum (f := fun i => ‖w (x + τ c.T i)‖) (fun _ _ => norm_nonneg _) hn
    ugrow [a]

variable {x : Hy X} {z : Hy ℂ}

lemma Rates.center (r : c.Rates) (t : Ev (x 0 ≤ 3*c.T)) (p : Ev (sp x ∈ Ha.cube)) :
    ∃ n : Hy ℤ, Ev (-3 ≤ n) ∧ c.Cabin (x + τ c.T n) := by
  suffices Ev (∃ n : ℤ, -3 ≤ n ∧ x + τ c.T n ∈ cell c.T) by
    obtain ⟨n, hn⟩ := ev_exists.mp this
    exact ⟨n, hn.left, hn.right⟩
  filter_upwards [r.time, t, p] with _ time t p
  have pos := zero_lt_one.trans_le time
  obtain ⟨n, h⟩ := (existsUnique_add_zsmul_mem_Ico pos (x 0) 0).exists
  rw [zsmul_eq_mul, zero_add] at h
  refine ⟨n, ?_, ?_, ?_⟩
  · have a : (-3:ℝ) ≤ n := le_of_mul_le_mul_right (by linarith only [t, h.1]) pos
    exact_mod_cast a
  · rw [τ_time]; exact ⟨h.1, h.2.le⟩
  · rwa [τ_sp]

lemma jet_spin [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    {k : Hy ℕ} {b : Budget} (h : JetAt b k A f x) (s : ‖z‖ ≲[b] 1) :
    JetAt b k A (z • f) x := by
  have t : ‖ContinuousLinearMap.lsmul ℝ (E := E) ℂ z‖ ≲[b] 1 := by vgrow [s]
  exact (h.clm_comp t).mono (by ugrow [])

variable [Fintype I]

namespace Link

variable (l : c.Link z)
include l

lemma perR : Ev (Per c.T c.R) := l.weight.mono fun t => ⟨t.per, t.time⟩

lemma R_shift (x : Hy X) (n : Hy ℤ) : Ev (c.R (x + τ c.T n) = c.R x) :=
  l.perR.mono fun t => t.shift ..

lemma nz : Ev (z ≠ 0) := l.twist.mono fun t => norm_pos_iff.mp (zero_lt_one.trans_le t)

lemma cost_shift (m : ℤ) {n : Hy ℤ} (h : Ev (m ≤ n)) : ‖z^(-n)‖ ≲[c.W.sub] 1 := by
  obtain ⟨p, hp⟩ := exists_nat_ge (-m)
  have k : Ev (‖z^(-n)‖ ≤ ‖z‖^p) := by
    filter_upwards [h, l.twist] with _ h tw
    rw [norm_zpow, ← zpow_natCast]
    exact zpow_le_zpow_right₀ tw ((neg_le_neg h).trans hp)
  have a : ‖z‖^p ≲[c.W.sub] 1 := by simpa only [one_pow] using l.cost.pow p
  ugrow [k, a]

variable [NormedSpace ℂ E]

lemma turn_eq (hf : Ev (Turn c.T z f)) (n : Hy ℤ) :
    Ev (f = z^(-n) • (fun x => f (x + τ c.T n))) := by
  filter_upwards [hf, l.nz] with _ hf nz
  funext x
  rw [Pi.smul_apply, τ, hf.int nz n x, zpow_neg, inv_smul_smul₀ (zpow_ne_zero _ nz)]

lemma reach [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    {m : ℕ∞ω} (hf : c.Line z m f)
    {b : Budget} (bigger : c.W.sub ≤ b) {k : Hy ℕ}
    (h : c.Clear b k A f) (t : Ev (x 0 ≤ 3*c.T)) :
    JetAt b k A f x := by
  by_cases p : Ev (sp x ∈ Ha.cube)
  · obtain ⟨n, w, hx⟩ := l.center t p
    refine (jet_spin (shift_jet (h _ hx)) ((l.cost_shift _ w).mono bigger)).congr ?_
    exact (l.turn_eq hf.turn n).mono fun e => .of_forall (congrFun e)
  · apply JetAt.zero.congr
    filter_upwards [ev_not.mpr p, hf, l.width] with _ p hf w
    exact hf.rim.quiet fun a => p (Ha.mem_cube_of_rad ((a.trans w).trans (by norm_num)))

end Link

abbrev Deck (c : Channel I) (x : Hy X) :=
  Ev (|x 0| ≤ 3 * c.T ∧ sp x ∈ Ha.cube)

namespace Link

variable (l : c.Link z) [NormedSpace ℂ E]
include l

lemma deck (j : ℕ) (hf : Ev (Turn c.T z f))
    (h : c.Rings fun x M => c.Cabin x → c.R x ^ j * ‖f x‖ ≲[c.W.sub] M * A) :
    c.Rings fun x M => c.Deck x → c.R x ^ j * ‖f x‖ ≲[c.W.sub] M * A := by
  let s := Finset.Icc (-3:ℤ) 4
  have few : ↑s.card ≲[c.W.sub] 1 := by ugrow []
  roll_maj [Rings.shifts h l.toRates l.perR few] with x M p hx
  obtain ⟨n, w, b⟩ := l.center (hx.mono fun d => (le_abs_self _).trans d.1) hx.right
  have k : Ev (n ∈ s) := by
    filter_upwards [w, hx, b, l.time] with _ w hx b time
    have t := b.1.2
    rw [τ_time] at t
    have a : (n:ℝ) ≤ 4 := le_of_mul_le_mul_right
      (by linarith only [t, (abs_le.mp hx.1).1]) (zero_lt_one.trans_le time)
    exact Finset.mem_Icc.mpr ⟨w, by exact_mod_cast a⟩
  obtain ⟨N, m, q⟩ := p n k
  have e : Ev (c.R x ^ j * ‖f x‖ =
      ‖z^(-n)‖ * (c.R (x + τ c.T n)^j * ‖f (x + τ c.T n)‖)) := by
    filter_upwards [l.turn_eq hf n, l.R_shift x n] with _ turn r
    rw [congrFun turn x, Pi.smul_apply, norm_smul, r, mul_left_comm]
  ugrow [e, q b, m, l.cost_shift _ w]

variable [NormedSpace ℝ E] {m : ℕ∞ω}

lemma dc_deck (hf : c.Line z m f) :
    c.Rings fun x M => c.Deck x → c.R x ^ 2 * ‖f x‖ ≲[c.W.sub] M * c.dc f := by
  apply l.deck _ hf.turn
  roll_maj [l.dc_major hf.cont] with x M p hx
  ugrow [p hx]

lemma xc_deck (hf : c.Line z m f) :
    c.Rings fun x M => c.Deck x → c.R x * ‖f x‖ ≲[c.W.sub] M * c.xc f := by
  have h := l.deck (A := c.xc f) 1 hf.turn (by
    roll_maj [l.xc_major hf.cont] with x M p hx
    ugrow [p hx])
  simpa only [pow_one] using h

lemma zc_deck (hf : c.Line z ∞ f) :
    c.Rings fun x M => c.Deck x →
      (‖f x‖ ≲[c.W.sub] M * c.zc f) ∧ c.R x * ‖grad f x‖ ≲[c.W.sub] M * c.zc f := by
  have p := l.zc_major (hf.thread 1).cd
  have turn : Ev (Turn c.T z (grad f)) := hf.turn.mono fun t => t.grad
  have a := l.deck (A := c.zc f) 0 hf.turn (by
    roll_maj [p] with x M q hx
    ugrow [q hx])
  have b := l.deck (A := c.zc f) 1 turn (by
    roll_maj [p] with x M q hx
    ugrow [q hx])
  roll_maj [a, b] with x M a b hx
  ugrow [a hx, b hx]

end Link

/-! ## Precision

Auxiliary regularization to arbitrary accuracy. Here the starting fields
have internal regularity through each *fixed* order, and we arrange internal
smoothness. Choosing this precision after seeing coefficients avoids
introducing any high-derivative coefficient assumptions. -/

namespace Inhale

variable [NormedSpace ℝ E] {F : ℝ → X → E} {k : ℕ}

lemma joint_fd {m n : ℕ∞ω} (h : ContDiff ℝ m (Function.uncurry F)) (le : n + 1 ≤ m) :
    ContDiff ℝ n (Function.uncurry fun t => fderiv ℝ (F t)) :=
  ContDiff.fderiv (f := fun p : ℝ × X => F p.1)
    (h.comp (contDiff_fst.fst.prodMk contDiff_snd)) contDiff_snd le

lemma joint_pd {m n : ℕ∞ω} (h : ContDiff ℝ m (Function.uncurry F))
    (le : n + 1 ≤ m) (i : Fin 4) :
    ContDiff ℝ n (Function.uncurry fun t => pd i (F t)) :=
  (joint_fd h le).clm_apply contDiff_const

lemma joint_j2 (h : ContDiff ℝ (k+2) (Function.uncurry F)) :
    ContDiff ℝ k (Function.uncurry fun t => j2 (F t)) := by
  have a (i) : ContDiff ℝ (k+1) (Function.uncurry fun t => pd i (F t)) :=
    joint_pd h (by rw [add_assoc]; norm_num) i
  exact ((h.of_le (le_self_add ..)).prodMk
      (contDiff_pi.mpr fun i => (a i).of_le (le_self_add ..))).prodMk
    (contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => joint_pd (a j) le_rfl i)

lemma joint_chime {L : X → LC I ℝ} {u : ℝ → X → I → ℂ}
    (d : ContDiff ℝ k L) (h : ContDiff ℝ (k+2) (Function.uncurry u)) :
    ContDiff ℝ k (Function.uncurry fun t => chime L (u t)) := by
  have a : ContDiff ℝ k (fun p : ℝ × X => toComplexL (L p.2)) :=
    (toComplexL.contDiff.comp d).comp contDiff_snd
  have b := LC.resid_cd.comp (a.prodMk (joint_j2 h))
  exact b

lemma joint_jet (h : ContDiff ℝ k (Function.uncurry F)) :
    Continuous (fun p : ℝ × X => jnorm k (F p.1) p.2) := by
  induction k generalizing E with
  | zero => simp only [jnorm_zero]; exact h.continuous.norm
  | succ k ih =>
    simp only [jnorm_succ']
    have a : ContDiff ℝ k (Function.uncurry fun t => fderiv ℝ (F t)) :=
      joint_fd h (by simp)
    have b := ih a
    exact h.continuous.norm.max b

def Spot (T : ℝ) (k : ℕ) (e : ℝ) (g : X → E) :=
  ContDiff ℝ k g ∧ ∀ x ∈ cell T, jnorm k g x ≤ e

lemma spot (h : ContDiff ℝ k (Function.uncurry F)) {g : X → E} (eq : F 0 = g)
    (T : ℝ) {e : ℝ} (pos : 0 < e) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Spot T k e (F t - g) := by
  subst g
  have d : ContDiff ℝ k (Function.uncurry fun t => F t - F 0) :=
    h.sub (h.comp ((contDiff_const (c := 0)).prodMk contDiff_snd))
  obtain ⟨u, v, ou, -, uh, vh, sub⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0:ℝ))) (compact_cell T)
    (isOpen_lt (joint_jet d) (continuous_const (y := e))) (by
      rintro ⟨t,x⟩ ⟨rfl,_⟩
      change jnorm k (F 0 - F 0) x < e
      rwa [sub_self, jnorm_zero_fun])
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ou.mem_nhds (uh rfl))] with t ht
  refine ⟨d.comp ((contDiff_const (c := t)).prodMk contDiff_id), fun x hx => ?_⟩
  have q := sub (show (t,x) ∈ u ×ˢ v from ⟨ht,vh hx⟩)
  change jnorm k (F t - F 0) x < e at q
  exact q.le

lemma polish {u : X → I → ℂ} {r T : ℝ} {z : ℂ} {j : ℕ}
    (d : 0.12 ≤ r ∧ r ≤ 0.13) (h : Strand r T z (j+2) u) (L : X → LC I ℝ)
    {e : ℝ} (pos : 0 < e) :
    ∃ v : X → I → ℂ, ∀ k ≤ j, Strand r T z ∞ v ∧ Spot T k e (v-u) ∧
      (ContDiff ℝ k L → Spot T k e (chime L v - chime L u)) := by
  have le : (j : ℕ∞ω) + 2 ≤ ∞ := by
    rw [← Nat.cast_ofNat, ← Nat.cast_add, ← WithTop.coe_natCast]
    exact WithTop.coe_le_coe.mpr le_top
  let v (t : ℝ) := blend t u
  have c : ContDiff ℝ (j+2) (Function.uncurry v) := blend_joint le h.cd
  have eq : v 0 = u := blend_zero _
  have close : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ k ≤ j, Spot T k e (v t-u) ∧
      (ContDiff ℝ k L → Spot T k e (chime L (v t) - chime L u)) := by
    apply (eventually_all_finite (Set.finite_Iic j)).mpr
    intro k hk
    have c' : ContDiff ℝ (k+2) (Function.uncurry v) := c.of_le (by gcongr; exact hk)
    refine (spot (k := k) (c'.of_le (le_self_add ..)) eq T pos).and ?_
    rw [eventually_imp_distrib_left]
    intro dL
    exact spot (joint_chime dL c') (congrArg (chime L) eq) T pos
  obtain ⟨t, ht, lo, hi⟩ := (close.and
    (Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 0.0001))).exists
  exact ⟨v t, fun k hk =>
    ⟨⟨rim_blend d ⟨lo.le, hi⟩ h.rim,
      blend_shift (ContinuousLinearMap.lsmul ℝ ℂ z) T h.cd.continuous h.turn,
      blend_smooth lo h.cd.continuous⟩, ht k hk⟩⟩

omit [Fintype I] in
lemma spot_clear {e : Hy ℝ} {n : ℕ} (h : Ev (Spot c.T n e f)) :
    c.Clear c.W.sub n e f := by
  intro x hx
  have a : Ev (jnorm n f x ≤ e) := filter_all _ => (¡h).2 x ¡hx
  have d : Ev (0 ≤ jnorm n f x) := .of_forall (jnorm_nonneg ..)
  exact ⟨h.mono fun t => t.1.contDiffAt, by ugrow [a, d]⟩

end Inhale

lemma grad_jet [NormedSpace ℝ E] {b : Budget} (h : JetAt b 1 A f x) :
    ‖grad f x‖ ≲[b] A :=
  (show JetAt b 0 A (grad f) x from .pi fun i => JetAt.pd i h).val

local notation "CField" => Hy (X → I → ℂ)

/-- Regularization at precision `e`, even budgeting for the errors
induced in the operator residual (without requiring high regularity
of coefficients). -/
structure Polish (c : Channel I) (z : Hy ℂ) (L : Hy (X → LC I ℝ)) (e : Hy ℝ)
    (u v : CField) : Prop where
  line : c.Line z ∞ v
  dcost : c.dc (v-u) ≲[c.W.sub] e
  xcost : c.xc (v-u) ≲[c.W.sub] e
  zcost : c.zc (v-u) ≲[c.W.sub] e
  crisp : c.Crisp c.W.sub e (v-u)
  clear (k : ℕ) : Ev (ContDiff ℝ k L) →
    c.Clear c.W.sub k e (chime L v - chime L u)

lemma Rates.polish (r : c.Rates) {u : CField} (h : c.Thread z u)
    (L : Hy (X → LC I ℝ)) {e : Hy ℝ} (pos : Ev (0 < e)) :
    ∃ v : CField, c.Polish z L e u v := by
  let d : Hy ℝ := e / c.W.K^2
  have dp : Ev (0 < d) := by unfold d; ugrow [pos, c.W.K_pos]
  have de : d ≲[c.W.sub] e := by unfold d; ugrow [c.W.K_sub]
  obtain ⟨v, hv⟩ := sat (fun k v => Strand c.r c.T z ∞ v ∧
      Inhale.Spot c.T k d (v-u) ∧
      (ContDiff ℝ k L → Inhale.Spot c.T k d (chime L v - chime L u))) (by
    intro j
    filter_upwards [h (j+2), r.rim, dp] with _ hu rim dp
    rw [Nat.cast_add, Nat.cast_ofNat] at hu
    exact Inhale.polish rim hu _ dp)
  have line : c.Line z ∞ v := (hv 0).left
  have b : c.Crisp c.W.sub d (v-u) := fun k => Inhale.spot_clear (hv k).right.left
  have a := r.zc_sup (fun x hx => ⟨(b 1 x hx).val, grad_jet (b 1 x hx)⟩)
  have cost : c.zc (v-u) ≲[c.W.sub] e := by unfold d at a; ugrow [a, c.W.K_pos]
  refine ⟨v, line, r.dc_sup (fun x hx => ((b 0 x hx).mono de).val),
    (r.xc_zc ((line.thread 1).sub (h 1)).cd).trans cost, cost,
    fun k x hx => (b k x hx).mono de, ?_⟩
  intro k hk x hx
  exact (Inhale.spot_clear (ev_imp.mp (hv k).right.right hk) x hx).mono de

/-! ## Polished pair of responses -/

section

variable [NormedSpace ℝ E] [NormedSpace ℂ E]
variable {u v : Hy (X → E)}

omit [Fintype I] [NormedSpace ℝ E] in
lemma xc_symm (c : Channel I) (u v : Hy (X → E)) :
    Ev (c.xc (u-v) = c.xc (v-u)) := by
  filter_upwards with _
  simpa only [neg_smul, one_smul, neg_sub] using
    (xn_rot (a := -1) (T := c.T) (R := c.R) (by simp) (v-u))

omit [Fintype I] [NormedSpace ℂ E] in
lemma Rates.xc_path (r : c.Rates) (hf : Ev (Continuous f)) (hu : Ev (Continuous u))
    (hv : Ev (Continuous v)) : c.xc (u-v) ≲ c.xc (u-f) + c.xc (f-v) := by
  simpa only [sub_add_sub_cancel] using r.xc_triangle
    (f := u-f) (g := f-v) (filter_all _ => (¡hu).sub ¡hf) (filter_all _ => (¡hf).sub ¡hv)

omit [Fintype I] [NormedSpace ℂ E] in
lemma Rates.dc_after (r : c.Rates) (hf : Ev (Continuous f)) (hg : Ev (Continuous g)) :
    c.dc g ≲ c.dc (g-f) + c.dc f := by
  simpa only [sub_add_cancel] using
    r.dc_triangle (f := g-f) (filter_all _ => (¡hg).sub ¡hf) hf

omit [Fintype I] [NormedSpace ℂ E] in
lemma Rates.xc_after (r : c.Rates) (hf : Ev (Continuous f)) (hg : Ev (Continuous g)) :
    c.xc g ≲ c.xc (g-f) + c.xc f := by
  simpa only [sub_add_cancel] using
    r.xc_triangle (f := g-f) (filter_all _ => (¡hg).sub ¡hf) hf

omit [Fintype I] [NormedSpace ℂ E] in
lemma Rates.zc_after (r : c.Rates) (hf : Ev (ContDiff ℝ 1 f)) (hg : Ev (ContDiff ℝ 1 g)) :
    c.zc g ≲ c.zc (g-f) + c.zc f := by
  simpa only [sub_add_cancel] using
    r.zc_triangle (f := g-f) (filter_all _ => (¡hg).sub ¡hf) hf

end

/-- A negative norm bound witnessed by a current with the same twist. -/
def Brief (c : Channel I) (z : Hy ℂ) (f : CField) (A : Hy ℝ) :=
  ∃ J : Hy (X → Fin 4 → I → ℂ), Ev (Strand 0.3 c.T z 1 J) ∧
    c.dc (c.R • (f - divg J)) + c.dc J ≺₀[c.W.sub] A

/-- Comparison waves upon applying the briefness hypothesis on the cell.
Both have internal smoothness now. -/
structure Relay (c : Channel I) (z : Hy ℂ) (f : CField)
    (A B : Hy ℝ) (u v : CField) : Prop where
  line : c.Line z ∞ u
  energy : c.zc u ≲[c.W.sub] B
  small : c.xc u ≺₀[c.W.sub] A
  wave : c.dc (chime c.Q u) ≲[c.W.sub] B
  mist : c.dc (chime c.Q u - f) ≺[c.W.sub] 1
  echo : c.Line z ∞ v
  close : c.xc (u-v) ≲[c.W.sub] c.W.a^5 * B
  poly : c.Crisp c.W.poly 1 f → c.Crisp c.W.poly 1 v
  slow : c.Crisp c.W.sub 1 (chime c.Q₀ v - f)

variable {f u v : Hy (X → I → ℂ)} {B e : Hy ℝ} {L : Hy (X → LC I ℝ)}

lemma Drift.small (d : c.Drift z L f u) (h : c.Brief z f A) : c.xc u ≺₀[c.W.sub] A := by
  obtain ⟨J, j, t⟩ := h
  ugrow [d.short J j, t]

lemma Polish.mist (p : c.Polish z L e u v) (d : c.Drift z L f u) (ep : Ev (0 < e))
    (k : ℕ) (cd : Ev (ContDiff ℝ k L)) :
    c.Clear c.W.sub k (e + c.xc u) (chime L v - f) := by
  intro x hx
  have nn := c.xc_nonneg u
  refine (((p.clear k cd x hx).mono ?_).add ((d.mist k x hx).mono ?_)).congr ?_
  · ugrow [nn, ep]
  · ugrow [nn, ep]
  · exact .of_forall (.of_forall fun _ => (sub_add_sub_cancel ..).symm)

lemma Polish.poly (p : c.Polish z L e u v) (d : c.Drift z L f u)
    (le : e ≲[c.W.sub] 1) (pf : c.Crisp c.W.poly 1 f) :
    c.Crisp c.W.poly 1 v := by
  intro k x hx
  have t := (p.crisp k x hx).mono le
  have t' : JetAt c.W.poly k 1 (v-u) x := ⟨t.cd, t.bound.mono c.W.sub_le⟩
  exact (t'.add (d.poly pf k x hx)).congr (.of_forall (.of_forall fun _ => (sub_add_cancel ..).symm))

lemma Polish.close (p : c.Polish z L e u v)
    (r : c.Rates) (hu : Ev (Continuous u))
    {L' : Hy (X → LC I ℝ)} {u' v' : CField}
    (p' : c.Polish z L' e u' v') (hu' : Ev (Continuous u'))
    (xu : c.xc (u-u') ≲[c.W.sub] B) (le : e ≲[c.W.sub] B) :
    c.xc (v-v') ≲[c.W.sub] B := by
  ugrow [r.xc_path hu p.line.cont p'.line.cont, r.xc_path hu' hu p'.line.cont,
    p.xcost, p'.xcost, c.xc_symm u' v', xu, le]

lemma Link.contQ (l : c.Link z) : Ev (Continuous c.Q) :=
  l.regularQ.mono fun t => t.continuous

lemma Link.relay (l : c.Link z) (hf : c.Line z ∞ f)
    (brief : c.Brief z f A) (apos : Ev (0 < A)) (ale : A ≲[c.W.sub] 1)
    (fee : c.dc f ≲[c.W.sub] B) (bpos : Ev (0 < B)) (ble : B ≲[c.W.sub] (c.W.a^2)⁻¹) :
    ∃ u v : CField, c.Relay z f A B u v := by
  obtain ⟨u₀, v₀, du, dv, gap⟩ := l.wind hf.thread
  let e : Hy ℝ := c.W.a ^ 5 * B * A
  have ep : Ev (0 < e) := by unfold e; ugrow [apos, bpos, c.W.a_pos]
  have ea : e ≺₀[c.W.sub] A := by unfold e; ugrow [ble, c.W.a_sub, c.W.a_pos]
  have eg : e ≲[c.W.sub] c.W.a ^ 5 * B := by unfold e; ugrow [ale]
  have eb : e ≲[c.W.sub] B := by ugrow [eg, c.W.a_sub]
  obtain ⟨u, p⟩ := l.polish du.thread c.Q ep
  obtain ⟨v, p'⟩ := l.polish dv.thread c.Q₀ ep
  have cd : Ev (ContDiff ℝ (↑(0:ℕ) : ℕ∞ω) c.Q) :=
    l.contQ.mono fun t => contDiff_zero.mpr t
  have m := l.dc_sup (fun x hx => (p.mist du ep 0 cd x hx).val)
  have en := du.energy.trans fee
  have sh := du.small brief
  have c1 := (du.thread 1).cd
  have c0 := (du.thread 0).cont
  refine ⟨u, v, p.line, ?_, ?_, ?_, ?_, p'.line, ?_, ?_, ?_⟩
  · ugrow [l.zc_after c1 (p.line.thread 1).cd, p.zcost, en, eb]
  · ugrow [l.xc_after c0 p.line.cont, p.xcost, sh, ea]
  · have cu := (p.line.wave l.perQ l.contQ).cont
    ugrow [l.dc_after hf.cont cu, fee, m, l.xc_zc c1, en, eb]
  · ugrow [m, ea, sh, ale]
  · exact p.close l.toRates c0 p' (dv.thread 0).cont (by ugrow [gap, fee]) eg
  · exact p'.poly dv (by ugrow [ea, ale])
  · intro k x hx
    have d : Ev (ContDiff ℝ k c.Q₀) := l.smoothQ₀.mono fun t =>
      t.of_le (by rw [← WithTop.coe_natCast]; exact WithTop.coe_le_coe.mpr le_top)
    exact (p'.mist dv ep k d x hx).mono (by ugrow [dv.small brief, ea, ale])

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Roll.Channel
