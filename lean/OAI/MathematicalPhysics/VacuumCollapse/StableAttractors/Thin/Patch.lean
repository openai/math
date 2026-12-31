module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewSmooth
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoWhitneyGraph
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.ChartAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.LabUniv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Thin.Lab
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvLip
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcInterpolate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Dom.CalcOrdinaryUniform
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewFog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorJacExtra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Background.SecondEAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEPeriodLimits
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondReadyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceChartJets
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Fixed
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomainAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCauchyJetCur
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinBoundsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.JetBound.JetPds

/-!
# A high template near the edge ([V] N1)

Rectangular prisms around the marked line. On a punctured prism above
the graph, base jets bounded; on the moving graph, moved jets bounded
and close. Extend first from the prism, then improve by the moving
graph. The Taylor data are always in lab coordinates; the prism map
needs only first derivatives.

We construct:
* `Plan`: base Whitney extension through order m+7.
* `Ideal`: after splicing into base by taper; still agrees on prism.
* `Improved`: correct by extending the difference at the moving graph.
* `Weld` on base prism for Ideal, and on moving graph for Improved:
  matching and vanishing wave residual jets.

Here "prism" includes positive thickness, as opposed to its bottom
(the graph). The "slit" is the punctured part in parameter space,
omitting θ = 0 everywhere (so we always exclude the marked line).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Thin

set_option autoImplicit false

open Set Filter
open scoped ContDiff Topology

open StableAttractors.Extensions
open scoped EO

open scoped Accelerate FastAdditive
open Wedge Surgery Cyl ER

variable {c : Source.Config} {s : Station c} {p : ℋ (Aug.Play c)}

-- Derivative counting

structure Levels (c : Source.Config) : Prop where
  big : 110 ≤ c.N
  spare : c.N + 50 ≤ Aug.mid c
  late : Aug.mid c ≤ c.r
  wave : m c = c.r + 500
  data : prep c = c.r + 900

lemma levels (c : Source.Config) [r : c.Ready] : Levels c := by
  have := r.large
  have := r.count
  have := r.late
  have := r.many
  have := r.high
  refine ⟨by omega, ?_, ?_, rfl, rfl⟩ <;> simp only [Aug.mid] <;> omega

scoped macro "thinom " c:term:max : tactic =>
  `(tactic| (cases levels $c; first | enat_omega | omega))

/-! ## Prism geometry -/

/-- Moving charts compared to base. -/
structure Shift (s : Station c) (p : ℋ (Aug.Play c)) : Prop where
  charts : Ev (p.Charts (Aug.mid c))
  period : Ev (p.L = s.L)
  phi {x : ℋ (X 4)} {y : X 4} :
    Cv x y → CvJet (c.N+2) p.phi x s.orbit.phi y
  psi {x : ℋ (X 4)} {y : X 4} :
    Cv x y → CvJet (c.N+2) p.psi x s.orbit.psi y

lemma Shift.base [c.Ready] (h : Base s) : Shift s s.orbit :=
  ⟨Ev.const_iff.mpr h.solves.charts, Ev.const_iff.mpr rfl,
    fun cv => CvJet.fixed ((h.solves.charts.phi_reg _).lower (by thinom c)) cv,
    fun cv => CvJet.fixed ((h.solves.charts.psi_reg _).lower (by thinom c)) cv⟩

lemma Shift.of_pose (h : Base s) {D} (fits : Ev (Fits s D p))
    (pose : ∀ (t : ℋ ℝ) (u : ℝ), Cv t u → CvJet (c.N+2) p.pose t s.orbit.pose u) :
    Shift s p := by
  have both {x : ℋ (X 4)} {y} (hx : Cv x y) :
      CvJet (c.N+2) p.phi x s.orbit.phi y ∧ CvJet (c.N+2) p.psi x s.orbit.psi y :=
    Source.chart_cv (pose _ _ (tendsto_pi_nhds.mp hx 0)) hx (h.solves.charts.pose_valid _)
  exact ⟨fits.mono fun f => f.solves.charts, fits.mono fun f => f.period,
    fun hx => (both hx).1, fun hx => (both hx).2⟩

namespace Prism

/-- Coordinates ((time, height above graph), θ). -/
abbrev Param := (ℝ × ℝ) × X 2

open Metric

def cubeP (a d : ℝ) : Set Param :=
  (univ ×ˢ Icc 0 d) ×ˢ closedBall 0 a

def slit (a d : ℝ) : Set Param :=
  cubeP a d \ {x | x.2 = 0}

variable {a d : ℝ} {x : Param}

lemma box_closed : IsClosed (cubeP a d) :=
  (isClosed_univ.prod isClosed_Icc).prod isClosed_closedBall

lemma box_mem : x ∈ cubeP a d ↔ (x.1.2 ∈ Icc 0 d ∧ ‖x.2‖ ≤ a) := by simp [cubeP]

lemma slit_prod : slit a d = (univ ×ˢ Icc 0 d) ×ˢ (closedBall 0 a \ {0}) := by
  ext
  simp [slit, cubeP, and_assoc]

lemma box_sub (ha : 0 < a) : cubeP a 0 ⊆ cubeP a a :=
  Set.prod_mono (Set.prod_mono (Subset.refl _) (Icc_subset_Icc_right ha.le)) (Subset.refl _)

lemma box_slit (ha : 0 < a) : cubeP a d ⊆ closure (slit a d) := by
  rw [slit_prod, closure_prod_eq]
  apply Set.prod_mono subset_closure
  apply subset_trans (closure_ball _ ha.ne').ge
  apply closure_minimal _ isClosed_closure
  intro x hx
  have dense : x ∈ closure (({0} : Set (X 2))ᶜ) := dense_compl_singleton 0 _
  refine closure_mono ?_ (isOpen_ball.inter_closure ⟨hx, dense⟩)
  exact fun _ hz => ⟨ball_subset_closedBall hz.1, hz.2⟩

lemma dense (ha : 0 < a) : DenseSegs (slit a d) := by
  have side : DenseSegs (closedBall (0 : X 2) a \ {0}) :=
    dense_segs (convex_closedBall ..) ⟨0, mem_interior_iff_mem_nhds.mpr
      (closedBall_mem_nhds _ ha)⟩ le_rfl (.id ℝ _) Function.surjective_id 0
  rw [slit_prod]
  rintro ⟨x, u⟩ ⟨hx, hu⟩ ⟨y, v⟩ ⟨hy, hv⟩
  refine closure_mono ?_ (mem_closure_image (f := fun z => ((x, z.1), (y, z.2)))
    (by fun_prop) (side u hu v hv))
  rintro _ ⟨⟨i, j⟩, h, rfl⟩ _ ⟨b, c, hb, hc, e, rfl⟩
  exact ⟨(convex_univ.prod (convex_Icc ..)) hx hy hb hc e, h ⟨b, c, hb, hc, e, rfl⟩⟩

variable (D : Drum) (q : Aug.Play c)

def rise (x : Param) : X 4 :=
  D.pt x.1.1 (D.hi x.2 + x.1.2) x.2

def read (y : X 4) : Param :=
  ((y 0, D.v y - D.hi (D.θ y)), D.θ y)

/-- Paint the prism into lab via alignment; peel to recover parameters. -/
def paint := q.phi ∘ rise D

def peel := read D ∘ q.psi

/-- Positive prism (or graph itself when `d=0`), in lab coordinates. -/
def face (a d : ℝ) := paint D q '' cubeP a d

lemma read_rise (x) : read D (rise D x) = x := by simp [read, rise]

lemma rise_read (y) : rise D (read D y) = y := by simp [read, rise]

lemma rise_punct (hne : x.2 ≠ 0) : rise D x ∈ D.punct := by
  intro h
  have eq : D.θ (rise D x) = 0 := by simp [Drum.θ, Drum.rel, h]
  exact hne (by simpa [rise] using eq)

lemma read_shift (t) (y) :
    read D (y + X.cons t 0) = read D y + ((t, 0), 0) := by
  simp [read, Drum.θ, Drum.v, Drum.rel]

lemma rise_shift (t x) :
    rise D (x + ((t, 0), 0)) = rise D x + X.cons t 0 := by
  rw [← rise_read D (rise D x + _), read_shift, read_rise]

variable {D q} {y : X 4}

lemma read_reg (h : D.Sound) : CAt 1 (read D) y := by
  have hh := h.hi_reg
  unfold CAt read Drum.θ Drum.v Drum.rel
  fun_prop

lemma rise_reg (h : D.Sound) : CAt 1 (rise D) x := by
  have hh := h.hi_reg
  unfold CAt rise Drum.pt
  fun_prop

section

variable {k : ℕ∞} (g : q.Charts k) (h : D.Sound)

lemma face_sub (ha : 0 < a) : face D q a 0 ⊆ face D q a a :=
  image_mono (box_sub ha)

include g

lemma peel_paint (D) (x) : peel D q (paint D q x) = x := by
  simp [peel, paint, g.psi_phi, read_rise]

lemma paint_peel (D) (y) : paint D q (peel D q y) = y := by
  simp [peel, paint, g.phi_psi, rise_read]

lemma in_image {U} : y ∈ paint D q '' U ↔ peel D q y ∈ U := by
  constructor
  · rintro ⟨x, hx, rfl⟩; rwa [peel_paint g]
  · exact fun h => ⟨_, h, paint_peel g ..⟩

lemma peel_shift (n : ℤ) (z) :
    peel D q (z + X.cons (n*q.L) 0) = peel D q z + ((n*q.L, 0), 0) := by
  simp [peel, g.psi_shift, read_shift]

lemma paint_shift (n : ℤ) (z) :
    paint D q (z + ((n*q.L, 0), 0)) = paint D q z + X.cons (n*q.L) 0 := by
  simp [paint, rise_shift, g.phi_shift]

lemma face_per : Periodic (fun y => y ∈ face D q a d) q.L := by
  have sh := peel_shift (D := D) g 1; simp only [Int.cast_one, one_mul] at sh
  intro z
  simp [face, in_image g, sh, box_mem]

lemma slit_per : Periodic (fun y => y ∈ paint D q '' slit a d) q.L := by
  have sh := peel_shift (D := D) g 1; simp only [Int.cast_one, one_mul] at sh
  intro z
  simp [in_image g, sh, slit, box_mem]

include h

lemma paint_reg : CAt (min 1 k) (paint D q) x :=
  ((g.phi_reg _).lower (min_le_right ..)).comp _ ((rise_reg h).lower (min_le_left ..))

lemma peel_reg : CAt (min 1 k) (peel D q) y :=
  ((read_reg h).lower (min_le_left ..)).comp _ ((g.psi_reg _).lower (min_le_right ..))

lemma face_closed : IsClosed (face D q a d) := by
  have e : face D q a d = peel D q ⁻¹' cubeP a d := Set.ext fun _ => in_image g
  rw [e]
  exact box_closed.preimage (continuous_iff_continuousAt.mpr fun _ => (peel_reg g h).continuousAt)

lemma face_slit (ha : 0 < a) :
    face D q a d ⊆ closure (paint D q '' slit a d) := by
  rintro _ ⟨x, hx, rfl⟩
  exact mem_closure_image (paint_reg g h).continuousAt (box_slit ha hx)

omit g in
lemma ray_seam (ha : 0 < a) (t) : q.ray t ∈ face D q a 0 := by
  refine ⟨((t, 0), 0), box_mem.mpr ⟨⟨le_rfl, le_rfl⟩, by simpa using ha.le⟩, ?_⟩
  simp [paint, rise, Drum.axis, h.center, Aug.Play.ray]

lemma off_ray (hy : y ∈ D.punct) : q.phi y ∉ range q.ray := by
  rintro ⟨t, ht⟩
  have e := congrArg q.psi ht; simp only [Aug.Play.ray, g.psi_phi] at e
  exact hy (by rw [← e, h.center, X.tail_cons])

end

end Prism
open Prism

variable {D : Drum} {K : Scale} {b : ℝ}

/-- Prism fits in the drum, and faces outward with its bottom in the wedge. -/
structure Room (D : Drum) (a σ : ℝ) : Prop where
  sound : D.Sound
  pos : 0 < a
  full : ∀ x ∈ cubeP a a, rise D x ∈ D.full
  small : ∀ x ∈ cubeP a a, ‖D.rel (rise D x)‖ < σ
  patch : ∀ x ∈ cubeP a a, ‖D.rel (rise D x)‖ < D.patch

lemma room (h : D.Sound) {σ : ℝ} (hp : 0 < σ) : ∃ a, Room D a σ := by
  obtain ⟨δ, dp, cove⟩ := h.cove_ball (show 0 < 20 * D.tail from mul_pos (by norm_num) h.tail_pos)
  have small : ∀ᶠ x in 𝓝 (0 : Param),
      ‖D.rel (rise D x)‖ < min δ (min σ D.patch) :=
    ((D.rel_reg.continuous.continuousAt.comp (rise_reg h).continuousAt).norm.eventually
      (gt_mem_nhds (by simp [rise, dp, hp, h.patch_pos])))
  obtain ⟨a, ha, s⟩ := Metric.nhds_basis_closedBall.mem_iff.mp small
  have rel (x) (hx : x ∈ cubeP a a) :
      ‖D.rel (rise D x)‖ < δ ∧ ‖D.rel (rise D x)‖ < σ ∧ ‖D.rel (rise D x)‖ < D.patch := by
    obtain ⟨⟨t, e⟩, θ⟩ := x
    obtain ⟨⟨he, hle⟩, hz⟩ := box_mem.mp hx
    have h0 := s (show ((0, e), θ) ∈ Metric.closedBall (0 : Param) a by
      change 0 ≤ e at he
      simpa [Prod.norm_def, abs_of_nonneg he, ha.le] using And.intro hle hz)
    simpa [rise] using h0
  exact ⟨a, h, ha, fun x hx => interior_subset
    (h.cove_full (interior_subset (cove _ (rel x hx).1.le))),
    fun x hx => (rel x hx).2.1, fun x hx => (rel x hx).2.2⟩

variable {a σ : ℝ}

namespace Room

variable (r : Room D a σ)
include r

lemma mem {q : Aug.Play c} {k} (g : q.Charts k) : face D q a a ⊆ tube 0.4 := by
  rintro _ ⟨x, hx, rfl⟩
  exact (g.phi_tube (by norm_num)).mpr (r.sound.bounded (r.full x hx))

lemma sub : cubeP a 0 ⊆ cubeP a a := box_sub r.pos

lemma bottom {x} (hx : x ∈ cubeP a 0) :
    rise D x ∈ D.wedge ∧ D.v (rise D x) = D.hi (D.θ (rise D x)) := by
  rw [box_mem] at hx
  have e : x.1.2 = 0 := le_antisymm hx.1.2 hx.1.1
  have eq : D.v (rise D x) = D.hi (D.θ (rise D x)) := by simp [rise, e]
  exact ⟨⟨r.full _ (r.sub (box_mem.mpr hx)), fun _ => eq.le⟩, eq⟩

variable {q : Aug.Play c} (g : Fits s D q)
include g

lemma domain : face D q a 0 ⊆ q.domain := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨rise D x, by rw [g.domain]; exact (r.bottom hx).1, rfl⟩

lemma seam {y} (hy : y ∈ face D q a a) (hd : y ∈ q.domain) :
    y ∈ face D q a 0 := by
  obtain ⟨x, hx, rfl⟩ := hy
  have gg := g.solves.charts
  rw [gg.mem_domain, paint, Function.comp_apply, gg.psi_phi, g.domain] at hd
  have h := hd.2 (r.patch _ hx)
  have e : x.1.2 ≤ 0 := by simpa [rise] using h
  rw [box_mem] at hx
  exact ⟨x, box_mem.mpr ⟨⟨hx.1.1, e⟩, hx.2⟩, rfl⟩

end Room

open Wave hiding tube

section extension
open scoped EvRW

/-!
## Punctured extension and periodization

The extension lemma `patch` combines punctured Whitney extension
and periodization. `patch_small` is its K-small version.
-/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure MapOk (S : Set E) (p : E → X 4) (M : ℝ) : Prop where
  anti : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ M * ‖p x - p y‖
  diff : ∀ x ∈ S, DifferentiableAt ℝ p x ∧ ‖fderiv ℝ p x‖ ≤ M

theorem patch {L : ℝ} (hL : 0 < L) (n : ℕ) (M : ℝ) :
    ∃ C : ℝ, ∀ (S : Set E) (p : E → X 4) (f : TenF) (B : ℝ),
      DenseSegs S → MapOk S p M →
      Periodic (fun x => x ∈ p '' S) L → Periodic f L →
      COn (n+1) f (p '' S) → 0 ≤ B →
      (∀ x ∈ p '' S, ∀ w : List (Fin 4), w.length ≤ n+1 → ‖pds w f x‖ ≤ B) →
      ∃ g, Periodic g L ∧ (∀ x, JetBound n g x (C*B)) ∧
        ∀ x ∈ p '' S, JEq x n g f := by
  obtain ⟨C, extend⟩ := extend_punct (E := E) (F := Ten ℝ) (d := 4) n M
  obtain ⟨D, rep⟩ := periodize (Ten ℝ) hL n
  let A := (↑(4 : ℕ) : ℝ)^n
  refine ⟨D * A * C, fun S p f B dense ok Srep frep fs hB bound => ?_⟩
  obtain ⟨u, cu, same, bd⟩ := extend S dense p ok.anti ok.diff f fs B hB
    (fun _ hx => bound _ (mem_image_of_mem p hx))
  obtain ⟨g, pg, cost, match'⟩ := rep u (A*(C*B)) fun x _ =>
    JetBound.of_pds (by decide) cu.contDiffAt (bd x)

  have matchU (x) (hx : x ∈ p '' S) : JEq x n u f := by
    refine ⟨cu.contDiffAt, (fs x hx).lower (by enat_omega), fun w lw => ?_⟩
    obtain ⟨y, hy, rfl⟩ := hx
    exact same y hy w (Nat.cast_le.mp lw)
  refine ⟨g, pg, ?_, fun x hx => ?_⟩
  · rw [mul_assoc, mul_assoc]; exact cost
  · obtain ⟨k, hk⟩ := wrap hL x
    let y := x + X.cons (k*L) 0
    have hy : y ∈ p '' S := (Srep.int_mul k x).mpr hx
    have hy' := (Srep y).mpr hy
    have echo := (match' y hk).2 ⟨c_shift cu.contDiffAt, cu.contDiffAt,
      fun w lw => by
        rw [pds_shift, (matchU _ hy').jets w lw,
          frep.pds w y, ← (matchU _ hy).jets w lw]⟩
    refine ⟨(cost x).smooth, (fs x hx).lower (by enat_omega), fun w lw => ?_⟩
    rw [← (pg.int_mul k).pds w x, ← (frep.int_mul k).pds w x]
    exact (echo.trans (matchU y hy)).jets w lw

theorem patch_small {L : ℝ} (hL : 0 < L) {n : ℕ} {M : ℝ}
    {S : Set E} {p : ℋ (E → X 4)} {f : ℋ TenF} {K : Scale} {b : ℝ}
    (dense : DenseSegs S) (ok : Ev (MapOk S p M))
    (rep : Ev (Periodic (fun x => x ∈ p '' S) L)) (frep : Ev (Periodic f L))
    (sym : ∀ y : ℋ E, Ev (y ∈ S) → K.g.Sym (↑(n+1)) f (p y) 1 (K.val ^ b)) :
    ∃ (g : ℋ TenF) (r : ℋ ℝ), K.Bd b r ∧
      Ev (Periodic g L ∧ (∀ x, JetBound n g x r) ∧ ∀ x ∈ p '' S, JEq x n g f) := by
  have sym' (x : ℋ (X 4)) (hx : Ev (x ∈ p '' S)) :
      K.g.Sym ↑(n+1) f x 1 (K.val ^ b) := by
    obtain ⟨y, hy⟩ := (Ev.exists_iff (r := fun y => y ∈ S ∧ p y = x)).mp hx
    have e : Ev (p y = x) := hy.mono fun h => h.2
    have h := sym y (hy.mono fun h => h.1)
    evrw [← e]
    exact h
  obtain ⟨B, bd, cost⟩ := cost_of_sym (R := p '' S) (n := n+1) sym'
  obtain ⟨C, extend⟩ := patch (E := E) hL n M
  have ex : Ev (∃ g, Periodic g L ∧ (∀ x, JetBound n g x (C*B)) ∧
      ∀ x ∈ p '' S, JEq x n g f) := by
    evt [cost, ok, rep, frep]
    exact extend _ _ _ _ dense ok rep frep (by simpa using cost.2.1) cost.1.le cost.2.2
  obtain ⟨g, hg⟩ := Ev.exists_iff.mp ex
  exact ⟨g, C*B, Scale.Bd.of_dom (bd.dom.const_mul C), hg⟩

end extension

/-- For the moving prism family, both derivative costs of parametrization
are bounded uniformly on this tube. -/
lemma shift_ok [c.Ready] (h : D.Sound) (hL : 0 < s.L) (g : Shift s p)
    {A : Set Param} (mem : Ev (MapsTo (paint D p) A (tube 1))) :
    ∃ M, Ev (MapOk A (paint D p) M) := by
  have bound (y : ℋ (X 4)) (hy : Ev (y ∈ tube 1)) :
      ordinary.Dom (fderiv ℝ (peel D p) y, fderiv ℝ (paint D p) (peel D p y)) 1 := by
    obtain ⟨n, _, z, _, cv⟩ := (PeriodCompact.tube hL _).slip_cv hy
    have r := ((g.psi cv).lower (by thinom c)).smooth (read_reg h)
    have b := r.fderiv_cv le_rfl
    have t := CvJet.fixed (rise_reg h) r.val
    have f := (((g.phi t.val).lower (by thinom c)).comp t).fderiv_cv le_rfl
    apply (Cv.dom (b.prodMk_nhds f)).congr
    evt [g.charts, g.period] with ch e
    change (fderiv ℝ (peel D p) (y+_), fderiv ℝ (paint D p) (peel D p (y+_))) = _
    rw [← e, peel_shift ch, fderiv_of_shift (peel_shift ch n), fderiv_of_shift (paint_shift ch n)]
  obtain ⟨M, _, hM⟩ := Gauge.Dom.uniform_ordinary_one (p := (· ∈ tube 1))
    (x := fun y => (fderiv ℝ (peel D p) y, fderiv ℝ (paint D p) (peel D p y))) bound
  simp only [Prod.norm_def, max_le_iff] at hM
  have hk : 1 ≤ min (1 : ℕ∞) (Aug.mid c) := le_min le_rfl (by thinom c)
  refine ⟨M, ?_⟩
  evt [hM, g.charts, mem] with hm hg mem
  refine ⟨fun x hx z hz => ?_, fun x hx =>
    ⟨(paint_reg hg h).diff hk, by simpa only [peel_paint hg] using (hm _ (mem hx)).2⟩⟩
  have lip := (tube_convex 1).norm_image_sub_le_of_norm_fderiv_le
    (fun _ _ => (peel_reg hg h).diff hk)
    (fun y hy => (hm y hy).1) (mem hz) (mem hx)
  simpa only [peel_paint hg] using lip

/-! ## Matching and wave jets -/

variable {k : ℕ∞}

lemma resid_same (h : Base s) {x} (hx : x ∈ tube 1)
    {u v} (ht : Temporal (tensor u x)) (j : JEq x (k+2) u v) :
    JEq x k ((nearOp s).F u) ((nearOp s).F v) := by
  -- CvJet at a constant sequence.
  have ju : CvJet (k+2) v x u x :=
    ⟨.of_ev (.all j.right), j.left, fun w lw => by rw [j.jets w lw]; exact cv_const⟩
  have data := data_reg (k := k) h x hx
  have jf := Frozen.F_cvJet (s := nearOp s) (t := nearOp s)
    ju ht (CvJet.fixed data cv_const)
  refine ⟨jf.reg, Frozen.F_cAt j.right ?_ data, fun w lw =>
    tendsto_nhds_unique (jf.cv w lw) tendsto_const_nhds⟩
  rwa [← j.value]

lemma resid_reg (h : Base s) {x} (hx : x ∈ tube 1)
    {u} (ht : Temporal (tensor u x)) (reg : CAt (k+2) u x) :
    CAt k ((nearOp s).F u) x :=
  (resid_same h hx ht (JEq.refl reg)).left

/-- Even on the marked line we ask for agreement at mid order
and vanishing template residual jets. -/
structure Weld (s : Station c) (q : Aug.Play c) (P : Set (X 4)) (k : ℕ∞) (G g : TenF) :
    Prop where
  mid : ∀ x ∈ P, JEq x (Aug.mid c) G g
  high : ∀ x ∈ P \ range q.ray, JEq x k G g
  solves : ∀ x ∈ P, JEq x (m c) ((nearOp s).F G) 0

lemma jeq_dense {n : ℕ∞} {x} {f g : TenF} (hf : CAt n f x) (hg : CAt n g x)
    {S : Set (X 4)} (hx : x ∈ closure S) (h : ∀ y ∈ S, JEq y n f g) :
    JEq x n f g := by
  refine ⟨hf, hg, fun w hw => ?_⟩
  have fc := hf.pds w (show (0 : ℕ∞) + w.length ≤ n by simpa)
  have gc := hg.pds w (show (0 : ℕ∞) + w.length ≤ n by simpa)
  exact tendsto_nhds_unique_of_frequently_eq fc.continuousAt gc.continuousAt
    ((mem_closure_iff_frequently.mp hx).mono fun _ hy => (h _ hy).jets w hw)

/-- Where a template G matches the given solution g to high order
on a dense piece, we have a weld by continuity. -/
lemma weld [c.Ready] (h : Base s) (hk : (m c:ℕ∞) + 2 ≤ k)
    {q : Aug.Play c} {G g : TenF} {P S : Set (X 4)} (dense : P ⊆ closure S)
    (reg : COn k G P) (mid : COn (Aug.mid c) g P) (high : COn k g (P \ range q.ray))
    (tube : P ⊆ tube 1) (temp : ∀ x ∈ P, Temporal (tensor g x))
    (wave : P ⊆ closure (interior {x | (nearOp s).F g x = 0}))
    (sub : S ⊆ P) (match' : ∀ y ∈ S, JEq y k G g) :
    Weld s q P k G g := by
  have hm : (Aug.mid c:ℕ∞) ≤ k := by thinom c
  have low (x) (hx : x ∈ P) : JEq x (Aug.mid c) G g :=
    jeq_dense ((reg x hx).lower hm) (mid x hx) (dense hx)
      fun y hy => (match' y hy).lower hm
  refine ⟨low, fun x hx => jeq_dense (reg x hx.1) (high x hx) (dense hx.1) match', fun x hx => ?_⟩
  have t : Temporal (tensor G x) := by rw [tensor, (low x hx).value]; exact temp _ hx
  refine jeq_dense (resid_reg h (tube hx) t ((reg x hx).lower hk))
    contDiffAt_const (dense hx) fun y hy => ?_
  have j := resid_same h (tube (sub hy)) (temp _ (sub hy)) ((match' y hy).symm.lower hk)
  exact j.symm.trans (JEq.of_closure j.left contDiffAt_const (wave (sub hy)))

/-! ## Extending base -/

lemma small_ball {x} (hx : x ∈ tube 0.4) : x ∈ tube 0.8 :=
  (show rad x ≤ _ from hx).trans (by norm_num)

lemma to_one {x} (hx : x ∈ tube 0.8) : x ∈ tube 1 :=
  (show rad x ≤ _ from hx).trans (by norm_num)

lemma base_reg (h : Base s) : COn (Aug.mid c) (s.g .inner) (tube 1) := by
  intro x hx
  have g := h.solves.charts
  exact h.solves.reg.g_domain x (g.mem_domain.mpr ((g.psi_tube (by norm_num)).mpr hx))

/-- The base, charts, and edge data. -/
structure Kit (s : Station c) (D : Drum) (K : Scale) (b : ℝ)
    (p : ℋ (Aug.Play c)) (σ : ℝ) (g : ℋ TenF) : Prop where
  input : Intake s D K b p
  shift : Shift s p
  upper : Upper s D K b p σ g
  sturdy : ∃ d, D.Sturdy d

/-- First Whitney patch. -/
structure Plan (s : Station c) (D : Drum) (σ a : ℝ) (E : TenF) : Prop where
  room : Room D a σ
  base : Base s
  periodic : Periodic E s.L
  reg (x) : CAt (m c + 7 : ℕ) E x
  away : COn (m c + 7 : ℕ) (s.g .inner) (tube 0.8 \ range s.orbit.ray)
  exactE : ∀ x ∈ paint D s.orbit '' slit a a, JEq x (m c + 7 : ℕ) E (s.g .inner)

variable {g : ℋ TenF}

lemma Kit.plan [c.Ready] (h : Kit s D K b p σ g) :
    ∃ a E, Plan s D σ a E := by
  have snd := h.sturdy.choose_spec.toSound
  obtain ⟨δ, hδ, C, hC⟩ := h.input.bounded
  obtain ⟨a, t⟩ := room snd (lt_min h.upper.pos hδ)
  have r : Room D a σ :=
    { t with small := fun x hx => lt_of_lt_of_le (t.small x hx) (min_le_left _ _) }
  have k := h.input.base
  have ch := k.solves.charts
  have mem := r.mem ch
  have mp : MapsTo (paint D s.orbit) (slit a a) (tube 1) :=
    fun x hx => to_one (small_ball (mem ⟨x, hx.1, rfl⟩))
  obtain ⟨M, hM⟩ := shift_ok snd k.good.pos (Shift.base k) (Ev.const_iff.mpr mp)
  have away (y) (hy : y ∈ tube 0.8) (off : y ∉ range s.orbit.ray) :=
    h.input.high y ⟨lt_of_le_of_lt (show rad y ≤ 0.8 from hy) (by norm_num), off⟩
  obtain ⟨_, ext⟩ := patch (E := Param) k.good.pos (m c + 7) M
  have sm : COn ((↑(m c + 7):ℕ∞)+1) (s.g .inner) (paint D s.orbit '' slit a a) := by
    rintro _ ⟨x, hx, rfl⟩
    exact (away _ (small_ball (mem ⟨x, hx.1, rfl⟩))
      (off_ray ch snd (rise_punct D hx.2))).lower (by thinom c)
  have bd (x) (hx : x ∈ paint D s.orbit '' slit a a) (w : List (Fin 4))
      (lw : w.length ≤ m c + 7 + 1) : ‖pds w (s.g .inner) x‖ ≤ max 0 C := by
    obtain ⟨x, hx, rfl⟩ := hx
    have he := (box_mem.mp hx.1).1.1
    exact (hC _ (rise_punct D hx.2) ((lt_min_iff.mp (t.small x hx.1)).2.le)
      (by simpa [rise]) w (by thinom c)).trans (le_max_right ..)
  obtain ⟨E, per, reg, j⟩ := ext _ _ _ _ (Prism.dense t.pos)
    (Ev.const_iff.mp hM) (slit_per ch) k.solves.periodic.g sm (le_max_left ..) bd
  exact ⟨a, E, r, k, per, fun x => (reg x).smooth,
    fun y hy => (away y hy.1 hy.2).lower (by thinom c), j⟩

lemma Plan.join [c.Ready] {E B} (h : Plan s D σ a E)
    (eq : ∀ x ∈ face D s.orbit a a, B =ᶠ[𝓝 x] E) :
    Weld s s.orbit (face D s.orbit a a) (m c + 7 : ℕ) B (s.g .inner) := by
  have ch := h.base.solves.charts
  have mem := h.room.mem ch
  have one : face D s.orbit a a ⊆ tube 1 := fun _ hx => to_one (small_ball (mem hx))
  have sub : paint D s.orbit '' slit a a ⊆ face D s.orbit a a :=
    image_mono sdiff_subset
  refine weld h.base (by thinom c) (face_slit ch h.room.sound h.room.pos)
    (fun x hx => (h.reg x).congr_of_eventuallyEq (eq x hx))
    (fun _ hx => base_reg h.base _ (one hx))
    (fun _ hx => h.away _ ⟨small_ball (mem hx.1), hx.2⟩)
    one (fun _ hx => (h.base.good.red.good _ (one hx)).temporal) ?_ sub ?_
  · intro x hx
    apply subset_closure
    apply interior_mono (fun _ hy => h.base.good.solved .inner _ hy)
    rw [tube_interior]
    exact lt_of_le_of_lt (show rad x ≤ _ from mem hx) (by norm_num)
  · exact fun x hx =>
      (JEq.of_eq (h.reg x) (eq x (sub hx)).symm).symm.trans (h.exactE x hx)

/-! ## Taper

Splice the high extension into the base by a periodic cutoff within
distance 2ε of the prism. The change in base is infinitesimal through
order N+1 thanks to matching through Aug.mid on the prism.
-/

section taper

open Gauge

lemma flat_sym {G : Gauge} {x : ℋ (X 4)} {f : ℋ TenF} {d : ℋ (Fin 4 → ℝ)} {u : ℋ ℝ}
    (j : Ev (JEq x k f 0)) : G.Sym k f x d u :=
  ⟨.of_ev (j.mono JEq.left), fun w hw _ => Dom.zero.congr (j.mono fun h =>
    ((h.jets w hw).trans (pds_zero ..)).symm)⟩

variable {k : ℕ} {x : ℋ (X 4)} {y : X 4} {ε : ℋ ℝ}

private lemma fading {u : ℋ TenF}
    (pos : Ev (0 < ε)) (tiny : Cv ε 0)
    (sym : ordinary.Sym (↑(k+1:ℕ)) u x (fun _ => ε⁻¹) (ε^(k+1))) :
    CvJet k u x 0 y := by
  refine ⟨sym.uc.lower (by enat_omega), contDiffAt_const, fun w hw => ?_⟩
  have hk := Nat.cast_le.mp hw
  have ex : k+1 - w.length ≠ 0 := by omega
  have cv : Cv (ε^(k+1 - w.length)) 0 := by
    simpa only [zero_pow ex] using tiny.pow (k+1 - w.length)
  rw [show pds w (0 : TenF) y = 0 by exact pds_zero ..]
  apply (sym.bound_iso w (by enat_omega)).cv_zero
  refine cv.congr_ev (pos.mono fun hp => ?_)
  rw [inv_pow, pow_sub₀ _ hp.ne']
  · omega

-- Two points within O(ε) tending to y; flatness at the first
-- gives symbol bounds at the second, shifting along the segment.

private lemma after_shift {u : TenF} {z : ℋ (X 4)}
    (pos : Ev (0 < ε)) (cv : Cv x y) (cv' : Cv z y) (hu : CAt k u y)
    (near : ordinary.Dom (x-z) ε)
    (flat : Ev (JEq z k u 0)) :
    ordinary.Sym k u x (fun _ => ε⁻¹) (ε^k) := by
  have base : ordinary.Sym k u z (fun _ => ε⁻¹) (ε^k) := flat_sym flat
  have box : ordinary.Box (fun _ => ε⁻¹) (x-z) 1 := by
    apply (Box.iso (pos.mono fun hp => inv_ne_zero hp.ne')).mpr
    simpa using near
  have top (t : ℋ ℝ) (ht : Ev (t ∈ Icc 0 1)) :
      ordinary.TopBound k u (z + t • (x-z)) (fun _ => ε⁻¹) (ε^k) := by
    obtain ⟨_, _, ct⟩ := exists_cv_mem isCompact_Icc ht
    have cs : Cv (z + t • (x-z)) y := by
      simpa using cv'.add (ct.smul (cv.sub cv'))
    have j := CvJet.fixed hu cs
    refine ⟨j.uc.ev_nat, fun w lw => ?_⟩
    apply (j.cv w (by rw [lw])).dom.congr_right
    simp only [List.map_const', List.prod_replicate, lw]
    evt [pos]
    rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero _ pos.ne')]
  simpa only [add_sub_cancel] using base.move box top

private lemma mist {u : TenF} {S : Set (X 4)}
    (pos : Ev (0 < ε)) (tiny : Cv ε 0) (cv : Cv x y)
    (hu : CAt (↑(k+1 : ℕ)) u y)
    (flat : ∀ z ∈ S, JEq z (↑(k+1 : ℕ)) u 0) :
    CvJet k (fog S ε • u) x 0 y := by
  by_cases h : Ev (∃ z ∈ S, dist x z < 2 * ε)
  · obtain ⟨z, hz⟩ := Ev.exists_iff.mp h
    have near : ordinary.Dom (x-z) ε := by
      refine ⟨2, ?_⟩
      evt [hz, pos]
      rw [← dist_eq_norm_sub, abs_of_pos pos]
      exact hz.2.le
    have cz : Cv z y := by
      simpa using cv.sub (near.cv_zero tiny)
    have sym := after_shift pos cv cz hu near (hz.mono fun h => flat _ h.1)
    apply fading pos tiny
    have s := ((fog_sym ordinary pos S x).lower le_top).smul sym
    simp only [one_mul] at s; exact s
  · apply (CvJet.fixed (f₀ := (0 : TenF)) contDiffAt_const cv).congr _ (EventuallyEq.refl ..)
    evt [pos, Ev.not_iff.mpr h] with pos far
    push Not at far
    filter_upwards [fog_eventually_zero pos far] with v hv
    change fog S ε v • u v = 0
    rw [hv]
    exact zero_smul _ _

def taper (s : Station c) (S : Set (X 4)) (E : TenF) (r : ℝ) : TenF :=
  s.g .inner + fog S r • (E - s.g .inner)

variable {S : Set (X 4)} {E : TenF} {r : ℝ}

lemma taper_eq (hp : 0 < r) {x} (hx : x ∈ S) :
    taper s S E r =ᶠ[𝓝 x] E := by
  filter_upwards [fog_eventually_one hp hx (by rw [dist_self]; exact hp.le)] with y hy
  change s.g .inner y + fog S r y • (E-s.g .inner) y = _
  rw [hy, one_smul, Pi.sub_apply, add_sub_cancel]

namespace Plan

variable (h : Plan s D σ a E)
local notation "P" => face D s.orbit a a
include h

lemma highT (hp : 0 < r) : COn (m c + 7 : ℕ) (taper s P E r) (tube 0.8) := by
  intro x hx
  by_cases hy : x ∈ range s.orbit.ray
  · have m : x ∈ P := by
      obtain ⟨t, rfl⟩ := hy
      exact face_sub h.room.pos (ray_seam h.room.sound h.room.pos t)
    exact (h.reg x).congr_of_eventuallyEq (taper_eq hp m)
  · have g := h.away x ⟨hx, hy⟩
    exact g.add (((fog_cAt hp P x).lower le_top).smul ((h.reg x).sub g))

lemma farT (hp : 0 < r) (hr : r < 0.01) {x} (hx : 0.45 ≤ rad x) :
    taper s P E r x = s.g .inner x := by
  have far (y) (hy : y ∈ P) : 2 * r ≤ dist x y := by
    have hy' : rad y ≤ 0.4 := h.room.mem h.base.solves.charts hy
    rw [dist_eq_norm]
    linarith only [hy', hx, hr, (abs_le.mp (Fixed.rad_lip x y)).2]
  change s.g .inner x + fog P r x • (E-s.g .inner) x = _
  rw [fog_eq_zero hp far, zero_smul, add_zero]

lemma perT (hp : 0 < r) : Periodic (taper s P E r) s.L :=
  let echo : Periodic (fun y => y ∈ P) s.L := face_per h.base.solves.charts
  let bg := h.base.good.periodic .inner
  Function.Periodic.add bg fun x => congrArg₂ (· • ·)
    (fog_periodic hp (fun y => (echo y).to_iff) x)
    (Function.Periodic.sub h.periodic bg x)

variable [c.Ready]

lemma cv (pos : Ev (0 < ε)) (tiny : Cv ε 0) (cxy : Cv x y) (hy : y ∈ tube 1) :
    CvJet (c.N+1 : ℕ) (taper s P E ε) x (s.g .inner) y := by
  have g := base_reg h.base y hy
  have hu : CAt (c.N+1+1 : ℕ) (E - s.g .inner) y :=
    ((h.reg y).lower (by thinom c)).sub (g.lower (by thinom c))
  have w := h.join (B := E) fun _ _ => .refl ..
  have fade := mist (S := P) pos tiny cxy hu fun z hz => by
    have j := w.mid z hz
    apply JEq.lower _ (show (↑(c.N+1+1):ℕ∞) ≤ Aug.mid c by thinom c)
    simpa only [sub_self] using j.sub (JEq.refl j.right)
  simpa only [Pi.zero_apply, add_zero] using! (CvJet.fixed (g.lower (by thinom c)) cxy).add fade

lemma cool (pos : Ev (0 < ε)) (tiny : Cv ε 0) :
    Ev (Cool s (taper s P E ε)) := by
  apply stable_cool h.base
  · intro x y cxy hx
    exact (h.cv pos tiny cxy (cxy.mem_closed (tube_closed _) hx)).lower (by thinom c)
  · evt [pos]; exact h.perT pos
  · evt [pos, tiny.ev (gt_mem_nhds (by norm_num : (0:ℝ) < 0.01))] with p e
    exact fun x _ hx => h.farT p e hx
  · evt [pos]
    intro x hx
    have g := (base_reg h.base x hx).lower (show (102:ℕ∞) ≤ Aug.mid c by thinom c)
    exact g.add (((fog_cAt pos P x).lower le_top).smul (((h.reg x).lower (by thinom c)).sub g))
  · evt [pos]; exact fun x hx => (h.highT pos x hx).lower (by thinom c)

end Plan
end taper

/-- A standard tapered template. -/
structure Ideal (s : Station c) (D : Drum) (σ a : ℝ) (B : TenF) : Prop where
  room : Room D a σ
  base : Base s
  cool : Cool s B
  high : COn (m c + 7 : ℕ) B (tube 0.8)
  weld : Weld s s.orbit (face D s.orbit a a) (m c + 7 : ℕ) B (s.g .inner)

lemma Plan.ideal [c.Ready] {E ε} (h : Plan s D σ a E) (hp : 0 < ε)
    (hc : Cool s (taper s (face D s.orbit a a) E ε)) :
    Ideal s D σ a (taper s (face D s.orbit a a) E ε) :=
  ⟨h.room, h.base, hc, h.highT hp, h.join fun _ hx => taper_eq hp hx⟩

/-! ## Improving a template on the moving face -/

section

variable {x : ℋ (X 4)} {y : X 4}

/-- Jets small with gain b. -/
abbrev KSmall (K : Scale) (b : ℝ) (k : ℕ∞) (u : ℋ TenF) (x : ℋ (X 4)) : Prop :=
  K.g.Sym k u x 1 (K.val ^ (-b))

namespace KSmall

variable {f : ℋ TenF}

lemma of_pd (hr : Ev (CAt k f x))
    (hd : ∀ w : List (Fin 4), w.length ≤ k → K.Bd (-b) (pds w f x)) :
    KSmall K b k f x :=
  Gauge.Sym.of_one_cost (.of_ev hr) fun w lw _ => (hd w lw).dom

lemma bd (h : KSmall K b k f x) (w : List (Fin 4)) (lw : w.length ≤ k) :
    K.Bd (-b) (pds w f x) :=
  Scale.Bd.of_dom (h.bound_one w lw)

lemma zero_cv (h : KSmall K b k f x) (hb : 0 < b) : CvJet k f x 0 y := by
  refine ⟨h.uc, contDiffAt_const, fun w lw => ?_⟩
  rw [show pds w (0 : TenF) y = 0 by exact pds_zero ..]
  exact (bd h w lw).cv_of_neg (neg_lt_zero.mpr hb)

end KSmall

/-- Shift a jet by a K-small displacement; use one spare derivative. -/
lemma shift_pd {f : TenF} {L R : ℝ} (hL : 0 < L)
    (hp : Periodic f L) (h : COn k f (tube R)) (hb : 0 < b)
    (hx : Ev (x ∈ tube R)) {z : ℋ (X 4)} (d : K.Bd (-b) (z-x))
    (w : List (Fin 4)) (lw : (w.length:ℕ∞) + 1 ≤ k) :
    K.Bd (-b) (pds w f z - pds w f x) := by
  obtain ⟨n, _, y, hy, cx⟩ := (PeriodCompact.tube hL R).slip_cv hx
  let t : ℋ (X 4) := X.cons (n*L) 0
  have d' : K.Bd (-b) ((z+t)-(x+t)) := by simpa only [add_sub_add_right_eq_sub] using d
  have cz := cx.perturb_bd d' (neg_lt_zero.mpr hb)
  have hw : CAt 1 (pds w f) y := (h y hy.1).pds w (by rwa [add_comm])
  exact (d'.post_cv hw cz cx).congr (.all <| congrArg₂ (· - ·)
    ((hp.int_mul n).pds w z) ((hp.int_mul n).pds w x))

lemma op_periodic (h : Base s) {u}
    (hp : Periodic u s.L) : Periodic ((nearOp s).F u) s.L :=
  congrFun ((link h).F (.of_eq <| funext hp)).shift_eq

end

/-! ### The improvement and its two estimates -/

/-- Improved template G: periodic, differs from ideal B by a globally
K-small extension. (We'll ask separately for the weld on the moving
bottom face.) -/
structure Improved (s : Station c) (D : Drum) (σ a : ℝ) (B : TenF) (K : Scale) (b : ℝ)
    (G : ℋ TenF) : Prop extends Ideal s D σ a B where
  pos : 0 < b
  periodic : Ev (Periodic G s.L)
  tiny (x : ℋ (X 4)) : KSmall K b (m c + 5) (G-B) x

variable {B : TenF} {G : ℋ TenF}

lemma Ideal.small (j : Ideal s D σ a B) : face D s.orbit a a ⊆ tube 0.8 :=
  fun _ hx => small_ball (j.room.mem j.base.solves.charts hx)

namespace Improved

variable (h : Improved s D σ a B K b G)
include h

lemma perturb {x : ℋ (X 4)} {y}
    (j : CvJet (m c + 5) B x B y) :
    CvJet (m c + 5) G x B y := by
  have d := ((h.tiny x).zero_cv h.pos).add j
  simp only [Pi.sub_apply, Pi.zero_apply, sub_add_cancel, zero_add] at d
  exact d

lemma cv {x : ℋ (X 4)} (hx : Ev (x ∈ tube 0.8)) {y} (cv : Cv x y) :
    CvJet (m c + 5) G x B y :=
  h.perturb (CvJet.fixed (h.cool.high y (cv.mem_closed (tube_closed _) hx)) cv)

lemma limit {x : ℋ (X 4)} (hx : Ev (x ∈ tube 0.8)) :
    ∃ y ∈ tube 0.8, CvJet (m c + 5) B x B y ∧ CvJet (m c + 5) G x B y := by
  obtain ⟨y, hy, j⟩ := (PeriodCompact.tube h.cool.red.period _).jet_limit
    (.all h.cool.red.periodic) (fun _ _ _ hy => CvJet.fixed (h.cool.high _ hy)) hx
  exact ⟨y, hy.1, j, h.perturb j⟩

lemma reg : Ev (COn (m c + 5) G (tube 0.8)) := by
  refine Ev.forall_imp.mpr fun x hx => ?_
  obtain ⟨_, _, _, j⟩ := h.limit hx
  simpa using j.uc (m c + 5) (by simp)

variable [c.Ready]

/-- Where a point is K-close to the original patch, we get K-close to
the station in low jets (even at the same point). -/
lemma close {x z : ℋ (X 4)} (hx : Ev (x ∈ face D s.orbit a a)) (hz : Ev (z ∈ tube 0.8))
    (d : K.Bd (-b) (z-x)) (w : List (Fin 4)) (lw : w.length + 1 ≤ Aug.mid c) :
    K.Bd (-b) (pds w G z - pds w (s.g .inner) z) := by
  have hxs := hx.mono fun a => h.small a
  have u := (h.tiny z).bd w (by thinom c)
  have v := shift_pd h.cool.red.period h.cool.red.periodic h.high h.pos
    hxs d w (by thinom c)
  have e := shift_pd h.cool.red.period h.base.good.red.periodic (base_reg h.base) h.pos
    (hxs.mono fun a => to_one a) d w (by thinom c)
  refine ((u.add v).sub e).congr ?_
  evt [h.reg, hx, hz] with r hx hz
  rw [show pds w (G-B) z = _ from pds_sub w ((r z hz).lower (by thinom c))
    ((h.high z hz).lower (by thinom c)), (h.weld.mid x hx).jets w (by thinom c)]
  abel

/-- At such points G solves to K-small error even to high order m.
The ideal field has this accuracy (shift from the prism); then use
stability under the globally small perturbation. -/
lemma error {x z : ℋ (X 4)} (hx : Ev (x ∈ face D s.orbit a a)) (hz : Ev (z ∈ tube 0.8))
    (d : K.Bd (-b) (z-x)) :
    KSmall K b (m c) ((nearOp s).F G) z := by
  have hxs := hx.mono fun a => h.small a
  obtain ⟨y, hy, bg, gg⟩ := h.limit hz
  have tb x (hx : x ∈ tube 0.8) := (h.cool.red.good x (to_one hx)).temporal
  have e : KSmall K b (m c) ((nearOp s).F G - (nearOp s).F B) z := by
    have adm {u : ℋ (Ten ℝ)} (cu : Cv u (B y)) : K.g.Adm (unpack u) := by
      have t := tb y hy
      refine ⟨cu.ev (temporal_eventually t), Gauge.Dom.of_ordinary ?_⟩
      exact ((cu.post (CAt.unpack (k := 0) contDiffAt_id).continuousAt).post
        t.temporalSize_cont).dom
    have tw : K.g.Twin (m c + 2) G B z 1 (K.val ^ (-b)) :=
      ⟨gg.sym.of_ordinary.lower (by thinom c), bg.sym.of_ordinary.lower (by thinom c),
        (h.tiny z).lower (by thinom c)⟩
    have dt := (PeriodCompact.tube h.cool.red.period 1).sym (G := K.g)
      (congrFun (link h.base).data.shift_eq)
      (data_reg (k := m c) h.base) (hz.mono fun a => to_one a)
    refine (Frozen.F_twin (s := nearOp s) (s' := nearOp s)
      tw (adm gg.val) (adm bg.val) ⟨dt, dt, ?_⟩).sub_sym
    simpa only [sub_self] using Gauge.Sym.zero
  have reg : COn (m c + 1) ((nearOp s).F B) (tube 0.8) := fun x hx =>
    resid_reg h.base (to_one hx) (tb _ hx) ((h.high _ hx).lower (by thinom c))
  have b : KSmall K b (m c) ((nearOp s).F B) z := by
    refine KSmall.of_pd (hz.mono fun a => (reg _ a).lower (by thinom c)) (fun w lw => ?_)
    refine (shift_pd h.cool.red.period (op_periodic h.base h.cool.red.periodic)
      reg h.pos hxs d w (by thinom c)).congr ?_
    evt [hx]
    rw [(h.weld.solves _ hx).jets w lw, show pds w (0 : TenF) x = 0 by exact pds_zero .., sub_zero]
  simpa only [KSmall, Pi.sub_apply, sub_add_cancel] using Gauge.Sym.add e b

end Improved

/-! ### Correcting to a weld -/

section seam
variable {q : Aug.Play c}

lemma domain_dense (f : Fits s D q) {d} (st : D.Sturdy d) :
    q.domain ⊆ closure (interior q.domain) := by
  let e := f.solves.charts.homeo
  change (e '' q.D) ⊆ closure (interior (e '' q.D))
  rw [← e.image_interior, ← e.image_closure, f.domain,
    ((st.hCones .wedge).lip st.pos).closure_interior]
  exact image_mono subset_closure

lemma trim_temporal (f : Fits s D q) {g} (t : Trim s D q σ g) {x} (hx : x ∈ q.domain) :
    Temporal (tensor g x) := by
  unfold tensor
  rw [t.eq hx]
  exact f.solves.sol.ok.temporal_domain hx

lemma trim_match (f : Fits s D q) {d} (st : D.Sturdy d)
    {g} (t : Trim s D q σ g) {x} (hx : x ∈ q.domain) :
    JEq x (Aug.mid c) g q.g :=
  JEq.of_closure (t.reg x hx) (f.solves.reg.g_domain x hx)
    (closure_mono (interior_mono fun _ hy => t.eq hy) (domain_dense f st hx))

/-- Corrector jets required only on the punctured bottom;
our data solve up to that graph on one side. -/
lemma weld_moving [c.Ready] (h : Base s) (f : Fits s D q) {d} (st : D.Sturdy d)
    (r : Room D a σ) {g G} (t : Trim s D q σ g)
    (reg : COn (m c + 5) G (tube 0.8))
    (j : ∀ x ∈ paint D q '' slit a 0, JEq x (m c + 5) G g) :
    Weld s q (face D q a 0) (m c + 5) G g := by
  have ch := f.solves.charts
  have mem : face D q a 0 ⊆ tube 0.8 :=
    fun _ hx => small_ball (r.mem ch (face_sub r.pos hx))
  have dom := r.domain f
  refine weld h (by enat_omega) (face_slit ch r.sound r.pos)
    (fun _ hx => reg _ (mem hx)) (fun _ hx => t.reg _ (dom hx))
    (fun _ hx => (t.high _ ⟨dom hx.1, hx.2⟩).lower (by thinom c))
    (fun _ hx => to_one (mem hx)) (fun _ hx => trim_temporal f t (dom hx))
    ?_ (image_mono sdiff_subset) j
  intro x hx
  have hs : ‖D.rel (q.psi x)‖ < σ := by
    obtain ⟨y, hy, rfl⟩ := hx
    rw [paint, Function.comp_apply, ch.psi_phi]
    exact r.small y (r.sub hy)
  have o : IsOpen {y | ‖D.rel (q.psi y)‖ < σ} :=
    isOpen_lt (D.rel_reg.continuous.comp ch.homeo.symm.continuous).norm continuous_const
  refine closure_mono ?_ (o.inter_closure ⟨hs, domain_dense f st (dom hx)⟩)
  apply interior_maximal _ (o.inter isOpen_interior)
  rintro y ⟨small, hy⟩
  have hd := interior_subset hy
  rw [ch.mem_domain, f.domain] at hd
  simpa only [ch.phi_psi] using! t.wave _ hd (le_of_lt small)

end seam

lemma Room.in_face (r : Room D a σ) (q : Aug.Play c) {x} (hx : x ∈ slit a 0) :
    paint D q x ∈ face D q a a :=
  ⟨_, r.sub hx.1, rfl⟩

lemma Kit.step (h : Kit s D K b p σ g) (x : ℋ Param) :
    K.Bd (-b) (paint D p x - paint D s.orbit x) :=
  h.input.placed [] (by simp) (rise D x)

lemma Kit.face_step (h : Kit s D K b p σ g) (y : ℋ (X 4)) (hy : Ev (y ∈ face D p a a)) :
    ∃ x : ℋ (X 4), Ev (x ∈ face D s.orbit a a) ∧ K.Bd (-b) (y-x) := by
  change Ev (∃ z ∈ cubeP a a, paint D p z = y) at hy
  obtain ⟨z, hz⟩ := Ev.exists_iff.mp hy
  exact ⟨paint D s.orbit z, hz.mono fun hz => ⟨z, hz.1, rfl⟩,
    (h.step z).congr (hz.mono fun hz => by rw [hz.2])⟩

namespace Kit

variable [c.Ready] (h : Kit s D K b p σ g) (j : Ideal s D σ a B)
include h j

/-- On the punctured moving bottom face, g−B is K-small by the
given upper jet comparisons at corresponding points: B is welded
to base at the stationary points and we can lose one derivative
to pass to the moving ones. -/
lemma tiny (x : ℋ Param) (hx : Ev (x ∈ slit a 0)) :
    KSmall K b (m c+5+1 : ℕ) (g-B) (paint D p x) := by
  have r := j.room
  have cg : Ev (CAt (prep c) g (paint D p x)) := by
    evt [h.input.fits, h.upper.trim, hx] with f t hx
    exact t.high _ ⟨r.domain f ⟨x, hx.1, rfl⟩,
      off_ray f.solves.charts r.sound (rise_punct D hx.2)⟩
  have cb : Ev (CAt (m c + 7 : ℕ) B (paint D p x)) := by
    evt [h.shift.charts, hx] with f hx
    exact j.high _ (small_ball (r.mem f (r.in_face _ hx)))
  apply KSmall.of_pd
  · evt [cg, cb]; exact (cg.lower (by thinom c)).sub (cb.lower (by thinom c))
  intro w lw
  have len : w.length ≤ m c+5+1 := by exact_mod_cast lw
  have u := h.upper.jets w (by thinom c) (rise D x) (hx.mono fun hx =>
    ⟨(r.bottom hx.1).1, rise_punct D hx.2, (r.bottom hx.1).2, (r.small _ (r.sub hx.1)).le⟩)
  have d := shift_pd h.input.base.good.pos j.cool.red.periodic j.high
    h.input.pos (hx.mono fun hx => j.small (r.in_face _ hx)) (h.step x)
    w (by thinom c)
  apply (u.sub d).congr
  evt [cg, cb, hx]
  refine Eq.trans ?_ (pds_sub w (cg.lower (by thinom c)) (cb.lower (by thinom c))).symm
  have jets := j.weld.high _ ⟨r.in_face _ hx,
    off_ray j.base.solves.charts r.sound (rise_punct D hx.2)⟩
  rw [jets.jets w (by thinom c)]
  unfold paint
  simp only [Function.comp_apply, sub_sub_sub_cancel_right]

/-- Extension of the small correction. -/
lemma improve : ∃ G : ℋ TenF,
    Improved s D σ a B K b G ∧
    Ev (Weld s p (face D p a 0) (m c + 5) G g) := by
  have r := j.room
  have hL := h.input.base.good.pos
  have mem : Ev (MapsTo (paint D p) (slit a 0) (tube 1)) := by
    evt [h.shift.charts] with ch
    exact fun x hx => to_one (small_ball (r.mem ch (r.in_face _ hx)))
  have rep : Ev (Periodic (fun z => z ∈ paint D p '' slit a 0) s.L) := by
    evt [h.shift.period, h.shift.charts] with he ch
    rw [← he]; exact slit_per ch
  obtain ⟨_, ok⟩ := shift_ok r.sound hL h.shift mem
  have per := h.upper.trim.mono fun t => show Periodic (g-B) s.L from
    Function.Periodic.sub t.periodic j.cool.red.periodic
  obtain ⟨e, _, bd, w⟩ := patch_small hL (n := m c+5) (Prism.dense r.pos) ok rep per (h.tiny j)
  have i : Improved s D σ a B K b (B+e) := by
    refine ⟨j, h.input.pos, w.mono fun k => Function.Periodic.add j.cool.red.periodic k.1,
      fun x => ?_⟩
    simpa [KSmall] using Gauge.Sym.of_jetBound (w.mono fun k => k.2.1 x) bd.dom
  refine ⟨_, i, ?_⟩
  obtain ⟨_, st⟩ := h.sturdy
  evt [w, h.input.fits, h.upper.trim, i.reg] with w f t reg
  refine weld_moving j.base f st r t reg ?_
  rintro _ ⟨x, hx, rfl⟩
  have cb := j.high _ (small_ball (r.mem f.solves.charts (r.in_face _ hx)))
  have we := w.2.2 _ ⟨x, hx, rfl⟩
  have a1 := we.sub (JEq.refl (f := -B) (cb.lower (by thinom c)).neg)
  simpa only [sub_neg_eq_add, sub_add_cancel, add_comm e B, Nat.cast_add, Nat.cast_ofNat] using a1

end Kit

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Thin
