module

public import OAI.Analysis.PotentialTheory.BiotSavart.Newton
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.Executive.Margins
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.PM.Pose
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.ChartTheory

/-!
# Execution setup and schedule

## Setup for purification

Fix an execution and use all estimates pointwise in the bank.
We need the two gauge books, predictions (even at family members
that won't be used for the final requested area read-off), and
the single-stage theories. In the last file we'll set this up
at every sufficiently separated bank as soon as we have a
suitable physical solver: the inputs of `Works`.
-/

open OAI.Analysis.AsymptoticField OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.IncompressibleFlow.VolumePreserving OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.LayerGeneration.Purify.Executive

open Set Metric Filter LocalizedVorticity Lens
open scoped Topology ContDiff FastVector

variable {p : TierBudgets}

section

abbrev portSetting (p : TierBudgets) (d : Port) (μ : ℝ) : Setting p := ⟨d.h, μ⟩

/-- A test of a chosen nominal design, the predicted packets for
that test, and the records and load/exit rules we'll use to actually
execute it. -/
structure Run (p : TierBudgets) where
  d : Port
  μ : ℝ
  K : Set R3
  Λ : Finset ℝ
  legal : LegalPath (portSetting p d μ)
  ok : d.OK p
  canvas : CanvasOK p d K
  list : ListOK p Λ
  plates : Plates (portSetting p d μ) p.hard

  ι : Type
  P : Party ι
  b : Booth
  G : Motion
  ap : Aperture p b
  drawing : Drawing (portSetting p d μ) (hatch d) b G
  ready : P.Ready (portSetting p d μ) d b G K

  f : ι → VortexLayer.Target
  M : ι → NotationBook
  v : ι → R3 → R3
  u : ι → R3 → R3
  pattern (i) : PatternOK d K Λ (portSetting p d μ) (f i) (u i) (M i)
  last (i) : FinalPattern p K Λ (f i) (M i p.rounds p.modules) (v i)

  main : SpectralBudget p
  quiet : SpectralBudget p
  rule : main.Rule (portSetting p d μ) Λ
  silence : quiet.Rule (portSetting p d μ) {0}

  pm : Records p
  paid : newtonC ≤ p.V
  load (i : ι) (g : Log) :
    hall p d ⊆ g.tape.dom → g.tape.Report p .scrub true g.fog →
    g.start = P.home (portSetting p d μ) i start →
    Lit d Λ (M i 0 p.modules) main quiet g.stop
  exit (i : ι) (g : ExitLog) :
    g.Ready d K (v i) main quiet → RawPortrait p d Λ (f i) g.port.stop

namespace Run
variable (r : Run p)

abbrev s := portSetting p r.d r.μ

@[scoped trop_rule]
lemma pitch : Tropical.Trop.Trigger r.d.h
    (p.V ^ (-2 / 3 : ℝ) * p.E / p.tierBudget 159000 ≤ r.d.h ∧
      r.d.h ≤ p.V ^ (-2 / 3 : ℝ) * p.E * p.tierBudget 159000) :=
  ⟨r.legal.hmin, r.legal.hmax⟩

@[scoped trop_rule]
lemma size : Tropical.Trop.Trigger r.d.δ
    (r.d.δ ≤ p.tierBudget 30500 * 1 ∧ 1 ≤ p.tierBudget 30500 * r.d.δ) := r.ok.size

lemma pos : 0 < r.d.h := by payfund []
lemma delta : 0 < r.d.δ := by payfund []

abbrev C := cart p r.d.h
abbrev hallSet := hall p r.d

variable {X Y : R3}

/-! ## Cartesian screen -/

lemma mem_dom : X ∈ r.C.dom ↔ r.d.h * ‖X‖ < p.tierBudget 41000 := by
  rw [mul_comm, ← lt_div_iff₀ r.pos]
  exact mem_ball_zero_iff

lemma hall_dom : r.hallSet ⊆ r.C.dom := fun _ hx =>
  r.mem_dom.mpr (lt_of_le_of_lt hx (by payfund []))

lemma regular : r.C.Regular r.d.h := Screen.regular_cart p r.pos

lemma cart_D (X) : fderiv ℝ r.C.label X = r.d.h • (1 : Mat 3 3) :=
  (r.d.h • (1 : Mat 3 3)).hasFDerivAt.fderiv

lemma cart_set : StageSet p r.d.h (p.tierBudget 45000) r.C where
  toRegular := r.regular
  size {X} hx := by
    change ‖r.d.h • X‖ ≤ _
    payfund [r.mem_dom.mp hx]
  jac {_} _ := by rw [cart_D, norm_smul, norm_one]; payfund []
  inv {_} _ := by
    rw [cart_D, mat_inverse_smul, mat_inverse_one, norm_smul, norm_one]
    payfund []

/-! ## Port screen -/

abbrev H := hatch r.d

lemma mem_H : X ∈ r.H.dom ↔
    |X 0| < 0.25 * r.d.period ∧ |X 1| < 0.25 * r.d.period :=
  mem_hatch r.pos r.delta

lemma port_open : IsOpen r.H.dom := by
  rw [show r.H.dom = {X | |X 0| < 0.25 * r.d.period} ∩ {X | |X 1| < 0.25 * r.d.period} from
    Set.ext fun _ => r.mem_H]
  exact (isOpen_lt (by fun_prop) continuous_const).inter
    (isOpen_lt (by fun_prop) continuous_const)

lemma inside_dom : r.d.inside ⊆ r.H.dom := by
  have hi : 0.1 * r.d.period < 0.25 * r.d.period :=
    mul_lt_mul_of_pos_right (by norm_num) (by payfund [])
  exact fun _ hx => r.mem_H.mpr ⟨hx.1.trans_lt hi, hx.2.trans_lt hi⟩

lemma dome (hx : X ∈ r.H.dom) : r.d.h • X ∈ r.d.dome := by
  obtain ⟨ha, hb⟩ := r.mem_H.mp hx
  constructor <;> rw [PiLp.smul_apply, smul_eq_mul]
  · payfund [ha]
  · payfund [hb]

lemma hatch_label : r.H.label = r.d.place ∘ (r.d.h • ·) := hatch_eq_cell r.d

lemma hatch_cart (X) : r.H.label X = r.d.h • r.d.cart X := by
  rw [hatch_label, Port.cart, smul_inv_smul₀ r.pos.ne']
  rfl

lemma hatch_size (hx : X ∈ r.H.dom) : ‖r.H.label X‖ ≤ p.tierBudget 31200 := by
  rw [hatch_label]
  have h := (r.ok.chart.gev _ (mem_univ 0) _ (r.dome hx) 0).norm_le
  simp only [map_zero, add_zero] at h
  exact h

lemma hatch_smooth (hx : X ∈ r.H.dom) :
    ContDiffAt ℝ ∞ r.H.label X := by
  rw [hatch_label]
  exact (r.ok.chart.smooth.smooth ⟨mem_univ 0, r.dome hx⟩).comp X
    (contDiffAt_id.const_smul _)

/-- Jacobian from port to Cartesian cell labels. -/
def gate (X : R3) : Mat 3 3 := fderiv ℝ r.d.place (r.d.h • X)

lemma det_gate (hx : X ∈ r.H.dom) : (r.gate X).det = 1 :=
  r.ok.chart.vol _ (mem_univ 0) _ (r.dome hx)

lemma D_label (hx : X ∈ r.H.dom) :
    HasFDerivAt r.H.label (r.d.h • r.gate X) X := by
  have hw : DifferentiableAt ℝ r.d.place (r.d.h • X) :=
    r.ok.chart.toIsChart.diff (mem_univ 0) (r.dome hx)
  rw [hatch_label, show r.d.h • r.gate X = r.gate X * (r.d.h • (1 : Mat 3 3)) from
    ContinuousLinearMap.ext fun _ => (map_smul (r.gate X) _ _).symm]
  exact hw.hasFDerivAt.comp X (r.d.h • (1 : Mat 3 3)).hasFDerivAt

lemma D_cart (hx : X ∈ r.H.dom) :
    HasFDerivAt r.d.cart (r.gate X) X := by
  rw [show r.d.cart = fun Y => r.d.h⁻¹ • r.H.label Y by rw [hatch_label]; rfl]
  simpa only [inv_smul_smul₀ r.pos.ne'] using! (r.D_label hx).const_smul r.d.h⁻¹

lemma norm_gate (hx : X ∈ r.H.dom) :
    ‖r.gate X‖ ≤ geo p ∧ ‖(r.gate X).inverse‖ ≤ geo p := by
  have ha : r.d.chart.ax 0 = 1 := by
    simp only [VortexLayer.Chart.ax, Port.chart, one_pow,
      inv_one, VortexLayer.vertScale_one, one_smul]
  have hg : r.d.chart.L 0 (r.d.h • X) = r.gate X := by rw [VortexLayer.Chart.L, ha]; rfl
  rw [← hg]
  exact ⟨(VortexLayer.ChartBound.norm_L r.ok.chart (mem_univ 0) (r.dome hx)).trans (by payfund []),
    (VortexLayer.ChartBound.norm_inverse_L r.ok.chart (mem_univ 0) (r.dome hx)).trans (by payfund [])⟩

lemma hatch_set :
    StageSet p r.d.h (p.tierBudget 33000) r.H where
  pos := r.pos
  domain := r.port_open
  smooth _ hx := (r.hatch_smooth hx).contDiffWithinAt
  det hx := by rw [(r.D_label hx).fderiv, mat_det_smul, r.det_gate hx, mul_one]
  size hx := (r.hatch_size hx).trans (by payfund [])
  jac hx := by
    rw [(r.D_label hx).fderiv, norm_smul]
    payfund [(r.norm_gate hx).1]
  inv hx := by
    rw [(r.D_label hx).fderiv, mat_inverse_smul, norm_smul]
    payfund [(r.norm_gate hx).2]

/-! ## Transition between frames -/

/-- Pullback coefficient along a change of labels. -/
def pull (A : Mat 3 3) : Bool → Mat 3 3
  | false => transp A
  | true => A.inverse

lemma norm_pull {A : Mat 3 3} {K} (h : ‖A‖ ≤ K ∧ ‖A.inverse‖ ≤ K) (j) :
    ‖pull A j‖ ≤ K := by
  cases j
  · simpa only [pull, norm_transp] using h.1
  · exact h.2

lemma pair_change {S S' : Screen} {F F' : Motion} {t}
    {m m' : ℝ → R3 → R3} {A : Mat 3 3}
    (hm : m t =ᶠ[𝓝 (S.place F t X)] m' t)
    (hx : S.place F t X = S'.place F' t Y)
    (hA : S.D F t X = S'.D F' t Y * A)
    (s : Setting p) (j) :
    (S.pair s F m t).get j X = pull A j ((S'.pair s F' m' t).get j Y) := by
  cases j <;> simp only [pull, Pair.get, Screen.pair, hA]
  · rw [transp_mul, hm.eq_of_nhds, hx, map_smul]
    rfl
  · rw [mat_inverse_mul_rev, curl_op.congr hm, hx, map_smul]
    rfl

lemma place_rest {F : Motion} {t} (ht : F t = id) (S : Screen) : S.place F t = S.label := by
  rw [Screen.place, ht]
  rfl

lemma pair_rest {F : Motion} {t} (ht : F t = id) (S : Screen) (s : Setting p) (m) :
    S.pair s F m t = S.pair s Motion.refl m t := by
  simp only [Screen.pair, Screen.D, place_rest ht]
  rfl

abbrev home (t : ℝ) (i : r.ι) := r.P.home r.s i t

end Run
end

/-!
## Cards from reading the drawing

We play every loop as-is; every shear as a pair of cards,
with a label change at the cut.
-/

structure Scheduled (p : TierBudgets) (g : Stage) (k : ℕ) (o : Op) : Prop where
  valid : g.Valid p
  op : g.ops[k]? = some o

/-- Margin points spent up to an op. -/
def spent (p : TierBudgets) (g : Stage) (k : ℕ) :=
  if k = g.ops.length then 20 * (g.index p + 1) else 20 * g.index p + 2 * k

lemma spent_zero (p : TierBudgets) (g : Stage) :
    spent p g 0 = 20 * g.index p := by
  rw [spent, ite_eq_right g.length_pos.ne, Nat.mul_zero, Nat.add_zero]

lemma spent_end (p : TierBudgets) (g : Stage) :
    spent p g g.ops.length = 20 * (g.index p + 1) := by
  rw [spent, ite_eq_left rfl]

variable {g : Stage} {k : ℕ} {o : Op}

namespace Scheduled

variable (h : Scheduled p g k o)
include h

lemma index : k < g.ops.length := (List.getElem?_eq_some_iff.mp h.op).choose

lemma cost : spent p g k + 2 ≤ spent p g (k + 1) := by
  rw [spent, ite_eq_right h.index.ne, spent]
  have := g.length_le
  split <;> omega

lemma limit : spent p g (k + 1) ≤ points p := by
  have := h.valid.index_lt
  have := h.index
  have := g.length_le
  rw [points, spent]
  split <;> omega

omit h in
lemma start_le : start ≤ g.time p k := by
  apply le_trans _ ((g.time_mono p).monotone (Nat.zero_le _))
  rw [Stage.time_zero, start, ← tick_zero p]
  exact (tick_lt p).monotone (Nat.zero_le _)

lemma stop_le : g.time p (k + 1) ≤ g.hi p := by
  rw [← Stage.time_end]
  exact (g.time_mono p).monotone h.index

lemma end_le : g.time p (k + 1) ≤ release := by
  rw [release, ← tick_count p]
  exact h.stop_le.trans ((tick_lt p).monotone h.valid.index_lt)

lemma split_le (ho : o ≠ .finish) : g.time p (k + 1) ≤ split p := by
  by_cases hg : g = .finish
  · subst g
    have hk : k < 3 := h.index
    have : k ≠ 2 := by
      rintro rfl
      exact ho (Option.some.inj h.op.symm)
    exact (Stage.time_mono p _).monotone (by omega)
  apply le_trans h.stop_le
  have hv : Stage.finish.Valid p := trivial
  have hi := h.valid.index_lt
  have hn : g.index p ≠ Stage.finish.index p := fun he =>
    hg (Stage.index_inj h.valid hv he)
  have hlt : g.index p < Stage.finish.index p := by
    have hf : Stage.finish.index p = count p - 1 := rfl
    omega
  have hz : g.hi p ≤ Stage.finish.time p 0 := by
    rw [Stage.time_zero]
    exact (tick_lt p).monotone hlt
  exact hz.trans ((Stage.time_mono p _).monotone (by decide))

omit h in
lemma duration :
    3 * (p.tierBudget 97000)⁻¹ ≤ g.time p (k + 1) - g.time p k := by
  have h1 : 0 < (count p : ℝ) := by exact_mod_cast count_pos p
  have h2 : (g.ops.length : ℝ) ≤ 6 := by exact_mod_cast g.length_le
  have h3 : 0 < (g.ops.length : ℝ) := by exact_mod_cast g.length_pos
  rw [Stage.time_succ, add_sub_cancel_left, Stage.width, Purify.duration]
  payfund [Tuned.tiny_count (p := p), h1, h2, h3]

end Scheduled

namespace Run

variable (r : Run p)

lemma length_pos : 0 < r.b.L := by payfund [r.ap.length, r.ap.supp]
lemma support : r.b.W < r.b.L / 2 := by
  linarith only [r.ap.length, r.ap.supp]

/-! ## Physical exterior -/

structure Outside (o : Op) (a z : ℝ) (F : Motion) : Prop where
  per : F.Per r.b.L
  velocity : EqOn F.velocity (r.G.per r.b.L).velocity (Icc a z)
  fwd (t) : MapsTo (F t) (perBox r.b.L) (perBox r.b.L)
  bwd (t) : MapsTo (F.symm t) (perBox r.b.L) (perBox r.b.L)
  exterior : ∃ U, (r.b.budget (o.seat p)).Tether a z U ∧
    ∀ t, EqOn (F t) (U t) (perBox r.b.L \ closedBall 0 (o.seat p))

variable {a z : ℝ} {F : Motion}

lemma box (h : F.SupportedIn (closedBall 0 r.b.W)) (t) :
    MapsTo (F.per r.b.L t) (perBox r.b.L) (perBox r.b.L) := by
  intro x hx
  rw [h.per_apply r.length_pos r.support t hx]
  exact h.mapsTo_perBox r.support t hx

lemma periodization (h : (r.b.budget (o.seat p)).Event a z F) :
    F.IsPeriodization (F.per r.b.L) r.b.L :=
  h.supp.periodization r.length_pos r.support

lemma outside (h : (r.b.budget (o.seat p)).Event a z F)
    (hv : EqOn r.G.velocity F.velocity (Icc a z)) :
    r.Outside o a z (F.per r.b.L) where
  per := (r.periodization h).per
  velocity t ht := by
    rw [h.supp.velocity_per r.length_pos r.support,
      r.drawing.event.supp.velocity_per r.length_pos r.support, hv ht]
  fwd := r.box h.supp
  bwd t := by
    rw [h.supp.symm_per r.length_pos r.support]
    exact r.box h.supp.symm t
  exterior := by
    obtain ⟨U, hu, he⟩ := h.tether
    exact ⟨U, hu, fun t x hx =>
      ((r.periodization h).eq t hx.1).trans (he t x hx.2)⟩

variable {r}

lemma Outside.ret (h : r.Outside o a z F) :
    r.Outside o a z (returning F z) where
  per := by
    have hf : (F.symm.freeze z).Per r.b.L := fun _ => h.per.symm z
    exact hf.trans h.per
  velocity t ht := by rw [returning, Motion.velocity_freeze_trans, h.velocity ht]
  fwd t _ hx := h.fwd t (h.bwd z hx)
  bwd t _ hx := h.fwd z (h.bwd t hx)
  exterior := by
    obtain ⟨U, hu, he⟩ := h.exterior
    refine ⟨U, hu, fun t x hx => ?_⟩
    have hz : F z x = x := by rw [he z hx, hu.rest z right_notMem_Ioo]; rfl
    have hi : F.symm z x = x := (F.bijective z).1 ((F.apply_symm_apply z x).trans hz.symm)
    rw [returning, Motion.trans_apply, Motion.freeze_apply, hi, he t hx]

lemma Outside.radial (h : r.Outside o a z F) {x} (hx : x ∈ perBox r.b.L) (t) :
    ‖F t x‖ ≤ max (o.seat p) ‖x‖ + r.b.H⁻¹ := by
  obtain ⟨U, hu, he⟩ := h.exterior
  let y := U.symm t (F t x)
  have heq : U t y = F t x := U.apply_symm_apply ..
  have hy : y ∈ perBox r.b.L :=
    hu.supp.symm.mapsTo_perBox r.support t (h.fwd t hx)
  have hy' : ‖y‖ ≤ max (o.seat p) ‖x‖ := by
    by_cases hy' : y ∈ closedBall 0 (o.seat p)
    · exact le_max_of_le_left (mem_closedBall_zero_iff.mp hy')
    · have hxy := (F.bijective t).1 ((he t ⟨hy, hy'⟩).trans heq)
      rw [hxy]
      exact le_max_right _ _
  rw [← heq]
  exact (sub_le_iff_le_add'.mp (le_of_abs_le (hu.pose t y))).trans (by gcongr)

/-! ## Card construction -/

variable (r)

lemma card {a' z' : ℝ} {i j} {load : Bool} {S : Screen}
    (hs : Scheduled p g k o)
    (hS : S = o.screen r.s r.H)
    (ha : g.time p k ≤ a') (hz : z' ≤ g.time p (k + 1))
    (ht : (p.tierBudget 97000)⁻¹ ≤ z' - a')
    (hi : i < j) (hj : j ≤ spent p g (k + 1))
    (hload : load = true → a' = start ∧ o = .scrub)
    (hb : r.Outside o (g.time p k) (g.time p (k + 1)) F)
    (hp : o.Shows r.s S F a' z') :
    Card.Valid ⟨a', z', F, o, load, i, j⟩ r.s S r.b r.G := by
  have hs' : start ≤ g.time p k := Scheduled.start_le
  exact {
    start_le := hs'.trans ha
    end_le := hz.trans hs.end_le
    time := ⟨ht, (sub_le_sub (hz.trans hs.end_le) (hs'.trans ha)).trans
      (by norm_num [start, release])⟩
    lt := hi
    limit := hj.trans hs.limit
    first := hload
    screen := by
      change StageSet p r.s.h (o.seat p) S
      rw [hS, Op.seat, Op.screen]
      split
      · exact r.hatch_set
      · exact r.cart_set
    pose := hp
    view := fun ht => by
      obtain ⟨q, _, hv, hc⟩ :=
        PM.select r.legal.toPitchOK hp ht (wide := False) False.elim
      exact ⟨q, hv, hc.cap, hc.swept, hc.span⟩
    vel := hb.velocity.mono (Icc_subset_Icc ha hz)
    per := hb.per
    tether := by
      obtain ⟨U, hu, he⟩ := hb.exterior
      exact ⟨U, hu.bound, hu.pose, he⟩
    radial := hb.radial
  }

theorem loop_card (hs : Scheduled p g k o) (ho : ∀ w, o ≠ .shear w)
    {S : Screen} (hS : S = o.screen r.s r.H)
    {load : Bool} (hload : load = true → g.time p k = start ∧ o = .scrub) :
    ∃ F, Card.Valid
      ⟨g.time p k, g.time p (k + 1), F, o, load, spent p g k, spent p g (k + 1)⟩ r.s S r.b r.G ∧
      F (g.time p k) = id ∧ F (g.time p (k + 1)) = id := by
  subst S
  obtain ⟨F, h, hv⟩ := r.drawing.read hs.valid k o hs.op
  obtain ⟨hz, hp⟩ := h.loop ho
  have hi := r.periodization h.event
  have ha := hi.id r.length_pos (h.event.start _ le_rfl)
  refine ⟨_, r.card hs rfl le_rfl le_rfl ?_ ?_ le_rfl hload
    (r.outside h.event hv) hp, ha, hi.id r.length_pos hz⟩
  · exact le_trans (by payfund []) Scheduled.duration
  · exact lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hs.cost

/-- Two frames, valid and matching for a shear. The change-of-label identity
is used with its derivative (hence applies to the full pair). -/
structure Elbow (w : Shear) (i j : ℕ) (a z : ℝ) (F G : Motion) : Prop where
  out : Card.Valid ⟨a, cut a z, F, .shear w, false, i, i + 1⟩ r.s r.C r.b r.G
  back : Card.Valid ⟨cut a z, z, G, .shear w, false, i + 1, j⟩ r.s r.C r.b r.G
  start : F a = id
  stop : G z = id
  change (X) (hx : X ∈ r.C.dom) :
    r.C.place G (cut a z) (X + w.jump r.s X) = r.C.place F (cut a z) X

private lemma cut_inside {a z d : ℝ} (hd : 0 < d) (hw : 3 * d ≤ z - a) :
    a ≤ cut a z ∧ cut a z ≤ z ∧ d ≤ cut a z - a ∧ d ≤ z - cut a z := by
  rw [cut]
  constructor
  · linarith
  exact ⟨by linarith, by linarith, by linarith⟩

theorem shear_cards {w : Shear} (hs : Scheduled p g k (.shear w)) :
    ∃ F G, r.Elbow w (spent p g k) (spent p g (k + 1)) (g.time p k) (g.time p (k + 1)) F G := by
  obtain ⟨F, h, hv⟩ := r.drawing.read hs.valid k _ hs.op
  obtain ⟨hp, hp', he⟩ := h.shear w rfl
  have hb := r.outside h.event hv
  obtain ⟨ha, hz, ha', hz'⟩ :=
    cut_inside (by payfund []) (Scheduled.duration (p := p) (g := g) (k := k))
  have hS : r.C = (Op.shear w).screen r.s r.H := rfl
  refine ⟨_, _, {
    out := r.card hs hS le_rfl hz ha' (Nat.lt_succ_self _) (Nat.le_of_lt hs.cost)
      (by simp) hb hp
    back := r.card hs hS ha le_rfl hz' hs.cost le_rfl (by simp) hb.ret hp'
    start := (r.periodization h.event).id r.length_pos (h.event.start _ le_rfl)
    stop := funext fun _ => (F.per _).apply_symm_apply _ _
    change := ?_
  }⟩
  intro X hx
  rw [Screen.place, Function.comp_apply, returning, Motion.trans_apply, Motion.freeze_apply]
  have he' : r.C.label (X + w.jump r.s X) =
      F.per r.b.L (g.time p (k + 1)) (r.C.label X) := (he X hx).symm
  rw [he', Motion.symm_apply_apply]
  rfl

/-! ## Transfer across a cut -/

namespace Elbow

variable {r} {i j : ℕ} {G : Motion} {w : Shear} (e : r.Elbow w i j a z F G) {X : R3}

lemma inv_jac :
    (w.jac r.s (-1) X).inverse = w.jac r.s 1 X := by
  apply ContinuousLinearMap.inverse_eq
  · exact w.jac_mul r.s X 1
  · have h := w.jac_mul r.s X (-1)
    rw [neg_neg] at h
    exact h

include e

lemma change' (hx : w.back r.s X ∈ r.C.dom) :
    r.C.place G (cut a z) X = r.C.place F (cut a z) (w.back r.s X) := by
  rw [← e.change _ hx, w.jump_back]

lemma jac (hx : w.back r.s X ∈ r.C.dom) :
    r.C.D G (cut a z) X = r.C.D F (cut a z) (w.back r.s X) * w.jac r.s (-1) X := by
  have hd := r.plates.bwd w X
  have he : r.C.place G (cut a z) =ᶠ[𝓝 X] r.C.place F (cut a z) ∘ w.back r.s :=
    (hd.continuousAt.eventually (r.regular.domain.eventually_mem hx)).mono
      (fun _ hy => e.change' hy)
  have hf := (r.regular.smooth_place F (cut a z)).contDiffAt (r.regular.domain.mem_nhds hx)
  rw [Screen.D, he.fderiv_eq]
  exact ((hf.differentiableAt (by simp)).hasFDerivAt.comp X hd).fderiv

lemma swap (hx : w.back r.s X ∈ r.C.dom) (m) (b) :
    (r.C.pair r.s G m (cut a z)).get b X =
    w.mat r.s b X ((r.C.pair r.s F m (cut a z)).get b (w.back r.s X)) := by
  have h : w.mat r.s b X = pull (w.jac r.s (-1) X) b := by
    cases b
    · rfl
    · exact inv_jac.symm
  rw [h]
  exact pair_change .rfl (e.change' hx) (e.jac hx) _ _

lemma handoff {B : Set R3} (hB : B ⊆ r.C.dom)
    (h : ∀ Y, w.back r.s Y ∈ B → ∀ b, ‖w.mat r.s b Y‖ ≤ p.tierBudget 210000) :
    Handoff p (r.C.place F (cut a z)) B (r.C.place G (cut a z)) (w.back r.s ⁻¹' B) := by
  intro X hx
  let Y := X + w.jump r.s X
  have hY : w.back r.s Y = X := w.back_jump ..
  have hB' : w.back r.s Y ∈ B := hY.symm ▸ hx
  refine ⟨Y, hB', (e.change _ (hB hx)).symm, ?_, ?_⟩
  · change ‖(r.C.D F (cut a z) X).inverse * r.C.D G (cut a z) Y‖ ≤ _
    rw [e.jac (hB hB'), hY, ← mul_assoc, mat_inverse_mul (r.regular.det_ne _ _ (hB hx)),
      one_mul, ← norm_transp]
    exact h Y hB' false
  · change ‖(r.C.D G (cut a z) Y).inverse * r.C.D F (cut a z) X‖ ≤ _
    rw [e.jac (hB hB'), hY, mat_inverse_mul_rev, inv_jac, mul_assoc,
      mat_inverse_mul (r.regular.det_ne _ _ (hB hx)), mul_one]
    exact h Y hB' true

end Elbow
end Run
end VorticityPreparation.LayerGeneration.Purify.Executive

end

end OAI.MathematicalPhysics.NavierStokes
