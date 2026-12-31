module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Phys.VariationAndLongitudeEvolution
import OAI.Analysis.NormEstimates.Triangle

/-!
# Fast plots

On the last half of the final heat card the placement is parked.
This lets us get smooth physical entrance profiles of the right
size on the diffusive scale; we do this on a disk too.

Longitude correction is zero and only vertical entrance jets are needed
at sharp price. We transfer velocity and entrance estimates through
the two continuing charts. The output `Head.shuttle` collects all the
inputs for the spectral method here.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.NormEstimates OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open Set
open scoped ContDiff FastVector FastVorticity

namespace VorticityPreparation.LayerGeneration.Phys
open VortexLayer

section Entrance
open Metric LP Chamber Bleaching Purify Purify.Executive

namespace Tour

variable {d : Rigging} {k : ℕ} {w : Tour d k} {r : Slot d} {C : Set R3}

/-- Final Purify slab. -/
abbrev roost (d : Rigging) : Segment :=
  ⟨(split d.p + release) / 2, release⟩

lemma Slip.parks (s : w.Slip r C) :
    (roost d).Good ∧ (d.p.tierBudget 120000)⁻¹ ≤ (roost d).b - (roost d).a ∧
      (roost d).I ⊆ Icc (split d.p) release ∧ ∀ t ∈ (roost d).I, r.F t = _root_.id := by
  have le : split d.p ≤ (roost d).a :=
    by dsimp only [roost]; linarith only [s.lt]
  have lo : start ≤ split d.p := s.split_time ▸ s.good.card.start_le
  refine ⟨⟨le_trans (by norm_num [start]) (lo.trans le), by dsimp only [roost]; linarith only [s.lt],
    by norm_num [roost, release]⟩, ?_, Icc_subset_Icc_left le, ?_⟩
  · have l : (d.p.tierBudget 97000)⁻¹ ≤ release - split d.p := by
      rw [← s.release_time, ← s.split_time]; exact s.good.card.time.1
    change _ ≤ release - (_ + _) / 2
    linarith only [l, show (d.p.tierBudget 120000)⁻¹ * 2 ≤ (d.p.tierBudget 97000)⁻¹ by payfund []]
  · have h := s.good.card.pose
    rw [s.finish] at h
    change ∀ t ∈ Icc ((split d.p + release) / 2) release, r.F t = _
    rw [← s.release_time, ← s.split_time]
    exact Screen.Heat.park h

variable [KernelTheory] [Chamber.ViscousTheory] [SmoothingLaw d.p (tier k 120)]

lemma Harbor.smooth {z : ℂ} (h : w.Harbor z) :
    let a := d.p.D ^ (-0.08 : ℝ) * d.p.a
    JetBoundOn (tier k 120) 1 d.p.V⁻¹ ((w.post z).A.m release) univ
        (d.p.tierBudget 130000 * (a * d.h ^ 2)) ∧
    JetBoundOn (tier k 120) 1 d.p.V⁻¹ ((w.post z).A.w release) univ
        (d.p.tierBudget 130000 * (a * d.h)) := by
  obtain ⟨r, C, s, g⟩ := h.endgame
  obtain ⟨sg, len, i, park⟩ := s.parks
  have j := i.trans h.clear.sub
  have j' : (roost d).I ⊆ d.plan.I := j.trans (Icc_subset_Icc_right w.ok.rf)
  have sl := w.slab (n := tier k 120) sg len j' h.norm
    ((h.clear.fields.1.mono j).held (by payfund []) (fun _ ht x =>
      ((h.vault _ (i ht)).tiny x).trans (by payfund [])))
    (h.clear.feed.vorts.mono j)
  have a t (ht : t ∈ (roost d).I) := g t (s.time.symm ▸ i ht)
  have b t (ht : t ∈ (roost d).I) := (a t ht).parked s.finish (park t ht)
  have c := h.clear.actEq
  refine SmoothingLaw.fast sl ?_ ?_
    ((h.clear.wa.mono i).held (by payfund []) (fun t ht x => (b t ht x).1.2))
    ((h.clear.ma.mono i).held (by payfund []) (fun t ht x => (b t ht x).1.1))
    (fun _ _ => rfl) ?_ ?_ (c.2.w.mono i) (fun _ ht => c.1.curl_eq _ (i ht)) (c.2.m.mono i)
  · constructor <;> payfund [w.ok.pitch]
  · constructor <;> payfund [w.ok.pitch]
  · intro t ht x
    have l := (norm_imVec_le _).trans ((a t ht).storage.sup x)
    simp [Bleaching.overlay] at l
    exact l.trans (by payfund [])
  · exact fun t ht x => (norm_imVec_le _).trans (((a t ht).self x).trans (by payfund []))

end Tour

namespace Fast

variable {d : Rigging} {k : ℕ} {x : Exposure d k}

/-- Interpolate to discard cold contributions even in high jets. -/
lemma chill (w : Tour d k) {f : R3 → C3} {y : R3}
    (b : JetBoundOn (tier k 270 + 1) 1 1 f univ (d.p.tierBudget 260600))
    (a : ∀ z ∈ closedBall y d.p.V⁻¹, ‖f z‖ ≤ (d.p.bond 14000)⁻¹) :
    JetBoundAt (tier k 120) 1 d.p.V⁻¹ f y (d.p.bond 13900)⁻¹ :=
  have j : JetBoundOn (2 * tier k 120) 1 d.p.V⁻¹ f (closedBall y d.p.V⁻¹) (d.p.tierBudget 260600) :=
    fun _ _ => ((b _ trivial).order (by tierfee)).shrink (by payfund [])
  have w := w.weight.down (2 * tier k 120)
  have l : interpCost 1 ^ (2 * tier k 120) ≤ d.p.tierBudget 1 :=
    (pow_le_pow_left₀ (interpCost_pos _).le (interpCost_one_le.trans (by payfund [])) _).trans
      (w.lift 0 1 (by decide))
  (j.interp_half (by payfund []) a).weaken (by payfund [l, interpCost_pos 1])

/-- Entrance unit for each physical channel. -/
def floor (d : Rigging) : Bool → ℝ
  | false => d.p.a * d.h ^ 2
  | true => d.p.a * d.h

def bubble (d : Rigging) (z : R3) := ball (d.U.F release z) (radius d / 2)

variable [KernelTheory] [Chamber.ViscousTheory] [SmoothingLaw d.p (tier k 120)]

lemma View.entrance (h : View x release) {z : R3} (hz : z ∈ d.U.dom)
    {u : ℂ} (g : x.w.Harbor u) (b) :
    JetBoundOn (tier k 120) 1 d.p.V⁻¹ ((x.w.post u).stack.total.field b release)
      (bubble d z) (capital d * floor d b) := by
  intro y hy
  have low q (hq : q ∈ closedBall y d.p.V⁻¹) := by
    have e := (dist_triangle q y _).trans (add_le_add (mem_closedBall.mp hq) (mem_ball.mp hy).le)
    have m : dist q (d.U.F release z) ≤ radius d := e.trans (by payfund [])
    have box := h.boxed (h.chartU.near _ h.row _ hz) m
    obtain ⟨s, p⟩ := h.remote hz (mem_closedBall.mpr m)
    exact And.intro (h.cold_disk (i := .S) g box (s.trans (by norm_num)))
      (h.cold_disk (i := .P) g box (p.trans (by norm_num)))
  cases b
  · have s := chill x.w ((g.level .S).m.jet g.time) (fun _ h => (low _ h).1.1)
    have p := chill x.w ((g.level .P).m.jet g.time) (fun _ h => (low _ h).2.1)
    exact (((g.smooth.1 y trivial).add s).add p).weaken (by unfold floor; payfund [h.pitch])
  · have s := chill x.w ((g.level .S).w.jet g.time) (fun _ h => (low _ h).1.2)
    have p := chill x.w ((g.level .P).w.jet g.time) (fun _ h => (low _ h).2.2)
    exact (((g.smooth.2 y trivial).add s).add p).weaken (by unfold floor; payfund [h.pitch])

end Fast
end Entrance

/-!
## Using a fast chart

We allow any continuing chart embedded in U with pointwise
well-conditioned change-of-frame. The fast longitude is static.
-/

open Fast

instance : Zero Meridian := ⟨⟨0, 0⟩⟩

namespace Pane

variable {d : Rigging} (p : Pane d true) {x z : R3} {t : ℝ}

/-- The Fast plot. -/
def snap (f : Pool) := p.bind f 0

/-- Identification with a U label and frame. -/
structure Link (t : ℝ) (x z : R3) : Prop where
  label : z ∈ d.U.dom
  here : p.q.F t x = d.U.F t z
  frame : ∃ C : Mat 3 3, p.q.col t x = col d t z * C ∧ ‖C‖ ≤ 2 ∧ ‖C.inverse‖ ≤ 2

/-- Fast chart with pointwise frame identification. -/
structure Shuttle : Prop extends base : p.Good where
  times : Icc release d.g ⊆ p.I
  link : ∀ t ∈ Icc release d.g, ∀ x ∈ p.S, ∃ z, p.Link t x z

lemma shuttle_outer (h : d.OK) : (outer d true).Shuttle :=
  have g := good_outer (a := true) h
  ⟨g, Icc_subset_Icc_right h.gs, fun _ _ x hx =>
    ⟨x, g.inside hx, rfl, 1, (mul_one _).symm,
      by simp, by simp⟩⟩

open Rigging in
lemma shuttle_central (h : d.OK) : (central d true).Shuttle := by
  have g := good_central (a := true) h
  refine ⟨g, Icc_subset_Icc_right h.gf, fun t ht x hx => ?_⟩
  have hx := g.inside hx
  have b : ‖tilt d.bind d.Q⁻¹ x‖ ≤ 1 := by payfund [h.tilt_bind d.Q⁻¹ x, h.pitch, h.q]
  refine ⟨_, h.bind_dom hx, rfl, ramp 1 (tilt d.bind d.Q⁻¹ x), h.col_bind true
    ⟨ht.1, ht.2.trans h.gs⟩ hx, (norm_ramp_le ..).trans (by pay [b]), ?_⟩
  rw [← one_smul ℝ (ramp 1 _).inverse, ← aft_eq one_ne_zero]
  exact (norm_aft_le ..).trans (by pay [b])

variable {p}

lemma Link.beta₂ {A B A' B'} {f : R3 → R3} (l : p.Link t x z)
    (h : Fast.Ping f (d.U.F t z) (col d t z) A B)
    (a : d.p.V * (A * 2) ≤ A') (b : d.p.V * (B * 2) ≤ B') :
    ‖(p.q.beta t x f).1‖ ≤ A' ∧ ‖(p.q.beta t x f).2‖ ≤ B' := by
  obtain ⟨C, e, c, _⟩ := l.frame
  unfold Frame.beta
  rw [l.here, e]
  change ‖d.p.V⁻¹⁻¹ • _‖ ≤ _ ∧ ‖d.p.V⁻¹⁻¹ • (fderiv ℝ f _ * (col d t z * C))‖ ≤ _
  rw [inv_inv, ← mul_assoc]
  constructor
  · exact le_trans (by payfund [h.val]) a
  · exact le_trans (by payfund [h.grad, c]) b

lemma Link.beta {A} {f : R3 → R3} (l : p.Link t x z)
    (h : Fast.Ping f (d.U.F t z) (col d t z) A) :
    ‖p.q.beta t x f‖ ≤ d.p.V * (A * 2) :=
  max_le_iff.mpr (l.beta₂ h le_rfl le_rfl)

namespace Shuttle
variable (h : p.Shuttle)
include h

lemma snug (u) (ht : t ∈ Icc release d.g) : p.Snug 0 u t := by
  refine ⟨h.base, h.times ht, differentiable_const _, fun _ => rfl, ?_, ?_⟩
  · intro x _
    change ‖(0 : ℝ)‖ ≤ _
    payfund [h.range (h.times ht)]
  · intro x _
    rw [show (0 : Meridian).ℓ u t = fun _ => 0 from rfl, fderiv_fun_const, Pi.zero_apply]
    payfund [h.range (h.times ht)]

lemma attaches (f : Pool) (u) : p.Attaches 0 f u (Icc release d.g) := by
  refine ⟨h.snug u, TransportEquation.zero .advect, ?_,
    fun _ _ => differentiable_const _, fun _ _ _ _ => rfl⟩
  rw [show (0 : Meridian).ℓ u = (0 : Meridian).src u from rfl,
    show (fun t => grad ((0 : Meridian).src u t)) = 0 from funext fun _ => grad_op.zero]
  exact TransportEquation.zero .lieOne

end Shuttle

/-- State when longitude zero, written as a function of a physical
impulse-vorticity pair. -/
def still (p : Pane d true) (t : ℝ) (m w : R3 → R3) (x : R3) :=
  GS.pack ((M d)⁻¹ • transp (p.q.col t x) (m (p.q.F t x)))
    ((d.Q⁻¹ / M d) • (p.q.col t x).inverse (w (p.q.F t x))) 0 0

/-- Identify the masked GS as the stationary state not just at the working labels
but at all nearby labels (for jets). -/
lemma Shuttle.same (h : p.Shuttle) (f : Pool) (u)
    (ht : t ∈ Icc release d.g) (hx : x ∈ p.S) :
    (p.snap f).gs u t =ᶠ[nhds x] p.still t (f.m u t) (f.w u t) := by
  have e := h.snug u ht
  have b : 0.06 < p.flat.hot x := lt_of_lt_of_le (by norm_num) (Pane.mem hx)
  filter_upwards [h.hot_cont.continuousAt.eventually (le_mem_nhds b)] with y hy
  have eq : p.receive 0 u t = id := (e.back f).symm
  change p.film f 0 u t (p.receive 0 u t y) = _
  rw [eq, id_eq, film, bright hy, one_smul, e.fixed rfl, Frame.readState, Frame.state, grad_op.zero]
  simp only [Pi.zero_apply, mul_zero, map_zero, smul_zero]
  rfl

end Pane

namespace Fast.Limit
variable {d : Rigging} {k : ℕ} {x : Exposure d k} {t : ℝ} {z : R3}

lemma packet (h : Limit x t) (hz : z ∈ d.U.dom) :
    ‖transp (col d t z) (x.total.m t (d.U.F t z))‖ ≤ 100 * factor d * M d ∧
    ‖(col d t z).inverse (x.total.w t (d.U.F t z))‖ ≤ 100 * factor d * N d := by
  obtain ⟨m, w⟩ := h.pairing (Chart.labelAt_self _ _ hz) false
  obtain ⟨s, p⟩ := h.remote hz (Metric.mem_closedBall_self (by payfund []))
  obtain ⟨s, v⟩ := h.current.tail .S _ (s.trans (by norm_num))
  obtain ⟨p, a⟩ := h.current.tail .P _ (p.trans (by norm_num))
  constructor
  · change ‖transp _ (x.m .A false _ _ + x.m .S false _ _ + x.m .P false _ _)‖ ≤ _
    rw [map_add, map_add]
    payfund [m, s false, p false, h.norm_col hz, norm_transp (col d t z), h.prices]
  · change ‖(col d t z).inverse (x.vor .A false _ _ + x.vor .S false _ _ + x.vor .P false _ _)‖ ≤ _
    rw [map_add, map_add]
    payfund [w, v, a, h.norm_inv hz, h.prices]

lemma size {p : Pane d true}
    (h : Limit x t) (g : p.Shuttle) (hz : z ∈ p.S) :
    ‖(p.snap x.w.pool).gs x.u t z‖ ≤ fastCost d := by
  obtain ⟨y, l⟩ := g.link t h.fast z hz
  obtain ⟨C, e, b, i⟩ := l.frame
  rw [(g.same _ _ h.fast hz).eq_of_nhds]
  change ‖p.still t (x.total.m t) (x.total.w t) z‖ ≤ _
  rw [Pane.still, l.here, e, transp_mul, mat_inverse_mul_rev, mul_apply_eq_comp, mul_apply_eq_comp]
  apply (GS.packL.le_opNorm (_, _, _, _)).trans
  unfold fastCost
  payfund [h.packet l.label, b, i, norm_transp C, h.prices, GS.norm_packL_le]

end Fast.Limit

/-!
## Longitudinal jets at Fast entrance

Use pre-release (not tiny) disk width to transfer slab smoothing to
all real secants, then pass through the vertical chart map.
-/

namespace Pane

variable {d : Rigging} (p : Pane d true)

def rise (x : R3) (t : ℝ) :=
  x + (p.q.d release * t) • ez

namespace Shuttle

variable {p} (g : p.Shuttle) {n : ℕ} (w : Weight d.p n)
include g w

lemma growing {x : R3} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : R3 → E}
    (hf : JetBoundAt n 2 (d.p.tierBudget 112000)⁻¹
      (fun z => f (x + p.q.ax release z)) 0 (d.p.tierBudget 112000)) :
    JetBoundAt n 1 d.p.V (fun t => f (p.rise x t)) 0 (d.p.tierBudget 113000) := by
  let L := ContinuousLinearMap.toSpanSingleton ℝ (d.p.V⁻¹ • ez)
  have j := w.unitAt (s := 1) hf 112100 112200 (by payfund []) (by payfund [])
  rw [← L.map_zero] at j
  refine ((j.precomp L ?_).weaken (by payfund [])).congr ?_
  · simp [L, norm_smul]; payfund []
  filter_upwards with t
  simp [L, rise, Frame.d, Chart.ax, smul_apply]
  simp only [smul_smul]
  have := g.Rpos (g.times ⟨le_rfl, g.rg⟩)
  congr 3
  field_simp
  rfl

/-- Stick to the vertical in labels; at the diffusive-scale vertical
step one can use the sharp physical jets with affordable scaling cost. -/
lemma stick {x} (hx : x ∈ p.S) {m v : R3 → R3}
    (jm : JetBoundAt n 1 d.p.V⁻¹ m (p.q.F release x) (d.p.D ^ (-1 : ℝ) * floor d false))
    (jv : JetBoundAt n 1 d.p.V⁻¹ v (p.q.F release x) (d.p.D ^ (-1 : ℝ) * floor d true)) :
    JetBoundAt n 1 1 (fun t => p.still release m v (p.rise x t)) 0 (fastCost d) := by
  have dom := g.inside hx
  have t := g.times ⟨le_rfl, g.rg⟩
  have l := g.growing w
    (((g.deck.chart.jet_L t dom n).shrink (by payfund [])).weaken (by payfund []))
  have i := g.growing w (f := fun x => (p.q.L release x).inverse)
    (((g.deck.chart.jet_inverse_L t dom n).shrink (by payfund [])).weaken (by payfund []))
  have f := g.growing w
    (((g.deck.chart.gev _ t _ dom n).shrink (by payfund [])).weaken (by payfund []))
  have j : jetSeminorm n 1 1 (fun t => p.q.F release (p.rise x t)) 0 ≤
    d.p.tierBudget 113000 * d.p.V⁻¹ := by
    simpa [mul_comm] using f.taper one_pos (by payfund [])
  rw [← show p.rise x 0 = x by simp [rise]] at jm jv
  have a := (jm.scale (by payfund [])).comp' (f := fun t => p.q.F release (p.rise x t)) f.smooth j
  have b := (jv.scale (by payfund [])).comp' (f := fun t => p.q.F release (p.rise x t)) f.smooth j
  simp only [still, p.q.inverse_col (g.Rpos t).ne' (g.k_pos t).ne']
  simp only [p.q.col_eq (g.Rpos t).ne']
  have col := (l.mul (JetBoundAt.const (p.q.down release))).shrink (show 1 ≤ _ by payfund [])
  have inv := ((JetBoundAt.const (p.q.up release)).mul i).shrink (show 1 ≤ _ by payfund [])
  have A := ((col.map_of_le_one _ norm_transpCLM_le).clm_apply a).const_smul (M d)⁻¹
  have B := (inv.clm_apply b).const_smul (d.Q⁻¹ / M d)
  refine ((A.prodMk
    (B.prodMk ((JetBoundAt.const _).prodMk (JetBoundAt.const _)))).map GS.packL).weaken ?_
  have z : Zone d release := ⟨g.ok, le_rfl, g.rg⟩
  have r := g.timing.release_depth
  unfold floor fastCost Frame.down Frame.up Frame.aspect
  rw [show p.q.k release = d.Q⁻¹ from rfl, Pane.R_eq]
  payfund [r.1, r.2, z.prices, norm_vertScale_le (d.R release ^ 3 * d.Q⁻¹),
    norm_vertScale_le (d.R release ^ 3 * d.Q⁻¹)⁻¹, w.lift 113000 114000 (by decide), GS.norm_packL_le]

end Shuttle

lemma sec_still (x : R3) (t : ℝ) (m v m' v' : R3 → R3) (a : ℝ) :
    a • (p.still t m v x - p.still t m' v' x) =
      p.still t (a • (m - m')) (a • (v - v')) x := by
  simp only [still, Pi.smul_apply, Pi.sub_apply, map_smul, map_sub]
  have back (b c) : GS.pack b c 0 0 = GS.packL (b, c, 0, 0) := rfl
  rw [back, back, back, ← map_sub, ← map_smul]
  congr 1
  simp [Prod.mk_sub_mk, Prod.smul_mk, smul_sub, smul_comm a]
  rfl

end Pane

open Metric Chamber LP

lemma Fast.Mirror.add {d : Rigging} {f f' g g'} (h : Mirror d f g) (h' : Mirror d f' g') :
    Mirror d (f + f') (g + g') :=
  ⟨h.hol.add h'.hol, fun u hu => by rw [Pi.add_apply, h.trace u hu, h'.trace u hu, ← map_add]; rfl⟩

namespace Tour

variable {d : Rigging} {k : ℕ} {w : Tour d k} {p : Pane d true}
  [KernelTheory] [Chamber.ViscousTheory] [Chamber.HolTheory]
  [SmoothingLaw d.p (tier k 120)]

/-- Physical entrance jets on U, with secants as well. -/
lemma Head.standing (h : w.Head) {z} (hz : z ∈ d.U.dom) (b : Bool) :
    Along (head d.p k) (fun u => (w.pool.cargo u).field b release)
      (fun f => JetBoundAt (tier k 120) 1 d.p.V⁻¹ f (d.U.F release z)
        (d.p.D ^ (-1 : ℝ) * floor d b)) := by
  have s := (h.fast 0 (by norm_num)).atTime (s := release) ⟨le_rfl, w.ok.rg⟩
  let P := reVec (d := 3) ℂ
  let f := fun u : ℂ => (w.post u).stack.total.field b release
  have hn : ‖P‖ ≤ 1 := opNorm_le_one_iff.mpr norm_reVec_le
  have rel := h.cruise.released
  have mirror x : Mirror d (fun u => (w.pool.cargo u).field b release x) (f · x) := by
    have a := ((secure rel .A b x).add (secure rel .S b x)).add (secure rel .P b x)
    cases b <;> exact a
  have c : ∀ u, (head d.p k).hits u → (w.pool.cargo u).field b release = P ∘ f u := by
    intro u hu
    funext x
    have l := (mirror x).trace u (le_trans hu (by norm_num [head]))
    rw [Function.comp_apply, l]
    simp [P]
  have j u (hu : u ∈ halo d.p) := s.entrance hz (rel.disk hu) b
  have y : d.U.F release z ∈ bubble d z := mem_ball_self (by payfund [])
  have n : 0 ≤ floor d b := by cases b <;> unfold floor <;> payfund [w.ok.pitch]
  have halo u (hu : (head d.p k).hits u) := halo_spread (d := d) (le_trans hu (by norm_num [head]))
  constructor
  · intro u hu
    rw [c u hu]
    exact ((j _ (halo u hu (mem_ball_self (by payfund []))) _ y).map_of_le_one P hn).weaken
      (by payfund [n])
  intro u v hu hv
  rw [c u hu, c v hv]
  have l := secBall (by payfund []) (r := d.p.D ^ (0.1 : ℝ)) (by payfund []) isOpen_ball
    (fun x _ => (mirror x).hol) j
    ((closedBall_subset_ball (by payfund [])).trans (halo u hu))
    (halo v hv (mem_ball_self (by payfund []))) _ y
  refine ((l.map_of_le_one P hn).weaken ?_).congr (.of_forall fun _ => by simp)
  payfund [n]

/-- Vertical state jets at entrance; apply the stationary readout
to base fields and secants using its linearity. -/
lemma Head.upright (h : w.Head) (g : p.Shuttle) :
    Along (head d.p k) (fun u => (p.snap w.pool).gs u release) (fun a =>
      ∀ x ∈ p.S, JetBoundAt (tier k 120) 1 1
        (fun z : ℝ => a (p.rise x z)) 0 (fastCost d)) := by
  have t : release ∈ Icc release d.g := ⟨le_rfl, w.ok.rg⟩
  have e (u x) (hx : x ∈ p.S) := (g.same w.pool u t hx).comp_tendsto
    (show Filter.Tendsto (p.rise x) (nhds 0) (nhds x) by
      have : Continuous (p.rise x) := by unfold Pane.rise; fun_prop
      simpa [Pane.rise] using this.tendsto 0)
  have a := w.weight.down (tier k 120)
  constructor
  · intro u hu x hx
    obtain ⟨z, l⟩ := g.link _ t x hx
    refine (g.stick a hx ?_ ?_).congr (e u x hx)
    · rw [l.here]; exact (h.standing l.label false).base u hu
    · rw [l.here]; exact (h.standing l.label true).base u hu
  · intro u v hu hv x hx
    obtain ⟨z, l⟩ := g.link _ t x hx
    have sec := (e v x hx).sub (e u x hx)
    refine (g.stick a hx ?_ ?_).congr (sec.mono fun y hy =>
      (congrArg ((v - u)⁻¹ • ·) hy).trans (p.sec_still (p.rise x y) _ _ _ _ _ _))
    · rw [l.here]; exact (h.standing l.label false).sec u v hu hv
    · rw [l.here]; exact (h.standing l.label true).sec u v hu hv

end Tour

/-! ## Velocity bounds to spectral velocity inputs

Use sharp Fast estimates of the velocity field and its derivative,
in U; transfer to `beta` in any linked pane. To get secants, transfer
the same estimates on velocity variations using mean value.
-/

lemma Along.of_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : Course} {f : ℝ → E} {B : ℝ}
    (h : ∀ u, c.hits u → ‖f u‖ ≤ B ∧ ∃ v, HasDerivAt f v u ∧ ‖v‖ ≤ B) :
    Along c f (fun x => ‖x‖ ≤ B) := by
  refine ⟨fun u hu => (h u hu).1, fun u v hu hv => ?_⟩
  have a := (convex_Icc (-c.r) c.r).norm_image_sub_le_of_norm_deriv_le
    (fun z hz => (h z (abs_le.mpr hz)).2.elim fun _ e => e.1.differentiableAt)
    (fun z hz => (h z (abs_le.mpr hz)).2.elim fun _ e => e.1.deriv.symm ▸ e.2)
    (abs_le.mp hu) (abs_le.mp hv)
  pay [a, (h u hu).1]

lemma Along.of_deriv₂ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {c : Course} {f : ℝ → E × F} {A B : ℝ}
    (h : ∀ u, c.hits u → (‖(f u).1‖ ≤ A ∧ ‖(f u).2‖ ≤ B) ∧
      ∃ v, HasDerivAt f v u ∧ ‖v.1‖ ≤ A ∧ ‖v.2‖ ≤ B) :
    Along c f (fun x => ‖x.1‖ ≤ A ∧ ‖x.2‖ ≤ B) := by
  have l : Along c (fun u => (f u).1) (fun x => ‖x‖ ≤ A) :=
    of_deriv fun u hu =>
      let ⟨a, _, d, b⟩ := h u hu
      ⟨a.1, _, d.fst, b.1⟩
  have r : Along c (fun u => (f u).2) (fun x => ‖x‖ ≤ B) :=
    of_deriv fun u hu =>
      let ⟨a, _, d, b⟩ := h u hu
      ⟨a.2, _, d.snd, b.2⟩
  exact ⟨fun u hu => (h u hu).1, fun u v hu hv => ⟨l.sec u v hu hv, r.sec u v hu hv⟩⟩

lemma Echo.beta {I u t} {f : Fam R3} {g} {q : Frame} {x : R3} {b : R3 → R3}
    (h : Echo I u 1 f g) (ht : t ∈ I)
    (a : DifferentiableAt ℝ (f u t - b) (q.F t x)) :
    HasDerivAt (fun v => q.beta t x (f v t - b)) (q.beta t x (g t)) u := by
  have c : ∀ᶠ v in nhds u, DifferentiableAt ℝ (f v t) (q.F t x) := by
    obtain ⟨p, _, _, e, _⟩ := h
    exact e.mono fun _ r => r t ht ▸ ((p _ _).contDiff.differentiable (by simp) _)
  have d := c.self_of_nhds.sub a
  rw [sub_sub_cancel] at d
  have e := (((h.lin (.fderiv ℝ) (show 0 + 1 ≤ 1 from le_rfl)).eval (q.F t x)).deriv _ ht).sub_const
    (fderiv ℝ b (q.F t x))
  have j := (e.congr_of_eventuallyEq (c.mono fun _ hw => fderiv_sub hw d)).clm_comp
    (hasDerivAt_const u (q.col t x))
  rw [ContinuousLinearMap.comp_zero, add_zero] at j
  exact ((((h.eval (q.F t x)).deriv _ ht).sub_const (b (q.F t x))).prodMk j).const_smul (q.b t)⁻¹

lemma Pane.Link.hit {I u t} {f : Fam R3} {g} {d : Rigging} {p : Pane d true} {x z : R3}
    {b : R3 → R3} {A B}
    (l : p.Link t x z) (h : Echo I u 1 f g) (ht : t ∈ I)
    (a : Fast.Ping (f u t - b) (d.U.F t z) (col d t z) A)
    (c : Fast.Ping (g t) (d.U.F t z) (col d t z) A)
    (bill : d.p.V * (A * 2) ≤ B) :
    ‖p.q.beta t x (f u t - b)‖ ≤ B ∧
    ∃ v, HasDerivAt (fun w => p.q.beta t x (f w t - b)) v u ∧ ‖v‖ ≤ B :=
  ⟨(l.beta a).trans bill, _, h.beta ht (by rw [l.here]; exact a.diff), (l.beta c).trans bill⟩

/-! ## Collection for the spectral method -/

namespace Tour

variable {d : Rigging} {k : ℕ} {w : Tour d k} {p : Pane d true}

variable [KernelTheory] [Chamber.ViscousTheory] [Chamber.HolTheory]
  [SmoothingLaw d.p (tier k 120)]
  [Fare d.p] [Stock d.p k ℝ] [Stock d.p k ℂ]

lemma Head.shuttle (h : w.Head) (g : p.Shuttle) :
    Fast d k w.pool p.q p.S (p.snap w.pool) (w.r.u d) := by
  have i := h.cruise.mono (t := d.g) ⟨w.ok.rg, w.ok.gb⟩
  have c := (w.weight.down (tier k 240)).clip w.ok
  have bend u (hu : (head d.p k).hits u) :=
    (zoom (d := d) (k := k) (show (0.85 : ℝ) < 0.86 by norm_num)).bend ⟨hu, by simp⟩
  refine ⟨i.works g.base ⟨?_, ?_⟩ (fun _ _ => g.attaches ..) .rfl (by norm_num),
    fun u hu t ht _ hx => ((h.fast u hu).atTime ht).size g hx,
    h.upright g, ?_, ?_, ?_⟩
  · exact fun _ _ => (Band.zero c).weaken (by change _ ≤ d.p.tierBudget 265500; pay [])
  · exact fun _ _ => Shot.of_joint (fun _ _ _ _ => JetBoundAt.zero)
      (by rw [mul_zero]; change _ ≤ d.p.tierBudget 265500; pay [])
  · intro t ht x hx
    obtain ⟨z, l⟩ := g.link t ht x hx
    refine .of_deriv fun u hu => ?_
    have s := (h.fast u hu).atTime ht
    have a := s.active_velocity l.label s.agree
    exact l.hit ((i.book.v.echo (bend u hu)).order (by tierfee)) ht (a false) (a true) (by payfund [])
  · intro t ht x hx
    obtain ⟨z, l⟩ := g.link t ht x hx
    refine .of_deriv₂ fun u hu => ?_
    have s := (h.fast u hu).atTime ht
    have a := s.discrepancy l.label s.agree
    have b := a true
    rw [Exposure.model_true, sub_zero] at b
    have dv := (s.active_velocity l.label s.agree false).diff
    have dm := (s.model false l.label).diff
    rw [← l.here] at dv dm
    refine ⟨?_, _, ?_, l.beta₂ b (by payfund []) (by payfund [])⟩
    · have e : p.q.beta t x (w.pool.v u t - d.H t - w.r.u d t) = _ :=
        p.q.beta_sub _ _ dv dm
      rw [← e]
      exact l.beta₂ (a false) (by payfund []) (by payfund [])
    · exact (((i.book.v.echo (bend u hu)).order (by tierfee)).beta ht dv).sub_const _
  · intro t ht x hx
    obtain ⟨z, l⟩ := g.link t ht x hx
    refine .of_deriv fun u hu => ?_
    have s := (h.fast u hu).atTime ht
    have pos : 0 < nearScale d / d.R t := by unfold nearScale; pay [s.rpos]
    have a := s.near_bs l.label
    simpa only [sub_zero] using! l.hit (b := 0) (B := d.p.E ^ (-20 : ℝ))
      ((i.book.w.echo (bend u hu)).lin (.biotSavart pos) (by tierfee)) ht
      (by rw [sub_zero]; exact a false) (a true) (by payfund [])

end Tour

end VorticityPreparation.LayerGeneration.Phys

end

end OAI.MathematicalPhysics.NavierStokes
