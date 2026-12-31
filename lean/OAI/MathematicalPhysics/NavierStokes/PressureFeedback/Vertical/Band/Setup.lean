module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Vertical.Band.Problem.Symbols
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Cross
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.WrapperRoute
import OAI.Analysis.AsymptoticField.MatrixNorm
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PolarPhase.Axes


open OAI.Analysis.AsymptoticField.GaugeSpace OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Vertical.Band

open PressureFeedback Analysis.AsymptoticField Set PolarPhase MovingDomain NonlinearStack Principal
open Wrapper Realm Matrix
open Real (exp)
open scoped FastCol Matrix.Norms.Elementwise Principal.Fast

namespace Problem

open Ladder

variable [Scale] [par : Params] [Separated par]
  (r : Problem) {e : r.Port} {t : 𝓡} {y : r.Point}

/-! ## Chart and stack -/

/-- The chart for the band. -/
abbrev d : Chart r.R where
  n := 8
  ℓ q := r.b.ell (index 5 q)
  ν := exp r.h
  E := pr 362
  ζ := r.ζ
  k := r.k
  C := pr 360.7
  width _ := exp (2.56 * par.B 360)

abbrev p := r.d.p

/-- The bridge to the given real frozen apron. -/
def bridge : PhaseCrossingData r.R r.Port r.world 5 where
  base := r.base
  label := Port.x
  peg := Point.port
  s := r.b.score r.world 1
  f := r.frame.F
  v j := (r.frame.X j).1
  F := r.F
  D := r.D
  tick := .main
  k e i := r.slope i e.x

abbrev stack := r.bridge.stack

/-! ## Elementary rewrites -/

lemma level (i) : r.R.lev i = (r.b.slot i).val + 2 := rfl

lemma lev_iff (i) (j : PS) : r.R.lev i = j.val + 2 ↔ r.b.slot i = j := by
  rw [r.level, add_left_inj, Fin.val_inj]

lemma slot (j : PS) : r.R.slot (j.val + 2) = r.b.angles j := by
  ext; simp [Realm.slot, r.lev_iff, Banner.angles]

lemma ℓ (j : PS) : r.d.ℓ (j.val + 2) = r.b.ell j.castSucc :=
  congrArg r.b.ell (index_prev j)

lemma main (j : PS) : r.R.lev (.main j) = j.val + 2 := by
  rw [r.lev_iff, r.rig.surface.slot]; rfl

/-! ## Apertures -/

abbrev tilt := exp (-2.99 * par.B 360)

/-- Single-angle rule for this slot at this site. `plane` allows either near
planarity with respect to slope, or vertical slope (dummy choice when
the slot is silent here), covered by horizontality. -/
structure Aperture (j : PS) (e : r.Port) (θ : Ang KP) (k : AsymptoticVector3) : Prop where
  mask : r.bridge.Mask j e θ k
  vertical : Strong j → k 2 = 1 ∧ ‖k - asymptoticUnitVec 2‖ ≤ tilt
  plane : k = asymptoticUnitVec 2 ∨
    Ladder.aligned k (DifferentialLayer.beta (r.l j.castSucc (e.pt r.w.anchor θ)))

lemma aperture (j : PS) (e : r.Port) (θ) : ∃ k, r.Aperture j e θ k := by
  have supp {a} (ha : a ∈ PhaseCrossingData.circle r.R (j.val + 2) 0) i
      (hi : r.b.slot i ≠ j) : a i = 0 :=
    ha i (mt (r.lev_iff i j).mp hi)
  by_cases active : Active r.b j (e.x, θ)
  · obtain ⟨m, brace, plane⟩ := (r.grade.edge j).plane _ ⟨r.label e, trivial⟩ active
    refine ⟨_, ?_, brace.vertical, .inr (plane _ r.rig.anchor)⟩
    refine .inl ⟨m, brace.main, ?_, fun a ha hm => .inr (brace.gate a (supp ha) hm)⟩
    rw [r.slot, Ladder.wave]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← (Finset.mem_filter.mp hi).2]
    rfl
  · refine ⟨asymptoticUnitVec 2, .inr (fun a ha => .inr ?_), fun _ => ?_, .inl rfl⟩
    · by_contra no; exact active ⟨a, supp ha, no⟩
    · simp [asymptoticUnitVec, tilt, Real.exp_nonneg]

/-! ## The crossing -/

lemma workspace (e : r.Port) : e.x ∈ r.world.W := r.site ▸ e.site

theorem cross : r.bridge.OK r.p where
  score := r.fits.score one_pos
  frozen := ⟨r.steps.pref, r.steps.velocity, r.steps.child⟩
  label := r.workspace
  times := r.times
  tests := r.tests
  lift _ := r.lift
  F n := PhaseCrossingData.ReadsM.iff.mpr fun e _ ht θ => r.readF n e ht θ
  D n := PhaseCrossingData.ReadsM.iff.mpr fun e _ ht θ => r.readD n e ht θ
  det n e θ _ ht := Filter.eventually_of_mem (r.clock_open.mem_nhds ht) fun u hu => by
    have m : SymbolAlgebra.A.mat (r.bridge.point e u θ) (r.bridge.f n).1 =
        (ladder r.frame.F n (e.pt u θ)).1 := rfl
    rw [m]
    exact r.grade.det n _ (r.sheet e hu θ)
  count := rfl
  level i _ := r.level i
  tick := r.main
  quiet i hi := by rw [r.level] at hi; contradiction
  mask j e θ := (r.aperture j e θ).imp fun _ g => g.mask
  packet e _ ht θ i _ k := congrFun (r.read_k i e ht θ) k
  slopes _ e := ⟨1, one_ne_zero, fun i _ t ht θ => by
    rw [one_smul]; exact r.apron_wave i (p := e.pt t θ) ⟨ht, r.workspace e, trivial⟩⟩

lemma gated : r.bridge.Gated := by
  intro a y θ j u hu
  refine r.lift fun t ht => ?_
  rw [← r.amp_base y.port ht, ← r.amp_base y.port ht]
  have hg : (y.x, θ) ∈ r.w.gate u := r.rig.gates u ▸ mem_iUnion.mpr ⟨j, hu⟩
  simpa only [Port.pt, Prod.mk_add_mk, add_zero] using
    (r.isAmp a).gate _ y.port.mem _ (y.port.here ht θ) u hg

/-! ## Frequencies -/

lemma wavelength (q) : r.d.ℓ q ≠ 0 := (r.kit.ok.ell _).ne'

lemma ω (q) : r.d.ω q = exp (P.w (index 5 q)) := by
  change ‖r.b.ell _‖⁻¹ = _
  rw [r.rig.surface.ell]
  change ‖P.ell _‖⁻¹ = _
  rw [P.norm_ell, Real.exp_neg, inv_inv]

lemma route : r.d.toRoute.OK where
  start := show 1 < 8 by decide
  wave q _ := r.wavelength q
  ν_pos := Real.exp_pos _
  room := by trop []
  pitch := by
    intro i hi j hj lt
    have ji : index 5 i < index 5 j := by
      have := hi.1
      have m : j < 8 := hj.2
      rw [Fin.lt_def]
      dsimp only [index]
      omega
    rw [r.ω, r.ω]
    trop [P.step ji]

lemma chart_price : 1 < r.p.C := by trop []

lemma freq_pos {q} (hq : q ∈ r.d.active) : 0 < r.p.freq q :=
  div_pos (mul_pos (r.route.ν_pos.trans_le (r.route.low hq))
    (norm_pos_iff.mpr (r.wavelength q))) (Real.exp_pos _)

/-- Vertical shift in leaf units. -/
def ρ (e : r.Port) : 𝓡 := r.d.ℓ r.p.b * e.ξ

/-- Vertical shift at leaf, zero elsewhere. -/
def shift (q : ℕ) (e : r.Port) : 𝓡 := if q = r.p.b then r.ρ e else 0

lemma eval_ξ (q) (y : r.Point) (θ) :
    r.R.ve y θ (r.p.ξ q) = cVec (r.shift q y.port • asymptoticUnitVec 2) := by
  change r.R.ve y θ (if q = r.p.b then r.d.length q • r.ζ else 0) = _
  rw [shift]
  split
  · subst q
    rw [map_smul, r.eval_ζ, ρ, ← smul_smul, map_smulₛₗ _ (r.d.ℓ _)]
    rfl
  · simp

lemma freq_leaf (e) : r.p.freq r.p.b ≤ ‖r.ρ e‖ / r.d.E := by
  change r.d.freq _ * _ / _ ≤ _
  rw [Route.freq, ite_eq_left rfl, ρ, norm_mul]
  trop [(r.high.range _ e.mem).1]

/-- Stable denominator input on the full band: norm bounded below on disks,
real, changes by little on petite spatial steps at real times. -/
structure Firm (v : Vec r.R.A) (a : ℝ) : Prop where
  pos : 0 < a
  low (y θ) : a ≤ ‖r.R.ve y θ v‖
  real (y θ) : star (r.R.ve y θ v) = r.R.ve y θ v
  change_le {e e' δ} (g : Near e e' δ) (t θ) :
    let V := r.R.ve (r.basePath e t) θ v
    ‖r.R.ve (r.basePath e' t) (θ + δ) v - V‖ ≤ ‖V‖ / r.d.E

lemma shift_eq {e e' : r.Port} (g : e'.ξ = e.ξ) (q) :
    r.shift q e' = r.shift q e := by
  simp only [shift, ρ, g]

lemma leaf : r.p.b ∈ r.d.active := ⟨le_rfl, r.route.end_lt⟩

lemma firm_ξ : r.Firm (r.p.ξ r.p.b) (r.p.freq r.p.b) where
  pos := r.freq_pos r.leaf
  low y θ := by
    rw [r.eval_ξ, norm_cVec, norm_smul, norm_asymptoticUnitVec, shift, ite_eq_left rfl]
    trop [r.freq_leaf y.port]
  real y θ := by rw [r.eval_ξ, star_cVec]
  change_le g t θ := by
    dsimp only
    rw [r.eval_ξ, r.eval_ξ, r.port_path, r.port_path, r.shift_eq g.carrier, sub_self]
    trop []

/-! ### Modes -/

variable {q : ℕ} {m : Ang KP}

lemma eval_mode (j : PS) (hm : r.p.Mode (j.val + 2) m) (y : r.Point) (θ) :
    r.R.ve y θ (r.p.freqVec (j.val + 2) m) =
      cVec (r.shift (j.val + 2) y.port • asymptoticUnitVec 2 +
        (2 * cpi) • LayerMatching.pitch r.b j m y.port.x) := by
  rw [Packet.freqVec, map_add, r.eval_ξ, map_add]
  congr 1
  rw [map_sum, LayerMatching.pitch, Finset.smul_sum, Finset.smul_sum, map_sum]
  refine Finset.sum_subset_zero_on_sdiff (Finset.subset_univ _) ?_ ?_
  · intro i hi
    have a := (Finset.mem_sdiff.mp hi).2
    simp only [Realm.slot, Finset.mem_filter, Finset.mem_univ, true_and] at a
    rw [hm.here i a, zero_smul, smul_zero, smul_zero, map_zero]
  · intro i hi
    have l := (r.lev_iff i j).mp (Finset.mem_filter.mp hi).2
    rw [smul_comm (r.b.ell _) (m i), smul_smul (2 * cpi) (m i), map_smul, map_smulₛₗ]
    change _ • r.R.ve y θ (r.k i) = _
    rw [r.eval_k, Problem.slope, l]

/-- The range includes the pure vertical mode at leaf, and the
nonzero slot modes at our resolution. On those nonzero modes it
is already the horizontal component that gives a floor; and there
can only be cancellation in the vertical component when the vertical
shift in slot units isn't too big. -/
lemma firm_mode (hq : q ∈ r.d.active) (hm : r.p.Mode q m) :
    r.Firm (r.p.freqVec q m) (r.p.freq q) := by
  by_cases z : m = 0
  · rw [hm.active.resolve_right (not_not.mpr z), z]
    simpa [Packet.freqVec] using r.firm_ξ
  obtain ⟨i, hi⟩ := Function.ne_iff.mp z
  have l : r.R.lev i = q := by_contra fun ne => hi (hm.here i ne)
  obtain ⟨j, hj⟩ : ∃ j : PS, r.b.slot i = j := ⟨_, rfl⟩
  rw [r.level, hj] at l
  subst q
  have g := r.kit.pitch j m hm.integer
    (fun i => (norm_le_pi_norm m i).trans hm.bound)
    (fun i lt => hm.here i (by
      rw [Ne, r.lev_iff, r.rig.surface.slot]
      exact lt.ne'))
    ⟨i, by rwa [r.rig.surface.slot] at hj, hi⟩
  have two_pi : ‖2 * cpi‖ = 1 := by rw [norm_mul, norm_ofNat_col, norm_cpi, one_mul]
  have low (e : r.Port) :
      (pr 361)⁻¹ ≤ ‖r.shift (j.val + 2) e • asymptoticUnitVec 2 +
        (2 * cpi) • LayerMatching.pitch r.b j m e.x‖ := by
    refine le_trans ?_ (norm_hor_le _)
    rw [map_add, map_smul, hor_asymptoticUnitVec_two, smul_zero, zero_add, map_smul, norm_smul]
    rw [two_pi, one_mul]
    exact g.high _ (r.label e)
  refine ⟨r.freq_pos hq, ?_, fun y θ => by rw [r.eval_mode j hm, star_cVec], ?_⟩
  · intro y θ
    rw [r.eval_mode j hm, norm_cVec]
    have a := low y.port
    by_cases leaf : j.val + 2 = r.p.b
    · have bound : r.p.freq (j.val + 2) ≤ ‖r.shift (j.val + 2) y.port‖ / r.d.E := by
        rw [leaf, shift, ite_eq_left rfl]; exact r.freq_leaf y.port
      trop [a, bound, (g.jet _ (r.label y.port)).norm, two_pi, norm_asymptoticUnitVec (2 : Fin 3)]
    · refine le_trans ?_ a
      change r.d.freq _ * _ / _ ≤ _
      rw [Route.freq, ite_eq_right leaf, Route.ω]
      trop []
  · intro e e' δ near t θ
    dsimp only
    rw [r.eval_mode j hm, r.eval_mode j hm, r.port_path, r.port_path]
    rw [r.shift_eq near.carrier, ← map_sub, norm_cVec,
      add_sub_add_left_eq_sub, ← smul_sub, norm_cVec]
    trop [g.lip _ (r.label e) _ (r.label e'), near.close, two_pi, low e]

/-! ### Reciprocal criterion -/

lemma dot_reciprocal {v : Vec r.R.A} {a} (ha : 0 < a)
    (low : ∀ y θ, a ≤ ‖r.R.ve y θ v‖)
    (ell : ∀ y θ, let V := r.R.ve y θ v; ‖V‖ ^ 2 ≤ ‖V ⬝ᵥ V‖)
    (locality : ∀ {e e' : r.Port} {δ}, Near e e' δ → ∀ t ∈ r.w.c.dom, ∀ θ,
      ‖r.R.ve (r.basePath e' t) (θ + δ) v‖ ≤ ‖r.R.ve (r.basePath e t) θ v‖) :
    Packet.Reciprocal (v ⬝ᵥ v) := by
  refine r.reciprocal (sq_pos_of_pos ha) (fun y θ => ?_) ?_
  · rw [eval_dotProduct]
    exact (pow_le_pow_left₀ ha.le (low y θ) 2).trans (ell y θ)
  · intro e e' δ near t ht θ
    rw [eval_dotProduct, eval_dotProduct]
    trop [locality near t ht θ, ell (r.basePath e t) θ]

lemma Firm.recip {r : Problem} {v : Vec r.R.A} {a} (u : r.Firm v a) :
    Packet.Reciprocal (v ⬝ᵥ v) := by
  refine r.dot_reciprocal u.pos u.low (fun y θ => ?_) ?_
  · dsimp only
    rw [← star_dot_norm, u.real]
    exact norm_cre_le _
  · intro e e' δ near t _ θ
    trop [u.change_le near t θ]

/-! ## Certification of the chart -/

private lemma steady {F : r.Port → AsymptoticVector3} {v : Vec r.R.A} {b}
    (hv : ∀ y θ, r.R.ve y θ v = cVec (F y.port)) (hb : 0 ≤ b)
    (le : ∀ e, ‖F e‖ ≤ b) : Principal.Fixed v ∧ ‖v‖ ≤ b := by
  refine ⟨⟨fun y θ => ?_, fun j y θ β _ => ?_, fun hT t _ θ => ?_⟩,
    vec_norm_le hb (fun y θ => ?_)⟩
  · rw [hv, star_cVec]
  · rw [← ve_apply, ← ve_apply, hv, hv]
  · rw [hv, hv, r.along hT _]
  · rw [hv, norm_cVec]
    exact le _

/-- Frequency certification. -/
theorem ready : r.d.Ready where
  toOK := r.route
  end_eq := rfl
  short := show 8 ≤ 1000 by decide
  angles := by rw [KP.card]; decide
  dummy i := by rw [r.level]; omega
  price := r.chart_price
  fee := by trop []
  width q := by
    rw [show r.R.rate q = exp Wind.aLog from rfl]
    exact ⟨by trop [], by trop []⟩
  carrier := r.steady (F := fun e => e.ξ • asymptoticUnitVec 2) r.eval_ζ (by trop []) fun e => by
    rw [norm_smul, norm_asymptoticUnitVec]
    trop [(r.high.range _ e.mem).2]
  waves i := r.steady (F := fun e => r.slope i e.x) (r.eval_k i) (by trop []) fun e =>
    (r.size_slope i e.site).trans (by trop [])
  modes hq hm := ⟨(r.firm_mode hq hm).low, (r.firm_mode hq hm).recip⟩

end Problem

/-!
## Quantitative frame estimates

In the late clock the columns are highly anisotropic: tangential columns
already short while one column may still be tall. For travel one can
allow that column to be tall because it cancels between two times; we
compare at real centers by the submotion estimate, with the arc displacement
free by sector control. Similarly the column estimates themselves extend
to the complex arc. Curl and strain remain mild too.

We also check the dual reciprocal. For membership we ensure stability
of its size on very small steps by using again a relative-frame estimate,
here a hypothesis on the real times.
-/

section
variable [Scale]

/-- Frames differing by a free rotation in sharp norm (no orthogonality). -/
private def Similar (F G : Principal.Mat 𝓒) : Prop :=
  ∃ A : Principal.Mat 𝓒, A.det = 1 ∧ ‖A‖ ≤ 1 ∧ F = A * G

attribute [local trop_rule] norm_adjugate_le

namespace Similar

variable {F G : Principal.Mat 𝓒}

private lemma of_le (d : F.det = 1) (e : G.det = 1)
    (h : ‖F * G.adjugate‖ ≤ 1) : Similar F G :=
  ⟨_, by simp [d, det_adjugate, e], h,
    by rw [Matrix.mul_assoc, adjugate_mul, e, one_smul, Matrix.mul_one]⟩

private lemma symm (h : Similar F G) : Similar G F := by
  obtain ⟨A, d, b, rfl⟩ := h
  exact ⟨A.adjugate, by simp [det_adjugate, d], by trop [b],
    by rw [← Matrix.mul_assoc, adjugate_mul, d, one_smul, Matrix.one_mul]⟩

private lemma dual (h : Similar F G) (v) :
    ‖F.adjugateᵀ *ᵥ v‖ ≤ ‖G.adjugateᵀ *ᵥ v‖ := by
  obtain ⟨A, -, b, rfl⟩ := h
  rw [adjugate_mul_distrib, transpose_mul, ← mulVec_mulVec]
  trop [b]

private lemma travel {F' G'} (h : Similar F G) (h' : Similar F' G') :
    ‖F * F'.adjugate‖ ≤ ‖G * G'.adjugate‖ := by
  obtain ⟨A, -, b, rfl⟩ := h
  obtain ⟨A', -, b', rfl⟩ := h'
  rw [adjugate_mul_distrib, Matrix.mul_assoc, ← Matrix.mul_assoc G]
  trop [b, b']

private lemma columns {γ Z} (h : Similar F G) (col : Columns G G.adjugateᵀ γ Z) :
    Columns F F.adjugateᵀ γ Z where
  short i hi := by
    obtain ⟨A, -, b, rfl⟩ := h
    change ‖A *ᵥ Gᵀ i‖ ≤ _
    trop [col.short i hi, b]
  height := by
    obtain ⟨A, -, b, rfl⟩ := h
    trop [col.height, b]
  lower := by trop [h.symm.dual up, col.lower]

end Similar

end

namespace Problem

open Ladder

variable [Scale] [par : Params] [Separated par]
  (r : Problem) {e : r.Port} {t : 𝓡} {y : r.Point}

abbrev γ := pr 359
abbrev N := r.bridge.frame

lemma detF (n y θ) : (r.R.me y θ (r.F n)).det = 1 := by
  rw [← eval_det, show (r.F n).det = 1 from r.cross.detF n, map_one]

private lemma arc (n) (y : r.Point) (θ) :
    Principal.Sector (r.R.me y θ (r.F n)) ∧
      Similar (r.R.me y θ (r.F n)) (cMat (r.l n (y.port.pt y.t θ)).1) := by
  obtain ⟨s, rel⟩ := r.sector (r.F n) (r.cross.detF n) y θ
    (fun t => (r.l n (y.port.pt t θ)).1)
    (fun t ht i j => (r.amp_base y.port ht θ _).trans
      (congrArg (· i j) (r.readF n y.port ht θ)))
    (fun _ ht => (r.grade.node n).sector _ (r.sheet y.port ht θ))
  refine ⟨s, Similar.of_le (r.detF ..) ?_ rel⟩
  rw [det_cMat, r.grade.det _ _ (r.sheet y.port y.time θ)]
  simp

lemma cMat_inv (n) (e : r.Port) (ht : t ∈ r.w.c.dom) (θ) :
    cMat ((r.l n (e.pt t θ)).1⁻¹) = (cMat (r.l n (e.pt t θ)).1).adjugate := by
  rw [inv_of_det_one (r.grade.det _ _ (r.sheet e ht θ)), cMat_adj]

/-! ## Strain -/

def gradient (n) := r.D n * (r.F n).adjugate

lemma read_rate (n) (e : r.Port) (ht : t ∈ r.w.c.dom) (θ) :
    r.R.me (r.basePath e t) θ (r.gradient n) = cMat (Ladder.strainRate (r.l n (e.pt t θ))) := by
  rw [gradient, Ladder.strainRate, map_mul, map_mul, r.cMat_inv _ _ ht,
    me_adjugate, r.readF _ _ ht, r.readD _ _ ht]

lemma strain (n y θ) : ‖r.R.me y θ (r.gradient n)‖ ≤ lateCap :=
  r.arc_bound (M := strainRate ∘ r.l n) (fun _ ht => r.read_rate n y.port ht θ)
    ((r.grade.node n).strain _ (r.sheet y.port y.time θ) _ y.width)

/-! ## Travel -/

private lemma span_frame (n) (e : r.Port) (θ) {s}
    (hs : s ∈ r.w.c.dom) (ht : t ∈ r.w.c.dom) :
    Geo.Span (fun t => (r.l n (e.pt t θ)).1) (fun _ => 1)
      lateCap r.w.c.dom s t := by
  have sub := r.rig.ord.uIcc_subset hs ht
  refine {
    one := by trop []
    openU := r.clock_open
    reg := ((r.fileF n).reg r.ok.sheet).comp (.prod .id (.const _)) (fun _ hu => e.here hu θ)
    sub := sub
    length := ?_
    depth := fun _ _ => by trop []
    det := fun _ hu => r.grade.det n _ (r.sheet e (sub hu) θ)
    tangent := fun _ hu => ((r.grade.node n).columns _ (r.sheet e (sub hu) θ)).1
    strain := ?_ }
  · rw [← sub_sub_sub_cancel_right t s r.w.anchor]
    trop [r.rig.short t ht, r.rig.short s hs]
  · intro u hu
    have d : HasDerivAt (fun t => (r.l n (e.pt t θ)).1) (r.l n (e.pt u θ)).2 u := by
      rw [← r.frame_speed n (e.here (sub hu) θ)]
      exact (r.fileF n).hasDerivAt (p := e.pt u θ) r.ok (e.here (sub hu) θ)
    rw [dirDerivWithin_one, derivWithin_univ, d.deriv, ← Ladder.strainRate,
      ← norm_cMat, ← r.read_rate _ _ (sub hu)]
    exact r.strain ..

lemma travel (n) {z : r.Point} (same : y.port = z.port) (θ) :
    ‖r.R.me y θ (r.N n).F * (r.R.me z θ (r.N n).C)ᵀ‖ ≤ γ := by
  rw [Frame.C, me_transpose, me_adjugate, transpose_transpose]
  apply ((r.arc n y θ).2.travel (r.arc n z θ).2).trans
  rw [same, ← r.cMat_inv n z.port z.time, ← map_mul, norm_cMat]
  have := r.span
  exact (Geo.SpanTheory.forward (r.span_frame n z.port θ z.time y.time)).trans (by trop [])

lemma columns (n y θ) :
    Columns (r.R.me y θ (r.N n).F) (r.R.me y θ (r.N n).C) γ height := by
  rw [Frame.C, me_transpose, me_adjugate]
  obtain ⟨tang, height⟩ := (r.grade.node n).columns _ (r.sheet y.port y.time θ)
  apply (r.arc n y θ).2.columns
  rw [← cMat_adj, ← cMat_transpose]
  apply columns_real
  · exact fun i hi => (tang.col i hi).trans (by trop [])
  · trop [height, norm_asymptoticUnitVec (2 : Fin 3)]
  · trop []
  · rw [mulVec_asymptoticUnitVec, transpose_transpose, adjugate_eq_cross]
    change 1 ≤ γ * ‖(r.l n _).1ᵀ 0 ⨯₃ (r.l n _).1ᵀ 1‖
    rw [← mulVec_asymptoticUnitVec, ← mulVec_asymptoticUnitVec]
    trop [tang.cross]

/-! ## Curl -/

lemma pair (n y θ) :
    r.R.me y θ (r.N n).B =
      (r.R.me y θ (r.F n))ᵀ * r.R.me y θ (r.D n) -
      (r.R.me y θ (r.D n))ᵀ * r.R.me y θ (r.F n) := by
  rw [← me_transpose, ← me_transpose, ← map_mul, ← map_mul, ← map_sub]; rfl

lemma curl (n y θ) :
    let C := r.R.me y θ (r.N n).C
    ‖C * r.R.me y θ (r.N n).B * Cᵀ‖ ≤ γ := by
  dsimp only
  rw [r.pair, Frame.C, me_transpose, me_adjugate, transpose_transpose]
  change ‖(r.R.me y θ (r.F n)).adjugateᵀ * _ * (r.R.me y θ (r.F n)).adjugate‖ ≤ _
  rw [mul_sub, ← Matrix.mul_assoc, ← transpose_mul,
    mul_adjugate, r.detF, one_smul, transpose_one, Matrix.one_mul, sub_mul,
    Matrix.mul_assoc, Matrix.mul_assoc, mul_adjugate, r.detF, one_smul, Matrix.mul_one,
    ← transpose_mul, ← me_adjugate, ← map_mul, ← gradient]
  trop [r.strain n y θ]

lemma paid : r.bridge.Paid r.p where
  F n y θ := (r.columns n y θ).height.trans (by trop [])
  sector n y θ := (r.arc n y θ).1
  B n y θ := by
    rw [r.pair]
    have F : ‖r.R.me y θ (r.F n)‖ ≤ height := (r.columns n y θ).height
    have D : r.R.me y θ (r.D n) = r.R.me y θ (r.gradient n) * r.R.me y θ (r.F n) := by
      rw [gradient, map_mul, me_adjugate, Matrix.mul_assoc, adjugate_mul, r.detF, one_smul,
        Matrix.mul_one]
    rw [D]
    trop [r.strain n y θ, F]

/-- Frame certification. -/
lemma stage : r.p.Stage r.stack :=
  r.cross.stage r.paid r.ready.valid r.d.leaf

lemma breeze {T} (hT : T ∈ r.R.tubes) (P : Fiber r.p r.p.b T) (q) :
    Breeze P (r.stack.N q) univ γ where
  travels t _ s _ θ _ := r.travel _ ((r.along hT t).trans (r.along hT s).symm) θ
  curl _ _ _ _ := r.curl ..

/-! ## Dual denominators -/

lemma dual (q) {e' : r.Port} {δ} (g : Near e e' δ)
    (ht : t ∈ r.w.c.dom) (θ) (x : Vec 𝓒) :
    ‖r.R.me (r.basePath e' t) (θ + δ) (r.stack.N q).C *ᵥ x‖ ≤
      ‖r.R.me (r.basePath e t) θ (r.stack.N q).C *ᵥ x‖ := by
  simp only [Frame.C, me_transpose, me_adjugate]
  refine Similar.dual (Similar.of_le (r.detF ..) (r.detF ..) ?_) x
  rw [r.readF _ _ ht, r.readF _ _ ht, ← r.cMat_inv _ _ ht, ← map_mul, norm_cMat,
    ← e.shift e' θ δ]
  exact (r.grade.node _).relative _ (r.sheet e ht θ) _ g.small

/-- Closure for physical (dual-frame) denominators. -/
lemma reciprocal_cofactor {q} (hq : q ∈ Icc r.p.b r.R.n)
    {v : Vec r.R.A} {a} (u : r.Firm v a) :
    let K := (r.stack.N q).C *ᵥ v
    Packet.Reciprocal (K ⬝ᵥ K) := by
  have n := r.stage.nodes q hq
  refine r.dot_reciprocal (a := a / r.p.C) (by trop [u.pos]) ?_ ?_ ?_
  · intro y θ
    rw [ve_mulVec]
    trop [n.lower_dual y θ (r.R.ve y θ v), u.low y θ]
  · intro y θ
    dsimp only
    rw [ve_mulVec]
    exact (n.elliptic _ _ _ (u.real y θ)).ge
  · intro e e' δ g t ht θ
    rw [ve_mulVec, ve_mulVec]
    let V := r.R.ve (r.basePath e t) θ v
    rw [← sub_add_cancel (r.R.ve (r.basePath e' t) (θ + δ) v) V, mulVec_add]
    trop [n.lower_dual (r.basePath e t) θ V, u.change_le g t θ, r.dual q g ht θ V,
      n.sizeC (r.basePath e' t) (θ + δ)]

end Problem
end PressureFeedback.Vertical.Band

end

end OAI.MathematicalPhysics.NavierStokes
