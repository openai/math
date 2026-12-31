module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChargingGeometry.Arithmetic
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChargingGeometry.ChargingGeometryRay
public import OAI.Analysis.AsymptoticField.KSet
public import OAI.Analysis.AsymptoticField.NI
public import OAI.Analysis.AsymptoticField.GrowthTac.Col.FieldTactic
public import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.Analysis.AsymptoticField.MVT

/-!
# Duration units; nearly triangular systems

Technical heart of the geodesic estimates (Paper II A4.2,
A4.10). We use *approximate* Riccati solutions: it suffices
to put the Jacobi system in triangular form up to tiny error.

More precisely, we seek transformed coordinates A and B for the
variation, so that in appropriate weights:

* if A and B are under control, B is nearly constant;
* if moreover B starts tiny, A is nearly constant.

To close such a bootstrap, we need the weights nondecreasing.
All this up to polylog factors, with "tiny" errors smaller than
all inverse polylogs; and integrating w.r.t. log of duration
(the natural time scale), so the length is already polylog.

See `Gauge`, `Forward.stable` and `Forward.sharp`.
-/

open OAI.Analysis.AsymptoticField.StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public noncomputable section
namespace HarmonicTransfer.ChargingGeometry

open Analysis.AsymptoticField Set

variable [Scale]
variable {I J : Set 𝓡} {s t : 𝓡} {c f : 𝓡 → 𝓡}

/-! ## Integration and absorption -/

lemma Duration.nz (r : Duration I c) (u) (hu : u ∈ I) : c u ≠ 0 :=
  (r.pos u hu).ne'

/-- The mean value argument used to estimate integrals on paths
(without needing a global derivative notation to handle rough paths). -/
lemma Duration.mean (r : Duration I c) (nf : NearlyInternalOn f I) (st : uIcc s t ⊆ I)
    {P : 𝓡 → 𝓡 → Prop}
    (d : ∀ u ∈ uIcc s t, ∃ v, HasDerivWithinAt f v I u ∧ P u v) :
    ∃ u ∈ uIcc s t, ∃ v, P u v ∧
      f t - f s ≼ₐ (clog (c t) - clog (c s)) * (c u * v) := by
  choose! f' df hf using d
  choose! c' dc hc using r.deriv
  obtain ⟨u, hu, he⟩ := NearlyInternalOn.cauchy_mvt
    (nf.mono st) ((r.ni.clog r.nz).mono st)
    (f' := f') (g' := fun u => (c u)⁻¹ * c' u)
    (fun u hu => (df u hu).mono st)
    (fun u hu => (hasDerivAt_clog (r.nz u (st hu))).comp_hasDerivWithinAt _
      ((dc u (st hu)).mono st))
  refine ⟨u, hu, f' u, hf u hu, ?_⟩
  ctrop [he, hc u (st hu), r.nz u (st hu)]

lemma Duration.tiny (r : Duration I c) (nf : NearlyInternalOn f I) (st : uIcc s t ⊆ I) {M : 𝓡}
    (d : ∀ u ∈ uIcc s t, ∃ v, HasDerivWithinAt f v I u ∧ c u * v ≺ₚ M) :
    f t - f s ≺ₚ M := by
  obtain ⟨u, -, v, h, k⟩ := r.mean nf st (P := fun u v => c u * v ≺ₚ M) d
  ctrop [h, k, av_clog_arch (c t), av_clog_arch (c s)]

/-- Absorb errors smaller than any polylogarithmic power.
If any oversized bound self-improves, the targeted bound holds. -/
lemma absorb (nf : NearlyInternalOn f (uIcc s t)) (M : 𝓡)
    (step : ∀ L : 𝓡, M ≺ₚ L → (∀ u ∈ uIcc s t, f u ≼ₚ L) →
      ∀ u ∈ uIcc s t, f u ≺ₚ L) :
    ∀ u ∈ uIcc s t, f u ≼ₚ M := by
  obtain ⟨x, hx, h⟩ := kSet_uIcc.exists_isMaxOn ⟨_, left_mem_uIcc⟩ nf.abs
  have ha (u) (hu : u ∈ uIcc s t) : f u ≼ₚ f x := by
    have : |f u| ≤ |f x| := h hu
    ctrop [this]
  have hx' : f x ≼ₚ M := by
    by_contra hn
    have := step _ hn ha x hx
    ctrop (mode := polylog) [this]
  exact fun u hu => by ctrop [ha u hu, hx']

/-! ## Monotonicity -/

lemma earlier {u v : 𝓡} (hu : u ∈ uIcc s t) (hv : v ∈ uIcc u t) : u ∈ uIcc s v := by
  refine (uIcc_subset_uIcc_union_uIcc hu).elim id fun k => ?_
  rw [eq_of_mem_uIcc_of_mem_uIcc k hv]
  exact right_mem_uIcc

/-- Growing up to polylogarithmic factors along the path. -/
@[expose] def Growing (s t : 𝓡) (U : 𝓡 → 𝓡) : Prop :=
  ∀ v ∈ uIcc s t, ∀ u ∈ uIcc s v, U u ≼ₚ U v

@[expose] def Shrinks (s t : 𝓡) (c : 𝓡 → 𝓡) : Prop :=
  ∀ v ∈ uIcc s t, ∀ u ∈ uIcc s v, c v ≼ₚ c u

lemma Outward.shrinks (o : Outward s t) : Shrinks s t h := by
  intro v hv u hu
  ctrop [((o.first hv).tail hu).decrease, h_pos v]

lemma diskH_shrinks (ht : start ≤ t) (hts : t ≤ s) : Shrinks s t diskH := by
  intro v hv u hu
  rw [uIcc_of_ge hts] at hv
  rw [uIcc_of_ge hv.2] at hu
  ctrop [diskH_pos (ht.trans hv.1), mono_diskH hu.1]

/-! ## Variation stability -/

variable {X Y : 𝓡 → 𝓡}

/-- Variation stability in both directions. -/
structure Stable (X Y : 𝓡 → 𝓡) (s t : 𝓡) (G : ℝ) : Prop where
  fwd : ‖(X t, Y t)‖ ≤ G * ‖(X s, Y s)‖
  rev : ‖(X s, Y s)‖ ≤ G * ‖(X t, Y t)‖

namespace Stable
variable {F G : ℝ} {r : 𝓡}

lemma mono (a : Stable X Y s t F) (h : F ≤ G) : Stable X Y s t G :=
  ⟨a.fwd.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _)),
   a.rev.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))⟩

lemma symm (a : Stable X Y s t F) : Stable X Y t s F := ⟨a.rev, a.fwd⟩

lemma trans (a : Stable X Y r s F) (b : Stable X Y s t G)
    (hf : 0 ≤ F) (hg : 0 ≤ G) : Stable X Y r t (F * G) where
  fwd := by trop [a.fwd, b.fwd, hf, hg]
  rev := by trop [a.rev, b.rev, hf, hg]

end Stable

variable [MovingLoop] {x K E : 𝓡 → 𝓡}

lemma NearPath.mono {P} (p : NearPath I x P) (h : J ⊆ I) : NearPath J x P where
  x_ni := p.x_ni.mono h
  P_ni := p.P_ni.mono h
  deriv u hu := by
    obtain ⟨_, _, dx, dP, e⟩ := p.deriv u (h hu)
    exact ⟨_, _, dx.mono h, dP.mono h, e⟩

lemma NearVariation.mono (v : NearVariation I x X Y) (h : J ⊆ I) : NearVariation J x X Y where
  X_ni := v.X_ni.mono h
  Y_ni := v.Y_ni.mono h
  deriv u hu := by
    obtain ⟨_, _, dx, dy, e⟩ := v.deriv u (h hu)
    exact ⟨_, _, dx.mono h, dy.mono h, e⟩

lemma NearVariation.rate (v : NearVariation I x X Y) (u) (hu : u ∈ I)
    {ε : 𝓡} (he : ε ≠ 0) :
    ∃ a b, HasDerivWithinAt X a I u ∧ HasDerivWithinAt Y b I u ∧
      ‖(a - Y u, b - jacobi (u, x u) * X u)‖ < max ‖ε‖ ‖(X u, Y u)‖ := by
  obtain ⟨_, _, dx, dy, err⟩ := v.deriv u hu
  refine ⟨_, _, dx, dy, ?_⟩
  rcases err with k | ⟨rfl, rfl⟩
  · exact k.trans_le (le_max_right ..)
  · simp [he]

/-! ## Jacobi fields in a Riccati gauge -/

/-- An approximate Riccati solution K, with approximate integrating
factor E. We will normalize X and the corrected variation Y-KX with
reciprocal factors. -/
structure Gauge (I : Set 𝓡) (c x K E : 𝓡 → 𝓡) : Prop where
  duration : Duration I c
  niK : NearlyInternalOn K I
  niE : NearlyInternalOn E I
  nz : ∀ u ∈ I, E u ≠ 0
  normK : ∀ u ∈ I, ‖K u‖ ≤ 1
  approx : ∀ u ∈ I, ∃ k e,
    HasDerivWithinAt K k I u ∧ HasDerivWithinAt E e I u ∧
    (c u) ^ 2 * (k + (K u) ^ 2 - jacobi (u, x u)) ≺ₚ 1 ∧
    c u * (e - K u * E u) ≺ₚ E u

namespace Gauge

/-- Stability weight W means the allowance is
`X ≼ₚ L * W`, `Y - KX ≼ₚ L * W/c`, i.e. for the
transformed system the weights are W/E and WE/c.
We want both to be growing in the sense above. With E growing
and c shrinking, we can use W=E; in reverse, c/E.
-/
private structure Good (s t : 𝓡) (c E W : 𝓡 → 𝓡) : Prop where
  ni : NearlyInternalOn W (uIcc s t)
  nz : ∀ u ∈ uIcc s t, W u ≠ 0
  gx : Growing s t fun u => W u / E u
  gy : Growing s t fun u => W u * E u / c u

variable {W : 𝓡 → 𝓡}

-- In coordinates A=X/E and B=(Y−KX)E, one-way coupling
-- up to tiny errors. Here M is pointwise allowance for X, c(Y−KX).
omit [MovingLoop] in
private lemma pointwise {X Y X' Y' b c E E' K K' M : 𝓡}
    (err : ‖(X' - Y, Y' - b * X)‖ < max ‖M‖ ‖(X, Y)‖)
    (nk : ‖K‖ ≤ 1) (nc : ‖c‖ = 1)
    (hr : c ^ 2 * (K' + K ^ 2 - b) ≺ₚ 1) (hi : c * (E' - K * E) ≺ₚ E)
    (ha : X ≼ₚ M) (hb : c * (Y - K * X) ≼ₚ M) :
    c * ((Y' - (K' * X + K * X')) * E + (Y - K * X) * E') ≺ₚ M * E / c ∧
    (c * (Y - K * X) ≺ₚ M →
      c * ((X' * E - X * E') / E ^ 2) ≺ₚ M / E) := by
  have n : ‖(X, Y)‖ ≤ ‖M‖ := by ctrop (mode := fine) [ha, hb, nc, nk]
  have small : ‖(X' - Y, Y' - b * X)‖ < ‖M‖ :=
    err.trans_le (max_le le_rfl n)
  have cn : c ≠ 0 := by ctrop (mode := fine) [nc]
  constructor
  · have ek : c ^ 2 * ((Y' - b * X) - K * (X' - Y)) ≺ₚ M := by
      ctrop (mode := fine) [small, nc, nk]
    rw [show (Y' - (K' * X + K * X')) * E + (Y - K * X) * E' =
      (((Y' - b * X) - K * (X' - Y)) - (K' + K ^ 2 - b) * X) * E +
        (Y - K * X) * (E' - K * E) by ring]
    ctrop [hr, hi, ha, hb, ek, cn]
  · intro ht
    have ex : c * (X' - Y) ≺ₚ M := by ctrop (mode := fine) [small, nc]
    rw [show X' * E - X * E' =
      ((X' - Y) + (Y - K * X)) * E - X * (E' - K * E) by ring]
    ctrop [hi, ha, ht, ex]

/-- In a good weight:

* the cost cannot increase more than polylogarithmically;
* sharp if initially smaller in second component. -/
private lemma transfer (g : Gauge (uIcc s t) c x K E)
    (v : NearVariation (uIcc s t) x X Y) (w : Good s t c E W) :
    let A u := X u / E u
    let Z u := c u * (Y u - K u * X u)
    let cost u := max |X u| |Z u| / W u
    cost t ≼ₚ cost s ∧ (Z s ≺ₚ cost s * W s →
      A t - A s ≺ₚ cost s * W t / E t ∧ Z t ≺ₚ cost s * W t) := by
  intro A Z cost
  let B u := (Y u - K u * X u) * E u
  -- Even with oversized bound L, if B starts tiny (at that scale),
  -- B stays tiny, then A stays nearly constant.
  have drift {L : 𝓡} (boot : ∀ u ∈ uIcc s t, cost u ≼ₚ L)
      (init : Z s ≺ₚ L * W s) :
      ∀ u ∈ uIcc s t, A u - A s ≺ₚ L * W u / E u ∧ Z u ≺ₚ L * W u := by
    have rates (u) (hu : u ∈ uIcc s t) :
        ∃ a b, HasDerivWithinAt A a (uIcc s t) u ∧ HasDerivWithinAt B b (uIcc s t) u ∧
          c u * b ≺ₚ L * W u * E u / c u ∧
          (Z u ≺ₚ L * W u → c u * a ≺ₚ L * W u / E u) := by
      obtain ⟨_, _, dk, de, r, i⟩ := g.approx u hu
      have nz : L * W u ≠ 0 := by ctrop [init, w.nz u hu]
      obtain ⟨_, _, dx, dy, err⟩ := v.rate u hu nz
      refine ⟨_, _, dx.div de (g.nz u hu), (dy.sub (dk.mul dx)).mul de,
        pointwise err (g.normK u hu) (g.duration.unit u hu) r i ?_ ?_⟩
      · ctrop [boot u hu, w.nz u hu]
      · ctrop [boot u hu, w.nz u hu]
    have driver (u) (hu : u ∈ uIcc s t) : Z u ≺ₚ L * W u := by
      have d : B u - B s ≺ₚ L * W u * E u / c u := by
        have ni : NearlyInternalOn B _ := (v.Y_ni.sub (g.niK.mul v.X_ni)).mul g.niE
        apply g.duration.tiny ni (uIcc_subset_uIcc_left hu)
        intro r hr
        obtain ⟨_, _, _, db, k, -⟩ := rates r (uIcc_subset_uIcc_left hu hr)
        exact ⟨_, db, by ctrop [k, w.gy u hu r hr]⟩
      ctrop [d, init, w.gy u hu s left_mem_uIcc, g.duration.nz s left_mem_uIcc]
    intro u hu
    refine ⟨?_, driver u hu⟩
    apply g.duration.tiny (v.X_ni.div g.niE g.nz) (uIcc_subset_uIcc_left hu)
    intro r hr
    have hp := uIcc_subset_uIcc_left hu hr
    obtain ⟨_, _, da, _, _, k⟩ := rates r hp
    exact ⟨_, da, by ctrop [k (driver r hp), w.gx u hu r hr]⟩

  -- Thus an oversized bound self-improves.
  suffices h : ∀ u ∈ uIcc s t, cost u ≼ₚ cost s from
    ⟨h t right_mem_uIcc, fun init => drift h init t right_mem_uIcc⟩
  have ni : NearlyInternalOn Z _ := g.duration.ni.mul (v.Y_ni.sub (g.niK.mul v.X_ni))
  apply absorb ((v.X_ni.abs.max ni.abs).div w.ni w.nz)
  intro L big boot u hu
  have ws := w.nz s left_mem_uIcc
  obtain ⟨d, z⟩ := drift boot (by ctrop [big, ws]) u hu
  ctrop [d, z, big, ws, w.gx u hu s left_mem_uIcc]

private lemma norm_bound (h : Gauge (uIcc s t) c x K E)
    (v : NearVariation (uIcc s t) x X Y) (w : Good s t c E W) :
    ‖(X t, Y t)‖ ≤ ‖W t‖ / ‖W s‖ * ‖(X s, Y s)‖ := by
  ctrop (mode := fine) [(h.transfer v w).1, h.normK s left_mem_uIcc, h.normK t right_mem_uIcc,
    h.duration.unit s left_mem_uIcc, h.duration.unit t right_mem_uIcc, w.nz t right_mem_uIcc]

end Gauge

/-! ## Consequences -/

/-- A gauge in the case of shrinking duration and expanding factor. -/
structure Forward (s t : 𝓡) (c x K E : 𝓡 → 𝓡) : Prop
    extends Gauge (uIcc s t) c x K E where
  shrinks : Shrinks s t c
  growing : Growing s t E

namespace Forward

private lemma normal (h : Forward s t c x K E) : Gauge.Good s t c E E where
  ni := h.niE
  nz := h.nz
  gx v hv _ _ := by ctrop [h.nz v hv]
  gy v hv u hu := by
    ctrop [h.shrinks v hv u hu, h.growing v hv u hu, h.duration.nz v hv]

private lemma reverse (h : Forward s t c x K E) :
    Gauge.Good t s c E fun u => c u / E u where
  ni := by rw [uIcc_comm]; exact h.duration.ni.div h.niE h.nz
  nz v hv := by
    rw [uIcc_comm] at hv
    exact div_ne_zero (h.duration.nz v hv) (h.nz v hv)
  gx u hu v hv := by
    have hx : v ∈ uIcc s t := by rw [uIcc_comm]; exact uIcc_subset_uIcc_left hu hv
    rw [uIcc_comm] at hu
    have hyr : u ∈ uIcc s v := by
      rw [uIcc_comm] at hv
      exact earlier hu hv
    ctrop [h.shrinks v hx u hyr, h.growing v hx u hyr, h.nz u hu]
  gy v hv _ _ := by
    rw [uIcc_comm] at hv
    ctrop [h.duration.nz v hv, h.nz v hv]

lemma stable (h : Forward s t c x K E)
    (v : NearVariation (uIcc s t) x X Y) {G : ℝ} (hG : ‖E t‖ / ‖E s‖ ≤ G) :
    Stable X Y s t G where
  fwd := (h.norm_bound v h.normal).trans (mul_le_mul_of_nonneg_right hG (norm_nonneg _))
  rev := by
    have g : Gauge (uIcc t s) c x K E := by rw [uIcc_comm]; exact h.toGauge
    rw [uIcc_comm] at v
    apply (g.norm_bound v h.reverse).trans
    trop [hG, h.duration.unit s left_mem_uIcc, h.duration.unit t right_mem_uIcc]

/-- Sharp transport of the angular Jacobi field. If its corrected
velocity starts tiny (on its natural scale), it stays tiny and length
grows exactly as predicted up to tiny relative error. -/
lemma sharp (h : Forward s t c x K E) (v : NearVariation (uIcc s t) x X Y)
    (ha : c s * (Y s - K s * X s) ≺ₚ X s) :
    X t / E t - X s / E s ≺ₚ X s / E s ∧
    c t * (Y t - K t * X t) ≺ₚ X t ∧
    ‖Y t‖ ≤ ‖X t‖ := by
  have hs := h.nz s left_mem_uIcc
  obtain ⟨d, b⟩ := (h.transfer v h.normal).2 (by ctrop [ha, hs])
  have d' : X t / E t - X s / E s ≺ₚ X s / E s := by ctrop [d, ha]
  have e : c t * (Y t - K t * X t) ≺ₚ X t := by ctrop [b, d', ha]
  refine ⟨d', e, ?_⟩
  ctrop (mode := fine) [e, h.duration.unit t right_mem_uIcc, h.normK t right_mem_uIcc]

end Forward

end HarmonicTransfer.ChargingGeometry

end

end OAI.MathematicalPhysics.NavierStokes
