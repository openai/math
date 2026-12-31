module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Lab.Catch.ThirdLensVisits
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDot
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections

/-!
# Capture: momentum estimate and conclusion

Instead of changing time variable, test the change in *full*
momentum (relative to the comparison host trajectory) against a
moving vector tangent to U-levels. This absorbs the worst derivative
of the fast metric. The remaining forces integrate to power gain
relative to the bootstrap bound: away from visits by spacetime
decay, at visits by compression. Recover the missing momentum
component using nullity and positivity of dU on both velocities.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Lab.Catch

set_option autoImplicit false

@[expose] public section
noncomputable section

open Extensions
open scoped Dominance VDom

open scoped Accelerate
open Ep _root_.Filter Ribbon Gauge

-- Work in one fixed configuration for uniformity.

set_option linter.unusedSectionVars false

variable [Epoch] [Ladder] [Lab] [Ready]

/-! ## Momentum law with residual -/

def dp (g : Field) (t) (y w : Pose) :=
  X.cons (-fderiv ℝ (Function.uncurry (Ray.H g 0)) (t, y) (1, w)) w.2

lemma mom_deriv {g : Field} {t} {y : ℝ → Pose} {w : Pose}
    (h : Ray.Good g 0 t (y t)) (d : HasDerivAt y w t) :
    HasDerivAt (fun s => Ray.momentum g 0 s (y s)) (dp g t (y t) w) t :=
  ((h.reg_H.diff (by decide)).along_path ((hasDerivAt_id t).prodMk d) rfl).neg.xcons d.snd

def shove (g : Field) (t) (y : Pose) (v : X 4) :=
  (Ray.tick g 0 t y / 2) *
    (fderiv ℝ g (Ray.event t y) v).bil (Ray.velocity g 0 t y) (Ray.velocity g 0 t y)

/-- Momentum derivative against a fixed vector, including residual term. -/
lemma momentum_law {g : Field} {t} {y : Pose}
    (h : Ray.Good g 0 t y) (w : Pose) (v : X 4) :
    dp g t y w ⬝ᵥ v = shove g t y v +
      Ray.omega (w - Ray.rhs g 0 t y)
        ((X.tail v, 0) - v 0 • Ray.rhs g 0 t y) := by
  have m : TemporalAt 1 g (Ray.event t y) :=
    ⟨h.metric.smooth.lower (by decide), h.metric.eventually_temporal⟩
  have d := Ray.fderiv_H m (h.mass.lower (by decide)) h.rad (v 0) (X.tail v, 0)
  have val : fderiv ℝ (Function.uncurry (Ray.H g 0)) (t, y) (v 0, X.tail v, 0)
      = -shove g t y v := by
    rw [d]
    simp [Ray.event, Ray.delta, shove, Ray.tick, Ray.velocity]
  have e := h.ext_eq (1, w) (v 0, X.tail v, 0)
  simp only [Ray.omegaExt, val, mul_one, one_smul] at e
  rw [← e, X.dot_tail]
  simp [Ray.omega, Ray.taut, dp]; ring

lemma polarization {r : ℋ ℝ} {M N : ℋ (Mat 4)} {v w : ℋ (X 4)}
    (d : M - N ≲ r) (a : Ev (M.Symm))
    (b : v ≲ 1) (c : w ≲ 1)
    (p : M.bil v v ≲ r) (q : N.bil w w ≲ r) :
    ((v + w) ⬝ᵥ (M.mv v - N.mv w)) ≲ r := by
  refine (((d.bil b c).trans (by dominance)).add (p.sub q)).congr ?_
  evt [a]
  simp only [Mat.sub_bil, dotProduct_sub, add_dotProduct, ← Mat.bil_eq_dot]
  rw [a.bil w v]
  ring

variable [Armed] [Chase] [Fair]

section
open scoped EvRW Price
variable [Zoom] [Split]
variable {s t : ℋ ℝ}

section
variable [Cur]
def diffP (t) := Ray.momentum realG 0 t (z t) - lmom t
def rhs (t) := Ray.rhs realG 0 t (z t)
def diffRate (t) :=
  dp realG t (z t) (dz t) - dp host t (line t) (Ray.rhs host 0 t (line t))
end

namespace Boot
variable (h : Boot t)
include h

lemma dp_deriv : Ev (HasDerivAt diffP (diffRate t) t) := by
  evt [h.light.ok, h.on.deriv, h.close.light.ok, line_deriv t] with p d q f
  exact (mom_deriv p d).sub (mom_deriv q f)

lemma estimate_p : diffP t ≲ R t := h.like.momentum.diff

lemma crude_G : fderiv ℝ realG (hereX t) ≲ H.val ^ 4 :=
  (h.spot.near.env.actual.drift.D_shift (l := 0) le_top (fun _ => by dominance)).val

lemma crude : rhs t ≲ H.val ^ 4 := by
  have hd : (rhs t).1 ≲ 1 := by
    refine h.like.slope.left.tail.congr ?_
    evt []; simp [tangent, Ray.event, rhs]
  refine Dom.prodMk (hd.trans (by pay [])) (Dom.tuple fun i => ?_)
  have e : Ev ((rhs t).2 i = shove realG t (z t) (axis (X 4) i.succ)) := by
    evt [h.light.ok] with g
    rw [rhs, g.rhs_eq]
    simp only [Ray.rhsJet, Pi.zero_apply, Ray.delta, Nat.reduceAdd, fderiv_zero, zero_apply,
      zero_sub, mul_neg, neg_neg]
    rfl
  change (rhs t).2 i ≲ _
  evrw [e]
  have a := h.like.velocity.left
  have b := h.like.tick.left
  exact (((show Ray.tick realG 0 t (z t) / 2 ≲ 1 by dominance only [b]).mul
    ((h.crude_G.eval (.const (axis (X 4) i.succ))).bil a a))).trans (by dominance)

lemma residual_pair {v : ℋ (X 4)} (d : v ≲ 1) :
    diffRate t ⬝ᵥ v -
      (shove realG t (z t) v - shove host t (line t) v) ≲ R t := by
  have e : Ev (diffRate t ⬝ᵥ v - (shove realG t (z t) v - shove host t (line t) v) =
      Ray.omega (dz t - rhs t) ((X.tail v, 0) - v 0 • rhs t)) := by
    evt [h.light.ok, h.close.light.ok] with a b
    rw [diffRate, sub_dotProduct, momentum_law a, momentum_law b, sub_self, rhs]
    have f (x : Pose) : Ray.omega 0 x = 0 := by simp [Ray.omega, Ray.taut]
    rw [f]; ring
  evrw [e]
  have y : (X.tail v, 0) - v 0 • rhs t ≲ H.val ^ 4 :=
    (.sub ((d.tail.prodMk .zero).trans (by pay []))
      (((d.coord 0).smul h.crude).trans (by pay [])))
  have a : dz t - rhs t ≲ ℓ ^ 9 := h.residual
  exact .sub ((a.snd.dot y.fst).trans (by zoom [(budget t).lo, Fair.large]))
    ((y.snd.dot a.fst).trans (by zoom [(budget t).lo, Fair.large]))

/-- The part computed with host connection everywhere. -/
def smooth [Cur] (t : ℝ) (v : X 4) :=
  let w := Ray.velocity realG 0 t (z t)
  (Ray.tick realG 0 t (z t) / 2) *
    (fderiv ℝ host (hereX t) v).bil w w

lemma smooth_err {v : ℋ (X 4)} (d : v ≲ 1) :
    smooth t v - shove host t (line t) v ≲ R t := by
  have f := mates_one (show hereX t - track t ≲ R t from h.off)
    (fun x _ => (Sym.of_ordinary (host_clear.low x)).D_one 1)
  have w := h.like.velocity
  exact ((h.like.tick.div (.std 2) (by dominance) (by dominance)).mul
    ((f.apply (.refl d)).bil w w)).diff

/-- Allowance: order R except at visits, there losing factor `ℓ^(-0.01)`. The loss
is absorbable over the short visit-span. -/
def ReachCost (r : ℋ ℝ) (t : ℋ ℝ) : Prop :=
  R t ≲ r ∧ (Visit t → ℓ ^ (-0.01 : ℝ) * R t ≲ r)

lemma force_err {v : ℋ (X 4)} (d : v ≲ 1) (test : Ev (du (hereX t) v = 0))
    {r : ℋ ℝ} (g : ReachCost r t) :
    fderiv ℝ realG (hereX t) v - fderiv ℝ host (hereX t) v ≲ r := by
  have n := h.spot.near
  have f := Armed.force n
  have e : Ev (fderiv ℝ realG (hereX t) v - fderiv ℝ host (hereX t) v =
      fderiv ℝ (realG - host) (hereX t) v) := by
    evt [n.env.actual.uc.diff le_top, (host_clear.low (hereX t)).uc.diff (by decide)] with a b
    rw [(a.hasFDerivAt.sub b.hasFDerivAt).fderiv]; rfl
  evrw [e]
  have p : K.Bd 0 v := by dominance only [d]
  have w : ℓ ^ (0.005 : ℝ) * (height t + ℓ ^ (0.91 : ℝ)) ≲ R t := by
    zoom [(budget t).lo, (budget t).high, Fair.large]
  by_cases a : Visit t
  · refine ((f.all p test).trans ?_).trans (g.2 a)
    change ℓ ^ (-0.005 : ℝ) * (height t + _) ≲ _
    pay [w]
  · refine (f.tail p test ?_).trans (w.trans g.1)
    unfold Visit at a; evt [Ev.not_iff.mpr a] with e
    by_contra! g
    apply e
    refine ⟨?_, g.2⟩
    unfold u rin rout; exact ⟨by price [g.1], by price [g.1]⟩

lemma weight {v : ℋ (X 4)} (d : v ≲ 1) (test : Ev (du (hereX t) v = 0))
    {r : ℋ ℝ} (g : ReachCost r t) :
    diffRate t ⬝ᵥ v ≲ r := by
  have a : shove realG t (z t) v - smooth t v ≲ r := by
    have tick : Ray.tick realG 0 t (z t) / 2 ≲ 1 :=
      by dominance only [h.like.tick.left]
    have w := h.like.velocity.left
    refine ((tick.mul ((h.force_err d test g).bil w w)).trans (by dominance)).congr ?_
    evt []; rw [Mat.sub_bil, mul_sub]; rfl
  exact (((h.residual_pair d).trans g.1).add (a.via ((h.smooth_err d).trans g.1))).congr
    (.all (sub_add_cancel ..))

end Boot

/-! ## Testing -/

section
variable [Cur]
def testAt (e : X 4 →L[ℝ] ℝ) (w v : X 4) := e w • v - e v • w
def test (w v : X 4) (t) := testAt (du (hereX t)) w v
/-- Momentum discrepancy wedged with dU (evaluate at arbitrary fixed vectors). -/
def probe (w v : X 4) (t) := diffP t ⬝ᵥ test w v t
end

namespace Boot

lemma tester {w v : ℋ (X 4)} (c : w ≲ 1) (d : v ≲ 1)
    {e : ℋ (X 4 →L[ℝ] ℝ)} (b : e ≲ 1) : testAt e w v ≲ 1 :=
  .sub (((b.eval c).smul d).trans (by dominance))
    (((b.eval d).smul c).trans (by dominance))

variable (h : Boot t) {w v : ℋ (X 4)} (dw : w ≲ 1) (d : v ≲ 1)
include h dw d

lemma test_bd : test w v t ≲ 1 := tester dw d h.spot.du_bd

lemma test_deriv :
    ∃ a : ℋ (X 4), Ev (HasDerivAt (test w v) a t) ∧ a ≲ 1 := by
  have n := h.spot.near.dU_low
  refine ⟨testAt (fderiv ℝ du (hereX t) (dx t)) w v, ?_,
    tester dw d (((n.D_one 0).val.eval h.dx_bd).trans (by dominance))⟩
  evt [n.uc.diff (by decide), h.on.event] with g p
  have e := g.hasFDerivAt.comp_hasDerivAt t p
  simpa only [map_zero, add_zero] using! ((e.clm_apply (hasDerivAt_const t w)).smul_const v).sub
    ((e.clm_apply (hasDerivAt_const t v)).smul_const w)

lemma probe_deriv {r : ℋ ℝ} (g : ReachCost r t) :
    ∃ a : ℋ ℝ, Ev (HasDerivAt (probe w v) a t) ∧ a ≲ r := by
  obtain ⟨_, e, f⟩ := h.test_deriv dw d
  have z : Ev (du (hereX t) (test w v t) = 0) := by
    evt []; simp only [test, testAt, map_sub, map_smul, smul_eq_mul]; ring
  refine ⟨_, ?_, (h.weight (h.test_bd dw d) z g).add
    ((h.estimate_p.dot f).trans (by dominance only [g.1]))⟩
  evt [e, h.dp_deriv] with p q; exact q.dotProd p

/-- Total probe drift. In case of a visit, split travel away
from this visit into a short piece and a piece free of visits,
unless the whole distance is short already. -/
lemma probe_drift : probe w v t - probe w v cut ≲ δ * R t := by
  have mid {x y z : ℋ ℝ} (a : Before x t) (b : Before y t)
      (p : Ev (z ∈ Set.uIcc x y)) : Before z t := by
    unfold Before at *
    evt [a, b, p]
    exact Set.ordConnected_Icc.uIcc_subset a b p
  have long {x y : ℋ ℝ} (a : Before x t) (b : Before y t)
      (p : ∀ z : ℋ ℝ, Ev (z ∈ Set.uIcc x y) → ¬ Visit z) :
      probe w v y - probe w v x ≲ δ * R t := by
    refine (dom_interval (r := R t) ?_).trans ?_
    · intro z g; have c := mid a b g
      exact (h.sub c).probe_deriv dw d ⟨h.mono c, fun k => (p z g k).elim⟩
    · zoom [(h.sub b).late.span.via (h.sub a).late.span.switch]
  have short {x y : ℋ ℝ} (a : Before x t) (b : Before y t)
      (p : y - x ≲ ℓ ^ (0.02 : ℝ)) :
      probe w v y - probe w v x ≲ δ * R t := by
    refine (dom_interval (r := ℓ ^ (-0.01 : ℝ) * R t) ?_).trans (by zoom [p])
    intro z g; have c := mid a b g
    exact (h.sub c).probe_deriv dw d ⟨by zoom [h.mono c], fun _ => by zoom [h.mono c]⟩
  by_cases total : ∃ s : ℋ ℝ, Before s t ∧ Visit s
  swap
  · exact long h.begin h.self (fun z g u => total ⟨_, h.begin.between g, u⟩)
  obtain ⟨s, a, p⟩ := total
  have span {x : ℋ ℝ} (b : Before x t) (q : Visit x) :
      x - s ≲ ℓ ^ (0.05 : ℝ) := by
    by_cases j : Ev (s ≤ x)
    · refine (h.sub b).visit_span q ?_ p
      unfold Before at *
      evt [j, a]; exact ⟨a.1, j⟩
    refine ((h.sub a).visit_span p ?_ q).switch
    unfold Before at *
    evt [Ev.not_iff.mpr j, b] with j b; exact ⟨b.1, le_of_not_ge j⟩
  have leg {x : ℋ ℝ} (b : Before x t) : probe w v x - probe w v s ≲ δ * R t := by
    by_cases k : x - s ≲ ℓ ^ (0.02 : ℝ)
    · exact short a b k
    -- Split off distance ℓ^0.02.
    obtain ⟨y, d⟩ := Ev.exists_iff.mp (show Ev (∃ y ∈ Set.uIcc s x,
        |y - s| = ℓ ^ (0.02 : ℝ)) by
      have n : Ev (|s - s| ≤ ℓ ^ (0.02 : ℝ)) := by simp only [sub_self, abs_zero]; zoom []
      have m : Ev (ℓ ^ (0.02 : ℝ) ≤ |x - s|) := by zoom [k]
      evt [n, m]
      exact intermediate_value_uIcc (continuous_id'.sub continuous_const).abs.continuousOn
        (Set.mem_uIcc.mpr (.inl ⟨n, m⟩)))
    obtain ⟨g, e⟩ := Ev.and_iff.mp d
    have c := mid a b g
    refine (long c b ?_).via (short a c (by dominance only [e]))
    intro z j u
    have f : y - s ≲ ‖z - s‖ := Dom.of_le (by
      evt [g, j]
      rcases Set.mem_uIcc.mp g with h | h <;>
        rcases Set.mem_uIcc.mp j with d | d <;>
          price [h.1, h.2, d.1, d.2])
    exact k (by zoom [f, e, span (mid c b j) u])
  exact (leg h.self).via (leg h.begin).switch

lemma reading_p : probe w v t ≲ δ * R t := by
  have c := h.sub h.begin
  have e : Like b realG cut (z cut) host cut (line cut) :=
    ⟨c.light, c.close.light,
      c.metric (dom_event (by simp only [sub_self]; dominance) deviation) (by dominance),
      ⟨.of_ordinary c.light.sound.bd, .of_ordinary c.close.light.sound.bd, deviation⟩⟩
  have a : probe w v cut ≲ δ * R t :=
    (e.momentum.diff.dot (c.test_bd dw d)).trans (by dominance only [(budget t).lo])
  exact ((h.probe_drift dw d).add a).congr (.all (sub_add_cancel ..))

omit dw d

/-! ## Nullity recovers the missing component -/

def sumVel [Cur] (t) := Ray.velocity realG 0 t (z t) + lvel t

lemma summary : sumVel t ≲ 1 ∧ K.Lo 0 (du (hereX t) (sumVel t)) := by
  have m := (h.like.velocity.mono (budget t).bd).trans h.soon.lvel_k
  have f := (Mates.refl h.spot.du_bd).apply (m.add h.soon.lvel_k)
  refine ⟨m.left.add h.soon.lvel_k.left, ?_⟩
  have g : du (hereX t) (sumVel t) - 2 * du (hereX t) k ≲ δ ^ 2 :=
    f.diff.congr (by evt []; rw [two_mul, ← map_add]; rfl)
  zoom [g, h.spot.du_k.mag]

lemma polar : diffP t ⬝ᵥ sumVel t ≲ δ * R t := by
  refine (polarization (h.metric h.position (budget t).lo).diff
    (h.light.adm.temporal.mono fun a => a.lorentz.symm)
    h.like.velocity.left h.like.velocity.right ?_ ?_).congr ?_
  · exact .congr .zero (h.light.ok.mono fun a => (a.bil_velocity.trans neg_zero).symm)
  · exact .congr .zero (h.close.light.ok.mono fun a => (a.bil_velocity.trans neg_zero).symm)
  · evt [h.light.ok, h.close.light.ok] with p q
    rw [dotProduct_comm, hereX, track, p.mv_velocity, q.mv_velocity]; rfl

include d in
/-- Test the wedge with one slot equal to the sum velocity at the final time
(a fixed vector/nonstandard parameter for the probe estimate).
This uses polarization at that time to disentangle the two terms. -/
lemma pair : diffP t ⬝ᵥ v ≲ δ * R t := by
  have f := h.reading_p h.summary.1 d
  simp only [probe, test, testAt, dotProduct_sub, dotProduct_smul, smul_eq_mul] at f
  have e : du (hereX t) (sumVel t) * (diffP t ⬝ᵥ v) ≲ δ * R t :=
    (f.add (((h.spot.du_bd.eval d).mul h.polar).trans (by dominance))).congr
      (.all (sub_add_cancel ..))
  dominance only [h.summary.2, e]

lemma upgrade : z t - line t ≲ δ * R t := by
  have g : diffP t ≲ δ * R t :=
    Dom.tuple fun i => (h.pair (.const (Pi.single i 1))).congr (by evt []; simp)
  refine (h.position.tail.prodMk g.tail).congr ?_
  evt []
  simp only [η, Nat.reduceAdd, hereX, Ray.event, track, X.tail_sub, X.tail_cons, diffP,
    Ray.momentum, Ray.cov, Pi.zero_apply, lmom]
  rfl

lemma strict : Ev (‖z t - line t‖ < R t) := by zoom [(budget t).pos, h.upgrade]

end Boot

/-! ## Close bootstrap -/

lemma close_bootstrap : tiny (z finish - line finish) := by
  let f : ℋ (ℝ → ℝ) := fun w => ‖z w - line w‖
  have ct (w : ℋ ℝ) (a : Late w) : Ev (ContinuousAt f w) := by
    evt [a.on.deriv, line_deriv w] with p q
    exact (p.continuousAt.sub q.continuousAt).norm

  -- R may only be continuous near the baseline, so first stop coarsely.
  obtain ⟨t, m, c, stop⟩ := first_cut (f := f) (g := fun _ => δ)
    cut_last (by unfold f; zoom [deviation, Split.small])
    (fun w d => (ct _ d).mono fun p => ⟨p, continuousAt_const⟩)
  have a : Late t := m
  have lt (w : ℋ ℝ) (d : Ev (w ∈ Set.Icc cut t)) : Late w := by
    unfold Late at *
    evt [a, d]; exact ⟨d.1, d.2.trans a.2⟩
  have ctR (w : ℋ ℝ) (d : Ev (w ∈ Set.Icc cut t)) :
      Ev (ContinuousAt R w) := by
    have p := lt w d
    have g : hereX w - track w ≲ δ := by
      refine dom_event (by simp only [sub_self]; dominance) (Dom.of_le ?_)
      evt [c, d]; exact (c w d).trans (le_abs_self _)
    have n : Near (hereX w) := p.soon.close.near.close (by zoom [g])
    evt [p.on.event, n.U_low.uc.diff (by decide)] with e u
    exact continuousAt_const.add (continuousAt_const.mul
      ((Shutter.V_smooth _).continuous.continuousAt.comp
        (u.continuousAt.comp e.continuousAt)))

  obtain ⟨s, ms, cs, stop'⟩ := first_cut (f := f) (g := R) a.le
    (by unfold f; zoom [deviation, (budget cut).lo, (budget cut).pos])
    (fun w d => (ct w (lt w d)).and (ctR w d))
  have h : Boot s := ⟨lt s ms, cs⟩
  have e : Ev (s = t) := stop' h.strict
  have j : Ev (f t < δ) := by
    evrw [← e]; unfold f
    zoom [h.error, (budget s).bd]
  have d : Ev (s = finish) := by evt [e, stop j] with e g; exact e.trans g
  evrw [← d]
  zoom [h.error, (budget s).bd]

end

/-- Miss: no appreciable net turn. -/
lemma miss : tiny (z finish - design.before model) := by
  obtain ⟨i, ⟨p⟩⟩ := arrange
  have e : line finish - approach ≲ finish - design.t :=
    (Fair.last.like here (by dominance)).pose.diff
  have f := Fair.last; unfold Close at f
  have d : tiny (line finish - approach) := by dominance only [e, f]
  vdom [close_bootstrap, d, approach_match.diff, shutter_small]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Lab.Catch
