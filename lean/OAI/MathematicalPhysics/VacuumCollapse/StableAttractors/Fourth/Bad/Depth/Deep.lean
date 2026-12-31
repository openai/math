module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Bad.Depth.Depth
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthBadWedgeHarbor
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HFMax.Window
meta import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price.Lex
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HFMax.Feedback
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HFMax.Thin
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HFMax.Tracks
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthTwinAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthTwinBand
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewExtend
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewFog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewRegular
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewSupport
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Chart
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Barrier
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.Barrier
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.WP
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric

/-!
# Template and deep phase (EBad.2–3)

Goal: `Depth.first` erases the residual on deep targets.

* `Premise.feed`: template feedback leaves a residual which permits
  inexpensive cutting at appropriate scales.
* `Premise.ready`: prepare a blended operator close to template but
  agreeing with the actual one where needed for deep solves. It
  inherits outflow even on notched domains (while notch depths are
  small, as arranged by the planner in `Bad.Depth`).
* `Premise.solve`: carry out a plan to erase one chip. This uses
  the thin bootstrap, with the moving notch ensuring both thinness
  and applicability of operator agreement.
* Patch.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Bad.Depth

open scoped Accelerate FastAdditive

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Dominance Price

open Set Topology
open Wave Twin I
open Ep (K)

variable [Epoch] {j : Job}

/-! ## Two copies

Throughout this phase the coupler is absent, so we can solve each row separately.
-/

section Copies

variable {s : Session j}

lemma diagonal_act [Cur] (h : s.C = 0) (u v : j.Field) :
    s.op.act (join u v) = join (j.op u) (j.op v) := by
  rw [Session.op, h]
  change join _ (j.op v - fun x => (0 : Coeff _).acc u x) = _
  simp only [Coeff.zero_acc]
  exact congrArg _ (sub_zero _)

structure Answer (s : Session j) (x b : ℝ) (f u : ℋ j.Field) : Prop where
  band : (wed 50 s.γ).Band j.order x b u
  smooth : Ev (COn ⊤ u univ)
  clock : Ev (tsupport u ⊆ s.clock 0.24)
  eqn (p : ℋ (X 4)) : deep p → Ev (j.op u p = f p)

lemma gate (plain : s.Plain) {r : ℝ} {v : ℋ j.Pair}
    (supp : Ev (tsupport v ⊆ s.clock r)) :
    Ev (tsupport v ⊆ s.gate r) := by
  evt [plain, supp]
  exact fun _ hp => ⟨supp hp, fun _ => by rw [plain.2]; trivial⟩

lemma diagonal {x b : ℝ} {f : ℋ j.Pair} (plain : s.Plain)
    (ok : ∀ a : Bool, ∃ u : ℋ j.Field, Answer s x b (row a f) u) :
    (s.task 50 x 0.24 deep).Can b f := by
  obtain ⟨u, hu⟩ := ok false
  obtain ⟨v, hv⟩ := ok true
  refine ⟨join u v, .mk (hu.band.twinJoin hv.band) ?_ ?_ ?_⟩
  · evt [hu.smooth, hv.smooth] with a b
    exact fun p hp => (a p hp).twinJoin (b p hp)
  · exact gate plain (join_supp hu.clock hv.clock)
  · intro p hp
    evt [plain, hu.eqn p hp, hv.eqn p hp] with pl a b
    change s.op.act _ _ = _
    rw [diagonal_act pl.1]
    exact row_ext a b

end Copies

/-!
## Coefficient estimates (EBad.2–3)

We extend the coefficient error from wedge 50 and trim it near
the quiet zone (harmless in powers). For multipliers at
scales close to their support distance from that zone, Taylor
from the zone shows that multiplying this error preserves
inexpensive rates up through many derivatives. We exploit this
both for the blend operator (modifying template by untrimmed error
times a cutoff to a neighborhood of the zone) and when erasing a
deep source chip.
-/

section Coefficients

abbrev V := Ep.wedgeV 50
abbrev G := View.all K (X 4)

abbrev actual [Cur] (j : Job) := wave j Ep.gStar
abbrev model [Cur] (j : Job) := wave j Ep.template

@[price_unfold] def cap := 100 * Ep.p

/-- Extended coefficient error. -/
def delta [Cur] (j : Job) : LinearEq j.Idx :=
  (Ep.wedgeH 50).extend (actual j - model j)

/-- Coefficient error, trimmed to zero near the quiet zone. -/
def trimmed [Cur] (j : Job) (r : ℝ) : LinearEq j.Idx :=
  delta j - fun x => fog (Z r) K.val⁻¹ x • delta j x

def addend [Cur] (j : Job) (r : ℝ) : LinearEq j.Idx :=
  fun x => mask r x • delta j x

/-- Wave for deep solves. -/
def blend [Cur] (j : Job) (r : ℝ) : LinearEq j.Idx :=
  model j + addend j r

/-- A multiplier used to localize a deep source. -/
structure Chip (r : ℋ ℝ) (f : ℋ (X 4 → ℝ)) (q : ℝ) : Prop where
  deep : transition / 2 ≤ q
  small : q ≤ cap
  band : G.Band 0 q 0 f
  near (p : ℋ (X 4)) : Ev (p ∈ tsupport f) →
    ∃ z : ℋ (X 4), Ev (z ∈ Z r) ∧ K.Bd (-(q - step)) (p - z)

/-- Common hypotheses. -/
structure Premise (A : ℝ) (s : Session j) (r : ℋ ℝ) : Prop where
  geo : Ep.Wedges
  inp : DeepInputs Ep.chart A
  rate : j.Rate s.γ A
  plain : s.Plain
  error : (View.of K (Z r)).Null (actual j - model j)

omit [Epoch] in
lemma restrict {S : ℋ (Set (X 4))} : (View.of K S).Sub G :=
  fun _ _ => ⟨trivial, .refl⟩

omit [Epoch] in
private lemma smul_zero_near {X F : Type} [TopologicalSpace X] [AddCommMonoid F] [Module ℝ F]
    {f : ℋ (X → ℝ)} (g : ℋ (X → F)) {p : ℋ X}
    (no : ¬ Ev (p ∈ tsupport f)) :
    Ev ((fun y => f y • g y) =ᶠ[𝓝 p] fun _ => 0) := by
  evt [Ev.not_iff.mpr no] with no
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp no] with y hy
  exact (congrArg (· • g y) hy).trans (zero_smul _ _)

omit [Epoch] in
private lemma fog_near {S : ℋ (Set (X 4))} {p : ℋ (X 4)} {q : ℝ} {δ : ℋ ℝ}
    (pos : Ev (0 < δ)) (size : K.Bd (-q) δ) (supp : Ev (p ∈ tsupport (fog S δ))) :
    ∃ z : ℋ (X 4), Ev (z ∈ S) ∧ K.Bd (-q) (p-z) := by
  obtain ⟨z, hz⟩ := Ev.exists_iff.mp ((pos.and supp).mono fun k =>
    near_of_mem_tsupport_fog k.1 k.2)
  simp only [dist_eq_norm] at hz
  exact ⟨z, hz.mono And.left, by dominance only [size, hz.mono And.right]⟩

omit [Epoch] in
private lemma finite_cost {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℋ (X 4 → F)} {n : ℕ} {q b : ℝ}
    (hq : 0 ≤ q)
    (hs : ∀ p : ℋ (X 4), K.g.Sym n f p (fun _ => K.val ^ q) (K.val ^ b)) :
    G.Low n (b + n * q) f := by
  have h (p : ℋ (X 4)) (_ : G.has p) :
      K.g.Sym n f p (fun _ => K.val ^ q) (G.w p * K.val ^ b) := by
    simp only [G, View.all, one_mul]; exact hs p
  obtain ⟨uc, jets⟩ := View.sym_iff_jet.mp h
  exact .intro uc fun w hw => (jets w (by exact_mod_cast hw)).mono (by price only [hw, hq])

section
variable [Ladder]

lemma chip_mask (r : ℋ ℝ) : Chip r (mask r) (transition/2) := by
  have pos : Ev (0 < K.val ^ (-(transition/2))) :=
    Ev.all (Real.rpow_pos_of_pos K.pos _)
  refine ⟨le_rfl, by price only, fog_band pos (K.pow_mag _).lo _, fun _ hp => ?_⟩
  exact fog_near pos ((K.pow_mag _).bd.mono (by price only)) hp

lemma blended_order (j : Job) : thinLevel j ≤ reserve := by
  price only [order_le j]

end

namespace Premise

variable {A : ℝ} {s : Session j} {r : ℋ ℝ} (h : Premise A s r)
include h

lemma quiet_sub : Ev (Z r ⊆ W) := by
  evt [h.inp.domains] with d
  change Z r ⊆ Ep.wedge _
  rw [(d 50 (by constructor <;> norm_num)).1]
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x, hx.1, rfl⟩

lemma safe : K.Safe (Ep.wedgeH 50) :=
  h.geo.wedge_safe (Ep.levEv 50)

lemma stable (k : ℕ) (hk : j.order + 20 ≤ k) :
    HFMax.Stable W (model j) k s.γ :=
  h.inp.feedback j _ h.rate k hk

lemma regular_model : Ev (HFMax.Regular W (model j)) :=
  (h.stable _ le_rfl).reg

lemma smooth_model : Ev (COn ⊤ (model j) W) := by
  evt [h.regular_model] with m
  exact m.smooth

lemma smooth_delta : Ev (COn ⊤ (delta j) univ) := by
  evt [h.safe.1, h.inp.smooth j, h.smooth_model] with v a m
  exact fun _ _ => v.extend_cAt (fun p hp => (a p hp.1).sub (m p hp.1))

lemma on_wedge : Ev (EqOn (delta j) (actual j - model j) W) := by
  evt [h.safe.1] with v
  exact fun _ hp => v.extend_eq _ hp

lemma smooth_trimmed : Ev (COn ⊤ (trimmed j r) univ) := by
  evt [h.smooth_delta] with sm
  exact fun p hp => (sm p hp).sub ((fog_cAt (inv_pos.mpr K.pos) _ p).smul (sm p hp))

lemma smooth_blend : Ev (COn ⊤ (blend j r) W) := by
  evt [h.smooth_model, h.smooth_delta] with m d
  exact fun p hp => (m p hp).add
    ((fog_cAt (Real.rpow_pos_of_pos K.pos _) _ p).smul (d p trivial))

/-! ### Extension and trim -/

variable [Ladder]

lemma raw_band : V.Band (reserve+1) cap scar (actual j - model j) :=
  ((h.inp.actual j).lower (by price only)).sub
    ((h.inp.template j).mono (by price only) le_rfl (by price only))

lemma delta_band : G.Band (reserve+1) cap scar (delta j) :=
  h.raw_band.ck_extend h.safe Ep.wedge_access

lemma delta_err : V.Null (delta j - (actual j - model j)) :=
  h.raw_band.cap.ck_extend_error h.safe Ep.wedge_self_access (fun _ hp => hp)

lemma quiet_null : (View.of K (Z r)).Null (delta j) :=
  ((h.delta_err.restrict (View.of_sub h.quiet_sub)).add h.error).congr
    (Ev.all (sub_add_cancel _ _))

lemma trim_err : G.Null (delta j - trimmed j r) := by
  let f : ℋ (X 4 → ℝ) := fog (Z r) K.val⁻¹
  have pos : Ev (0 < K.val⁻¹) := Ev.all (inv_pos.mpr K.pos)
  have size : K.Mag (-1) K.val⁻¹ := by dominance only
  have fb := fog_band pos size.lo (Z r)
  have d : (View.of K (tsupport f)).Null (delta j) := by
    apply h.quiet_null.extend h.delta_band.cap
    intro y hy
    obtain ⟨z, hz, dist⟩ := fog_near pos size.bd hy
    exact ⟨z, 1, by price only, dist, hz, .refl, fun _ _ => ⟨trivial, .refl⟩⟩
  have nn : G.Null (fun y => f y • delta j y) := by
    intro n b y _
    by_cases hy : Ev (y ∈ tsupport f)
    · exact d.smul_left (fb.cap.restrict restrict) n b y hy
    · exact Gauge.Sym.zero.congr (smul_zero_near _ hy)
  exact nn.congr (Ev.all (sub_sub_cancel _ _).symm)

lemma trimmed_band : G.Band reserve cap scar (trimmed j r) :=
  (h.delta_band.of_null h.trim_err).lower (Nat.le_succ _)

lemma trimmed_err : V.Null (trimmed j r - (actual j - model j)) :=
  (h.trim_err.symm.restrict restrict).trans h.delta_err

/-! ### The chip gain -/

/-- Localizing coefficient difference near the quiet zone. Compared with
`delta_band`, we drop one order but gain decay (negative final price). -/
lemma chip_delta {f : ℋ (X 4 → ℝ)} {q : ℝ} (c : Chip r f q) :
    G.Band reserve cap (-scar) (fun p => f p • delta j p) := by
  -- Cap is automatic; renew with low jets. Taylor from Z saves
  -- (reserve+1) * (q-step); repaying jets costs reserve * q.
  have q0 : 0 ≤ q := by price only [c.deep]
  apply View.all_reg.renew (h.delta_band.cap.smul_left (c.band.widen c.small).cap)
  let b := scar - (↑(reserve+1 : ℕ) : ℝ) * (q-step)
  refine (finite_cost (b := b) q0 ?_).grow ?_
  · intro p
    by_cases hp : Ev (p ∈ tsupport f)
    · obtain ⟨z, hz, dist⟩ := c.near p hp
      have start := View.Null.bare_sym (d := View.of K (Z r)) h.quiet_null z hz
        (q-step) b
      have moved := h.delta_band.low.sym_move_all dist (start.lower le_top)
      have le : (reserve : ℕ∞) ≤ ↑(reserve+1 : ℕ) := by exact_mod_cast Nat.le_succ _
      apply Gauge.Sym.lower _ le
      refine (((c.band.all_sym q0 p).lower le_top).smul
        (moved.cost (fun _ => by dominance only))).mono ?_
      simp only [Real.rpow_zero, one_mul]
      exact .refl
    · exact Gauge.Sym.zero.congr (smul_zero_near _ hp)
  · unfold b
    have slack : (↑(reserve+1 : ℕ) : ℝ) * step + 2 * scar ≤ transition / 2 := by
      have hle : (↑(reserve+1 : ℕ) : ℝ) ≤ Ep.root := by price only
      exact (add_le_add (mul_le_mul_of_nonneg_right hle (sq_nonneg _)) le_rfl).trans
        (by price only)
    rw [Nat.cast_add, Nat.cast_one] at slack ⊢
    linarith only [slack, c.deep]

lemma chip_trimmed {f : ℋ (X 4 → ℝ)} {q : ℝ} (c : Chip r f q) :
    G.Band reserve cap scar (fun p => f p • trimmed j r p) := by
  refine ((h.chip_delta c).grow (b' := scar) (by price only)).of_null ?_
  apply (h.trim_err.smul_left c.band.cap).congr
  evt []
  exact funext fun _ => smul_sub ..

lemma addend_band : G.Band reserve cap (-scar) (addend j r) :=
  h.chip_delta (chip_mask r)

lemma blend_band : V.Band reserve cap 0 (blend j r) :=
  ((h.inp.template j).lower (by price only)).add
    ((h.addend_band.grow (by price only)).restrict restrict)

end Premise

end Coefficients

/-!
## Template feedback (EBad.2)

Get an entry `Session.Holds` by high frequency feedback. It is
for the actual operator: we used the template only as a proxy,
putting (trimmed coefficient error × solution jet) into the residual.

Crucially the residual is zero on the quiet zone, inexpensive
after any Chip multiplication, and suitable to feed into `Session.patch`.
-/

section Feed

/-- The forcing after feedback. We can erase it on deep targets using
the estimated chip scale. -/
structure Chippable (s : Session j) (r : ℋ ℝ) (x b : ℝ) (v : ℋ j.Pair) : Prop where
  zero : Ev (EqOn v 0 (Z r))
  chip {f : ℋ (X 4 → ℝ)} {q : ℝ} (_ : Chip r f q) :
    (wed 50 s.γ).Band j.order x b (fun p => f p • v p)

private structure RowReturn (s : Session j) (r : ℋ ℝ) (x b : ℝ) (f u g v : ℋ j.Field) : Prop where
  field : (wed 50 s.γ).Band j.order x b u
  slow : (wed 50 s.γ).Band j.order slowCut b g
  smooth : Ev (COn ⊤ u univ)
  clock : Ev (tsupport u ⊆ s.clock 0.21)
  clock_g : Ev (tsupport g ⊆ s.clock 0.21)
  delay : Ev (tsupport g ⊆ {p | s.lo 0.2 + 1 ≤ p 0})
  equation : (wed 50 s.γ).Null (j.op u + g + v - f)
  smooth_v : Ev (COn ⊤ v univ)
  clock_v : Ev (tsupport v ⊆ s.clock 0.21)
  zero : Ev (EqOn v 0 (Z r))
  band : (wed 50 s.γ).Band j.order x b v
  chip {m : ℋ (X 4 → ℝ)} {q : ℝ} (_ : Chip r m q) :
    (wed 50 s.γ).Band j.order x b (fun p => m p • v p)

variable [Ladder]

namespace Premise

variable {A : ℝ} {s : Session j} {r : ℋ ℝ} (h : Premise A s r)
include h

variable {x b : ℝ}

omit h in
private lemma acc_band {u : ℋ j.Field} {d : ℋ (LinearEq j.Idx)}
    (hx : Ep.eps0 ≤ x) (hu : (wed 50 s.γ).Band j.order x (b+20*x) u)
    (hd : G.Band reserve cap scar d) :
    (wed 50 s.γ).Band j.order x (b + fee x) (fun p => (d p).acc u p) := by
  have d' := to_order (hd.restrict restrict)
  exact (hu.acc (d'.widen (by price only [hx]))).grow (by price only [hx])

private lemma equation {u g f : ℋ j.Field}
    (hu : (wed 50 s.γ).Band j.order x b u)
    (e : (wed 50 s.γ).Null (f - single (model j) u - g)) :
    (wed 50 s.γ).Null
      (j.op u + g + (fun p => (trimmed j r p).acc u p) - f) := by
  apply ((hu.cap.acc_null h.trimmed_err).sub e).congr
  evt []
  funext p
  -- Use `actual` on both sides for easy cancellation.
  change _ = ((single (actual j) u + g) + _) p - f p
  simp only [single, Pi.sub_apply, Pi.add_apply, Coeff.sub_acc]
  abel

-- `RowReturn` bundles the per-copy output.

private lemma row_feed {pair : ℋ j.Pair} (src : Source j s.γ x b 0.2 s.o s.a pair)
    (hx : Ep.eps0 ≤ x) (a : Bool) :
    ∃ u g v : ℋ j.Field, RowReturn s r x (b + fee x) (row a pair) u g v := by
  let S : ℋ ℝ := s.lo 0.2
  let T : ℋ ℝ := s.hi 0.2 + 1
  let f : ℋ j.Field := row a pair
  -- Use feedback at higher order.
  have ord := order_le j
  have ha : V.Band (j.order + 20 + 5) x 0 (model j) :=
    (h.inp.template j).mono (by omega) (by price only [hx]) le_rfl
  have hf : (wed 50 s.γ).Band (j.order + 20 - 1) x (b + 20*x) f := by
    have t := ((src.band.row a).restrict (wed_global (w := 50))).trade (j.order+20)
    rw [Nat.add_sub_cancel_left] at t
    exact t.mono (Nat.sub_le _ _) le_rfl (by price only [hx])
  have hi : Ev (COn ⊤ f W ∧ HFMax.Quiet W f S ∧ HFMax.Ends W f T) := by
    evt [src.smooth, s.timed.mp src.timed] with sm supp
    have sp := (tsupport_row a _).trans supp
    have sm' : COn ⊤ f W := fun _ _ => CAt.row sm.contDiffAt a
    refine ⟨sm', HFMax.quiet_of_support sm' (fun _ hp => (sp hp).1), fun p _ hp => ?_⟩
    by_contra nz
    have le : p 0 ≤ s.hi 0.2 := (sp (subset_tsupport f nz)).2
    exact (not_lt_of_ge le) ((lt_add_one _).trans_le hp)
  obtain ⟨u, g, out, bu, bg, e⟩ := HFMax.feedback h.stable ha hf hi

  -- Return to original order; check clocks.
  have bu' : (wed 50 s.γ).Band j.order x (b + 20*x) u := bu.lower (by omega)
  have inc : b+20*x ≤ b + fee x := by price only [hx]
  have clocks : Ev (tsupport u ⊆ s.clock 0.21 ∧ tsupport g ⊆ s.clock 0.21) := by
    evt [out, s.hi_gap 0.2 0.21 1 3] with out buf
    obtain ⟨_, _, su, sg, tu, tg⟩ := out
    have low : s.lo 0.21 ≤ S := s.lo_mono (by norm_num)
    have high : T + Real.log K.val ^ 3 ≤ s.hi 0.21 := by
      simpa only [one_mul] using buf
    exact ⟨fun _ hp => ⟨low.trans (su.support hp),
        le_trans (tu.support hp) high⟩,
      fun _ hp => ⟨low.trans ((le_add_of_nonneg_right zero_le_one).trans (sg.support hp)),
        le_trans (tg.support hp) high⟩⟩

  -- Finally put in coefficient error.
  refine ⟨u, g, fun p => (trimmed j r p).acc u p, {
    field := bu'.grow inc
    slow := ?_
    smooth := (Ev.and_iff.mp out).1
    clock := (Ev.and_iff.mp clocks).1
    clock_g := (Ev.and_iff.mp clocks).2
    delay := ?_
    equation := h.equation bu' e
    smooth_v := ?_
    clock_v := ?_
    zero := ?_
    band := acc_band hx bu' h.trimmed_band
    chip := ?_
  }⟩
  · exact (bg.of_slow.grow inc).restrict
      (fun _ _ => ⟨Ev.all trivial, .refl⟩)
  · evt [out]
    exact out.2.2.2.1.support
  · evt [out, h.smooth_trimmed] with out sm
    exact fun p hp => (sm p hp).acc ((out.1 p hp).lower le_top)
  · evt [clocks]
    exact (tsupport_acc ..).trans clocks.1
  · evt []
    intro p hp
    have he : trimmed j r p = 0 := by
      rw [trimmed, Pi.sub_apply, fog_of_mem (inv_pos.mpr K.pos) hp, one_smul, sub_self]
    dsimp only
    rw [he]
    exact Coeff.zero_acc ..
  · intro m q ch
    apply (acc_band hx bu' (h.chip_trimmed ch)).congr
    evt []
    exact funext fun p => Coeff.smul_acc ..

lemma feed {f : ℋ j.Pair} (src : Source j s.γ x b 0.2 s.o s.a f)
    (hx : Ep.eps0 ≤ x) :
    ∃ v : ℋ j.Pair, s.Holds 50 x (b + fee x) 0.21 f v ∧ Chippable s r x (b + fee x) v := by
  obtain ⟨u, g, v, a⟩ := h.row_feed src hx false
  obtain ⟨u', g', v', a'⟩ := h.row_feed src hx true
  refine ⟨join v v', ⟨join u u', join g g', {
    load := {
      band := a.band.twinJoin a'.band
      smooth := ?_
      supp := gate h.plain (join_supp a.clock_v a'.clock_v)
    }
    reply := {
      field := a.field.twinJoin a'.field
      slow := a.slow.twinJoin a'.slow
      timed := s.timed.mpr (join_supp a.clock a'.clock)
      timedSlow := s.timed.mpr (join_supp a.clock_g a'.clock_g)
      delay := ?_
    }
    smooth := ?_
    equation := ?_
  }⟩, ⟨?_, ?_⟩⟩
  · evt [a.smooth_v, a'.smooth_v] with l r
    exact fun p _ => (l p trivial).twinJoin (r p trivial)
  · intro rough
    refine ⟨1, Ev.all one_pos, (K.const_mag one_ne_zero).lo, ?_⟩
    evt [join_supp a.delay a'.delay] with d
    have le : s.a ≤ s.lo 0.2 := (s.lo_le.mp le_rfl).2 rough
    exact fun _ hp => (add_le_add_left le 1).trans (d hp)
  · evt [a.smooth, a'.smooth] with l r
    exact fun p hp => (l p hp).twinJoin (r p hp)
  · apply (a.equation.twinJoin a'.equation).congr
    evt [h.plain] with pl
    rw [diagonal_act pl.1]
    funext _ ⟨b, _⟩
    cases b <;> rfl
  · evt [a.zero, a'.zero] with l r
    intro p hp
    exact row_ext (l hp) (r hp)
  · intro m q ch
    apply ((a.chip ch).twinJoin (a'.chip ch)).congr
    evt []
    funext _ ⟨b, _⟩
    cases b <;> rfl

end Premise
end Feed

open Wedge HFMax

/-!
## Deep wave and confinement (EBad.3)

We show that the blend satisfies the low-frequency hypotheses
required for HF estimates at the (possibly lower) thin order.
Moreover notched wedge domains are outflow for this wave.
In particular, if a source is absent in such a domain up through
some time (with depth still small), so is the retarded solution.

This will allow us to propagate both the small support needed for
the thin bootstrap and the localization of the solution where
the operator agrees with the actual one.
-/

section DeepWave
open ER

/-! ### Tracking and goodness of the blend -/

namespace Premise

variable {A : ℝ} {s : Session j} {r : ℋ ℝ} (h : Premise A s r)
include h

omit h in
private lemma principal [Cur] (g : TenF) (x : X 4) :
    (wave j g x).p = wpOf (tensor g x) := by
  cases j <;> rfl

lemma formula : Ev (∀ p ∈ W,
    blend j r p = (1 - mask r p) • model j p + mask r p • actual j p) := by
  evt [h.on_wedge] with d
  intro p hp
  rw [blend, Pi.add_apply, addend, d hp, Pi.sub_apply, smul_sub, sub_smul, one_smul]
  abel

variable [Ladder]

lemma tracks {R : LinearEq j.Idx} (t : Tracks W (model j) R) :
    Tracks W (blend j r) R := by
  apply t.perturb
  intro x y _
  have low := h.addend_band.low.lower (n' := 100) (by price only)
  refine ⟨low.uc x trivial, contDiffAt_const, ?_⟩
  intro w hw
  rw [pds_zero]
  exact (Tiny.of_bd ((low.jet w (by exact_mod_cast hw)).all_val x) (by price only)).cv

lemma good : Ev (∀ p ∈ W, (blend j r p).p.Good) := by
  obtain ⟨R, _, gd, tr, _⟩ := (h.stable _ le_rfl).ref
  refine (h.tracks tr).good_of_symm ?_ gd ?_
  · evt [h.regular_model] with m
    exact m.domain.sub
  · evt [h.formula, h.inp.temporal] with eq temp
    intro p hp i k
    obtain ⟨t, u⟩ := temp p hp
    have sym (g : TenF) (ok : Temporal (tensor g p)) :
        (wave j g p).p.c i k = (wave j g p).p.c k i := by
      rw [principal]
      exact ok.wpOf_good.1 i k
    rw [eq p hp]
    exact congrArg₂ (fun a b => (1 - mask r p)*a + mask r p*b) (sym _ t) (sym _ u)

end Premise

/-! ### Guarding notched domains via affinity of normalized inverse metrics -/

omit [Epoch] in
private lemma ell_affine (p q : WP) (t : ℝ) :
    WP.ell ((1-t) • p + t • q) = (1-t) • p.ell + t • q.ell := by
  rw [← funext WP.ellL_eq]
  dsimp only
  rw [map_add, map_smul, map_smul, smul_add, smul_add, add_add_add_comm _ ((1-t) • _),
    ← add_smul, sub_add_cancel, one_smul]

omit [Epoch] in
private lemma cone {m n : Mat 4} {p : WP} {t : ℝ} (J : Mat 4)
    (g : Temporal m) (h : Temporal n) (ok : p.Good) (ht : t ∈ Icc 0 1)
    (e : p = (1-t) • wpOf m + t • wpOf n) :
    ∃ a ≥ (0 : ℝ), ∃ b ≥ (0 : ℝ),
    (p.metric.pull J).inv = a • (m.pull J).inv + b • (n.pull J).inv := by
  refine ⟨-((1-t) * (m.inv 0 0)⁻¹), ?_, -(t * (n.inv 0 0)⁻¹), ?_, ?_⟩
  · exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2)
      (inv_nonpos.mpr g.inv_zero_neg.le))
  · exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos ht.1
      (inv_nonpos.mpr h.inv_zero_neg.le))
  · simp only [Mat.inv_pull]
    rw [ok.metric_inv, e, ell_affine, g.ell_wpOf, h.ell_wpOf,
      smul_smul, smul_smul, neg_add, ← neg_smul, ← neg_smul,
      Mat.add_pull, Mat.smul_pull, Mat.smul_pull]

section

variable [Cur]

namespace Scene

variable {C : ℝ} (g : Scene C)
include g

lemma domain (hd : Domain W) (τ : ℝ) : Domain (notch τ) := by
  have ds : D.DrumSet (dent τ) := .morph _ Drum.dip_notch τ
  refine ⟨?_, (g.notch_sub τ).trans hd.sub, ?_⟩
  · have cont : Continuous Ep.chartInv :=
      continuous_iff_continuousAt.mpr fun p =>
        (Source.unchart_reg (x := p) (g.near.reg _ trivial) (g.fit.valid _)).continuousAt
    rw [show notch τ = Ep.chartInv ⁻¹' dent τ from Set.ext (g.mem _)]
    exact (g.sound.closed ds).preimage cont
  · exact ⟨_, g.play50.sturdy.pos, (g.play50.inward _ g.near).hCones ds⟩

private lemma chartAt (x : X 4) : Ray.ChartAt 0 Ep.chart x where
  reg := Source.chart_reg (g.near.reg _ trivial) (g.fit.valid _)
  time := Filter.Eventually.of_forall (fun _ => rfl)
  det := (Source.chart_det (g.near.reg _ trivial) (g.fit.valid _)).ne'

private lemma transfer {S : Set (X 4)} {M : X 4 → Mat 4} {p : X 4}
    (hp : p ∈ frontier (Ep.chart '' S))
    (bar : ∀ x ∈ frontier S, x 0 = p 0 → Barrier S (pullMetric Ep.chart M x) x) :
    Barrier (Ep.chart '' S) (M p) p :=
  Aug.barrier_chart hp (g.near.reg _ trivial) (g.fit.valid _) bar

variable {M : X 4 → Mat 4}

lemma barrier (guards : D.Guards (pullMetric Ep.chart M) D.wedge) :
    ∀ p ∈ frontier W, Barrier W (M p) p := by
  rw [g.image]
  exact fun _ hp => g.transfer hp fun _ hx _ => guards.barrier_wedge g.sound hx

lemma barrier_notch (guards : D.Guards (pullMetric Ep.chart M) D.wedge)
    {τ : ℝ} {p : X 4} (small : dpth τ (p 0) ≤ D.tail) (hp : p ∈ frontier (notch τ)) :
    Barrier (notch τ) (M p) p := by
  refine g.transfer hp fun x hx e => ?_
  rw [← e] at small
  exact (guards.mono (g.dent_sub τ)).barrier_morph g.sound Drum.dip_notch small hx

end Scene

abbrev metric (j : Job) (r : ℝ) (p : X 4) := (blend j r p).p.metric

/-- Conditions for the deep wave, including its barriers. -/
structure Ready (j : Job) (r : ℝ) : Prop where
  regular : Regular W (blend j r)
  guards : D.Guards (pullMetric Ep.chart (metric j r)) D.wedge
  exact (p : X 4) : p ∈ W → mask r p = 1 → blend j r p = actual j p

end

namespace Premise

variable {A : ℝ} {s : Session j} {r : ℋ ℝ} (h : Premise A s r)
include h

lemma scene : ∃ C : ℝ, Ev (Scene C) := h.geo.geom

variable [Ladder]

lemma guards : Ev (D.Guards (pullMetric Ep.chart (metric j r)) D.wedge) := by
  obtain ⟨_, g⟩ := h.scene
  evt [g, h.formula, h.good, h.inp.guards, h.inp.temporal] with g eq gd guards temp
  obtain ⟨⟨δ, hδ, a⟩, ⟨ε, hε, b⟩⟩ := guards
  refine ⟨min δ ε, lt_min hδ hε, fun x hx => ?_⟩
  let p := Ep.chart x
  have hp : p ∈ W := by rw [g.image]; exact ⟨x, hx, rfl⟩
  have ha := (a x hx).weaken g.sound (min_le_left δ ε)
  have hb := (b x hx).weaken g.sound (min_le_right δ ε)
  have ht : mask r p ∈ Icc 0 1 :=
    ⟨fog_nonneg (Real.rpow_pos_of_pos K.pos _) _ _,
      fog_le_one (Real.rpow_pos_of_pos K.pos _) _ _⟩
  obtain ⟨u, hu, v, hv, e⟩ :=
    cone (jac Ep.chart x) (temp p hp).1 (temp p hp).2 (gd p hp) ht (by
      rw [eq p hp, ← principal (j := j), ← principal (j := j)]
      rfl)
  exact ha.blend hb ((g.chartAt x).temporal (gd p hp).temporal) hu hv e

lemma ready : Ev (Ready j r) := by
  obtain ⟨_, g⟩ := h.scene
  evt [g, h.regular_model, h.formula, h.good, h.smooth_blend, h.guards]
    with g reg eq gd sm guards
  refine ⟨⟨reg.domain, sm, gd, g.barrier guards⟩, guards, fun p hp hm => ?_⟩
  rw [eq p hp, hm, sub_self, zero_smul, one_smul, zero_add]

lemma blend_stable (k : ℕ) (hk : thinLevel j ≤ k) :
    Stable W (blend j r) k (s.γ + 1000 * Ep.κ) := by
  have ok := h.inp.thin j _ h.rate k hk
  obtain ⟨R, γ₀, gd, tr, c, upper⟩ := ok.ref
  exact ⟨h.ready.mono fun b => b.regular, ok.cones, ok.order,
    R, γ₀, gd, h.tracks tr, c, upper⟩

end Premise

/-! ### Applying uniqueness -/

omit [Epoch] in
private lemma quiet_supported {ι : Type} [Fintype ι] {S : Set (X 4)}
    {u v : HFMax.Field ι} {T : ℝ} (q : Quiet S u T) (dom : Domain S)
    {y : X 4} (hy : y ∈ past S T)
    (sub : tsupport v ⊆ tsupport u) (cont : ContinuousAt v y) :
    v y = 0 := by
  by_contra nz
  obtain ⟨z, hz, hi⟩ := mem_closure_iff_nhds.mp (dom.dense_past hy) _ (cont.eventually_ne nz)
  refine notMem_tsupport_iff_eventuallyEq.mpr ?_ (sub (subset_tsupport v hz))
  filter_upwards [mem_interior_iff_mem_nhds.mp hi] with x hx
  exact q x hx.1 hx.2

variable [Cur]

/-- Causal confinement via the moving notch. -/
lemma Ready.confine {r C : ℝ} (h : Ready j r) (g : Scene C) {τ T : ℝ} {u f : j.Field}
    (small : ∀ t ≤ T, dpth τ t ≤ D.tail) (q : Quiet (notch τ) f T)
    (sol : Solves W (blend j r) u f) (ret : Retarded W u) :
    Domain (notch τ) ∧ Quiet (notch τ) u T := by
  have dom := g.domain h.regular.domain τ
  have sub : past (notch τ) T ⊆ W := fun _ hx => g.notch_sub τ hx.1
  refine ⟨dom, quiet_upto dom ?_ ?_ ?_ (sol.restrict sub) ?_ q⟩
  · exact fun x hx => h.regular.smooth x (sub hx)
  · exact fun x hx => h.regular.good x (sub hx)
  · exact fun _ hx t => g.barrier_notch h.guards (small _ t) hx
  · obtain ⟨a, ret⟩ := ret
    exact ⟨a, ret.restrict (g.notch_sub τ)⟩

end DeepWave

/-!
## Erasing chips (EBad.3)

We pay a higher growth rate till the scheduled stop. Amplify
by a _constant_ chosen to make the source fit into that weight;
then solve, cut off and unscale. The wave equation with actual
operator holds at deep targets even during cutoff thanks to the
notch and the timing plan. The growth increment is affordable
because we only need the solution for a short time.
-/

def extra := 1000 * Ep.κ

lemma extra_pos : 0 < extra := mul_pos (by norm_num) Ep.κ_pos

variable {ι : Type}

def sealTime (T : ℝ) (u : HFMax.Field ι) := HFMax.cut (T - tick) (tick/2) u

def amplify (t : ℝ) (u : HFMax.Field ι) : HFMax.Field ι :=
  fun y => Real.exp (extra * t) • u y

def finish (T t : ℝ) (u : HFMax.Field ι) := amplify (-t) (sealTime T u)

lemma tsupport_amp (t : ℝ) (u : HFMax.Field ι) :
    tsupport (amplify t u) ⊆ tsupport u := tsupport_smul_subset_right _ _

section Finish

variable {u : HFMax.Field ι} {T t : ℝ} {y : X 4}

lemma seal_lt (h : y ∈ tsupport (sealTime T u)) :
    y 0 < T :=
  lt_of_not_ge fun le => notMem_tsupport_iff_eventuallyEq.mpr
    (cut_after (half_pos tick_pos) (by price only [le]) u) h

lemma finish_lt (h : y ∈ tsupport (finish T t u)) : y 0 < T :=
  seal_lt (tsupport_amp _ _ h)

lemma finish_sub : tsupport (finish T t u) ⊆ tsupport u :=
  (tsupport_amp ..).trans (tsupport_smul_subset_right ..)

variable [Fintype ι]

lemma cAt_amp (h : CAt ⊤ u y) : CAt ⊤ (amplify t u) y :=
  (CAt.const (Real.exp (extra * t))).smul h

lemma cAt_finish (h : CAt ⊤ u y) : CAt ⊤ (finish T t u) y :=
  cAt_amp ((veil_c _ (half_pos tick_pos) _).smul h)

/-- Before the last tick, undo the amplification. -/
lemma unscale {f : HFMax.Field ι} {A B : LinearEq ι}
    (h : CAt ⊤ u y) (e : single B u y = amplify t f y)
    (same : B y = A y) (early : y 0 ≤ T - tick) :
    single A (finish T t u) y = f y := by
  have cut : finish T t u =ᶠ[𝓝 y] Real.exp (extra * -t) • u := by
    filter_upwards [cut_before (half_pos tick_pos) early u] with z hz
    rw [finish, amplify, sealTime, hz]
    rfl
  rw [single_congr _ cut, single_smul _ _ (h.lower le_top),
    ← single_congr_left same, e,
    amplify, smul_smul, ← Real.exp_add, mul_neg, neg_add_cancel, Real.exp_zero, one_smul]

end Finish

/-! ### Outcome of solving ordinarily -/

section Ordinary

variable [Cur]

/-- A deep source chip for a single copy. -/
structure Bit (s : Session j) (r : ℝ) (p : X 4) (q : ℝ) (f : j.Field) : Prop where
  smooth : COn ⊤ f W
  pad : tsupport f ⊆ pad p q
  clock : tsupport f ⊆ s.clock 0.21
  zero : EqOn f 0 (Z r)

/-- Ordinary outcome, recorded both for the amplified retarded
solve `u` and the final solution (unscaled and cut off). -/
structure Outcome (s : Session j) (r : ℝ) (p : X 4) (ν T : ℝ) (f u : j.Field) : Prop where
  solves : Solves (past W T) (blend j r) u (amplify (p 0) f)
  ret : Retarded W u
  small (t : ℝ) : t ≤ T → HFMax.Small W u t (K.val ^ (-ν))
  smooth : COn ⊤ (finish T (p 0) u) univ
  clock : tsupport (finish T (p 0) u) ⊆ s.clock 0.24
  exact (y : X 4) : y ∈ W → ¬ mild y → j.op (finish T (p 0) u) y = f y

variable {s : Session j} {r q ν τ T : ℝ} {p : X 4} {f : j.Field}

lemma Bit.notch_zero (b : Bit s r p q f) (plan : Plan r p q ν τ T) :
    EqOn f 0 (notch τ) := by
  intro y ny
  by_contra nz
  have pad := b.pad (subset_tsupport f nz)
  exact nz (b.zero ((plan.inside y pad).2 ny))

lemma Bit.past_end (b : Bit s r p q f) (plan : Plan r p q ν τ T)
    {y : X 4} (late : T < y 0) : f y = 0 := by
  by_contra nz
  have le := (plan.inside _ (b.pad (subset_tsupport f nz))).1
  price only [plan.room, le, tick_pos, late]

/-- Carry out one deep plan. Apply confinement *before* the support-size
estimate and the test of the final equation at targets. -/
lemma ordinary_step {C : ℝ} (g : Scene C) (ready : Ready j r)
    (sm : COn ⊤ (actual j) W) (plan : Plan r p q ν τ T)
    (end_time : T ≤ s.hi 0.24) (b : Bit s r p q f) :
    ∃ u, Outcome s r p ν T f u := by
  have src : COn ⊤ (amplify (p 0) f) W := fun y hy => cAt_amp (b.smooth y hy)
  have quiet : Quiet W (amplify (p 0) f) (s.lo 0.21) :=
    HFMax.quiet_of_support src fun _ hy => (b.clock (tsupport_amp _ _ hy)).1
  let u := ret W (blend j r) (amplify (p 0) f)
  obtain ⟨smu, sol, delay⟩ := ready.regular.retarded src quiet
  have fin : COn ⊤ (finish T (p 0) u) univ := fun _ hy => cAt_finish (smu _ hy)
  have ret : Retarded W u := ⟨_, delay.restrict (subset_univ _)⟩
  have off : Quiet (notch τ) (amplify (p 0) f) T := by
    intro y ny _
    have zero : f y = 0 := b.notch_zero plan ny
    rw [amplify, zero, smul_zero]
  obtain ⟨dom, confined⟩ := ready.confine g plan.depth off sol ret

  refine ⟨u, sol.past, ret, ?_, fin, ?_, ?_⟩
  · intro t ht
    refine ⟨X.tail (Ep.poleAxis t), ?_⟩
    rintro y hy rfl far
    have ny : y ∈ notch τ := by
      by_contra h
      apply far.not_ge
      refine le_trans ?_ (plan.outside _ ⟨hy, h⟩ ht).1
      rw [dist_eq_norm, dist_eq_norm, ← X.tail_sub]
      exact X.norm_tail_le _
    exact ⟨confined y ny ht, confined.pds_zero dom (fun z _ => smu z trivial) ⟨ny, ht⟩ [0]⟩
  · exact fun _ hy =>
      ⟨(s.lo_mono (by norm_num)).trans (delay.support (finish_sub hy)),
        (finish_lt hy).le.trans end_time⟩
  · intro y hy bad
    change single (actual j) _ _ = _
    rcases le_or_gt (y 0) T with t | t
    · by_cases ny : y ∈ notch τ
      · refine Eq.trans ?_ (b.notch_zero plan ny).symm
        exact quiet_supported confined dom ⟨ny, t⟩ ((tsupport_single ..).trans finish_sub)
          ((sm y hy).single ((fin y trivial).lower le_top)).continuousAt
      · obtain ⟨_, mask1, late⟩ := plan.outside _ ⟨hy, ny⟩ t
        exact unscale (smu y trivial) (sol.eqn hy) (ready.exact y hy mask1)
          (le_of_not_ge (fun l => bad (late l)))
    · rw [b.past_end plan t]
      by_contra nz
      exact t.not_ge (finish_lt (tsupport_single _ _ (subset_tsupport _ nz))).le

end Ordinary

/-! ### Paying for extra growth -/

/-- View with extra growth, used on the short duration of a deep solve. -/
def short (T γ : ℋ ℝ) := view K (past W T) (γ + extra)

section Weight

variable [Fintype ι] {u : ℋ (HFMax.Field ι)} {T γ t : ℋ ℝ} {n : ℕ} {x b : ℝ}

lemma band_amp (hu : (wed 50 γ).Band n x b u)
    (span : Ev (∀ y ∈ tsupport u, |y 0 - t| ≤ tick)) :
    (short T γ).Band n x b (amplify t u) := by
  rw [← add_zero b]
  unfold amplify
  apply hu.scale_supported
  intro y hy supp
  refine ⟨?_, ?_⟩
  · change Ev (y ∈ past W T) at hy
    change Ev (y ∈ W)
    evt [hy]
    exact hy.1
  · have e : Ev (Real.exp (extra * t) * Real.exp (γ * y 0) ≤
        Real.exp (extra*tick) * Real.exp ((γ + extra) * y 0)) := by
      evt [span, supp]
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      have d : t - y 0 ≤ tick :=
        le_trans (le_abs_self _) ((abs_sub_comm ..).le.trans (span y supp))
      price only [mul_le_mul_of_nonneg_left d extra_pos.le]
    change K.g.Dom (Real.exp (extra * t) * Real.exp (γ * y 0))
      (Real.exp ((γ + extra) * y 0) * K.val ^ (0:ℝ))
    dominance only [e]

lemma band_finish (hu : (short T γ).Band n x b u)
    (span : Ev (T ≤ t + (3 * Ep.p / Ep.κ) * Real.log K.val)) :
    (wed 50 γ).Band n x (b + 3000*Ep.p) (finish T t u) := by
  have cut : (short T γ).Band n x b (sealTime T u) :=
    cut_band (half_pos tick_pos) hu _
  unfold finish amplify
  apply cut.scale_supported
  intro y hy supp
  refine ⟨?_, ?_⟩
  · change Ev (y ∈ W) at hy
    change Ev (y ∈ past W T)
    evt [hy, supp]
    exact ⟨hy, (seal_lt supp).le⟩
  · have e : Ev (Real.exp (extra * -t) * Real.exp ((γ + extra) * y 0) ≤
        Real.exp (γ * y 0) * K.val ^ (3000*Ep.p)) := by
      evt [supp, span]
      rw [Real.rpow_def_of_pos K.pos, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      have lo := sub_le_iff_le_add'.mpr ((seal_lt supp).le.trans span)
      have time := mul_le_mul_of_nonneg_left lo extra_pos.le
      unfold extra at time ⊢
      rw [← mul_assoc, mul_assoc (1000:ℝ) Ep.κ (3 * Ep.p / Ep.κ),
        mul_div_cancel₀ _ Ep.κ_pos.ne'] at time
      price only [time]
    change K.g.Dom (Real.exp (extra * -t) * Real.exp ((γ + extra) * y 0))
      (Real.exp (γ * y 0) * K.val ^ (3000*Ep.p))
    dominance only [e]

end Weight

/-! ### Thin estimate and deep answers -/

variable [Ladder]

namespace Premise

variable {A : ℝ} {s : Session j} {r : ℋ ℝ} (h : Premise A s r)
include h

variable {p : ℋ (X 4)} {T : ℋ ℝ} {x b ν : ℝ} {f u : ℋ j.Field}

omit h [Ladder] in
private lemma down (hx : 0 ≤ x) (hu : (wed 50 s.γ).Band j.order x b f) :
    (wed 50 s.γ).Band (thinLevel j - 1) x (b + 500*x) f := by
  apply (hu.trade _).grow
  rw [max_eq_left hx]
  apply add_le_add (le_refl _)
  apply mul_le_mul_of_nonneg_right _ hx
  exact_mod_cast (show thinLevel j - 1 - j.order ≤ 500 by unfold thinLevel; omega)

omit h [Ladder] in
private lemma up (hx : 0 ≤ x)
    (hu : (short T s.γ).Band (thinLevel j - 2) x (b + 500*x) u) :
    (short T s.γ).Band j.order x (b + 1100*x) u := by
  apply (hu.trade _).grow
  rw [max_eq_left hx, add_assoc, ← add_mul]
  apply add_le_add (le_refl _)
  apply mul_le_mul_of_nonneg_right _ hx
  exact_mod_cast (show 500 + (j.order - (thinLevel j - 2)) ≤ 1100 by unfold thinLevel; omega)

lemma short_band (hx : Ep.eps0 ≤ x) (pos : 0 < ν)
    (out : Ev (Outcome s r p ν T f u))
    (hf : (short T s.γ).Band (thinLevel j - 1) x b (amplify (p 0) f)) :
    (short T s.γ).Band (thinLevel j - 2) x b u := by
  have band := h.blend_band.mono ((Nat.sub_le _ 1).trans (blended_order j))
    (show cap ≤ x by price only [hx]) le_rfl
  have sub := h.ready.mono fun b => b.regular.domain.sub
  have thin := Thin.of_low sub (Ev.all (Real.rpow_pos_of_pos K.pos _))
    (K.pow_mag (-ν)).bd band.low (by price only [pos])
  exact thin.band h.blend_stable (out.mono fun b => b.solves)
    (out.mono fun b => b.ret) (out.mono fun b => b.small)
    ((band.lower (by omega)).restrict (View.of_sub (Ev.all (fun h => h.1)))) hf

/-- Apply `ordinary_step` and estimate via thin propagation.
The temporary order change costs at most 1100 derivatives
(`down` then `up`). -/
lemma solve {q : ℝ} {τ : ℋ ℝ}
    (plan : Ev (Plan r p q ν τ T))
    (hx : Ep.eps0 ≤ x) (pos : 0 < ν)
    (clock : Ev (p ∈ s.clock 0.21)) (bit : Ev (Bit s r p q f))
    (band : (wed 50 s.γ).Band j.order x b f) :
    ∃ u : ℋ j.Field, Answer s x (b + piece x) f u := by
  have span : Ev (T ≤ p 0 + (3 * Ep.p / Ep.κ) * Real.log K.val) := by
    evt [plan]
    exact plan.short
  have solved : Ev (∃ u, Outcome s r p ν T f u) := by
    obtain ⟨_, g⟩ := h.scene
    evt [g, h.ready, h.inp.smooth j, plan, bit, span, clock,
      s.hi_log 0.21 0.24 (3 * Ep.p / Ep.κ)] with g ready sm plan bit span clock buffer
    refine ordinary_step g ready sm plan ?_ bit
    apply span.trans
    refine le_trans ?_ buffer
    exact add_le_add_left (clock.2.trans (le_add_of_nonneg_right zero_le_one)) _
  obtain ⟨u, out⟩ := Ev.exists_iff.mp solved
  have supp : Ev (∀ y ∈ tsupport f, |y 0 - p 0| ≤ tick) := by
    evt [bit, plan]
    exact fun y hy => (plan.inside y (bit.pad hy)).1
  have nn : 0 ≤ x := by price only [hx]
  have hu := h.short_band hx pos out (band_amp (down nn band) supp)
  refine ⟨_, (band_finish (up nn hu) span).grow ?_, ?_, ?_, fun y hy => ?_⟩
  · price only [hx]
  · evt [out]; exact out.smooth
  · evt [out]; exact out.clock
  · evt [out, hy.1.1, hy.2] with out yw no
    exact out.exact y yw no

lemma works {q : ℝ} {v : ℋ j.Pair}
    (hx : Ep.eps0 ≤ x) (load : s.Load 50 x b 0.21 v) (chippable : Chippable s r x b v)
    (ch : Choice r p q) (clock : Ev (p ∈ s.clock 0.21)) :
    (s.task 50 x 0.24 deep).Works (b + piece x) v p q := by
  intro m sm band supp
  obtain ⟨_, pos, _, _, plan⟩ := ch.plan
  have chip : Chip r m q :=
    ⟨ch.range.1, ch.range.2.trans (by price only), band,
     fun y hy => ch.near y ((supp.and hy).mono fun k => k.1 k.2)⟩
  apply diagonal h.plain
  intro a
  refine h.solve plan hx pos clock ?_ ((chippable.chip chip).row a)
  evt [load.smooth, load.supp, chippable.zero, sm, supp] with vsm vs vz sm supp
  constructor
  · exact fun y hy => CAt.row ((sm y trivial).smul (vsm y hy)) a
  · exact (tsupport_row ..).trans ((tsupport_smul_subset_left ..).trans supp)
  · exact fun _ hy => (vs (tsupport_smul_subset_right _ _ (tsupport_row _ _ hy))).1
  · intro y hy
    have zero : v y = 0 := vz hy
    funext i
    dsimp only [row]
    rw [zero, smul_zero]; rfl

end Premise

/-- Template feedback followed by deep erasure (EBad.2–3). -/
theorem first (geo : Ep.Wedges) (speed : Ep.rates.κ = Ep.κ)
    {A : ℝ} (d : DeepInputs Ep.chart A)
    {s : Session j} (rate : j.Rate s.γ A) (valid : s.Valid) :
    First s := by
  intro plain x b hx f src
  obtain ⟨r, pos, lo, err⟩ := d.agree
  have h : Premise A s r := ⟨geo, d, rate, plain, (err j).symm⟩
  obtain ⟨v, hv, chippable⟩ := h.feed src hx
  rw [two_mul, ← add_assoc]
  refine hv.update valid wedge_refl wedge_refl (by norm_num) hx le_rfl (by price only) ?_

  obtain ⟨qs, range, ok⟩ := choices geo speed (r := r) ⟨pos, lo⟩
  have load := hv.load
  refine Session.patch h.geo fitsDeep hx load.supp (by norm_num) qs range ?_
  intro p hp nz
  have no : Ev (p ∉ Z r) := by
    evt [nz, chippable.zero] with nz zero
    exact fun hz => nz (zero hz)
  have clock : Ev (p ∈ s.clock 0.21) := by
    evt [nz, load.supp] with nz supp
    exact (supp (subset_tsupport v nz)).1
  obtain ⟨q, hq, ch⟩ := ok p hp no
  exact ⟨q, hq, h.works hx load chippable ch clock⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Bad.Depth
