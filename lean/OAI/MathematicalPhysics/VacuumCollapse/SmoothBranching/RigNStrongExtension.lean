module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Strong.Loop.Barrier
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Recur.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Extending cycle equations globally

The equations have a longitudinal update from tick to tick,
and a transverse stationarity condition involving
the two legs incident to a corner. We make this into a global recurrence
`Ops`, to which we'll apply the abstract sequence-space theorem.

Write the variables centered at the tuned solution. We first put a large
smooth clip on all variables used to evaluate a leg. The longitudinal
update retains the identity plus a small increment, even on large inputs.

The transverse equation is rearranged into a fixed point form using
the mixing matrix. Here we use a much smaller clip (except for leg
evaluations), in order to keep the Lipschitz cost low. We need this
through a family, so we arrange a common choice of clipping functions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped RealArith

section
namespace Rig.Strong.Loop

open Code Hb Recur Set Filter Ultra
open scoped Matrix Topology ContDiff FastInstances FastInstances.Normed

/-! ## Clips -/

structure Clip where
  r : ℝ
  pos : 0 < r
  f : ℝ → ℝ
  cd : ContDiff ℝ 4 f
  eq {x} : |x| ≤ r → f x = x
  lo {x} : x ≤ -(2*r) → f x = f (-(2*r))
  hi {x} : 2*r ≤ x → f x = f (2*r)
  lip (x y) : |f x - f y| ≤ |x-y|

open Real in
theorem clip_exists {r : ℝ} (hr : 0 < r) : ∃ c : Clip, c.r = r := by
  let d (x : ℝ) := smoothTransition (2 - x/r) * smoothTransition (2 + x/r)
  have cd : ContDiff ℝ 3 d := by unfold d; fun_prop
  have hb (x : ℝ) : |d x| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _))]
    exact (mul_le_of_le_one_left (smoothTransition.nonneg _) (smoothTransition.le_one _)).trans
      (smoothTransition.le_one _)
  let f (x : ℝ) := ∫ y in (0:ℝ)..x, d y
  have hd (x) : HasDerivAt f (d x) x :=
    intervalIntegral.integral_hasDerivAt_right (cd.continuous.intervalIntegrable _ _)
      (cd.continuous.stronglyMeasurableAtFilter _ _) cd.continuous.continuousAt
  have hm {s : Set ℝ} {x y} (hs : Convex ℝ s) (hx : x ∈ s) (hy : y ∈ s) :
      ∃ z ∈ s, f x - f y = (x-y)*d z := by
    obtain ⟨z,hz,he⟩ := domain_mvt (fun t _ => (hd t).hasFDerivAt.hasFDerivWithinAt) hs hy hx
    exact ⟨z, hs.segment_subset hy hx hz, he⟩
  refine ⟨⟨r, hr, f, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
  · apply (contDiff_succ_iff_deriv (n := 3)).mpr
    exact ⟨fun x => (hd x).differentiableAt, by simp, (funext fun x => (hd x).deriv).symm ▸ cd⟩
  · intro x hx
    obtain ⟨z,hz,he⟩ := hm (convex_Icc (-r) r) (abs_le.mp hx)
      (show 0 ∈ Icc (-r) r from ⟨by linarith, hr.le⟩)
    have hl : -1 ≤ z/r := (le_div_iff₀ hr).mpr (by rarith [hz.1])
    have hu : z/r ≤ 1 := (div_le_iff₀ hr).mpr (by rarith [hz.2])
    change f x - f 0 = (x-0) * (smoothTransition _ * smoothTransition _) at he
    rwa [show f 0 = 0 from by simp [f], sub_zero, sub_zero,
      smoothTransition.one_of_one_le (by rarith [hu]),
      smoothTransition.one_of_one_le (by rarith [hl]), mul_one, mul_one] at he
  · intro x hx
    obtain ⟨z,hz,he⟩ := hm (convex_Iic _) hx self_mem_Iic
    have hl : z/r ≤ -2 := (div_le_iff₀ hr).mpr (by rarith [mem_Iic.mp hz])
    have hv : d z = 0 := mul_eq_zero_of_right _ (smoothTransition.zero_of_nonpos (by rarith [hl]))
    exact sub_eq_zero.mp (by rw [he,hv,mul_zero])
  · intro x hx
    obtain ⟨z,hz,he⟩ := hm (convex_Ici _) hx self_mem_Ici
    have hl : 2 ≤ z/r := (le_div_iff₀ hr).mpr hz
    have hv : d z = 0 := mul_eq_zero_of_left (smoothTransition.zero_of_nonpos (by rarith [hl])) _
    exact sub_eq_zero.mp (by rw [he,hv,mul_zero])
  · intro x y
    obtain ⟨z,_,he⟩ := hm convex_univ (mem_univ x) (mem_univ y)
    rw [he, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hb z)

end Rig.Strong.Loop
end

/-! ## Jet conveniences -/

section
namespace Ultra.JetAt

open scoped FastInstances FastInstances.Normed

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {k : ℕ} {A B : Hy ℝ} {f : Hy (E → F)} {x : Hy E}

/-- Standard finite-order jet estimate. -/
abbrev FiniteJet (k : ℕ) (A : Hy ℝ) (f : Hy (E → F)) (x : Hy E) :=
  JetAt Budget.base k A f x

theorem size_base (h : FiniteJet k A f x) : ‖f x‖ ≲ A := Budget.bound_base.mp h.val

theorem norm_base (h : FiniteJet k A f x) : jnorm k f x ≲ A := Budget.bound_base.mp h.bound

theorem weaken_base (h : FiniteJet k A f x) (hb : A ≲ B) : FiniteJet k B f x :=
  h.mono (Budget.bound_base.mpr hb)

theorem const_base {c : Hy F} (hc : ‖c‖ ≲ A) : FiniteJet k A (fun _ => c) x :=
  const (Budget.bound_base.mpr hc)

theorem id_base (hx : ‖x‖ ≲ 1) : FiniteJet k 1 (fun y => y) x :=
  JetAt.id (Budget.bound_base.mpr hx)

theorem then_base {g : Hy (F → G)}
    (h : FiniteJet k 1 f x) (hg : FiniteJet k A g (f x)) :
    FiniteJet k A (fun y => g (f y)) x :=
  h.comp_left hg (.const _)

theorem pre_base {g : Hy (F → G)}
    (L : E →L[ℝ] F) (hg : FiniteJet k A g (L x)) :
    FiniteJet k A (fun y => g (L y)) x := by
  apply hg.comp_centered (f := fun y => L y) _ (.const _)
  apply (of_hasFDerivAt (k := k) (g := fun _ => L)
    (const (.const _)) _ _).of_le (.of_forall (Nat.le_succ _))
  · simp only [sub_self, norm_zero]; exact .zero
  · exact .of_forall (Filter.Eventually.of_forall fun _ => L.hasFDerivAt.sub_const _)

end Ultra.JetAt
end

namespace Rig.Strong.Loop
open scoped Ultra.Grow

open Code Hb Recur Set Filter Ultra Ultra.JetAt
open scoped Matrix Topology ContDiff FastInstances FastInstances.Normed

namespace Clip
variable (c : Clip)

theorem zero : c.f 0 = 0 := c.eq (by rw [abs_zero]; exact c.pos.le)

theorem bound (x) : |c.f x| ≤ 2*c.r := by
  have sm (y) : |c.f y| ≤ |y| := by simpa only [c.zero, sub_zero] using c.lip y 0
  have hp : 0 ≤ 2*c.r := by have := c.pos; positivity
  rcases le_total x (-(2*c.r)) with h|h
  · rw [c.lo h]
    exact (sm _).trans (by rw [abs_neg,abs_of_nonneg hp])
  rcases le_total (2*c.r) x with h|h'
  · rw [c.hi h]
    exact (sm _).trans (by rw [abs_of_nonneg hp])
  exact (sm _).trans (abs_le.mpr ⟨h,h'⟩)

theorem jet (x : Hy ℝ) : FiniteJet 4 1 c.f x := by
  by_cases hl : Ev (x < -(2*c.r))
  · apply (const (c := c.f (-(2*c.r))) (.const _)).congr
    exact hl.mono fun hx => (eventually_lt_nhds hx).mono fun _ hy => c.lo hy.le
  by_cases hu : Ev (2*c.r < x)
  · apply (const (c := c.f (2*c.r)) (.const _)).congr
    exact hu.mono fun hx => (eventually_gt_nhds hx).mono fun _ hy => c.hi hy.le
  exact of_compact isCompact_Icc (fun _ _ => c.cd.contDiffAt)
    (((ev_not.mpr hl).mono fun h => le_of_not_gt h).and
      ((ev_not.mpr hu).mono fun h => le_of_not_gt h))

def plane (x : V 2) : V 2 := fun i => c.f (x i)
def cut (z : Q) : Q := (c.f z.1, c.plane z.2)
def edge (z : Edge) : Edge := (c.cut z.1, c.plane z.2)

theorem plane_eq {x} (hx : ‖x‖ ≤ c.r) : c.plane x = x :=
  funext fun _ => c.eq ((norm_le_pi_norm x _).trans hx)
theorem cut_eq {x} (hx : ‖x‖ ≤ c.r) : c.cut x = x :=
  Prod.ext (c.eq ((norm_fst_le x).trans hx)) (c.plane_eq ((norm_snd_le x).trans hx))
theorem edge_eq {x} (hx : ‖x‖ ≤ c.r) : c.edge x = x :=
  Prod.ext (c.cut_eq ((norm_fst_le x).trans hx)) (c.plane_eq ((norm_snd_le x).trans hx))

theorem cut_bound (x) : ‖c.cut x‖ ≤ 2*c.r :=
  max_le (c.bound _) ((pi_norm_le_iff_of_nonneg (by rarith [c.pos])).mpr fun _ => c.bound _)

theorem plane_lip (x y) : ‖c.plane x - c.plane y‖ ≤ ‖x-y‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun _ =>
    (c.lip _ _).trans (norm_le_pi_norm (x-y) _)

theorem plane_jet (x : Hy (V 2)) : FiniteJet 4 1 c.plane x :=
  JetAt.pi fun i => pre_base (.proj (φ := fun _ => ℝ) i) (c.jet _)

theorem cut_jet (x : Hy Q) : FiniteJet 4 1 c.cut x :=
  (pre_base (.fst ℝ ℝ (V 2)) (c.jet _)).prodMk (pre_base (.snd ℝ ℝ (V 2)) (c.plane_jet _))

theorem edge_jet (x : Hy Edge) : FiniteJet 4 1 c.edge x :=
  (pre_base (.fst ℝ Q (V 2)) (c.cut_jet _)).prodMk (pre_base (.snd ℝ Q (V 2)) (c.plane_jet _))

theorem edge_cd : ContDiff ℝ 4 c.edge :=
  contDiff_iff_contDiffAt.mpr fun x => ev_const.mp (c.edge_jet x).cd

end Clip

/-- Two clips: broad (leg evaluations) and narrow (corner update). -/
structure Clips where
  big : Clip
  small : Clip

variable (W : Loop)

def incoming (i : ℤ) (z : Q) := W.n i + z

/-- Leg on edge (z,x'). -/
def castEdge (i : ℤ) (e : Edge) : Ends :=
  (step (W.T (W.t i)) (W.incoming i e.1), (W.n (i+1)).2 + e.2)

def longitudinal (i : ℤ) (e : Edge) :=
  W.e i (W.castEdge i e) - (W.n (i+1)).1 - e.1.1

/-- The principal part of the transverse update. -/
def slack (i : ℤ) (z : Q) :=
  z.2 - W.k.mix (dx (W.g i) (W.incoming i z))

variable (b : Clips)

/-- Clip-regularized leg. -/
def castLeg (i : ℤ) (e : Edge) := W.castEdge i (b.big.edge e)

/-- Angle adjustment. -/
def adjust (i : ℤ) (s : Q × Edge) : V 2 :=
  let p := W.incoming i (b.small.cut s.2.1)
  let η := (W.rcv (i-1) (W.castLeg b (i-1) (s.1, s.2.1.2))).2
  let θ := (W.snd i (W.castLeg b i s.2)).2
  W.k.mix (W.ε⁻¹ • (dw (W.T (W.t i)) p • η - θ))

def ops : Ops where
  F i e := W.longitudinal i (b.big.edge e)
  G i s := W.slack i (b.small.cut s.2.1) - W.adjust b i s

/-! ## Decoding -/

theorem cast_zero (i : ℤ) : W.castEdge i 0 = W.c i := by
  rw [castEdge, incoming, Prod.fst_zero, Prod.snd_zero, add_zero, add_zero]
  rfl

theorem cast_eq (i : ℤ) {e} (he : ‖e‖ ≤ b.big.r) :
    W.castLeg b i e = W.castEdge i e := by rw [castLeg, b.big.edge_eq he]

theorem arrival {i : ℤ} {z z' : Q} (he : ‖(z, z'.2)‖ ≤ b.big.r)
    (hs : z'.1 = z.1 + (W.ops b).F i (z,z'.2)) :
    W.p i (W.castEdge i (z,z'.2)) = W.incoming (i+1) z' := by
  refine Prod.ext ?_ rfl
  change _ = _ + W.longitudinal i (b.big.edge _) at hs
  rw [b.big.edge_eq he, longitudinal] at hs
  change W.e i (W.castEdge i _) = (W.n _).1 + z'.1
  rarith [hs]

namespace Tuned
variable {W} (h : W.Tuned)
include h

private theorem station (i : ℤ) {s} (hs : ‖s.2.1‖ ≤ b.small.r) :
    s.2.1.2 = (W.ops b).G i s ↔
      mismatch (W.T (W.t i)) (W.incoming i s.2.1)
        (W.rcv (i-1) (W.castLeg b (i-1) (s.1, s.2.1.2))).2
        (W.snd i (W.castLeg b i s.2)).2 = 0 := by
  have hd := (h.T (h.post i) (W.incoming i s.2.1)).differentiableAt (by decide)
  change _ = W.slack i (b.small.cut _) - W.adjust b i s ↔ _
  unfold slack adjust
  rw [b.small.cut_eq hs, sub_sub, ← map_add, g, Strings.G,
    ← mismatch_delay hd h.ε_pos.ne']
  rw [eq_comm, sub_eq_self, ← map_zero W.k.mix, h.seed.mix.eq_iff]
  rw [smul_eq_zero_iff_right (inv_ne_zero h.ε_pos.ne'), map_zero]

theorem sol_zero : (W.ops b).Sol univ 0 where
  step {i} _ _ := by
    have he : ‖(0 : Edge)‖ ≤ b.big.r := by rw [norm_zero]; exact b.big.pos.le
    change 0 = 0 + W.longitudinal i (b.big.edge 0)
    rw [b.big.edge_eq he, longitudinal, W.cast_zero, show W.e i (W.c i) - (W.n (i+1)).1 = 0 from h.offset i]
    simp
  side {i} _ _ _ := by
    change (0 : Q × Edge).2.1.2 = (W.ops b).G i 0
    rw [h.station b i (by simpa using b.small.pos.le)]
    have hz j : W.castLeg b j 0 = W.c j :=
      (W.cast_eq b j (by simpa using b.big.pos.le)).trans (W.cast_zero j)
    change mismatch _ (W.incoming i 0)
      (W.rcv _ (W.castLeg b _ 0)).2 (W.snd _ (W.castLeg b _ 0)).2 = 0
    rw [hz,hz,incoming,add_zero]
    have hm := (W.join (h.paired (i-1))).match_angle
    rwa [h.arrival, sub_add_cancel] at hm

theorem match_edge {i : ℤ} {z z' x}
    (he : ‖(z, z'.2)‖ ≤ b.big.r) (he' : ‖(z',x)‖ ≤ b.big.r)
    (hz : ‖z'‖ ≤ b.small.r)
    (hs : z'.1 = z.1 + (W.ops b).F i (z,z'.2))
    (hg : z'.2 = (W.ops b).G (i+1) (z,z',x)) :
    W.Match i (W.castEdge i (z,z'.2)) (W.castEdge (i+1) (z',x)) := by
  have ha := W.arrival b he hs
  unfold p rcv at ha
  apply (W.pair_iff ..).mpr
  refine ⟨by rw [ha]; rfl, ?_⟩
  rw [ha]
  have := (h.station b (i+1) (s := (z,z',x)) hz).mp hg
  rw [W.cast_eq b _ he, W.cast_eq b _ he', add_sub_cancel_right] at this
  exact this

theorem n_periodic : Function.Periodic W.n W.s.N := by
  intro i
  conv_lhs => rw [← one_mul W.s.N]
  exact h.note_shift 1 (W.t i)

theorem e_periodic : Function.Periodic W.e W.s.N := by
  intro i
  conv_lhs => rw [← one_mul W.s.N]
  exact h.echo_E (h.leg i) 1

theorem T_periodic (i : ℤ) : W.T (W.t (i+W.s.N)) = W.T (W.t i) := by
  conv_lhs => rw [← one_mul W.s.N]
  exact h.echo_T (h.post i) 1

theorem cast_periodic : Function.Periodic W.castEdge W.s.N := by
  intro i; funext x
  unfold castEdge incoming
  rw [h.n_periodic i, h.T_periodic, add_right_comm i, h.n_periodic (i+1)]

theorem shift : (W.ops b).Shift (W.ops b) W.s.N where
  F i := by
    funext z
    simp only [ops, longitudinal]
    rw [h.cast_periodic i, h.e_periodic i,
      add_right_comm i, h.n_periodic (i+1)]
  G i := by
    funext z
    simp only [ops, adjust, slack, g, Strings.G, incoming, rcv, snd, castLeg]
    rw [show i+W.s.N-1 = i-1+W.s.N from by omega,
      h.cast_periodic (i-1), h.cast_periodic i, h.e_periodic (i-1), h.e_periodic i,
      h.T_periodic, h.n_periodic i]

end Tuned

/-! ## Extension estimates -/

namespace Feels
variable {W : Hy Loop} (h : Feels W)
include h

theorem g_jet (i : Hy ℤ) {p : Hy Q} (hp : ‖p‖ ≲ 1) :
    FiniteJet 5 1 (W.g i) p :=
  ⟨h.tuned.mono (fun t => (t.cd_g _ _).of_le (by decide)),
    Budget.bound_base.mpr ((h.corner i).jets p hp)⟩

theorem incoming_jet (i : Hy ℤ) {p : Hy Q} (hp : ‖p‖ ≲ 1) :
    FiniteJet 4 1 (W.incoming i) p :=
  (const_base (h.note i)).add (id_base hp)

theorem T_jet (i : Hy ℤ) {p : Hy Q} (hp : ‖p‖ ≲ 1) :
    FiniteJet 5 1 (W.T (W.t i)) p := by
  have ha := ((h.g_jet i hp).const_smul (Budget.bound_base.mpr h.small.bound))
  simp only [one_mul] at ha
  apply ((id_base hp).fst.add ha).congr
  exact h.tuned.mono fun t => Eventually.of_forall fun _ => delay_eq _ t.ε_pos.ne' _

theorem step_jet (i : Hy ℤ) {p : Hy Q} (hp : ‖p‖ ≲ 1) :
    FiniteJet 4 1 (step (W.T (W.t i))) p :=
  ((h.T_jet i hp).prodMk (id_base hp).snd).of_le (.of_forall (by intro; decide))

theorem cast_jet (i : Hy ℤ) {z : Hy Edge} (hz : ‖z‖ ≲ 1) :
    FiniteJet 4 1 (W.castEdge i) z := by
  have h₀ := id_base (k := 4) hz
  have h₁ := h₀.fst.then_base (h.incoming_jet i h₀.fst.size_base)
  exact (h₁.then_base (h.step_jet i h₁.size_base)).prodMk
    ((const_base (h.note (i+1))).snd.add h₀.snd)

theorem cast_leg_jet (i : Hy ℤ) (z : Hy Edge) :
    FiniteJet 4 1 (W.castLeg b i) z :=
  (b.big.edge_jet z).then_base (h.cast_jet i (b.big.edge_jet z).size_base)

theorem error_jet (i : Hy ℤ) {q : Hy Ends} (hq : ‖q‖ ≲ 1) :
    FiniteJet 4 W.ε (W.error i) q := by
  apply of_bound (B := W.ε^100)
  · ugrow [h.small]
  filter_upwards [h.tuned, h.within hq] with _ t hn
  exact ⟨(t.cd_error i hn).of_le (by decide),
    (jnorm_mono (by decide : 4 ≤ 6)).trans (t.leg_est i hn).jet⟩

theorem longitudinal_jet (i : Hy ℤ) {z : Hy Edge} (hz : ‖z‖ ≲ 1) :
    FiniteJet 4 W.ε (W.longitudinal i) z := by
  -- e(cast) − first coordinate − arrival baseline
  let f : Hy (Edge → ℝ) := fun x => W.error i (W.castEdge i x) +
    (W.a i - 1) * (W.castEdge i x).1.1 + W.ε * W.g i (W.incoming i x.1)
  have hf (y : Hy Edge) (hy : ‖y‖ ≲ 1) : FiniteJet 4 W.ε f y := by
    have hi := (id_base hy).fst.then_base
      (h.incoming_jet i (by vgrow [hy]))
    have hg := hi.then_base ((h.g_jet i hi.size_base).of_le (.of_forall (by intro; decide)))
    have hc := h.cast_jet i hy
    have ha := hc.fst.fst.const_smul (Budget.bound_base.mpr (h.gain_bound i))
    have hb := hg.const_smul (c := W.ε) Budget.Bound.rfl
    simp only [mul_one] at ha hb
    exact (((hc.then_base (h.error_jet i hc.size_base)).add ha).add hb)
  apply ((hf z hz).sub (const_base (hf 0 (by vgrow [])).size_base)).congr
  filter_upwards [h.tuned] with _ t
  apply Eventually.of_forall
  intro x
  have he (y : Edge) : W.longitudinal i y =
      f y + (W.n i).1 + W.e i 0 - (W.n (i+1)).1 := by
    have hc : (W.castEdge i y).1.1 =
        (W.n i).1 + y.1.1 + W.ε * W.g i (W.incoming i y.1) :=
      delay_eq (W.T (W.t i)) t.ε_pos.ne' _
    dsimp only [longitudinal, f, error]
    rarith [hc]
  have hz' : W.longitudinal i 0 = 0 := by
    rw [longitudinal, W.cast_zero, show W.e i (W.c i) - (W.n (i+1)).1 = 0 from t.offset i]
    simp
  rarith [he x, he 0, hz']

theorem F_jet (i : Hy ℤ) (z : Hy Edge) :
    FiniteJet 4 W.ε ((W.ops b).F i) z :=
  (b.big.edge_jet z).then_base (h.longitudinal_jet i (b.big.edge_jet z).size_base)

theorem mix : ‖W.k.mix‖ ≲ 1 := by
  obtain ⟨_,he⟩ := std_zero_iff.mp (h.seed.map fun k => ‖k.mix‖)
  ugrow [he]

theorem mix_jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Hy ℝ} {f : Hy (E → V 2)} {x : Hy E}
    (hf : FiniteJet 4 A f x) : FiniteJet 4 A (fun z => W.k.mix (f z)) x := by
  simpa only [one_mul] using hf.clm_comp (Budget.bound_base.mpr h.mix)

theorem dx_jet (i : Hy ℤ) {p : Hy Q} (hp : ‖p‖ ≲ 1) :
    FiniteJet 4 1 (dx (W.g i)) p := by
  have hd := JetAt.fderiv (k := 4) (h.g_jet i hp)
  exact JetAt.pi fun j => hd.map (.apply ℝ ℝ (0,Pi.single j 1))

theorem dw_jet (i : Hy ℤ) {p : Hy Q} (hp : ‖p‖ ≲ 1) :
    FiniteJet 4 1 (dw (W.T (W.t i))) p :=
  (JetAt.fderiv (k := 4) (h.T_jet i hp)).map (.apply ℝ ℝ (1,0))

theorem slack_jet (i : Hy ℤ) {z : Hy Q} (hz : ‖z‖ ≲ 1) :
    FiniteJet 4 1 (W.slack i) z := by
  have h₁ := h.incoming_jet i hz
  exact (id_base hz).snd.sub (h.mix_jet (h₁.then_base (h.dx_jet i h₁.size_base)))

theorem rcv_jet (i : Hy ℤ) {q : Hy Ends} (hq : ‖q‖ ≲ 1) :
    FiniteJet 4 (W.ε^100) (fun p => (W.rcv i p).2) q := by
  apply of_bound Budget.Bound.rfl
  filter_upwards [h.tuned,h.within hq] with _ t hn
  exact ⟨(t.leg_est i hn).land_cd.snd.of_le (by decide),
    (jnorm_mono (by decide : 4 ≤ 5)).trans (t.leg_est i hn).receive⟩

theorem snd_jet (i : Hy ℤ) {q : Hy Ends} (hq : ‖q‖ ≲ 1) :
    FiniteJet 4 (W.ε^100) (fun p => (W.snd i p).2) q := by
  apply of_bound Budget.Bound.rfl
  filter_upwards [h.tuned,h.within hq] with _ t hn
  exact ⟨(t.leg_est i hn).launch_cd.snd.of_le (by decide),
    (jnorm_mono (by decide : 4 ≤ 5)).trans (t.leg_est i hn).send⟩

omit h in
private theorem cut_jet (s : Hy (Q × Edge)) :
    FiniteJet 4 1 (fun t => b.small.cut t.2.1) s :=
  pre_base (.snd ℝ Q Edge) (pre_base (.fst ℝ Q (V 2)) (b.small.cut_jet _))

theorem adjust_jet (i : Hy ℤ) (s : Hy (Q × Edge)) :
    FiniteJet 4 W.ε (W.adjust b i) s := by
  have hp := (cut_jet b s).then_base (h.incoming_jet i (cut_jet b s).size_base)
  have hd := hp.then_base (h.dw_jet i hp.size_base)
  let L : Q × Edge →L[ℝ] Edge :=
    (ContinuousLinearMap.fst ..).prod
      ((ContinuousLinearMap.snd ..).comp
        ((ContinuousLinearMap.fst ..).comp (ContinuousLinearMap.snd ..)))
  have hx := pre_base (x := s) L (h.cast_leg_jet b (i-1) _)
  have hy := pre_base (x := s) (.snd ℝ Q Edge) (h.cast_leg_jet b i _)
  have ha := hd.smul (hx.then_base (h.rcv_jet (i-1) hx.size_base)) (.const _)
  simp only [one_mul] at ha
  have hb := hy.then_base (h.snd_jet i hy.size_base)
  have hc := (ha.sub hb).const_smul (c := W.ε⁻¹) Budget.Bound.rfl
  exact (h.mix_jet hc).weaken_base (by ugrow [h.small])

theorem G_jet (i : Hy ℤ) (s : Hy (Q × Edge)) :
    FiniteJet 4 1 ((W.ops b).G i) s :=
  ((cut_jet b s).then_base (h.slack_jet i (cut_jet b s).size_base)).sub
    ((h.adjust_jet b i s).weaken_base h.small.bound)

end Feels

/-! ## Preparing for the recurrence theorem -/

def Flat (r : ℝ) : Prop :=
  ∀ i x y, ‖x‖ ≤ 2*r → ‖y‖ ≤ 2*r → x.1 = y.1 →
    ‖W.slack i x - W.slack i y‖ ≤ 1/16 * ‖x-y‖

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Bounded C^k at a point. -/
structure BoundAt (k : ℕ) (R : ℝ) (f : E → F) (x : E) : Prop where
  cd : ContDiffAt ℝ k f x
  jet : jnorm k f x ≤ R

namespace BoundAt
variable {k : ℕ} {R S : ℝ} {f : E → F} {x : E}

theorem val (h : BoundAt k R f x) : ‖f x‖ ≤ R :=
  (norm_le_jnorm ..).trans h.jet
theorem mono (h : BoundAt k R f x) (hle : R ≤ S) : BoundAt k S f x :=
  ⟨h.cd,h.jet.trans hle⟩
theorem deriv (h : BoundAt (k+1) R f x) : BoundAt k R (fderiv ℝ f) x :=
  ⟨h.cd.fderiv_right (Nat.cast_succ k).ge, jnorm_fderiv_le.trans h.jet⟩
theorem lipOn {s : Set E} (h : ∀ z ∈ s, BoundAt (k+1) R f z)
    (hs : Convex ℝ s) {y} (hx : x ∈ s) (hy : y ∈ s) :
    ‖f x - f y‖ ≤ R * ‖x-y‖ :=
  hs.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (h z hz).cd.differentiableAt (by simp))
    (fun z hz => (h z hz).deriv.val) hy hx
theorem lip (h : ∀ z, BoundAt (k+1) R f z) (x y : E) :
    ‖f x - f y‖ ≤ R * ‖x-y‖ :=
  lipOn (fun z _ => h z) convex_univ trivial trivial
end BoundAt

/-- Uniformizing a jet estimate on any set of tests. -/
theorem uniform_jet {α : Type*} (k : ℕ) (p : Hy (α → Prop)) (A : Hy (α → ℝ))
    (f : Hy (α → E → F)) (x : Hy (α → E))
    (h : ∀ a : Hy α, Ev (p a) → Ev (0 ≤ A a) ∧ FiniteJet k (A a) (f a) (x a)) :
    ∃ C : ℝ, 0 < C ∧ Ev (∀ a, p a → BoundAt k (C * A a) (f a) (x a)) := by
  obtain ⟨C,hC,hb⟩ := uniformizeBound p (fun a => jnorm k (f a) (x a)) A
    (fun a ha => (h a ha).2.norm_base)
  refine ⟨C,hC,ev_forall.mpr fun a => ev_imp.mpr fun ha => ?_⟩
  filter_upwards [ha,hb,(h a ha).1,(h a ha).2.cd] with _ h₁ hb' hp hd
  exact ⟨hd, (le_abs_self _).trans ((abs_of_nonneg hp) ▸ hb' _ h₁)⟩

end

theorem Tuned.d_slack {W : Loop} (h : W.Tuned) (i : ℤ) (x : V 2) :
    fderiv ℝ (W.slack i) 0 (0,x) = x - W.k.mix (twist (W.g i) (W.n i) x) := by
  have hd := (cd_dx (h.cd_g i (W.incoming i 0)) (m := 1)
    (by decide)).differentiableAt (by decide)
  have hi := hasFDerivAt_id (𝕜 := ℝ) (0 : Q)
  have hin : HasFDerivAt (W.incoming i) (.id ℝ _) 0 := hi.const_add _
  have he := DFunLike.congr_fun (hi.snd.sub (W.k.mix.hasFDerivAt.comp _
    (hd.hasFDerivAt.comp _ hin))).fderiv (0,x)
  change fderiv ℝ (W.slack i) _ _ =
    x - W.k.mix (fderiv ℝ (dx (W.g i)) (W.incoming i 0) (0,x)) at he
  rw [he, incoming, add_zero]; rfl

theorem Tuned.flat {W : Loop} (h : W.Tuned) {C r : ℝ}
    (hC : 0 ≤ C) (hr : 0 < r) (hr' : 2*r ≤ 1) (hb : C * (2*r) ≤ 1/32)
    (hj : ∀ i x, ‖x‖ ≤ 1 → BoundAt 4 C (W.slack i) x)
    (hm : ∀ i, ‖(ContinuousLinearMap.id ℝ _) -
      W.k.mix.comp (twist (W.g i) (W.n i))‖ ≤ 1/1000) :
    W.Flat r := by
  intro i x y hx hy he
  have hc : Convex ℝ {z : Q | ‖z‖ ≤ 2*r} := by
    simpa [Metric.closedBall] using convex_closedBall (0 : Q) (2*r)
  have hj' : ∀ z, ‖z‖ ≤ 2*r → BoundAt 4 C (W.slack i) z :=
    fun _ hz => hj i _ (hz.trans hr')
  have ht : ‖W.slack i x - W.slack i y - fderiv ℝ (W.slack i) 0 (x-y)‖ ≤ 1/32 * ‖x-y‖ := by
    apply hc.norm_image_sub_le_of_norm_fderiv_le'
      (fun z hz => (hj' z hz).cd.differentiableAt (by decide)) _ hy hx
    intro z hz
    apply (BoundAt.lipOn (fun v hv => (hj' v hv).deriv) hc hz
      (show ‖(0:Q)‖ ≤ 2*r by rw [norm_zero]; positivity)).trans
    rw [sub_zero]; exact (mul_le_mul_of_nonneg_left hz hC).trans hb
  have hd : ‖fderiv ℝ (W.slack i) 0 (x-y)‖ ≤ 1/1000 * ‖x-y‖ := by
    conv_lhs =>
      rw [show x-y = (0,(x-y).2) from Prod.ext (sub_eq_zero.mpr he) rfl, h.d_slack]
    exact (ContinuousLinearMap.le_of_opNorm_le _ (hm i) _).trans
      (mul_le_mul_of_nonneg_left (norm_snd_le (x-y)) (by norm_num))
  rarith [ht,hd,norm_nonneg (x-y),norm_sub_norm_le (W.slack i x - W.slack i y)
    (fderiv ℝ (W.slack i) 0 (x-y))]

structure Ready (K : ℝ) : Prop extends W.Tuned where
  size : 1 ≤ K
  big : 8*W.k.R ≤ b.big.r
  ε : W.ε ≤ 1
  range (i z) : ‖W.castLeg b i z‖ ≤ W.B
  F (i z) : BoundAt 4 (K*W.ε) ((W.ops b).F i) z
  G (i z) : BoundAt 4 K ((W.ops b).G i) z
  flat : W.Flat b.small.r
  adjust (i z) : BoundAt 4 (1/16) (W.adjust b i) z

namespace Ready
variable {W b} {K : ℝ} (h : W.Ready b K)
include h

theorem same_u (i : ℤ) {p q : Q × Edge} (he : p.2.1.1 = q.2.1.1) :
    ‖(W.ops b).G i p - (W.ops b).G i q‖ ≤ 1/8 * ‖p-q‖ := by
  let x := b.small.cut p.2.1
  let y := b.small.cut q.2.1
  have hh : x.1 = y.1 := congrArg b.small.f he
  have hd : ‖x-y‖ ≤ ‖p-q‖ := by
    apply max_le
    · rw [Prod.fst_sub, hh, sub_self, norm_zero]; exact norm_nonneg _
    · exact (b.small.plane_lip ..).trans
        ((norm_snd_le (p-q).2.1).trans
          ((norm_fst_le (p-q).2).trans (norm_snd_le (p-q))))
  have ha := (h.flat i x y (b.small.cut_bound _) (b.small.cut_bound _) hh).trans
    (mul_le_mul_of_nonneg_left hd (by norm_num))
  change ‖(W.slack i x - W.adjust b i p) - (W.slack i y - W.adjust b i q)‖ ≤ _
  rw [sub_sub_sub_comm]
  apply (norm_sub_le ..).trans
  rarith [ha,BoundAt.lip (h.adjust i) p q]

theorem F' (i z) : BoundAt 4 K ((W.ops b).F i) z :=
  (h.F i z).mono (mul_le_of_le_one_right (zero_le_one.trans h.size) h.ε)

theorem strong {δ : ℝ} (he : K*W.ε ≤ δ) :
    (W.ops b).Strong K δ (K*W.ε) where
  nonneg := mul_nonneg (zero_le_one.trans h.size) h.ε_pos.le
  small := he
  F_bd i z := (h.F' i z).val
  G_bd i z := (h.G i z).val
  F_lip i p q :=
    (BoundAt.lip (h.F i) p q).trans (le_add_of_nonneg_left (mul_nonneg
      ((mul_nonneg (zero_le_one.trans h.size) h.ε_pos.le).trans he) (abs_nonneg _)))
  G_lip i p q := by
    let r : Q × Edge := (p.1, (q.2.1.1,p.2.1.2), p.2.2)
    have ha : ‖p-r‖ ≤ |p.2.1.1 - q.2.1.1| := by
      simp [r,Prod.norm_def,abs_nonneg]
    have hb : ‖r-q‖ ≤ ‖p-q‖ := by
      simp only [r, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero]
      gcongr; exact norm_nonneg _
    apply (norm_sub_le_norm_sub_add_norm_sub _ ((W.ops b).G i r) _).trans
    apply add_le_add
    · exact (BoundAt.lip (h.G i) p r).trans
        (mul_le_mul_of_nonneg_left (ha.trans (le_max_right ..)) (zero_le_one.trans h.size))
    · exact (h.same_u i (p := r) (q := q) rfl).trans
        (mul_le_mul_of_nonneg_left hb (by norm_num))

theorem high : (W.ops b).High K where
  F_cd i := contDiff_iff_contDiffAt.mpr fun z => (h.F i z).cd
  G_cd i := contDiff_iff_contDiffAt.mpr fun z => (h.G i z).cd
  F_bd i z _ hj := (iteratedFDeriv_le_jnorm hj.2).trans (h.F' i z).jet
  G_bd i z _ hj := (iteratedFDeriv_le_jnorm hj.2).trans (h.G i z).jet

end Ready

/-! ### Common parameters -/

def Family (A : Hy (Set Loop)) : Prop :=
  ∀ W : Hy Loop, Ev (W ∈ A) → Feels W

namespace Family
variable {A : Hy (Set Loop)} (h : Family A)
include h

theorem clips : ∃ b : Clips, ∀ W : Hy Loop, Ev (W ∈ A) →
    Ev (8*W.k.R ≤ b.big.r ∧ W.Flat b.small.r) := by
  obtain ⟨R,hR,hr⟩ := uniformizeBound (fun W => W ∈ A) (fun W => W.k.R)
    (fun _ => 1) (fun W hw => (h W hw).R_same.1)
  obtain ⟨C,hC,hj⟩ := uniform_jet 4
    (α := Loop × ℤ × Q)
    (fun x => x.1 ∈ A ∧ ‖x.2.2‖ ≤ 1)
    (fun _ => 1)
    (fun x => x.1.slack x.2.1) (fun x => x.2.2)
    (fun x hx => ⟨.of_forall zero_le_one, (h x.1 hx.left).slack_jet _
      (Bound.of_le (.of_forall (norm_nonneg _)) hx.right)⟩)
  simp only [abs_one,mul_one] at hr hj
  obtain ⟨big,e₁⟩ := clip_exists (r := 8*R) (by positivity)
  let r := min (1/2) (1/64/C)
  obtain ⟨small,e₂⟩ := clip_exists (r := r) (by unfold r; positivity)
  refine ⟨⟨big,small⟩, fun W hw => ?_⟩
  have hm : Ev (∀ i, ‖(ContinuousLinearMap.id ℝ _) -
      W.k.mix.comp (twist (W.g i) (W.n i))‖ ≤ 1/1000) :=
    ev_forall.mpr fun i => ((h W hw).corner i).mix
  filter_upwards [hr,hj,hm,(h W hw).tuned,hw] with _ hr' hj' hm' t hw'
  constructor
  · exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hr' W hw'))
      (by norm_num : (0:ℝ) ≤ 8)).trans_eq e₁.symm
  · have hu : small.r ≤ 1/2 := e₂.le.trans (min_le_left ..)
    have hv : small.r * C ≤ 1/64 := (le_div_iff₀ hC).mp (e₂.le.trans (min_le_right ..))
    exact t.flat hC.le small.pos (by rarith [hu]) (by rarith [hv])
      (fun i x hx => hj' (W,i,x) ⟨hw',hx⟩) hm'

theorem ready : ∃ (b : Clips) (K : ℝ), 1 ≤ K ∧
    ∀ W : Hy Loop, Ev (W ∈ A) → Ev (W.Ready b K) := by
  obtain ⟨b,hb⟩ := h.clips
  obtain ⟨F,_,hf⟩ := uniform_jet 4
    (α := Loop × ℤ × Edge) (fun x => x.1 ∈ A) (fun x => x.1.ε)
    (fun x => (x.1.ops b).F x.2.1) (fun x => x.2.2)
    (fun x hx => ⟨(h x.1 hx).pos.mono fun hp => hp.le, (h x.1 hx).F_jet b _ _⟩)
  obtain ⟨G,_,hg⟩ := uniform_jet 4
    (α := Loop × ℤ × (Q × Edge)) (fun x => x.1 ∈ A) (fun _ => 1)
    (fun x => (x.1.ops b).G x.2.1) (fun x => x.2.2)
    (fun x hx => ⟨.of_forall zero_le_one, (h x.1 hx).G_jet b _ _⟩)
  simp only [mul_one] at hg
  let K := max 1 (max F G)
  have hk : 1 ≤ K := le_max_left ..
  have hkf : F ≤ K := le_max_of_le_right (le_max_left ..)
  have hkg : G ≤ K := le_max_of_le_right (le_max_right ..)
  refine ⟨b,K,hk, fun W hw => ?_⟩
  have hr := h W hw
  have ha : Ev (∀ i z, BoundAt 4 (1/16) (W.adjust b i) z) := by
    simp only [ev_forall]
    intro i z
    have hj := hr.adjust_jet b i z
    have hs : Ev (jnorm 4 (W.adjust b i) z ≤ 1/16) := by ugrow [hj.norm_base,hr.small]
    filter_upwards [hj.cd,hs] with _ d s using ⟨d,s⟩
  have hd : Ev (∀ i z, ‖W.castLeg b i z‖ ≤ W.B) := by
    simp only [ev_forall]
    exact fun i z => hr.within (hr.cast_leg_jet b i z).size_base
  filter_upwards [hb W hw, hf,hg,ha,hd,hw,hr.tuned,hr.small_le zero_lt_one]
    with _ hb' f g a d hw' t he
  exact ⟨t,hk,hb'.1,he,d,fun i z =>
      (f (W,i,z) hw').mono (mul_le_mul_of_nonneg_right hkf t.ε_pos.le),
    fun i z => (g (W,i,z) hw').mono hkg, hb'.2,a⟩

end Family
end Rig.Strong.Loop

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
