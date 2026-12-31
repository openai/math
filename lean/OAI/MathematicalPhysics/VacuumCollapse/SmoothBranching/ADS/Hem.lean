module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet.Evolve
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ClosedDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateProofs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEBanach
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord.ManConformalBridge

/-!
# Upgrade the closed past criterion

We treat the geometry first, then reduce the upgrade to an extension
lemma (`Restore`), and finally prove that lemma and assemble.

## Geometry of the quiet shape

We want to restore a solution through a neighborhood, using
small perturbations of hyperbolic equations that already hold
inside. We will arrange an inward push (to evaluate their
residuals), and also show that a shape determined *inside*
is still a shape for fields modified *outside*.

Use one vector field with a uniform forward-admissibility property
for small positive steps, even in the neighborhood of the vertex
and at corners. We also get exact interior density.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Hem

set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions

section
open _root_.Set _root_.Filter Cartan Quiet _root_.Matrix
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

section Geometry
variable {p v : V 4} {K : Set (V 4)} {c : Cap}

abbrev slice (p : V 4) := 𝓝 (0 : ℝ) ×ˢ 𝓝 p

def Ahead (p : V 4) (A : Set (V 4)) (f : ℝ × V 4 → ℝ) : Prop :=
  ∀ᶠ z in slice p, 0 < z.1 → z.2 ∈ A → 0 < f z

lemma ahead {A : Set (V 4)} {f d : ℝ × V 4 → ℝ}
    (hd : ∀ᶠ z in slice p, HasDerivAt (fun s => f (s, z.2)) (d z) z.1)
    (hz : ∀ᶠ q in 𝓝 p, q ∈ A → 0 ≤ f (0, q))
    (h : Ahead p A d) : Ahead p A f := by
  obtain ⟨_, hs, _, hp, w⟩ := eventually_prod_iff.mp (hd.and h)
  obtain ⟨l, u, ⟨hl, hu⟩, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hs
  filter_upwards [tendsto_fst.eventually (gt_mem_nhds hu), tendsto_snd.eventually (hp.and hz)]
    with ⟨s, q⟩ hsu ⟨hq, hz'⟩ hs ha
  have r (t : ℝ) (ht : t ∈ Icc 0 s) := w (sub ⟨hl.trans_le ht.1, ht.2.trans_lt hsu⟩) hq
  obtain ⟨t, ht, e⟩ := exists_hasDerivAt_eq_slope _ _ hs
    (fun _ g => (r _ g).1.continuousAt.continuousWithinAt)
    (fun _ g => (r _ (Ioo_subset_Icc_self g)).1)
  rw [sub_zero] at e
  have dt := ((r _ (Ioo_subset_Icc_self ht)).2 ht.1 ha).trans_eq e
  rw [lt_div_iff₀ hs, zero_mul, sub_pos] at dt
  exact (hz' ha).trans_lt dt

lemma ahead_pos {A : Set (V 4)} {f : ℝ × V 4 → ℝ} {x : ℝ}
    (t : Tendsto f (slice p) (𝓝 x)) (hx : 0 < x) : Ahead p A f :=
  (t.eventually (lt_mem_nhds hx)).mono fun _ h _ _ => h

/-! ### Inward vector

At Scri the past normal `W` has positive derivative of Ω; one can add an
arbitrary multiple of the future gradient `N` (to move also in positive
time, as needed at a corner). At the vertex one checks second derivative
for Ω and first derivative for the branch selector. The formula for
`kick` interpolates these behaviors and a bottom lift.
-/

def W (c : Cap) (p : V 4) := (c.g p)⁻¹ *ᵥ (Pi.single 0 1)
def N (c : Cap) := Coord.gradUp c.g c.Ω
def ker (c : Cap) (p : V 4) := p 0 ^ 2 + N c p 0 ^ 2 - c.Ω p
def kick (c : Cap) (p : V 4) :=
  ker c p • W c p - (2 * W c p 0 * N c p 0) • N c p

def push (c : Cap) (s : ℝ) (p : V 4) := p + s • kick c p

@[simp] lemma push_zero : push c 0 p = p := by simp [push]

lemma push_deriv (s : ℝ) : HasDerivAt (fun r => push c r p) (kick c p) s := by
  simpa only [one_smul] using! ((hasDerivAt_id' s).smul_const (kick c p)).const_add p

public structure Good (c : Cap) (p : V 4) : Prop where
  sliced : Sliced (c.g p)
  metric : ContDiffAt ℝ ∞ c.g p
  omega : ContDiffAt ℝ ∞ c.Ω p

namespace Good
variable (g : Good c p)
include g

lemma Wneg : W c p 0 < 0 := by
  rw [W, mulVec_single_one]; exact g.sliced.inv_neg

lemma dual (v : V 4) : v ⬝ᵥ ((c.g p) *ᵥ W c p) = v 0 := by
  rw [W, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr g.sliced.det_ne),
    one_mulVec, dotProduct_single_one]

lemma along : grad c.Ω p ⬝ᵥ W c p = N c p 0 := by
  rw [grad_dot, df g.sliced, g.sliced.bil_comm]; exact g.dual _

lemma cd_W : ContDiffAt ℝ ∞ (W c) p :=
  (g.metric.matrix_inv g.sliced.det_ne).matrix_mulVec contDiffAt_const

lemma cd_N : ContDiffAt ℝ ∞ (N c) p := grad_cd g.sliced g.metric g.omega

lemma cd_ker : ContDiffAt ℝ ∞ (ker c) p :=
  (((contDiffAt_apply ..).pow 2).add ((contDiffAt_pi.mp g.cd_N 0).pow 2)).sub g.omega

lemma cd_kick : ContDiffAt ℝ ∞ (kick c) p :=
  (g.cd_ker.smul g.cd_W).sub
    (((contDiffAt_const.mul (contDiffAt_pi.mp g.cd_W 0)).mul
      (contDiffAt_pi.mp g.cd_N 0)).smul g.cd_N)

lemma t_kick : Tendsto (fun z => kick c z.2) (slice p) (𝓝 (kick c p)) :=
  g.cd_kick.continuousAt.tendsto.comp tendsto_snd

lemma t_push : Tendsto (Function.uncurry (push c)) (slice p) (𝓝 p) := by
  rw [show 𝓝 p = 𝓝 (push c 0 p) by simp]
  exact tendsto_snd.add (tendsto_fst.smul g.t_kick)

lemma cd_grad : ContDiffAt ℝ ∞ (grad c.Ω) p := g.omega.grad le_rfl

end Good

def rate (c : Cap) (p : V 4) :=
  ker c p - 2 * W c p 0 * (grad c.Ω p ⬝ᵥ N c p)

namespace Good
variable (g : Good c p)
include g

lemma dk : grad c.Ω p ⬝ᵥ kick c p = rate c p * N c p 0 := by
  rw [kick, dotProduct_sub, dotProduct_smul, dotProduct_smul, g.along, rate,
    smul_eq_mul, smul_eq_mul]
  ring

lemma ca_rate : ContinuousAt (rate c) p :=
  g.cd_ker.continuousAt.sub ((continuousAt_const.mul
    (contDiffAt_pi.mp g.cd_W 0).continuousAt).mul
      (g.cd_grad.continuousAt.dotProduct g.cd_N.continuousAt))

end Good

/-- Local signs at p: near the vertex we include the branch selector. -/
def sector (c : Cap) (v p : V 4) :=
  {q : V 4 | 0 ≤ q 0 ∧ 0 ≤ c.Ω q ∧ (p = v → 0 ≤ N c q 0)}

structure Profile (c : Cap) (v p : V 4) : Prop where
  near : ∀ᶠ q in 𝓝 p, Good c q
  time : 0 ≤ p 0
  omega : 0 ≤ c.Ω p
  scri : p ≠ v → c.Ω p = 0 → Outflow c c.Ω p
  top : p = v → 0 < p 0 ∧ c.Ω p = 0 ∧ fderiv ℝ c.Ω p = 0 ∧
    ∃ b : ℝ, b < 0 ∧ Coord.hessian c.g c.Ω p = b • c.g p

namespace Profile
variable (h : Profile c v p)
include h

lemma g : Good c p := h.near.self_of_nhds

lemma top_grad (e : p = v) : grad c.Ω p = 0 := grad_zero (h.top e).2.2.1

lemma top_N (e : p = v) : N c p = 0 := by
  change (c.g p)⁻¹ *ᵥ grad c.Ω p = _
  rw [h.top_grad e, mulVec_zero]

lemma nondeg : 0 < p 0 ^ 2 + N c p 0 ^ 2 + c.Ω p := by
  rcases h.omega.eq_or_lt with ho | ho
  · rw [← ho, add_zero]
    by_cases e : p = v
    · have ht := (h.top e).1
      positivity
    · have hn : 0 < N c p 0 := (h.scri e ho.symm).1
      positivity
  · positivity

lemma bottom (ht : p 0 = 0) : 0 < kick c p 0 := by
  have e : kick c p 0 = -(p 0 ^ 2 + N c p 0 ^ 2 + c.Ω p) * W c p 0 := by
    simp only [kick, ker, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ht]
    ring
  rw [e]
  exact mul_pos_of_neg_of_neg (neg_neg_of_pos h.nondeg) h.g.Wneg

lemma ker_pos (ho : c.Ω p = 0) : 0 < ker c p := by
  simpa only [ker, ho, add_zero, sub_zero] using h.nondeg

lemma rate_pos (ho : c.Ω p = 0) : 0 < rate c p := by
  have he : grad c.Ω p ⬝ᵥ N c p = 0 := by
    by_cases e : p = v
    · rw [h.top_grad e, zero_dotProduct]
    rw [grad_dot, df h.g.sliced]; exact (h.scri e ho).2
  rw [rate, he, mul_zero, sub_zero]
  exact h.ker_pos ho

lemma accel (e : p = v) :
    0 < fderiv ℝ (grad c.Ω) p (kick c p) ⬝ᵥ W c p := by
  obtain ⟨_, ho, hz, b, hb, he⟩ := h.top e
  rw [deriv_grad_crit h.g.sliced (h.g.omega.of_le (by decide)) hz b he, smul_dotProduct, smul_eq_mul,
    kick, h.top_N e, smul_zero, sub_zero, mulVec_smul, smul_dotProduct,
    smul_eq_mul, dotProduct_comm, h.g.dual]
  exact mul_pos_of_neg_of_neg hb (mul_neg_of_pos_of_neg (h.ker_pos ho) h.g.Wneg)

def D (c : Cap) (F : V 4 → V 4) (z : ℝ × V 4) :=
  fderiv ℝ F (push c z.1 z.2) (kick c z.2)

lemma t_D {F : V 4 → V 4} (d : ContDiffAt ℝ ∞ F p) :
    Tendsto (D c F) (slice p) (𝓝 (fderiv ℝ F p (kick c p))) := by
  have a := (d.fderiv_right (m := 1) (by decide)).continuousAt.tendsto.comp h.g.t_push
  exact (continuous_fst.clm_apply continuous_snd).continuousAt.tendsto.comp (a.prodMk_nhds h.g.t_kick)

omit h in
lemma deriv {F : V 4 → V 4} {z : ℝ × V 4} (d : ContDiffAt ℝ ∞ F (push c z.1 z.2)) :
    HasDerivAt (fun s => F (push c s z.2)) (D c F z) z.1 :=
  (d.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt _ (push_deriv _)

lemma ahead_grad (ho : c.Ω p = 0) :
    Ahead p (sector c v p) (fun z => grad c.Ω (push c z.1 z.2) ⬝ᵥ kick c z.2) := by
  by_cases e : p = v
  case neg =>
    refine ahead_pos ((h.g.cd_grad.continuousAt.tendsto.comp h.g.t_push).dotProduct h.g.t_kick) ?_
    rw [h.g.dk]; exact mul_pos (h.rate_pos ho) (h.scri e ho).1
  apply ahead (d := fun z => D c (grad c.Ω) z ⬝ᵥ kick c z.2)
  · filter_upwards [h.g.t_push.eventually h.near] with z g
    simpa only [dotProduct_zero, add_zero] using! (deriv g.cd_grad).dotProduct (hasDerivAt_const _ _)
  · filter_upwards [h.near, h.g.ca_rate.eventually (le_mem_nhds (h.rate_pos ho))] with q g r a
    rw [push_zero, g.dk]
    exact mul_nonneg r (a.2.2 e)
  · refine ahead_pos ((h.t_D h.g.cd_grad).dotProduct h.g.t_kick) ?_
    have j (v' : V 4) : v' ⬝ᵥ kick c p = ker c p * (v' ⬝ᵥ W c p) := by
      rw [kick, h.top_N e, smul_zero, sub_zero, dotProduct_smul, smul_eq_mul]
    rw [j]
    exact mul_pos (h.ker_pos ho) (h.accel e)

lemma ahead_W (e : p = v) :
    Ahead p (sector c v p) (fun z => grad c.Ω (push c z.1 z.2) ⬝ᵥ W c (push c z.1 z.2)) := by
  apply ahead (d := fun z => D c (grad c.Ω) z ⬝ᵥ W c (push c z.1 z.2) +
    grad c.Ω (push c z.1 z.2) ⬝ᵥ D c (W c) z)
  · filter_upwards [h.g.t_push.eventually h.near] with z g
    exact (deriv g.cd_grad).dotProduct (deriv g.cd_W)
  · filter_upwards [h.near] with q g a; rw [push_zero, g.along]; exact a.2.2 e
  · refine ahead_pos (((h.t_D h.g.cd_grad).dotProduct
      (h.g.cd_W.continuousAt.tendsto.comp h.g.t_push)).add
      ((h.g.cd_grad.continuousAt.tendsto.comp h.g.t_push).dotProduct (h.t_D h.g.cd_W))) ?_
    rw [h.top_grad e, zero_dotProduct, add_zero]
    exact h.accel e

lemma ahead_omega : Ahead p (sector c v p) (fun z => c.Ω (push c z.1 z.2)) := by
  rcases h.omega.eq_or_lt with ho | ho
  · refine ahead ?_ ?_ (h.ahead_grad ho.symm)
    · filter_upwards [h.g.t_push.eventually h.near] with z g
      rw [grad_dot]
      exact (g.omega.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt _ (push_deriv _)
    · exact Eventually.of_forall fun q a => by rw [push_zero]; exact a.2.1
  · exact ahead_pos (h.g.omega.continuousAt.tendsto.comp h.g.t_push) ho

lemma ahead_time : Ahead p (sector c v p) (fun z => push c z.1 z.2 0) := by
  rcases h.time.eq_or_lt with ht | ht
  · have t := ((continuous_apply 0).tendsto _).comp h.g.t_kick
    filter_upwards [t.eventually (lt_mem_nhds (h.bottom ht.symm))] with z hz hs a
    exact add_pos_of_nonneg_of_pos a.1 (mul_pos hs hz)
  · exact ahead_pos (((continuous_apply 0).tendsto _).comp h.g.t_push) ht

lemma ahead_sector :
    ∀ᶠ z in slice p, 0 < z.1 → z.2 ∈ sector c v p → push c z.1 z.2 ∈ sector c v p := by
  by_cases e : p = v
  · filter_upwards [h.ahead_omega, h.ahead_time, h.ahead_W e, h.g.t_push.eventually h.near]
      with z o t w g s a
    exact ⟨(t s a).le, (o s a).le, fun _ => (w s a).le.trans_eq g.along⟩
  · filter_upwards [h.ahead_omega, h.ahead_time] with z o t s a
    exact ⟨(t s a).le, (o s a).le, fun e' => (e e').elim⟩

end Profile

/-! ### Interior density and uniform inward push -/

public structure Shape (c : Cap) (K : Set (V 4)) (v : V 4) : Prop extends PastShape c K v where
  reg {p : V 4} : p ∈ K → ∀ᶠ q in 𝓝 p, Good c q

def core (c : Cap) (K : Set (V 4)) :=
  {p | p ∈ interior K ∧ 0 < c.Ω p}

namespace Shape

variable (h : Shape c K v)
include h

lemma g (hp : p ∈ K) : Good c p := (h.reg hp).self_of_nhds

lemma profile (hp : p ∈ K) : Profile c v p :=
  ⟨h.reg hp, (h.nonneg hp).1, (h.nonneg hp).2, h.scri hp, by
    rintro rfl; exact ⟨h.time_pos, h.Ω_zero, h.crit, h.hess⟩⟩

lemma core_open : IsOpen (core c K) := isOpen_iff_mem_nhds.mpr fun _ hp =>
  inter_mem (isOpen_interior.mem_nhds hp.1)
    ((h.g (interior_subset hp.1)).omega.continuousAt (lt_mem_nhds hp.2))

lemma core_mem (hp : p ∈ K) (t : 0 < p 0) (o : 0 < c.Ω p) : p ∈ core c K := by
  refine ⟨mem_interior_iff_mem_nhds.mpr ?_, o⟩
  have n : p ≠ v := by rintro rfl; exact o.ne' h.Ω_zero
  filter_upwards [h.local_iff hp n, (continuous_apply 0).tendsto p (le_mem_nhds t),
    (h.g hp).omega.continuousAt (le_mem_nhds o)] with q a b d using a.mpr ⟨b, d⟩

lemma sector_iff (hp : p ∈ K) :
    ∀ᶠ q in 𝓝 p, q ∈ K ↔ q ∈ sector c v p := by
  by_cases e : p = v
  · subst p
    filter_upwards [h.cone_iff, (continuous_apply 0).tendsto v (le_mem_nhds h.time_pos)] with q a t
    rw [a]; exact ⟨fun b => ⟨t, b.1, fun _ => b.2⟩, fun b => ⟨b.2.1, b.2.2 rfl⟩⟩
  · filter_upwards [h.local_iff hp e] with q a
    rw [a]; exact ⟨fun b => ⟨b.1, b.2, fun f => (e f).elim⟩, fun b => ⟨b.1, b.2.1⟩⟩

lemma push_core : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ p ∈ K, push c s p ∈ core c K := by
  suffices e : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ p ∈ K, p ∈ K → 0 < s → push c s p ∈ core c K by
    filter_upwards [e.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s a b p hp
    exact a p hp hp b
  refine Quiet.tube h.compact fun p hp => ?_
  have w := h.profile hp
  filter_upwards [w.ahead_sector, w.ahead_time, w.ahead_omega,
    tendsto_snd.eventually (h.sector_iff hp), w.g.t_push.eventually (h.sector_iff hp)]
    with z a t o b d hp s
  exact h.core_mem (d.mpr (a s (b.mp hp))) (t s (b.mp hp)) (o s (b.mp hp))

lemma close (hp : p ∈ K) : p ∈ closure (core c K) := by
  have t := (push_deriv (c := c) (p := p) 0).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi 0))
  rw [push_zero] at t
  exact mem_closure_of_tendsto t (h.push_core.mono fun _ e => e p hp)

public lemma dense : K ⊆ closure (interior K) :=
  fun _ hp => closure_mono (fun _ (x : _ ∈ core c K) => x.1) (h.close hp)

end Shape

/-! ### Shape transfer -/

public structure Match (c : Cap) (K : Set (V 4)) (v : V 4) (b : Cap) : Prop where
  old : Shape c K v
  new {p : V 4} : p ∈ K → ∀ᶠ q in 𝓝 p, Good b q
  metric : EqOn c.g b.g K
  omega : EqOn c.Ω b.Ω K

lemma Shape.deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f f' : V 4 → E}
    (h : Shape c K v) (hp : p ∈ K) (e : EqOn f f' K)
    (d : ContDiffAt ℝ ∞ f p) (d' : ContDiffAt ℝ ∞ f' p) :
    fderiv ℝ f p = fderiv ℝ f' p :=
  tendsto_nhds_unique_of_frequently_eq
    (d.fderiv_right (m := 0) (by decide)).continuousAt.tendsto
    (d'.fderiv_right (m := 0) (by decide)).continuousAt.tendsto
    ((mem_closure_iff_frequently.mp (h.close hp)).mono fun _ hq =>
      (e.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.mp hq.1)).fderiv_eq)

lemma Shape.christ {f f' : V 4 → Mat 4 4}
    (h : Shape c K v) (hp : p ∈ K) (e : EqOn f f' K)
    (d : ContDiffAt ℝ ∞ f p) (d' : ContDiffAt ℝ ∞ f' p) :
    Coord.christ f p = Coord.christ f' p := by
  unfold Coord.christ pd
  erw [h.deriv hp e d d', e hp]
  rfl

namespace Match
variable {b : Cap} (m : Match c K v b) (hp : p ∈ K)
include m hp

lemma g : Good b p := (m.new hp).self_of_nhds

lemma christ : Coord.christ c.g p = Coord.christ b.g p :=
  m.old.christ hp m.metric (m.old.g hp).metric (m.g hp).metric

lemma deriv : fderiv ℝ c.Ω p = fderiv ℝ b.Ω p :=
  m.old.deriv hp m.omega (m.old.g hp).omega (m.g hp).omega

lemma gradUp : Coord.gradUp c.g c.Ω p = Coord.gradUp b.g b.Ω p := by
  unfold Coord.gradUp pd
  rw [m.metric hp, m.deriv hp]

lemma hess : Coord.hessian c.g c.Ω p = Coord.hessian b.g b.Ω p := by
  have a i : EqOn (pd i c.Ω) (pd i b.Ω) K := fun _ h => by unfold pd; rw [m.deriv h]
  have b' i j : pd i (pd j c.Ω) p = pd i (pd j b.Ω) p := by
    have e := m.old.deriv hp (a j) ((m.old.g hp).omega.pd j le_rfl) ((m.g hp).omega.pd j le_rfl)
    rw [pd, e]; rfl
  simp only [Coord.hessian, m.christ hp, b', a _ hp]

lemma push_eq (s : ℝ) : push c s p = push b s p := by
  unfold push kick ker N W
  rw [m.metric hp, m.omega hp, m.gradUp hp]

lemma profile : Profile b v p where
  near := m.new hp
  time := (m.old.profile hp).time
  omega := (m.old.profile hp).omega.trans_eq (m.omega hp)
  scri := by
    unfold Outflow
    rw [← m.omega hp, ← m.gradUp hp, ← m.metric hp]
    exact (m.old.profile hp).scri
  top := by
    rw [← m.omega hp, ← m.deriv hp, ← m.hess hp, ← m.metric hp]
    exact (m.old.profile hp).top

/-- Exclude any spurious new points. A candidate near p can be
pushed, staying with strictly positive inequalities. The push
of positive length chosen in advance is interior, so we could
not have started outside. -/
lemma sector_new :
    ∀ᶠ q in 𝓝 p, q ∈ K ↔ q ∈ sector b v p := by
  obtain ⟨_, hu, _, g, w⟩ := eventually_prod_iff.mp
    ((m.profile hp).ahead_time.and (m.profile hp).ahead_omega)
  obtain ⟨l, r, ⟨hl, hr⟩, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hu
  obtain ⟨a, ⟨ha, ar⟩, pa⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hr)).and m.old.push_core).exists
  have i : push b a p ∈ interior K := m.push_eq hp a ▸ (pa _ hp).1
  have t : ContinuousAt (push b a) p :=
    continuousAt_id.add ((continuousAt_const (y := a)).smul (m.g hp).cd_kick.continuousAt)
  filter_upwards [m.old.sector_iff hp, g, t (isOpen_interior.mem_nhds i)]
    with q hq gq iq
  constructor
  · intro hk
    unfold sector N
    simp only [mem_ofPred_eq, ← m.omega hk, ← m.gradUp hk]
    exact hq.mp hk
  intro hs
  let Z := (fun s => push b s q) '' Ioc 0 a
  have conn : IsPreconnected Z := isPreconnected_Ioc.image _ fun s _ =>
    (push_deriv s).continuousAt.continuousWithinAt
  have k : Z ⊆ interior K ∪ Kᶜ := by
    rintro _ ⟨s, h, rfl⟩
    obtain ⟨t', o⟩ := w (sub ⟨hl.trans h.1, h.2.trans_lt ar⟩) gq
    by_cases e : push b s q ∈ K
    · exact Or.inl (m.old.core_mem e (t' h.1 hs)
        ((o h.1 hs).trans_eq (m.omega e).symm)).1
    · exact Or.inr e
  have cl := m.old.compact.isClosed
  rcases conn.subset_or_subset isOpen_interior cl.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset) k with h | h
  · have s := (push_deriv (c := b) (p := q) 0).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    rw [push_zero] at s
    apply cl.mem_of_tendsto s
    filter_upwards [Ioc_mem_nhdsGT ha] with s hs using interior_subset (h ⟨s, hs, rfl⟩)
  · exact (h ⟨a, ⟨ha, le_rfl⟩, rfl⟩ (interior_subset iq)).elim

omit hp in
public lemma pastShape : PastShape b K v := by
  obtain ⟨t, o, h, k⟩ := (m.profile m.old.vertex).top rfl
  refine ⟨m.old.compact, ?_, fun h => (m.profile h).scri, m.old.vertex, t, o, h, k, ?_⟩
  · intro p hp n
    filter_upwards [m.sector_new hp] with q hq
    rw [hq]; exact ⟨fun a => ⟨a.1, a.2.1⟩, fun a => ⟨a.1, a.2, fun e => (n e).elim⟩⟩
  · filter_upwards [m.sector_new m.old.vertex,
      (continuous_apply 0).tendsto v (le_mem_nhds t)] with q hq tq
    rw [hq]; exact ⟨fun a => ⟨a.2.1, a.2.2 rfl⟩, fun a => ⟨tq, a.1, fun _ => a.2⟩⟩

end Match

end Geometry

/-!
# Reading the restored box

Finish the upgrade theorem, modulo an extension lemma restoring the
equations through the boundary. This is an actual extension in the same
chart and with the same gauge, so we get exact agreement, including of
derivatives computed using the original smooth fields.

We also set up the extension: the bottom needs a small margin at the
corner for constraint propagation. We have the static germ there;
here we ensure the germ is a solution even if in the input it wasn't
presented as one (d might look different outside).
-/

def AtVac (c : Cap) (p : V 4) : Prop := ∀ᶠ q in 𝓝 p, c.Vacuum ∞ q

/-- Extension problem in a single chart. -/
structure Input (c : Cap) (K : Set (V 4)) (v : V 4) : Prop extends Shape c K v where
  regular {p} : p ∈ K → ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ c.d q
  equations {p} : p ∈ core c K →
    Coord.ricci c.physical p = 0 ∧ c.d p = c.Ω p • defect 0 c.physical p
  corner {x} : tx 0 x ∈ K → c.Ω (tx 0 x) = 0 → AtVac c (tx 0 x)

def Together (c b : Cap) (p : V 4) : Prop :=
  c.g =ᶠ[𝓝 p] b.g ∧ c.Ω =ᶠ[𝓝 p] b.Ω

def Restore : Prop :=
  ∀ {c K v}, Input c K v →
    ∃ b : Cap, (∀ p ∈ K, AtVac b p) ∧
      EqOn c.g b.g K ∧ EqOn c.Ω b.Ω K ∧ EqOn c.d b.d K ∧
      (∀ x, tx 0 x ∈ K → AtVac c (tx 0 x) → Together c b (tx 0 x))

lemma time_slice : Continuous (tx 0 : V 3 → V 4) := continuous_const.tx continuous_id

/-! ### Patch in d on the shelf -/

namespace Closed

variable {b : Box} {d : Data} {p : V 4} {x : V 3}
    (h : b.ClosedPast d)
include h

lemma shape : Shape b.c b.K b.v :=
  ⟨h.toPastShape, fun hp => (h.regular hp).mono fun _ g => ⟨g.1, g.2.1, g.2.2.1⟩⟩

lemma cdD (hp : p ∈ b.K) : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ b.c.d q :=
  (h.regular hp).mono fun _ g => g.2.2.2

lemma coincides (hp : p ∈ b.K) {e : Cap}
    (m : Together b.c e p) (v : AtVac e p) : b.c.d p = e.d p := by
  refine tendsto_nhds_unique_of_frequently_eq (cdD h hp).self_of_nhds.continuousAt.tendsto
    v.self_of_nhds.cd_d.continuousAt.tendsto ?_
  apply ((mem_closure_iff_frequently.mp ((shape h).close hp)).and_eventually
    (m.2.and ((Cap.physical_congr m.1 m.2).eventuallyEq_nhds.and v))).mono
  rintro q ⟨hq, o, ph, w⟩
  rw [(h.equations hq.1 hq.2).2, o, defect_congr ph]
  exact (w.divided.self_of_nhds (hq.2.trans_eq o).ne').symm

lemma radius : 20000 * 1 < b.R := by simpa only [mul_one] using h.radius

lemma shelf_near [EdgeAPI] (hx : x ∈ shelf b.R) :
    ∀ᶠ q in 𝓝 (tx 0 x), Together b.c (edge 1 b.R) q ∧ AtVac (edge 1 b.R) q := by
  have w := h.aligned hx.1 hx.2
  have z := EdgeAPI.vacuum_bottom (radius h)
    (x := x) ⟨by norm_num, (radius h).trans_le hx.1⟩ hx.2
  filter_upwards [w.eventually_nhds, z.eventually_nhds] with q m v
  exact ⟨⟨m.mono fun _ => And.left, m.mono fun _ => And.right⟩, v⟩

lemma corner_mem (hx : tx 0 x ∈ b.K) (z : b.c.Ω (tx 0 x) = 0) : x ∈ shelf b.R := by
  refine ⟨le_of_not_gt fun hx' => ?_, h.bottom.mp hx⟩
  exact zero_ne_one (z.symm.trans (h.inner hx hx'.le).self_of_nhds.1)

lemma patch [EdgeAPI] :
    ∃ d', let a := { b.c with d := d' }
    EqOn b.c.d a.d b.K ∧ (∀ x ∈ shelf b.R, AtVac a (tx 0 x)) ∧ Input a b.K b.v := by
  let e := edge 1 b.R
  obtain ⟨u, du, _, one, sup⟩ := cutoff (P := fun q => Together b.c e q ∧ AtVac e q)
    ((compact_shelf b.R).image time_slice) (by rintro _ ⟨_, hx, rfl⟩; exact shelf_near h hx)
  let a := { b.c with d := fun q => b.c.d q + u q • (e.d q - b.c.d q) }
  have eq : EqOn b.c.d a.d b.K := by
    intro q hq
    rcases sup q with ⟨m, v⟩ | z
    · simp [a, coincides h hq m v]
    · simp [a, z.self_of_nhds]
  have w x (hx : x ∈ shelf b.R) : AtVac a (tx 0 x) := by
    have same : a.d =ᶠ[𝓝 (tx 0 x)] e.d := by
      filter_upwards [one _ ⟨x, hx, rfl⟩] with q m
      simp [a, m]
    filter_upwards [shelf_near h hx, same.eventuallyEq_nhds] with q ⟨m, v⟩ t
    exact v.self_of_nhds.congr m.1 m.2 t
  refine ⟨a.d, eq, w, ?_⟩
  change Input a b.K b.v
  refine ⟨⟨?_, ?_⟩, ?_, ?_, fun hx z => w _ (corner_mem h hx z)⟩
  · exact ⟨h.compact, h.local_iff, h.scri, h.vertex, h.time_pos, h.Ω_zero, h.crit, h.hess, h.cone_iff⟩
  · exact fun hp => ((shape h).reg hp).mono fun _ g => ⟨g.sliced, g.metric, g.omega⟩
  · intro p hp
    filter_upwards [cdD h hp] with q dq
    rcases sup q with ⟨_, v⟩ | z
    · exact dq.add (du.contDiffAt.smul (v.self_of_nhds.cd_d.sub dq))
    · exact dq.congr_of_eventuallyEq (z.mono fun _ r => by simp [a, r])
  · intro p hp
    rw [← eq (interior_subset hp.1)]
    exact h.equations hp.1 hp.2

end Closed

/-! ### Readback -/

lemma second_eq {g g' : V 4 → Mat 4 4} (f : V 3 → V 4) (x : V 3)
    (e : g (f x) = g' (f x)) (a : Coord.christ g (f x) = Coord.christ g' (f x)) :
    Coord.second g f x = Coord.second g' f x := by
  unfold Coord.second Coord.acc Coord.along Coord.christApply
  rw [e, a]

lemma Good.physical {c : Cap} {p : V 4} (g : Good c p) (n : c.Ω p ≠ 0) :
    ContDiffAt ℝ ∞ c.physical p :=
  ((g.omega.inv n).pow 2).smul g.metric

public lemma Match.data {c a : Cap} {K v} (m : Match c K v a)
    {x : V 3} (hx : tx 0 x ∈ K) (n : c.Ω (tx 0 x) ≠ 0) :
    Coord.sliceData c.physical 0 x = Coord.sliceData a.physical 0 x := by
  have e : EqOn c.physical a.physical K := by
    intro p hp
    rw [Cap.physical, Cap.physical, m.omega hp, m.metric hp]
  have a := m.old.christ hx e ((m.old.g hx).physical n)
    ((m.g hx).physical ((m.omega hx).symm.trans_ne n))
  rw [Coord.sliceData, Coord.sliceData, e hx, second_eq _ _ (e hx) a]

lemma outer [SecondAPI] {a : Cap} {R} (h : Aligned 1 R a) {x} (hx : x ∈ shelf R) :
    ∀ᶠ y in 𝓝 x, a.Ω (tx 0 y) = (edge 1 R).Ω (tx 0 y) ∧
      (a.Ω (tx 0 y) ≠ 0 → Coord.sliceData a.physical 0 y =
        Coord.sliceData (edge 1 R).physical 0 y) := by
  filter_upwards [(time_slice.tendsto x).eventually (h hx.1 hx.2).eventually_nhds] with y m
  exact ⟨m.self_of_nhds.2, fun _ => Coord.sliceData_congr
    (Cap.physical_congr (m.mono fun _ => And.left) (m.mono fun _ => And.right))⟩

lemma box [SecondAPI] [EdgeAPI] (r : Restore) {b : Box} {d} (h : b.ClosedPast d) :
    ∃ c : Cap, { b with c }.Past d ∧ Match b.c b.K b.v c ∧ EqOn b.c.d c.d b.K := by
  obtain ⟨d', eq, w, i⟩ := Closed.patch h
  obtain ⟨c, v, g, o, f, bottom⟩ := r i
  have m : Match b.c b.K b.v c :=
    ⟨Closed.shape h, fun hp => (v _ hp).mono fun _ e => ⟨e.sliced.self_of_nhds, e.cd_g, e.cd_Ω⟩, g, o⟩
  have a : Aligned 1 b.R c := by
    intro x l u
    have t : Together b.c c (tx 0 x) :=
      ⟨(bottom x (h.bottom.mpr u) (w x ⟨l, u⟩)).1, (bottom x (h.bottom.mpr u) (w x ⟨l, u⟩)).2⟩
    filter_upwards [h.aligned l u, t.1, t.2] with p e q s
    exact ⟨q.symm.trans e.1, s.symm.trans e.2⟩
  refine ⟨c, ⟨⟨?_, m.pastShape, h.bottom⟩, a⟩, m, eq.trans f⟩
  change Leg ∞ 1 b.R _ c b.K
  refine ⟨fun hp => v _ hp, zero_le_one, Closed.radius h, ?_, fun hx l => outer a ⟨l, h.bottom.mp hx⟩⟩
  intro x hx l
  have j := l.trans_lt (show b.R < 10 * b.R by linarith [h.radius])
  filter_upwards [h.inner hx l, continuous_rad.tendsto x (ge_mem_nhds j)] with y z u
  have hy := h.bottom.mpr u
  exact ⟨(m.omega hy).symm.trans z.1,
    (m.data hy (z.1.trans_ne one_ne_zero)).symm.trans z.2⟩

/-! ### Transfer of calibration

Use the transport guaranteed in the upgraded box. Since all coefficients
along the resulting trajectories are unchanged in the old one, we get
literally the same news from the old fields.
-/

structure Maps (b : Box) (c : Cap) : Prop extends Match b.c b.K b.v c where
  cal : { b with c }.PastCalibration

namespace Maps

variable {b : Box} {c : Cap}
def rhs (c : Cap) (z : ℝ × V 4 × ℝ) : V 4 × ℝ :=
  (z.2.2⁻¹ • Coord.gradUp c.g c.Ω z.2.1,
    -((c.g z.2.1)⁻¹ * Coord.hessian c.g c.Ω z.2.1).trace / 4)

lemma good (b : Box) : b.gen.Good := odeC_good _

variable (m : Maps b c)
include m

lemma rhs_eq {z : ℝ × V 4 × ℝ} (hp : z.2.1 ∈ b.K) : rhs b.c z = rhs c z := by
  unfold rhs
  rw [m.gradUp hp, m.hess hp, m.metric hp]

lemma reg {z : ℝ × V 4 × ℝ} (hp : z.2.1 ∈ b.K) (s : z.2.2 ≠ 0) :
    ContDiffAt ℝ 1 (rhs b.c) z := by
  have g := m.old.g hp
  have met : Coord.IsMetricAt ∞ b.c.g z.2.1 :=
    ⟨g.metric, (m.old.reg hp).mono fun _ q => q.sliced.isSymm, g.sliced.det_ne⟩
  have h := (g.metric.matrix_inv g.sliced.det_ne).matrix_mul
    (met.hessian_contDiffAt (r := ∞) g.omega)
  have w := contDiffAt_matrix.mp h
  have p : ContDiffAt ℝ ∞ (fun z : ℝ × V 4 × ℝ => z.2.1) z := contDiffAt_id.snd.fst
  refine ContDiffAt.of_le (n := ∞) ?_ (by decide)
  exact ((contDiffAt_id.snd.snd.inv s).smul (g.cd_N.comp z p)).prodMk
    ((ContDiffAt.sum (fun i _ => (w i i).comp z p)).neg.div_const _)

lemma transport {u : ℝ} (hu : b.early ≤ u) {x : V 3} (hx : x ≠ 0) :
    b.cut u x = { b with c }.cut u x ∧
    b.scale u x = { b with c }.scale u x ∧ b.cut u x ∈ b.K := by
  let a := { b with c }
  let f := a.gen.flow a.early (a.rim x)
  have run := m.cal.runs hx hu
  have sol : b.gen.Sol f (uIcc b.early u) := by
    intro t ht
    have hp : (f t).1 ∈ b.K := run.2.2 _ (by rwa [uIcc_of_le hu] at ht)
    have s : 0 < (f t).2 := (m.cal.onScri hx
      (m.cal.runs hx (uIcc_of_le hu ▸ ht : t ∈ Icc b.early u).1)).2.2
    refine ⟨m.reg (z := (t, f t)) hp s.ne', ?_⟩
    change HasDerivWithinAt _ (rhs b.c (t, f t)) _ _
    rw [m.rhs_eq hp]
    exact ((good a).sol_segment run.2.1 t ht).2
  have e := (good b).eq_of_sol isPreconnected_uIcc sol left_mem_uIcc right_mem_uIcc
  rw [show f b.early = b.rim x from a.gen.flow_self ..] at e
  unfold Box.cut Box.scale
  rw [e]; exact ⟨rfl, rfl, run.2.2 _ (right_mem_Icc.mpr hu)⟩

lemma moves {u : ℝ} (hu : b.early ≤ u) {x : V 3} (hx : x ≠ 0) :
    b.cut u =ᶠ[𝓝 x] { b with c }.cut u :=
  (continuousAt_id.eventually_ne hx).mono fun _ hy => (m.transport hu hy).1

lemma transv {u : ℝ} (hu : b.early ≤ u) {x : V 3} (hx : x ≠ 0) :
    b.transverse u x = { b with c }.transverse u x := by
  unfold Box.transverse
  congr 1
  funext v
  obtain ⟨e, f, hp⟩ := m.transport hu hx
  have d i := (m.moves hu hx).pd_eq (i := i)
  simp only [Box.IsTransverse, f, d, ← e, m.metric hp, m.deriv hp]

lemma shear [SecondAPI] {p : V 4} (n : sp p ≠ 0) :
    b.shear p = { b with c }.shear p := by
  have hx : dir (sp p) ≠ 0 := mt dir_eq_zero.mp n
  simp only [Box.shear, show { b with c }.early = b.early from rfl]
  split
  · rfl
  rename_i h
  have hu := le_of_not_gt h
  obtain ⟨_, f, hp⟩ := m.transport hu hx
  rw [f, m.transv hu hx, second_eq _ _ (m.metric hp) (m.christ hp),
    Coord.second_congr .rfl (m.moves hu hx)]

lemma news [SecondAPI] {p : V 4} (n : sp p ≠ 0) :
    b.news p = { b with c }.news p := by
  have e : b.shear =ᶠ[𝓝 p] { b with c }.shear :=
    (continuous_sp.continuousAt.eventually_ne n).mono (fun _ h => m.shear h)
  exact e.pd_eq

lemma wave [SecondAPI] :
    b.wave .past = { b with c }.wave .past := by
  unfold Box.wave
  congr 1
  funext q
  have n : sp (cylMap q) ≠ 0 := by
    rw [cylMap, sp_tx]
    intro h
    have e : q.2.1 ⬝ᵥ q.2.1 = 1 := q.2.2
    simp [h] at e
  have e : b.news =ᶠ[𝓝 (cylMap q)] { b with c }.news :=
    (continuous_sp.continuousAt.eventually_ne n).mono (fun _ h => m.news h)
  unfold Tangent.radiation
  exact congrArg (fun x => _ • pull x _) e.pd_eq

end Maps

theorem finish [SecondAPI] [EdgeAPI] [Box.NewsAPI] (r : Restore) : ClosedPastTheory := by
  constructor
  intro b d h
  obtain ⟨c, p, m, w⟩ := box r h
  have a : Maps b c := ⟨m, Box.NewsAPI.past_calibration p⟩
  exact ⟨c, p, m.metric, m.omega, w, fun _ _ hx => a.news (by rwa [sp_tx]), a.wave⟩

end
/-!
# Restore the solution near a closed quiet box

Same CEFE evolution and recovery as `Quiet.Evolve`. Here we apply the
compact-set perturbative evolution lemma with a small twist: the reference
solves the equations on K but possibly not on any neighborhood. Consider
the forcing needed to make it a solution on a neighborhood. As perturbation
use **the same forcing shifted inwards**, hence now zero on a neighborhood
(`Shape.push_core`). Keep the original gauge and bottom trace. Thus the
output agrees *exactly* on K, by domain-of-dependence uniqueness.

Remaining details are about restoring from the reduced system and keeping
the matching germ on the static shelf.

This is also related to `Quiet.Evolve`'s extension through the bottom by
advancing the forcing.
-/

section
open _root_.Set _root_.Filter Cartan CEFE PDE Quiet Quiet.Evolve
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

variable {c : Cap} {K : Set (V 4)} {v p : V 4} {x : V 3}
    {S : VarSymSystem EParam SplitSp} {u : V 4 → SplitSp}

/-! ### Reference -/

structure Base (c : Cap) (p : V 4) : Prop extends Evolve.Reg 6 (makeVac c) p where
  made : Made (makeVac c) c p
  exact : Exact (makeVac c) 0 p 0

namespace Input

variable (i : Input c K v)
include i

lemma sliced (hp : p ∈ K) : ∀ᶠ q in 𝓝 p, Sliced (c.g q) :=
  (i.reg hp).mono fun _ => Good.sliced

variable [BridgeAPI]

lemma cd (hp : p ∈ K) : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ (makeVac c) q := by
  filter_upwards [i.reg hp, i.regular hp, (i.sliced hp).eventually_nhds] with q g d s
  exact cd_makeVac g.metric g.omega d s

lemma ready (hp : p ∈ K) : ∀ᶠ q in 𝓝 p, ∀ k, Evolve.Reg k (makeVac c) q := by
  filter_upwards [i.cd hp, i.sliced hp] with q d s
  exact fun _ => ⟨contDiffAt_infty.mp d _, makeVac_timeFrame s⟩

lemma base (hp : p ∈ K) : Base c p := by
  suffices t : Made (makeVac c) c p ∧ Exact (makeVac c) 0 p 0 from
    ⟨(i.ready hp).self_of_nhds _, t.1, t.2⟩
  refine makeVac_exact ((i.g hp).metric.of_le (by decide))
    ((i.g hp).omega.of_le (by decide))
    ((i.regular hp).self_of_nhds.of_le (by decide)) (i.sliced hp) ?_
  refine closure_mono (interior_maximal ?_ i.core_open) (i.close hp)
  intro q hq
  have s := (i.g (interior_subset hq.1)).sliced
  obtain ⟨r, d⟩ := i.equations hq
  exact (physEq_zero_iff s.isSymm s.det_ne).mpr ⟨hq.2.ne', d, by rw [r, mul_zero, zero_smul]⟩

lemma near (hp : p ∈ K) (h : AtVac c p) : ∀ᶠ q in 𝓝 p, Base c q := by
  filter_upwards [i.ready hp, h] with q r v
  obtain ⟨m, e⟩ := makeVac_of_vacuum (v.of_le (by decide))
  exact ⟨r _, m, e⟩

end Input

/-! ### Reduced solution -/

lemma Input.push_strong (i : Input c K v) {e : ℕ → ℝ} (t : Tendsto e atTop (𝓝 0))
    (hp : p ∈ K) {k : ℕ} :
    StrongAt True k atTop (fun n => push c (e n)) id p := by
  have a : StrongAt True k atTop (fun n _ => e n) (fun _ => (0 : ℝ)) p :=
    ⟨Eventually.of_forall fun _ => tendsCAt_const t, fun _ => Eventually.of_forall fun _ =>
      contDiffAt_const⟩
  have b := a.prodMk (StrongAt.fixed (f₀ := id) (Eventually.of_forall fun _ => contDiffAt_id))
  have r : ∀ᶠ z in 𝓝 ((0 : ℝ), p), ContDiffAt ℝ ∞ (Function.uncurry (push c)) z := by
    filter_upwards [continuous_snd.continuousAt.eventually (i.reg hp)] with z g
    exact contDiffAt_id.snd.add (contDiffAt_id.fst.smul (g.cd_kick.comp z contDiffAt_id.snd))
  exact (b.andThen (StrongAt.fixed r)).congr_limit (Eventually.of_forall fun _ => push_zero)

def gau (c : Cap) := Evolve.gauge (makeVac c)
def Y (c : Cap) (u : V 4 → SplitSp) := raw (decode u (gau c))

structure Run (c : Cap) (K : Set (V 4)) (v : V 4)
    (S : VarSymSystem EParam SplitSp) (u : V 4 → SplitSp) : Prop extends Input c K v where
  reduction : IsReduction S
  smooth {p : V 4} : p ∈ K → ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ (Y c u) q
  solved {p : V 4} : p ∈ K → ∀ᶠ q in 𝓝 p, Solved 6 S (gau c) u q 0
  data {x : V 3} : tx 0 x ∈ K → ∀ᶠ y in 𝓝 x, u (tx 0 y) = Evolve.state (makeVac c) (tx 0 y)

variable [BridgeAPI] [EvolutionAPI]

lemma Input.run [DivAPI] [VarSymAPI] (i : Input c K v) (hs : IsReduction S) :
    ∃ u, Run c K v S u := by
  obtain ⟨e, _, pos, t⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let z := makeVac c
  have d x (hx : tx 0 x ∈ K) : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (cutSp z 0) y :=
    ((time_slice.tendsto x).eventually (i.cd hx)).mono fun _ => cd_cutSp
  have g p (hp : p ∈ K) : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ (gau c) q := by
    filter_upwards [i.ready hp] with q r
    exact contDiffAt_infty.mpr fun k => (r k).cd_gauge.of_le (by simp)
  have f p (hp : p ∈ K) : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ (residual S z) q := by
    filter_upwards [i.ready hp] with q r
    exact contDiffAt_infty.mpr fun k => ((r k).cd_resid hs).of_le (by simp)
  obtain ⟨u, a⟩ := solve_family le_rfl ⟨id,tendsto_id⟩ hs i.compact (fun _ hp => (i.base hp).toReg)
    (fun _ hx => StrongAt.fixed (d _ hx)) (fun _ hp => StrongAt.fixed (g _ hp))
    (fun _ hp => (i.push_strong t hp).andThen (StrongAt.fixed (f _ hp)))
  let P n q := ContDiffAt ℝ ∞ (Y c (u n)) q ∧
    Solved 6 S (gau c) (u n) q (residual S z (push c (e n) q))
  obtain ⟨U, m, r⟩ := Buffer.select (P := P) i.compact
    (fun _ hp => ((a.strong _ hp).smooth trivial).and (a.solved _ hp))
  obtain ⟨_, h, b⟩ := Buffer.select_bottom (P := fun n x =>
    u n (tx 0 x) = Evolve.state z (tx 0 x)) i.compact a.data
  have t' : Tendsto e atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨t, Eventually.of_forall pos⟩
  obtain ⟨n, a', b', j⟩ := (r.and (b.and (t'.eventually i.push_core))).exists
  refine ⟨u n, i, hs, ?_, ?_, ?_⟩
  · intro p hp
    filter_upwards [nhds_le_nhdsSet hp m] with q hq using (a' q hq).1
  · intro p hp
    have s : ContinuousAt (push c (e n)) p :=
      continuousAt_id.add ((continuousAt_const (y := e n)).smul (i.g hp).cd_kick.continuousAt)
    filter_upwards [nhds_le_nhdsSet hp m, s (mem_interior_iff_mem_nhds.mp (j p hp).1)] with q hq hk
    have l := i.base hk
    rw [← l.toReg.zero hs l.exact]
    exact (a' q hq).2
  · intro x hx
    filter_upwards [(time_slice.tendsto x) (nhds_le_nhdsSet hx h)] with y hy using b' y hy

/-! ### Agreement -/

variable [DivAPI]

omit [BridgeAPI] in
lemma unique (hs : IsReduction S) (d : Depends c.g K {p | p 0 = 0})
    (b : ∀ p ∈ K, Base c p)
    (t : ∀ p ∈ K, Solved 6 S (gau c) u p 0)
    (s : ∀ x, tx 0 x ∈ K → u (tx 0 x) = Evolve.state (makeVac c) (tx 0 x)) :
    EqOn (Evolve.state (makeVac c)) u K := by
  have g p (hp : p ∈ K) := (b p hp).toReg
  intro p hp
  refine S.unique (p := param (gau c)) d ?_
    (fun _ h => (g _ h).cd_param.of_le (by decide))
    (fun _ h => (g _ h).cd_state.of_le (by decide))
    (fun _ h => (t _ h).cd.of_le (by decide))
    (fun _ h => (g _ h).dom hs) (fun _ h => (t _ h).dom) ?_
    (fun _ h => ((g _ h).zero hs (b _ h).exact).trans (t _ h).eqn.symm) ?_ p hp
  · intro q h; rw [← (b q h).made.metric]; exact (g _ h).frame.sliced
  · intro q h
    have e : c.g q = (decode (Evolve.state (makeVac c)) (Evolve.gauge (makeVac c)) q).metric := by
      rw [Evolve.reference]; exact (b q h).made.metric.symm
    rw [e]
    intro w
    exact hs.causal (param (gau c) q) _ ((g _ h).dom hs) w
  · rintro q ⟨h, z : q 0 = 0⟩
    rw [← show tx 0 (sp q) = q by rw [← z, tx_sp]] at h ⊢
    exact (s _ h).symm

omit [BridgeAPI] [EvolutionAPI] [DivAPI] in
lemma agree_raw (b : Base c p)
    (e : Evolve.state (makeVac c) =ᶠ[𝓝 p] u) : makeVac c p = Y c u p := by
  have a : (fun q => (makeVac c q).toSplit) =ᶠ[𝓝 p] decode u (gau c) := by
    rw [← Evolve.reference]
    exact e.mono fun q h => congrArg (fun w => SplitSp.decode w _) h
  have d : parts (fun q => (makeVac c q).toSplit) p = parts (decode u (gau c)) p :=
    funext fun _ => a.pd_eq
  refine (raw_toSplit b.toReg.diff).symm.trans ?_
  unfold Y raw splitD
  rw [d, ← a.eq_of_nhds]

omit [BridgeAPI] [EvolutionAPI] [DivAPI] in
lemma agree_cap (b : Base c p) (e : makeVac c p = Y c u p) : Made (Y c u) c p :=
  ⟨by rw [← e, b.made.metric], by rw [← e, b.made.omega], by rw [← e, b.made.divided]⟩

omit [BridgeAPI] [EvolutionAPI] [DivAPI] in
lemma Shape.safe (h : Shape c K v) : Buffer.Safe c.g K :=
  ⟨h.compact, fun hp => (h.nonneg hp).1, fun hp t =>
    h.step hp t (h.g hp).sliced ((h.g hp).metric.of_le (by decide))
      ((h.g hp).omega.of_le (by decide))⟩

namespace Run
variable (r : Run c K v S u)
include r

lemma eq (hp : p ∈ K) : makeVac c p = Y c u p := by
  have d : Depends c.g K {p | p 0 = 0} := by
    refine Depends.forward r.compact fun q h => ?_
    rcases (r.safe.time h).eq_or_lt with t | t
    · exact Or.inr t.symm
    · exact Or.inl (r.safe.step h t)
  have e := unique r.reduction d (fun _ => r.base)
    (fun _ h => (r.solved h).self_of_nhds) (fun _ h => (r.data h).self_of_nhds)
  refine tendsto_nhds_unique_of_frequently_eq (r.cd hp).self_of_nhds.continuousAt.tendsto
    (r.smooth hp).self_of_nhds.continuousAt.tendsto ?_
  refine (mem_closure_iff_frequently.mp (r.close hp)).mono fun q hq =>
    agree_raw (r.base (interior_subset hq.1))
      (e.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.mp hq.1))

lemma made (hp : p ∈ K) : Made (Y c u) c p :=
  agree_cap (r.base hp) (r.eq hp)

variable [FinitePropagation]

lemma germ (hx : tx 0 x ∈ K) (h : AtVac c (tx 0 x)) :
    makeVac c =ᶠ[𝓝 (tx 0 x)] Y c u := by
  have b := r.near hx h
  have t : Tendsto sp (𝓝 (tx 0 x)) (𝓝 x) := by
    simpa only [sp_tx] using continuous_sp.tendsto (tx 0 x)
  let U := {q | Base c q ∧ Solved 6 S (gau c) u q 0 ∧
    u (tx 0 (sp q)) = Evolve.state (makeVac c) (tx 0 (sp q))}
  have m : U ∈ 𝓝 (tx 0 x) := b.and ((r.solved hx).and (t.eventually (r.data hx)))
  obtain ⟨L, n, s, d⟩ := Depends.germ (r.g hx).metric.continuousAt (r.g hx).sliced m
  have e := unique r.reduction d (fun _ h => (s h).1) (fun _ h => (s h).2.1)
    (fun _ h => by simpa only [sp_tx] using (s h).2.2)
  filter_upwards [b, (e.eventuallyEq_of_mem n).eventuallyEq_nhds] with q w eq
  exact agree_raw w eq

lemma together (hx : tx 0 x ∈ K) (h : AtVac c (tx 0 x)) :
    Together c (cap (Y c u)) (tx 0 x) := by
  have a := (r.near hx h).and (r.germ hx h)
  exact ⟨a.mono fun _ w => (agree_cap w.1 w.2).metric.symm,
    a.mono fun _ w => (agree_cap w.1 w.2).omega.symm⟩

/-! ### Restore full equations -/

lemma trace (hx : tx 0 x ∈ K) :
    ∀ᶠ y in 𝓝 x, Base c (tx 0 y) ∧ makeVac c (tx 0 y) = Y c u (tx 0 y) := by
  rcases (r.nonneg hx).2.eq_or_lt with z | z
  · have a := r.corner hx z.symm
    exact (time_slice.tendsto x).eventually ((r.near hx a).and (r.germ hx a))
  · have n : tx 0 x ≠ v := by rintro rfl; exact z.ne' r.Ω_zero
    filter_upwards [(time_slice.tendsto x).eventually (r.local_iff hx n),
      (time_slice.tendsto x) ((r.g hx).omega.continuousAt (le_mem_nhds z))] with y hy o
    have j := hy.mpr ⟨le_rfl, o⟩
    exact ⟨r.base j, r.eq j⟩

lemma full (hp : p ∈ K) : ∀ᶠ q in 𝓝 p, Exact (Y c u) 0 q 0 := by
  apply Evolve.restore (K := K) (v := fun q => ((gau c) q).v) _ _ _ _ hp
  · refine ⟨r.compact, r.safe.time, ?_⟩
    intro q h t
    unfold PastStep
    have e : (cap (raw (decode u (gau c)))).g q = c.g q := (r.made h).metric
    rw [e]
    exact r.safe.step h t
  · exact fun _ h => (r.solved h).mono fun _ a => a.reduced le_rfl r.reduction rfl
  · intro x hx
    filter_upwards [(r.trace hx).eventually_nhds] with y j
    have b := j.self_of_nhds.1
    exact (b.exact.cut b.toReg.diff).congr (j.mono fun _ h => congrArg Raw.spatial h.2)

lemma vacuum (hp : p ∈ K) : AtVac (cap (Y c u)) p := by
  let L := closure {p | (Y c u p).I.Ω ≠ 0}
  have z : p ∈ L := by
    refine closure_mono ?_ (r.close hp)
    intro q hq
    exact (r.made (interior_subset hq.1)).omega.trans_ne hq.2.ne'
  have j : ∀ᶠ q in 𝓝 p, q ∈ L ↔ (Y c u q).I ≠ 0 := by
    filter_upwards [(r.full hp).eventually_nhds, r.smooth hp] with q a d
    exact dense_iff (d.of_le (by decide)) a.self_of_nhds.det
      (a.mono fun _ e => by rw [e.eqn];rfl)
  have d := (r.smooth hp).self_of_nhds
  have w : ContinuousAt (fun q => (Y c u q).I) p := d.continuousAt.fst
  have n : L ∈ 𝓝 p := by
    filter_upwards [j, w.eventually_ne (j.self_of_nhds.mp z)] with q e h using e.mpr h
  have t : TimeFrame (Y c u p).cof := by rw [← r.eq hp]; exact (r.base hp).frame
  filter_upwards [r.smooth hp, (r.full hp).eventually_nhds, eventually_eventually_nhds.mpr n,
    (cd_rawcof d).continuousAt.eventually t.eventually] with q d' e l t'
  exact vacuum_of_exact d' (by decide) e t' l

end Run

variable [FinitePropagation] [VarSymAPI]

lemma restore_chart : Restore := by
  obtain ⟨S, hs⟩ := EvolutionAPI.reduction
  intro c K v i
  obtain ⟨u, r⟩ := i.run hs
  exact ⟨cap (Y c u), fun _ => r.vacuum, fun _ hp => (r.made hp).metric.symm,
    fun _ hp => (r.made hp).omega.symm, fun _ hp => (r.made hp).divided.symm,
    fun _ => r.together⟩

public theorem assemble [SecondAPI] [EdgeAPI] [Box.NewsAPI] : ClosedPastTheory :=
  finish restore_chart

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Hem.assemble

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Hem
