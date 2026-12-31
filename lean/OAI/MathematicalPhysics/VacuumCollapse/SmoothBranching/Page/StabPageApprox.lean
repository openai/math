module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Page.StabPageGauge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Weyl.Vertical
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecBasic

/-!
# The tape alphabet

Interface to elementary band-limited tape. Approximation in the seminorm
through order μ (so in particular through Page.cost in use). This is possible
because the built tape has the extra μ moments. The approximant needn't be
Built—in particular we drop longitudinal compact support. It does have all
moments (and band support) and we can keep any slightly enlarged footprint.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Page

set_option autoImplicit false
public section
noncomputable section

open Weyl Feas Ultra
open scoped FastInstances Weyl.Fast

@[expose] def Band (B : ℝ) (p : Page) : Prop :=
  ∀ x ∈ tsupport (vertHat p), B⁻¹ ≤ |x 0| ∧ |x 0| ≤ B

class Alphabet where
  Simple : Page → Prop

export Alphabet (Simple)

class Copy [Alphabet] : Prop where
  approx {p : Page} {θ : Turf} {R R' : ℝ} (hp : Built θ p) (h : In R p)
    (hR : 0 < R) (hr : R < R') {ε : ℝ} (he : 0 < ε) :
    ∃ q : Page, In R' q ∧ size θ.μ (q - p) < ε ∧ Simple q ∧ ∃ B > 0, Band B q
  zero : Simple 0
  evalHat {P : Plan} {W : Work} {p : Hy Page} (hp : Ev (Simple p))
    (hs : Std P.stage p) {x : Var (V 3)} :
    Comp P W x → Comp P W (vertHat p x)
  evalHatDV {P : Plan} {W : Work} {p : Hy Page} (hp : Ev (Simple p))
    (hs : Std P.stage p) {N : Hy ℕ} (hN : Std P.stage N) {x : Var (V 3)} :
    Comp P W x → Comp P W (vertHat (Dv N p) x)
  eval {P : Plan} {W : Work} {p : Hy Page} (hp : Ev (Simple p))
    (hs : Std P.stage p) {x : Var (V 3)} :
    Comp P W x → Comp P W (p x)

variable {B B' R : ℝ} {p q : Page}

@[simp] theorem putV_mem_ann (x t) : putV x t ∈ ann R ↔ x ∈ ann R := by simp [ann]

theorem In.tsupp_hat (h : In R p) :
    tsupport (vertHat p) ⊆ ann R := by
  refine closure_minimal (fun x hx => ?_) (isClosed_ann _)
  by_contra hn
  have zero (t) : p (putV x t) = 0 := by
    by_contra ne
    exact hn ((putV_mem_ann _ _).mp (h ne))
  apply hx
  funext i
  simp [vertHat_apply_apply, zero]

theorem in_of_hat (h : Function.support (vertHat p) ⊆ ann R) : In R p := by
  intro x hx
  by_contra hn
  have zero (t) : vertHat p (putV x t) = 0 := by
    by_contra ne
    exact hn ((putV_mem_ann _ _).mp (h ne))
  apply hx
  rw [← vertSyn_vertHat p, vertSyn_apply]
  simp [zero]
  rfl

theorem Band.mono (hp : Band B p) (h : 0 < B) (hle : B ≤ B') : Band B' p :=
  fun x hx => ⟨(inv_anti₀ h hle).trans (hp x hx).1, (hp x hx).2.trans hle⟩

@[simp] theorem band_zero (B) : Band B 0 := by simp [Band, show ⇑(0 : FProfile (Fin 2)) = 0 from rfl]

theorem Band.add (hp : Band B p) (hq : Band B q) : Band B (p + q) := by
  intro x hx
  rw [map_add] at hx
  exact (tsupport_add _ _ hx).elim (hp x) (hq x)

theorem Band.smul (hp : Band B p) (a : ℝ) : Band B (a • p) := by
  intro x hx
  rw [map_smul] at hx
  exact hp x (tsupport_smul_subset_right (fun _ => a) _ hx)

theorem Band.neg (hp : Band B p) : Band B (-p) := by simpa using hp.smul (-1)

theorem Band.sub (hp : Band B p) (hq : Band B q) : Band B (p - q) :=
  sub_eq_add_neg p q ▸ hp.add hq.neg

theorem band_sum {ι : Type*} {s : Finset ι} {p : ι → Page}
    (hp : ∀ i ∈ s, Band B (p i)) : Band B (∑ i ∈ s, p i) :=
  Finset.sum_induction _ (Band B) (fun _ _ => Band.add) (band_zero B) hp

theorem Band.dv (hp : Band B p) (n : ℕ) : Band B (Dv n p) :=
  fun x hx => hp x (tsupport_vertHat_Dp _ _ hx)

theorem Band.compact (hp : Band B p) (h : In R p) :
    HasCompactSupport (vertHat p) := by
  refine (isCompact_closedBall (0 : V 3) (max R B)).of_isClosed_subset
    (isClosed_tsupport _) (fun x hx => ?_)
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonempty]
  exact Fin.cases ((hp x hx).2.trans (le_max_right ..)) (fun i =>
    ((pi_norm_le_iff_of_nonempty _).mp (h.tsupp_hat hx).2 i).trans (le_max_left ..))

theorem Band.mom (hp : Band B p) (h : In R p) (hB : 0 < B) (n : ℕ) :
    Mom n p :=
  mom_of_band (hp.compact h) (fun x hx =>
    abs_pos.mp ((inv_pos.mpr hB).trans_le (hp x hx).1)) _

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Page
