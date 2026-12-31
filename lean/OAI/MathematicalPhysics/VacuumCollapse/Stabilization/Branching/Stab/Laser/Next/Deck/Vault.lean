module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Edit
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.PanelAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierSobolev
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Deck

/-!
# A ball within the torus

On a shrinking deck, the central ball (radius `R`) is the chamber.
Outside, the state is extended canonically with a narrow stencil.
On the expanding deck we solve departure problems (zero data below
the rim) on the whole spatial torus. Their solutions already vanish
outside and near the boundary of the central ball, so are canonical
as well. Conversely, a canonical field vanishing below the rim just
in the central ball automatically does so everywhere.
-/

set_option autoImplicit false

public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Next

open Set Filter Branching.Ground SmoothBranching.Ground Branching.Ha SmoothBranching.Ha Branching.Micro SmoothBranching.Micro
open scoped Topology Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

variable {d : Deck} {q b : ℕ}

theorem west_shop (h : d.rate ≤ 0) : d.shop = d.vault := by
  rw [shop, ite_eq_left h]; rfl

theorem east_out (h : 0 < d.rate) : d.shop.out = univ :=
  ite_eq_right h.not_ge

theorem vault_out : d.vault.out ⊆ d.shop.out :=
  (le_or_gt d.rate 0).elim (fun h => (west_shop h).symm ▸ Subset.rfl)
    (fun h => (east_out h).symm ▸ subset_univ _)

theorem center_out : d.center ⊆ d.shop.out :=
  (subset_copies _).trans vault_out

namespace Firm

variable (hd : d.Firm q b) {t : ℝ} {x : V 3}
include hd

theorem inner_of_far (h : 0 < d.rate) (hx : d.R - 0.01 ≤ torRad x) (t : ℝ) :
    x ∈ d.shop.inner t := by
  change d.h _ < 0
  refine lt_of_not_ge fun hn => hx.not_gt (mem_ball.mp ?_)
  simpa only [sp_tx] using hd.contained h _ (le_trans (by linarith [hd.deep]) hn)

theorem cover_out (hx : x ∈ d.shop.out) (t : ℝ) :
    x ∈ ball d.R ∨ x ∈ d.shop.inner t := by
  rcases le_or_gt d.rate 0 with h|h
  · rw [west_shop h] at hx
    exact .inl hx
  rw [mem_ball]
  exact or_iff_not_imp_left.mpr fun h' => hd.inner_of_far h
    ((sub_le_self _ (by norm_num)).trans (not_lt.mp h')) _

variable [PanelAPI] [ParaPhysAPI]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : V 3 → E}

omit hd [ParaPhysAPI] in
theorem samples_outer (d : Deck) :
    ballStencil.Samples (outer (d.R - 0.01)) (ball d.R)ᶜ := by
  refine PanelAPI.forBall.1.samples (tor_outer _) ?_
  intro x hx y hy
  rw [mem_compl_iff, mem_ball, not_lt] at hx
  rw [Metric.mem_ball, dist_eq_norm] at hy
  rw [mem_outer]
  linarith only [hx, hy, (abs_le.mp ((abs_torRad_sub_le y x).trans (rad_le_two _))).1]

private theorem canon_e (h : 0 < d.rate) (hp : TPer f) (hc : ContDiff ℝ 5 f)
    (hs : d.shop.Safe t f) : d.vault.Canon f :=
  (samples_outer d).extendPhys_eq (by norm_num)
    (tor_mem_sob (k := 5) hp hc (by norm_num : (5:ℝ) ≤ _))
    (fun _ hx => hs _ (hd.inner_of_far h (mem_outer.mp hx).le _))

theorem canon_vault (hp : TPer f) (hc : ContDiff ℝ 5 f)
    (hs : d.shop.Safe t f) (h : d.shop.Canon f) :
    d.vault.Canon f := by
  rcases le_or_gt d.rate 0 with hw | he
  · rwa [← west_shop hw]
  · exact hd.canon_e he hp hc hs

omit hd [PanelAPI] in
theorem canon_shop (hp : TPer f) (hc : ContDiff ℝ 5 f)
    (h : d.vault.Canon f) : d.shop.Canon f := by
  rcases le_or_gt d.rate 0 with hw | he
  · rwa [west_shop hw]
  · unfold Shop.Canon Shop.cut
    rw [east_out he]
    exact funext fun x => (Shop.inward_univ _).eqOn_extendPhys (by norm_num)
      (tor_mem_sob (k := 5) hp hc (by norm_num : (5:ℝ) ≤ _)) (mem_univ x)

open Classical in
theorem safe_of_ball (hp : TPer f) (hc : ContDiff ℝ 5 f)
    (hv : d.vault.Canon f) (hz : ∀ x ∈ ball d.R, x ∈ d.shop.inner t → f x = 0) :
    d.shop.Safe t f := by
  rcases le_or_gt d.rate 0 with h | h
  · exact fun x hx => hz x
      (by simpa [sp_tx] using hd.inside h _ ((show d.h _ < 0 from hx).le.trans (by norm_num))) hx
  let g := (ball d.R).indicator f

  have gs : d.shop.Safe t g := by
    intro x hx
    by_cases xm : x ∈ ball d.R
    · exact (indicator_of_mem xm f).trans (hz x xm hx)
    · exact indicator_of_notMem xm f
  have gp : TPer g := by
    intro x k
    have e : x + grid k ∈ ball d.R ↔ x ∈ ball d.R := add_grid_mem_copies ..
    by_cases xm : x ∈ ball d.R
    · simp only [g, indicator_of_mem xm, indicator_of_mem (e.mpr xm), hp x k]
    · simp only [g, indicator_of_notMem xm, indicator_of_notMem (e.not.mpr xm)]
  have gc : ContDiff ℝ 5 g := by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases xm : x ∈ ball d.R
    · exact hc.contDiffAt.congr_of_eventuallyEq
        (((tor_ball _).isOpen.eventually_mem xm).mono fun _ hy => indicator_of_mem hy f)
    have xo : x ∈ outer (d.R - 0.01) :=
      mem_outer.mpr ((sub_lt_self _ (by norm_num)).trans_le (not_lt.mp (mem_ball.not.mp xm)))
    exact (contDiffAt_const (c := (0:E))).congr_of_eventuallyEq
      (((tor_outer _).isOpen.eventually_mem xo).mono fun _ hy =>
        gs _ (hd.inner_of_far h (mem_outer.mp hy).le _))
  have eq : g = f := (hd.canon_e h gp gc gs).symm.trans
    (((PanelAPI.forBall.2 _ hd.radius).extendPhys_indicator hp hc.continuous).trans hv)
  exact eq ▸ gs

end Firm

variable {j : ℕ} {u : State}

theorem at_five (hu : (Iso j univ).mem u) (le : 6 ≤ j) (t : ℝ) :
    ContDiff ℝ 5 (u t) :=
  (Iso_class (k := 5) (Iso_of_le hu.choose_spec le) isOpen_univ).space (mem_univ t)

variable [ParaPhysAPI]

theorem Ext.canon_shop (hu : d.Ext j u) (le : 6 ≤ j) (t : ℝ) : d.shop.Canon (u t) :=
  Firm.canon_shop (hu.per _ trivial) (at_five hu.iso le t) (hu.canon t)

namespace Firm

variable [PanelAPI] (hd : d.Firm q b)
include hd

theorem of_shadow (hu : d.Ext j u) (le : 6 ≤ j) (h : EqOn u.uncurry 0 d.shadow) :
    d.Vanishes u := by
  intro t
  refine hd.safe_of_ball (hu.per _ trivial) (at_five hu.iso le t) (hu.canon t) ?_
  rintro x ⟨k,hk⟩ hx
  rw [← hu.per t trivial x k, ← uncurry_tx u]
  exact h ⟨by simpa [field, center] using hk, (hd.height.per t x k).trans_lt hx⟩

theorem ext_of_fits (hu : (Iso j univ).mem u) (hp : u.Per univ)
    (hf : d.shop.FitsOn univ u) (le : 6 ≤ j) : d.Ext j u :=
  ⟨hu, hp, fun t => hd.canon_vault (hp _ trivial) (at_five hu le t)
    (hf _ trivial).1.2 (hf _ trivial).1.1⟩

end Firm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Deck
