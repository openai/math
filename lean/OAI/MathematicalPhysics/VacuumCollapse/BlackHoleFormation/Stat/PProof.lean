module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.Plane.PAPI
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.Plykin.PRobust
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.Plykin.PQuotient
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.Plykin.PCatProof
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.Plykin.PSuspend

/-!
# Completion of Plykin construction

We pass from one-turn estimates to the realization properties for drives
and assemble the construction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

section
namespace Plykin
open Plane

section Reduction
/-!
## Reduction from stable target to trap-plane dynamics

Lift the periodically repeated cycle as well as the actual drive.
Closeness with summable errors is preserved. Locally after a bi-Lipschitz
coordinate change, costs are preserved exactly.

We also transfer short-range shadowing to an interior patch where the
uniform partner property holds. Every orbit starting in the disk enters
this patch except for finitely many starts.
-/

namespace Stable

variable {τ : Trap} {T : Target} {Q : Pt → DiskPt} {L : Turn DiskPt → Turn Pt}
  {c d : Drive DiskPt}

lemma allowed (hd : T.Suitable d) (n) : Allowed T.turn T.tol (d n) :=
  ⟨hd.regular n, hd.near n⟩

lemma onPattern (hc : T.Pattern c) (n) : Allowed T.turn T.tol (c n) := by
  obtain ⟨a, hn⟩ := hc.near n
  have h := (half_lt_self T.tol_pos).le
  exact ⟨⟨fun x hx ↦ ((hc.regular n).smooth x hx).of_le (by decide),
          fun x hx ↦ ((hc.regular n).cost x hx).of_le (by decide)⟩,
         a, fun x hx ↦ (hn.map x hx).trans h, fun x hx ↦ (hn.deriv x hx).trans h,
         fun x hx ↦ (hn.cost x hx).trans h⟩

lemma mem {p} (hp : τ.Inside p) : p ∈ τ.S := hp (Metric.mem_closedBall_self τ.pos.le)

lemma inside_open (τ : Trap) : IsOpen {p | τ.Inside p} := by
  refine isOpen_iff_mem_nhds.mpr fun p (hp : τ.Inside p) ↦ ?_
  have ht : ∀ᶠ x in 𝓝 p, ∀ y ∈ Metric.closedBall (0:Pt) τ.δ, y+x ∈ τ.S :=
    tube (isCompact_closedBall _ _) fun y hy ↦
      (continuous_snd.add continuous_fst).continuousAt (τ.openS.mem_nhds (hp (by
        change y + p ∈ Metric.closedBall p τ.δ
        rwa [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_right,
          ← mem_closedBall_zero_iff])))
  exact ht.mono fun x hx z hz ↦ sub_add_cancel z x ▸ hx (z-x)
    (mem_closedBall_zero_iff.mpr ((dist_eq_norm ..).symm.trans_le hz))

lemma inside_marker (τ : Trap) : τ.Inside (0, -50) := by
  intro p hp
  have hd : dist p (0, -50) ≤ 1/1000 := (Metric.mem_closedBall.mp hp).trans τ.small
  have h₁ : |p.1 - 0| ≤ 1/1000 := (le_max_left _ _).trans hd
  have h₂ : |p.2 - -50| ≤ 1/1000 := (le_max_right _ _).trans hd
  apply τ.marker₁
  rw [sub_zero] at h₁
  exact ⟨abs_le.mp (h₁.trans (by norm_num)),
    by rw [← Real.closedBall_eq_Icc]; exact h₂.trans (by norm_num)⟩

-- Choose launches inside; almost every orbit is eventually eligible.

variable (h : Stable T.turn T.tol τ Q L)
include h

lemma upstairs (hd : T.Suitable d) {p} (hp : p ∈ τ.S) (n : ℕ) :
    Drive.orbit (L ∘ d) n p ∈ τ.S ∧ Q (Drive.orbit (L ∘ d) n p) = d.orbit n (Q p) := by
  induction n with
  | zero => exact ⟨hp, rfl⟩
  | succ n ih =>
    have ha := allowed hd n
    exact ⟨mem ((h.fits ha).maps _ ih.1),
      (h.semiconj ha _ ih.1).trans (congrArg (d n).go ih.2)⟩

lemma step (hd : T.Suitable d) (n : ℕ) :
    MapsTo (d n).go (Q '' τ.S) (Q '' {p | τ.Inside p}) := by
  rintro _ ⟨p, hp, rfl⟩
  have ha := allowed hd n
  exact ⟨_, (h.fits ha).maps p hp, h.semiconj ha p hp⟩

lemma geometry (shadow : Shadow) : T.Geometry (Q '' {p | τ.Inside p}) := by
  refine ⟨fun _ hd n ↦ h.inward (allowed hd n),
    ⟨_, _, inside_marker τ, rfl⟩, ?_,
    image_subset_iff.mpr (fun p hp ↦ h.inside p (mem hp)), ?_, ?_, ?_⟩
  · rw [isOpen_iff_mem_nhds]
    rintro _ ⟨p, hp, rfl⟩
    rw [← (h.regularQ p (subset_closure (mem hp))).map_nhds]
    exact image_mem_map ((inside_open τ).mem_nhds hp)
  · intro d hd
    exact (h.finite d (allowed hd)).subset fun x hx ↦ ⟨hx.1, fun n hn ↦
      hx.2 (n+1) (h.step hd n hn)⟩
  · exact fun _ hd n _ hx ↦ h.step hd n (image_mono (fun _ hp ↦ mem hp) hx)
  · intro ε he
    have hs : Repeats τ.S := fun _ hl _ hp ↦ τ.translate hp hl
    obtain ⟨u, hpos, hsmall, hpair⟩ := ((eventually_mem_nhdsWithin (s := Ioi (0:ℝ))).and
      (((eventually_le_nhds (half_pos τ.pos)).and (h.repeated.local_pair hs h.regularQ he))
       |>.filter_mono nhdsWithin_le_nhds)).exists
    change 0 < u at hpos
    obtain ⟨δ, hdp, hdl⟩ := exists_between (mul_pos hpos hpos)
    refine ⟨δ, hdp, ?_⟩
    rintro d hd _ ⟨p, hp, rfl⟩
    have hw : |p.2 + u - p.2| = u := by rw [add_sub_cancel_left, abs_of_pos hpos]
    obtain ⟨q, hq, hq₂, hshadow⟩ := shadow τ (L ∘ d) (fun n ↦ h.fits (allowed hd n)) p hp
      (p.2 + u) (hw.trans_le hsmall)
    rw [hw] at hshadow
    refine ⟨Q q, h.inside q hq, ?_, fun n ↦ ?_⟩
    · rw [dist_comm]
      have hdist : u ≤ dist q p := by
        rw [← hw, ← hq₂]
        exact le_max_right _ _
      exact hdl.trans_le ((mul_le_mul_of_nonneg_left hdist hpos.le).trans
        (hpair q hq p (mem hp) (hshadow 0)).2)
    · obtain ⟨hpn, hep⟩ := h.upstairs hd (mem hp) n
      obtain ⟨hqn, heq⟩ := h.upstairs hd hq n
      rw [← hep, ← heq, dist_comm]
      exact (hpair _ hqn _ hpn (hshadow n)).1

-- Lift the model; actual drives follow with summable errors.

lemma liftPattern (hc : T.Pattern c) :
    Model τ (L ∘ c) ∧ ∃ k : ℕ, 0 < k ∧ Function.Periodic (L ∘ c) k := by
  obtain ⟨k, hk, hper⟩ := hc.periodic
  have hall : ∀ᶠ C in atTop, ∀ n ∈ Iio k, ModelTurn τ ((L ∘ c) n) C :=
    (eventually_all_finite (finite_Iio k)).mpr fun n _ ↦
      eventually_atTop.2 (h.model (onPattern hc n) (hc.regular n))
  obtain ⟨C, hC, hm⟩ := ((eventually_ge_atTop 1).and hall).exists
  refine ⟨⟨C, hC, fun n ↦ ?_⟩, k, hk, hper.comp L⟩
  rw [← (hper.comp L).map_mod_nat n]
  exact hm _ (Nat.mod_lt n hk)

lemma liftClose (hc : T.Pattern c) (hf : T.Follows d c) :
    ∃ o, Close τ (L ∘ d) (L ∘ c) o :=
  let ⟨o, _, hs, herr⟩ := hf.error
  let ⟨C, _, hcmp⟩ := h.compare
  ⟨o, _, hs.mul_left C, fun n ↦
    hcmp (allowed hf.toSuitable n) (onPattern hc _) (herr n)⟩

lemma realizes : Realization := by
  intro shadow
  refine ⟨T, _, h.geometry shadow, fun c hc ↦ ?_⟩
  obtain ⟨hm, hper⟩ := h.liftPattern hc
  refine ⟨τ, L ∘ c, hm, hper, ?_⟩
  rintro d hf _ ⟨p, hp, rfl⟩
  obtain ⟨o, hclose⟩ := h.liftClose hc hf

  obtain ⟨ξ, hr, he, _, hξ⟩ := (h.regularQ p (subset_closure (mem hp))).to_one.inverse
  have hi : τ.Inside (ξ (Q p)) := he.symm ▸ hp
  have hu := (hr.cont.eventually (τ.openS.eventually_mem (mem hi))).and hξ
  obtain ⟨C, hC, _, hV, hb⟩ := hr.bilip
  refine ⟨_, o, hclose, ξ, C, _, inter_mem hV hu, hC,
    fun x hx y hy ↦ hb x hx.1 y hy.1, hr.smooth, hr.map_nhds, hi, ?_⟩
  rintro x ⟨-, hx, hq⟩ n
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  nth_rw 1 [← hq]
  rw [Drive.tick, ← (h.upstairs hf.toSuitable hx j).2]
  exact (h.cost _ _).symm

end Stable

end Reduction

end Plykin
end

namespace Plane
open Plykin

public theorem realization : Realization := by
  obtain ⟨_, hq⟩ := projects
  obtain ⟨_, _, hc⟩ := cat
  obtain ⟨_, hs, _, _, he⟩ := descend hc hq
  obtain ⟨_, T, hr⟩ := suspend hs he
  obtain ⟨ε, hε, _, _, hst⟩ := robust hr
  exact Stable.realizes (T := { T with tol := ε, tol_pos := hε }) hst

end Plane

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat
