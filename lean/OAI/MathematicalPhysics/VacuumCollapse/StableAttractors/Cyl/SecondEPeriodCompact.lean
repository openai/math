module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoords
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas

-- internal

/-!
# Compact modulo time shifts

A small tool for compactness/maximization on the cylinders.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

set_option autoImplicit false

open Set

variable {L : ℝ} {s t : Set (X 4)}

/-- Periodic set with compact restriction to the (closed) fundamental time block. -/
structure PeriodCompact (L : ℝ) (s : Set (X 4)) : Prop where
  pos : 0 < L
  periodic : Periodic (fun x => x ∈ s) L
  compact : IsCompact (s ∩ {x | x 0 ∈ Icc 0 L})

theorem slip_time (hL : 0 < L) (t : ℝ) :
    ∃ m : ℤ, t + m*L ∈ Icc 0 L := /-impl-/ by
  obtain ⟨m, hm, _⟩ := existsUnique_add_zsmul_mem_Ico hL t 0
  rw [zero_add, zsmul_eq_mul] at hm
  exact ⟨m, Ico_subset_Icc_self hm⟩

theorem Periodic.closure_mem (hp : Periodic (fun x => x ∈ s) L) :
    Periodic (fun x => x ∈ closure s) L := /-impl-/ by
  let e := Homeomorph.addRight (X.cons L (0 : X 3))
  have h : e ⁻¹' s = s := Set.ext fun x => iff_of_eq (hp x)
  intro x
  change (x ∈ e ⁻¹' closure s) = _
  rw [e.preimage_closure, h]

namespace PeriodCompact

theorem patch {T : Set (X 3)} (hL : 0 < L) (hT : IsCompact T) :
    PeriodCompact L (X.tail ⁻¹' T) := /-impl-/ by
  refine ⟨hL, fun x => by simp, ?_⟩
  rw [inter_comm]
  exact (X.consEquiv 3).symm.toHomeomorph.isCompact_preimage.mpr
    ((isCompact_Icc (a := 0) (b := L)).prod hT)

theorem tube (hL : 0 < L) (r : ℝ) :
    PeriodCompact L (Cyl.tube r) := /-impl-/
  patch hL (ball_compact r)

theorem subset (hs : PeriodCompact L s) (h : t ⊆ s) (hc : IsClosed t)
    (hp : Periodic (fun x => x ∈ t) L) :
    PeriodCompact L t := /-impl-/ by
  refine ⟨hs.pos, hp, ?_⟩
  have hi := hs.compact.inter_left hc
  rwa [← inter_assoc, inter_eq_left.mpr h] at hi

variable (hs : PeriodCompact L s)
include hs

/-- Slip by some number of periods into the block. -/
theorem slip {x : X 4} (hx : x ∈ s) :
    ∃ m : ℤ, x + X.cons (m*L) 0 ∈ s ∩ {x | x 0 ∈ Icc 0 L} := /-impl-/ by
  obtain ⟨m, hm⟩ := slip_time hs.pos (x 0)
  exact ⟨m, (hs.periodic.int_mul m x).mpr hx, hm⟩

/-- Check only in the block. -/
theorem all_of_block {P : X 4 → Prop} (hp : ∀ x ∈ s, P (x + X.cons L 0) = P x)
    (hb : ∀ x ∈ s ∩ {x | x 0 ∈ Icc 0 L}, P x) :
    ∀ x ∈ s, P x := /-impl-/ by
  have h : Periodic (fun x => x ∈ s → P x) L := fun x =>
    implies_congr_ctx (hs.periodic x) (hp x)
  intro x hx
  obtain ⟨m, hm⟩ := hs.slip hx
  exact (h.int_mul m x).mp (fun _ => hb _ hm) hx

variable {E : Type*} [TopologicalSpace E] {f : X 4 → E}

theorem image_of_mem (hp : ∀ x ∈ s, f (x + X.cons L 0) = f x) (hc : ContinuousOn f s) :
    IsCompact (f '' s) := /-impl-/ by
  convert hs.compact.image_of_continuousOn (hc.mono inter_subset_left) using 1
  refine Subset.antisymm ?_ (image_mono inter_subset_left)
  refine image_subset_iff.mpr (hs.all_of_block ?_ fun x hx => ⟨x, hx, rfl⟩)
  intro x hx
  rw [mem_preimage, mem_preimage, hp x hx]

theorem image (hp : Periodic f L) (hc : ContinuousOn f s) :
    IsCompact (f '' s) := /-impl-/
  hs.image_of_mem (fun x _ => hp x) hc

theorem exists_isMaxOn [LinearOrder E] [ClosedIciTopology E] (hne : s.Nonempty)
    (hp : Periodic f L) (hc : ContinuousOn f s) :
    ∃ x ∈ s, IsMaxOn f s x := /-impl-/ by
  obtain ⟨_, ⟨x, hx, rfl⟩, hm⟩ :=
    (hs.image hp hc).exists_isMaxOn (hne.image f) continuousOn_id
  exact ⟨x, hx, fun y hy => hm ⟨y, hy, rfl⟩⟩

theorem exists_isMinOn [LinearOrder E] [ClosedIicTopology E] (hne : s.Nonempty)
    (hp : Periodic f L) (hc : ContinuousOn f s) :
    ∃ x ∈ s, IsMinOn f s x := /-impl-/
  hs.exists_isMaxOn (E := Eᵒᵈ) hne hp hc

end PeriodCompact

/-- A periodic Cᵏ field is still Cᵏ on a slightly wider tube. -/
theorem Periodic.widen_tube {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X 4 → E} {k : ℕ∞} {r s : ℝ}
    (hp : Periodic f L) (hL : 0 < L) (hk : k ≠ ⊤) (hr : r < s)
    (hc : COn k f (tube r)) :
    ∃ t ∈ Ioo r s, COn k f (tube t) := /-impl-/ by
  have op : IsOpen {x | CAt k f x} :=
    isOpen_iff_mem_nhds.mpr fun _ hx => ContDiffAt.eventually hx (by simpa)
  have bad := (((PeriodCompact.tube hL s).compact.diff op).image continuous_rad).isClosed
  have n := bad.isOpen_compl.mem_nhds (x := r)
    (by rintro ⟨x, hx, e⟩; exact hx.2 (hc x e.le))
  obtain ⟨_, u, hu, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp n
  obtain ⟨t, rt, ht⟩ := exists_between (lt_min hr hu.2)
  obtain ⟨ts, tu⟩ := lt_min_iff.mp ht
  refine ⟨t, ⟨rt, ts⟩, fun x hx => ?_⟩
  obtain ⟨m, hm⟩ := (PeriodCompact.tube hL t).slip hx
  let T (z : X 4) := z + X.cons (m*L) 0
  rw [← show f ∘ T = f from funext (hp.int_mul m)]
  suffices g : CAt k f (T x) from g.comp x (contDiffAt_id.add contDiffAt_const)
  have p : rad (T x) ≤ t := hm.1
  rcases le_total (rad (T x)) r with h | h
  · exact hc _ h
  · exact by_contra fun h' =>
      sub ⟨hu.1.trans_le h, p.trans_lt tu⟩ ⟨_, ⟨⟨p.trans ts.le, hm.2⟩, h'⟩, rfl⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl
