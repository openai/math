module

public import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Exhaust
public import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Shrink

/-!
# Shrinking packets is a compact exhaustion
-/

public section

open Set Filter

namespace OAI.NumberTheory.BSD.RADCOM.Profile

variable {G : QGroup} {P Q R S : Profile G}

namespace CompactlyBelow

/-- Pointwise slack characterization; no lower semicontinuity needed. -/
lemma iff_local :
    P ≪ₚ Q ↔ ∀ y, ∃ δ > 0, ∀ ⦃x⦄, 0 < P x → dist x y < δ → P x + δ ≤ Q y := by
  constructor
  · intro h y
    have hy : (y,Q y) ∉ closure P.hypo := fun hy => (lt_irrefl _ (h hy).2)
    obtain ⟨d,hd,hd'⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl _ hy
    refine ⟨d/2, half_pos hd, ?_⟩
    intro x hx hxy
    by_contra! bad
    have hm : (x, max 0 (Q y - d/2)) ∈ P.hypo :=
      ⟨le_max_left .., max_lt hx (by linarith)⟩
    refine hd' ?_ (subset_closure hm)
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt]
    dsimp
    constructor
    · linarith
    · constructor
      · linarith [le_max_right (0:ℝ) (Q y - d/2)]
      · exact lt_of_le_of_lt (sub_nonpos.mpr (max_le (Q.nonneg y) (by linarith))) hd
  · intro h p hp
    obtain ⟨d,hd,hd'⟩ := h p.1
    obtain ⟨q,hq,hqp⟩ := Metric.mem_closure_iff.mp hp d hd
    rw [dist_comm, Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt] at hqp
    have := hd' (hq.1.trans_lt hq.2) hqp.1
    exact ⟨nonneg_of_mem_closure_hypo hp, by linarith [hqp.2.1, hq.2]⟩

lemma add (h : P ≪ₚ Q) (g : R ≪ₚ S) : P + R ≪ₚ Q + S := by
  rw [iff_local] at *
  intro y
  obtain ⟨a,ha,hP⟩ := h y
  obtain ⟨b,hb,hR⟩ := g y
  refine ⟨min a b, lt_min ha hb, ?_⟩
  intro x hx hxy
  rw [add_apply] at hx
  rw [add_apply, add_apply]
  rw [lt_min_iff] at hxy
  rcases (P.nonneg x).eq_or_lt with hp | hp
  · have := hR (x := x) (by linarith) hxy.2
    linarith [min_le_right a b, Q.nonneg y]
  · have hr : R x ≤ S y := by
      rcases (R.nonneg x).eq_or_lt with hr | hr
      · exact le_trans hr.ge (S.nonneg y)
      · linarith [hR hr hxy.2]
    linarith [hP hp hxy.1, min_le_left a b]

end CompactlyBelow
end OAI.NumberTheory.BSD.RADCOM.Profile

namespace OAI.NumberTheory.BSD.RADCOM.C09.Packet

open scoped OAI.NumberTheory.BSD.RADCOM.Profile

variable (p : Packet) (G : QGroup)

lemma compactlyBelow_shrink_shrink {m n : ℕ} (hmn : m < n) :
    (p.shrink m).profile G ≪ₚ (p.shrink n).profile G := by
  induction p with
  | zero => simp
  | wave w => simpa using w.compactlyBelow_shrink_shrink G hmn
  | add _ _ ih jh => simpa using ih.add jh

lemma monotone_profile_shrink : Monotone (fun n => (p.shrink n).profile G) :=
  monotone_nat_of_le_succ fun n => (p.compactlyBelow_shrink_shrink G (lt_add_one n)).le

lemma profile_shrink_le (n : ℕ) : (p.shrink n).profile G ≤ p.profile G := by
  intro z
  exact ge_of_tendsto (p.tendsto_profile_shrink z)
    ((eventually_ge_atTop n).mono fun _ hm => p.monotone_profile_shrink G hm z)

lemma shrink_compactlyBelow (n : ℕ) :
    (p.shrink n).profile G ≪ₚ p.profile G :=
  (p.compactlyBelow_shrink_shrink G (lt_add_one n)).trans_le (p.profile_shrink_le G _)

lemma shrink_exhausts :
    Profile.Exhausts (fun n => (p.shrink n).profile G) (p.profile G) :=
  ⟨fun _ => lsc_profile G _, p.shrink_compactlyBelow G, p.monotone_profile_shrink G,
    p.tendsto_profile_shrink⟩

end OAI.NumberTheory.BSD.RADCOM.C09.Packet
