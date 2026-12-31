module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfile
public import OAI.NumberTheory.Langlands.Profile.Mass
public import OAI.NumberTheory.Langlands.RankedBasic

/-! Common laws of the kernels, at fixed width. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape

open Profile
open _root_.MeasureTheory

variable {G : Type*} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [Group G] [BorelSpace G] [IsTopologicalGroup G]
variable {L : ℝ} {α : Type*} [Lattice α] [BoundedOrder α] [Ranked α]

/-- Basic kernel laws. -/
structure IsKernel (K : Profile G → α) (m : ℝ) : Prop where
  nonneg : 0 ≤ m
  zero : K 0 = ⊤
  sup (f g) : K (f ⊔ g) = K f ⊓ K g
  gap_le (f g) : gap (K f) (K g) ≤ m * (g - f).mass

/-- Stronger slot kernel laws. -/
structure IsSlotKernel (K : Profile G → α) (B : Box L) (m : ℝ) : Prop
    extends IsKernel K m where
  profile : K B.profile = ⊥
  rank (f) : rk (⊤ : α) - rk (K f) = m * (f ⊓ B.profile).mass

variable {K : Profile G → α} {m : ℝ} {B : Box L}

namespace IsKernel

variable (h : IsKernel K m)
include h

lemma rank_le (f) : rk (⊤ : α) - rk (K f) ≤ m * f.mass := by
  simpa only [h.zero, gap, top_inf_eq, tsub_zero] using h.gap_le 0 f

lemma anti : Antitone K := by
  intro f g le
  have e := h.sup g f
  rw [sup_eq_left.mpr le] at e
  exact e.le.trans inf_le_right

lemma of_ae_le {f g : Profile G} (le : f.toFun ≤ᵐ[TimeGroup.kappa G] g.toFun) :
    K g ≤ K f :=
  gap_nonpos.mp ((h.gap_le g f).trans_eq (by rw [(mass_sub_eq_zero_iff f g).mpr le,mul_zero]))

lemma of_ae_eq {f g : Profile G} (eq : f.toFun =ᵐ[TimeGroup.kappa G] g.toFun) :
    K f = K g :=
  le_antisymm (h.of_ae_le eq.ge) (h.of_ae_le eq.le)

lemma rdist_le (f g) : rdist (K f) (K g) ≤ m * dist f g := by
  rw [dist_comm,dist_eq_mass_sub_add,mul_add]
  exact add_le_add (h.gap_le ..) (h.gap_le ..)

lemma lip [MetricSpace α] [RankMetric α] : LipschitzWith m.toNNReal K :=
  LipschitzWith.of_dist_le_mul fun f g => by
    rw [dist_eq_rdist, Real.coe_toNNReal _ h.nonneg]
    exact h.rdist_le f g

lemma continuous [MetricSpace α] [RankMetric α] : Continuous K :=
  h.lip.continuous

lemma finset_sup {ι : Type*} (s : Finset ι) (f : ι → Profile G) :
    K (s.sup f) = s.inf fun i => K (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty,Finset.inf_empty]; exact h.zero
  | insert i s _ ih => rw [Finset.sup_insert, Finset.inf_insert,h.sup,ih]

end IsKernel

namespace IsSlotKernel

variable (h : IsSlotKernel K B m)
include h

lemma inf (f g) : K (f ⊓ g) = K f ⊔ K g := by
  symm
  refine eq_of_le_of_rk_ge (sup_le (h.anti inf_le_left) (h.anti inf_le_right)) ?_
  have e := rk_sup_add_rk_inf (K f) (K g)
  rw [← h.sup] at e
  have mp := congrArg (m * ·) (mass_sup_add_mass_inf (f ⊓ B.profile) (g ⊓ B.profile))
  rw [← inf_sup_right, inf_inf_inf_comm f _ g, inf_idem, mul_add, mul_add, ← h.rank, ← h.rank,
    ← h.rank, ← h.rank] at mp
  linarith only [e,mp]

lemma clip (f) : K (f ⊓ B.profile) = K f := by
  rw [h.inf,h.profile,sup_bot_eq]

lemma rank_fit {f} (le : f ≤ B.profile) : rk (⊤ : α) - rk (K f) = m * f.mass := by
  rw [h.rank, inf_eq_left.mpr le]

lemma gap_eq_fit {f g} (lf : f ≤ B.profile) (lg : g ≤ B.profile) :
    gap (K f) (K g) = m * (g - f).mass := by
  rw [gap_eq, ← h.inf, inf_comm, mass_sub, mul_sub, ← h.rank_fit lg,
    ← h.rank_fit (inf_le_right.trans lf)]
  abel

lemma gap_eq (f g) :
    gap (K f) (K g) = m * ((g ⊓ B.profile) - (f ⊓ B.profile)).mass := by
  rw [← h.clip f, ← h.clip g]
  exact h.gap_eq_fit inf_le_right inf_le_right

lemma rdist_eq_fit {f g} (lf : f ≤ B.profile) (lg : g ≤ B.profile) :
    rdist (K f) (K g) = m * dist f g := by
  rw [rdist,h.gap_eq_fit lf lg,h.gap_eq_fit lg lf,dist_comm,dist_eq_mass_sub_add,mul_add]

lemma finset_inf {ι : Type*} (s : Finset ι) (f : ι → Profile G) :
    s.sup (fun i => K (f i)) = K (s.fold (· ⊓ ·) B.profile f) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.profile]
  | insert i s hi ih => rw [Finset.sup_insert, Finset.fold_insert hi, h.inf,ih]

end IsSlotKernel
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape
