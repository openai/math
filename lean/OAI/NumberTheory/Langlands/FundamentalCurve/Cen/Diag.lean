module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Defs
public import OAI.NumberTheory.Langlands.FundamentalCurve.VTape.Valid.EnergyLimit

/-!
# Diagonal rules with two tapes

Adapts the proofs in `Diagonal`; kernel/diagonal may use LProfiles,
section law still applies to their cores.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cen

open ArithmeticIntersections Arith TimeGroup Filter Topology
open scoped Ac

variable {R : Arith}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {p : PrimePlaces R} {s : Sample p G}

lemma Source.mu_pos (M : Source s) : 0 < M.k.mult := M.good.source.mult_pos

variable (x : Slot s)

lemma Slot.paid_nn : 0 ≤ x.paid := le_max_right ..

lemma Slot.paid_eq (h : 0 ≤ x.w) : x.paid = x.w := max_eq_left h

lemma Slot.mu_pos : 0 < x.mu := x.M.mu_pos

lemma Slot.neutral : x.room.Neutral :=
  fun _ => x.M.good.source.neutral x.paid_nn

lemma Slot.rank : x.space.rank = x.mu * x.paid :=
  x.M.good.source.rank x.paid_nn

variable [Ambient R] [T2Space G] [SecondCountableTopology G] [KernelAPI]

lemma Source.valid (M : Source s) : M.t.Valid := VTape.valid M.good

namespace Slot

variable (P : LProfile G)

lemma core_kernel : s.Core x.space (x.kernel P) :=
  x.M.valid.core_kernel x.paid_nn P

lemma act_kernel (z : TimeGroup G) :
    s.act x.space z (x.kernel P) = x.kernel (P.right z) :=
  x.M.valid.act_kernel x.paid_nn P z

@[simp] lemma kernel_zero : x.kernel 0 = ⊤ := x.M.valid.kernel_zero x.paid_nn

lemma kernel_anti : Antitone x.kernel := x.M.valid.kernel_anti x.paid_nn

lemma rk_kernel : rk (x.kernel P) = x.mu * max (x.w - P.mass) 0 := by
  rw [kernel, x.M.valid.rk_kernel x.paid_nn]
  change x.mu * _ = _
  rw [paid, ← max_sub_sub_right, zero_sub, max_assoc, max_eq_right (neg_nonpos.mpr P.mass_nonneg)]

lemma capacity_moment : x.space.degree.capacity (x.kernel P) P.moment = 0 :=
  x.M.valid.capacity_moment x.paid_nn P

lemma kernel_sup (Q : LProfile G) :
    x.kernel (P ⊔ Q) = x.kernel P ⊓ x.kernel Q :=
  x.M.t.kernel_sup x.M.valid.ranks x.paid_nn P Q

end Slot

variable (y x : Slot s) (P : LProfile G)

lemma clear_diag : (x.room.pair y.room).space.Clear (diag y x P) :=
  y.M.valid.sect.clear_sections y.paid_nn (x.core_kernel P)

lemma rk_diag_paid :
    rk (diag y x P) = y.mu * x.space.degree.capacity (x.kernel P) y.paid :=
  y.M.valid.sect.rk_sections y.paid_nn (x.core_kernel P)

lemma diag_anti : Antitone (diag y x) :=
  fun _ _ h => y.M.valid.sect.sections_mono y.paid_nn
    (x.core_kernel _) (x.core_kernel _) (x.kernel_anti h)

@[simp] lemma diag_zero : diag y x 0 = ⊤ := by
  rw [diag, Slot.kernel_zero]
  exact y.M.valid.sect.sections_top y.paid_nn x.neutral.space

lemma diag_eq_iInf :
    diag y x P = ⨅ t, x.M.k.diagonal y.M.k s x.paid y.paid (P.trunc t) :=
  y.M.valid.sect.sections_iInf y.paid_nn x.neutral.space
    (fun _ => x.M.valid.sect.core_ker x.paid_nn _)

lemma diag_rev :
    diag y x P = (tBraid _ _).hom.pull (diag x y P.rev) := by
  rw [diag_eq_iInf, diag_eq_iInf,
    (tBraid x.space.gen y.space.gen).hom.gc.u_iInf]
  refine iInf_congr fun t => ?_
  rw [LProfile.trunc_rev]
  exact (x.M.good.pair y.M.good).diagonal_dual x.paid_nn y.paid_nn (P.trunc_lower t)

open scoped RankMetric

lemma diag_masked {P a b : LProfile G} (hr : P.Rect a b) (M N : LProfile G) :
    diag y x P ⊓ (x.kernel M).tensor (y.kernel N) ≤
      (x.kernel (M + a)).boxPlus (y.kernel (N + b)) := by
  refine ge_of_tendsto' (Sb.tendsto_boxPlus
    (x.M.t.tendsto_ker x.M.valid.ranks x.paid_nn (M + a))
    (y.M.t.tendsto_ker y.M.valid.ranks y.paid_nn (N + b))) ?_
  intro t
  rw [LProfile.trunc_add, LProfile.trunc_add]
  refine le_trans ?_ ((x.M.good.pair y.M.good).masked x.paid_nn y.paid_nn
    (hr.trunc t) (M.trunc t) (N.trunc t))
  rw [diag_eq_iInf]
  exact inf_le_inf (iInf_le _ (t+t)) (Sb.tensor_mono (iInf_le _ t) (iInf_le _ t))

lemma diag_le {P a b : LProfile G} (hr : P.Rect a b) :
    diag y x P ≤ (x.kernel a).boxPlus (y.kernel b) := by
  simpa using diag_masked y x hr 0 0

lemma tendsto_diag {P : LProfile G} {F : ℕ → LProfile G}
    (hf : Monotone F) (hle : ∀ n, F n ≤ P)
    (hm : Tendsto (fun n => (F n).mass) atTop (𝓝 P.mass)) :
    Tendsto (fun n => diag y x (F n)) atTop (𝓝 (diag y x P)) := by
  have he : x.kernel P = ⨅ n, x.kernel (F n) :=
    tendsto_nhds_unique
      (x.M.t.tendsto_kernel x.M.valid.ranks x.paid_nn P hm
        (.of_forall fun n => Or.inl (hle n)))
      (tendsto_atTop_iInf (x.kernel_anti.comp_monotone hf))
  rw [diag.eq_1 y x P, he, y.M.valid.sect.sections_iInf y.paid_nn x.neutral.space
    (fun n => x.core_kernel (F n))]
  exact tendsto_atTop_iInf ((diag_anti y x).comp_monotone hf)

end OAI.NumberTheory.Langlands.FundamentalCurve.Cen
