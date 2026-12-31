module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Shuttle
public import OAI.NumberTheory.Langlands.LProfile.Shave
import OAI.NumberTheory.Langlands.FundamentalCurve.VTape.Valid.LensProjection

/-!
# Forward transport through a rectangle

The shuttle has an edge x ← u with profile P. When quotienting out the kernel
constraint from another edge y → u (the pearl), we can transport through P,
installing new constraints on x. Including prior masked demands.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cen

open ArithmeticIntersections Arith TimeGroup Filter Topology
open scoped Ac

variable {R : Arith} [Ambient R]
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {p : PrimePlaces R} {s : Sample p G}
variable [T2Space G] [SecondCountableTopology G]
variable [KernelAPI]

open Ctx

variable (T : Room R) (x u : Slot s)

def aft : (x.room.pair u.room).Emb (Porch T x u) :=
  (Emb.inr ..).trans (Iso.assoc ..).symm.emb

lemma tail_rev (P : LProfile G) :
    tail T x u P.rev = cyl (aft T x u) (diag u x P) := by
  rw [← bond_diag, cyl_bond, bond_rev _ _ P]
  rfl

lemma tail_carry {P A B : LProfile G} (hr : P.Rect A B)
    (M : LProfile G) (L : T.space.Cut) :
    cyl (.inl ..) (L.boxPlus (x.kernel M)) ⊓ tail T x u P.rev ≤
      (L.boxPlus (x.kernel (M + A))).boxPlus (u.kernel B) := by
  have plain :
      cyl (.inl ..) (x.kernel M) ⊓ diag u x P ≤
        (x.kernel (M + A)).boxPlus (u.kernel B) := by
    rw [inf_comm]
    simpa [tensor_cyl] using diag_masked u x hr M 0
  let a := (Iso.assoc T x.room u.room).symm.emb
  have step := cyl_mono a (Sb.boxPlus_mono (le_refl L) plain)
  rw [Sb.boxPlus_inf] at step
  rw [cyl_inf] at step
  simp only [box_cyl, cyl_sup, cyl_cyl] at step
  simp only [tail_rev, box_cyl, cyl_sup, cyl_cyl, sup_assoc]
  exact (inf_le_inf le_rfl le_sup_right).trans step

lemma tail_deplete (M : Source s) (b : ℝ) (P F : LProfile G)
    (z : TimeGroup G) :
    let v := M.seat (F.mass + P.moment)
    tail T (M.seat b) v P.rev ⊓ cyl (.inr ..) (v.kernel (F.right z)) = ⊥ := by
  intro v
  let x := M.seat b
  have hv : v.paid - (F.right z).mass = P.moment := by
    rw [LProfile.mass_right, v.paid_eq (add_nonneg F.mass_nonneg P.moment_nonneg)]
    exact add_sub_cancel_left ..
  have d : diag v x P ⊓ cyl (.inr ..) (v.kernel (F.right z)) = ⊥ := by
    rw [cyl_inr]
    exact M.valid.diagonal_disjoint x.paid_nn v.paid_nn hv
  have h := congrArg (cyl (aft T x v)) d
  rw [cyl_inf, cyl_cyl, cyl_bot] at h
  rw [tail_rev]; exact h

variable {T}

lemma Chamber.carry (C : Chamber s T)
    {P Q F : LProfile G} (hr : P.Rect Q F) (z : TimeGroup G) :
    C.tandem x u 0 P.rev z ≤ (C.opp x Q z).boxPlus (u.kernel (F.right z)) := by
  rw [tandem_base, opp, opp]
  simp only [Sb.inf_boxPlus, Sb.finset_inf_boxPlus, zero_add]
  refine le_inf (inf_le_left.trans ?_) (le_inf ?_ (Finset.le_inf ?_))
  · rw [box_cyl]; exact (cyl_mono _ inf_le_left).trans le_sup_left
  · apply inf_le_right.trans
    simpa [box_cyl] using tail_carry T x u (hr.right z) 0 ⊥
  · intro q hq
    rw [add_comm Q q.Q, show (q.Q + Q).right z = q.Q.right z + Q.right z by ext; rfl]
    refine (inf_le_inf (cyl_mono _ ?_) le_rfl).trans (tail_carry T x u (hr.right z) _ _)
    exact inf_le_right.trans (inf_le_right.trans (Finset.inf_le hq))

end OAI.NumberTheory.Langlands.FundamentalCurve.Cen
