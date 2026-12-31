module

import OAI.NumberTheory.Langlands.TensorIsomorphisms
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Cyl
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Diag

/-!
# Deployed diagonals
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

open Ctx
variable {T U V : Room R}

variable (g h : Guest s T) (P : LProfile G)

lemma bond_eq (d : h.port.Disjoint g.port) :
    bond g h P = cyl (h.port.join g.port d) (diag g.x h.x P) := dite_eq_left d

lemma cyl_bond (a : T.Emb U) :
    cyl a (bond g h P) = bond (g.map a) (h.map a) P := by
  by_cases d : h.port.Disjoint g.port
  · rw [bond_eq _ _ _ d, cyl_cyl, join_trans]
    exact (bond_eq (g.map a) (h.map a) P (d.trans a)).symm
  · have d' : ¬ (h.map a).port.Disjoint (g.map a).port :=
      fun e => d fun i j h => e i j (congrArg a h)
    simp [bond,d,d']

lemma bond_diag (y x : Slot s) :
    bond (rear x.room y) ⟨x,.inl ..⟩ P = diag y x P := by
  rw [bond_eq _ _ _ (Emb.disjoint_inl_inr _ _)]
  simp only [rear, join_refl, cyl_refl]

variable [T2Space G] [SecondCountableTopology G] [KernelAPI]

lemma bond_rational : T.space.Rational (bond g h P) := by
  unfold bond
  split
  · refine rational_cyl _ (Bundle.d_ne_bot.mp ?_)
    rw [clear_diag]; simp
  · exact T.space.rational_top

@[simp] lemma bond_zero : bond g h 0 = ⊤ := by simp [bond]

lemma bond_anti : Antitone (bond g h) := by
  intro A B hAB
  unfold bond
  split
  · exact cyl_mono _ (diag_anti _ _ hAB)
  · exact le_rfl

lemma bond_rev : bond g h P = bond h g P.rev := by
  by_cases d : h.port.Disjoint g.port
  · have flip :
        diag g.x h.x P =
          cyl (Iso.braid g.x.room h.x.room).emb (diag h.x g.x P.rev) := by
      rw [cyl_iso, Iso.cohGen_braid, diag_rev g.x, IsoA.pull_eq_push]
      rw [tBraid_inv]
    rw [bond_eq _ _ _ d, bond_eq _ _ _ d.symm, flip, cyl_cyl]
    congr 1
    apply Emb.ext
    rintro (i|i) <;> rfl
  · simp [bond,d,show ¬ g.port.Disjoint h.port from fun e => d e.symm]

lemma bond_masked (d : h.port.Disjoint g.port)
    {P A B : LProfile G} (hr : P.Rect A B) (M : LProfile G) :
    bond g h P ⊓ cyl h.port (h.x.kernel M) ≤
      cyl h.port (h.x.kernel (M + A)) ⊔ cyl g.port (g.x.kernel B) := by
  have H := cyl_mono (h.port.join g.port d) (diag_masked g.x h.x hr M 0)
  rw [tensor_cyl, box_cyl] at H
  rw [bond_eq _ _ _ d]
  simpa only [zero_add, Slot.kernel_zero, cyl_top, inf_top_eq,
    cyl_inf, cyl_sup, cyl_cyl, inl_join, inr_join] using H

lemma bond_le (d : h.port.Disjoint g.port)
    {P A B : LProfile G} (hr : P.Rect A B) :
    bond g h P ≤ cyl h.port (h.x.kernel A) ⊔ cyl g.port (g.x.kernel B) := by
  simpa using bond_masked g h d hr 0

open scoped RankMetric in
lemma tendsto_bond {P : LProfile G} {F : ℕ → LProfile G}
    (hf : Monotone F) (hle : ∀ n, F n ≤ P)
    (hm : Tendsto (fun n => (F n).mass) atTop (𝓝 P.mass)) :
    Tendsto (fun n => bond g h (F n)) atTop (𝓝 (bond g h P)) := by
  unfold bond
  split
  · exact tendsto_cyl _ (tendsto_diag _ _ hf hle hm)
  · exact tendsto_const_nhds

end OAI.NumberTheory.Langlands.FundamentalCurve.Cen
