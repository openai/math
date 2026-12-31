module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.SpotAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Tight
import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Bond
import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.High.Row

/-!
# Exit estimate with a prior

Use the two-sided
prior rectangle directly: the same tiny rectangle can be tested
repeatedly, adding both sides to priors. Thus no disjointness needed.
Apply the rank argument `grid`.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cen.High

open Filter Topology
open ArithmeticIntersections Arith TimeGroup Ctx
open scoped Ac

variable {R : Arith} [Ambient R]
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G]
  {p : PrimePlaces R} {s : Sample p G} {T : Room R}

variable [KernelAPI]

private lemma masked (g h : Guest s T) (d : h.port.Disjoint g.port)
    {F a b : LProfile G} (hr : F.Rect a b) (P Q : LProfile G) :
    bond g h F ⊓ (cyl g.port (g.x.kernel P) ⊓ cyl h.port (h.x.kernel Q)) ≤
      cyl g.port (g.x.kernel (P+b)) ⊔ cyl h.port (h.x.kernel (Q+a)) := by
  have hi := diag_masked g.x h.x hr Q P
  rw [tensor_cyl, box_cyl] at hi
  have h' := cyl_mono (h.port.join g.port d) hi
  simp only [cyl_inf, cyl_cyl, cyl_sup, inl_join, inr_join] at h'
  rw [bond_eq g h F d, inf_comm (cyl g.port _), sup_comm]
  exact h'

private lemma box (g : Guest s T) (u : Slot s) {F a b : LProfile G} (hr : F.Rect a b)
    (P Q : LProfile G) :
    bond (g.map (.inl ..)) (rear T u) F ⊓
      (cyl g.port (g.x.kernel P)).tensor (u.kernel Q) ≤
      (cyl g.port (g.x.kernel (P+b))).boxPlus (u.kernel (Q+a)) := by
  rw [tensor_cyl (U := u.room), box_cyl (U := u.room), cyl_cyl, cyl_cyl]
  exact masked _ _ (((Emb.disjoint_inl_inr _ _).trans_left _).symm) hr P Q

private lemma end_kernel (u : Slot s) (P a : LProfile G) (n : ℕ)
    (hn : u.w - P.mass ≤ n * a.mass) :
    u.kernel (P + n • a) = ⊥ := by
  have h (j : ℕ) : (j • a).mass = j * a.mass := by
    induction j with
    | zero => simp
    | succ j ih => simp [succ_nsmul, ih, add_mul]
  refine (eq_of_le_of_rk_ge bot_le ?_).symm
  rw [Sb.rk_bot]
  rw [u.rk_kernel, LProfile.mass_add, h, max_eq_right (by linarith), mul_zero]

theorem leave [SpotAPI] (g : Guest s T) (u : Slot s) (P F : LProfile G)
    (V : T.space.Cut) (C : u.space.Cut) (hc : C ≤ u.kernel P)
    (N : ℕ) (hu : P.mass < u.w)
    (hlt : u.w - P.mass < N * F.mass) :
    rk (V.tensor C) ≤ N * gap (V.tensor C)
      (bond (g.map (.inl ..)) (rear T u) F) := by
  obtain ⟨k,hk⟩ := (((tendsto_mass_tighten F).const_mul (N:ℝ)).eventually
    (lt_mem_nhds hlt)).exists
  let a := tighten F k
  obtain ⟨_,hU,_,hc',hr⟩ := rect_tighten G k
  obtain ⟨b,ht,hb,-⟩ := spot u (P.mass_nonneg.trans_lt hu) hU hc' zero_lt_one
  obtain ⟨m,hm⟩ := exists_nat_gt (g.x.w / b.mass)
  rw [Sb.rk_tensor]
  apply grid
    (fun i => cyl g.port (g.x.kernel (0 + i • b))) m
    (fun j => u.kernel (P + j • a))
  · rw [end_kernel, cyl_bot]
    simpa using ((div_lt_iff₀ hb).mp hm).le
  · exact end_kernel _ _ _ _ (le_of_lt hk)
  · intro i j
    rw [succ_nsmul, succ_nsmul, ← add_assoc, ← add_assoc]
    exact box _ _ (hr _ ht _) _ _
  · simp
  · simpa using hc

end OAI.NumberTheory.Langlands.FundamentalCurve.Cen.High
