module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Comparison
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Event
import OAI.ArithmeticGeometry.Langlands.Viaduct.AddClose
import OAI.ArithmeticGeometry.Langlands.Viaduct.Dusk
import OAI.ArithmeticGeometry.Langlands.Viaduct.Fold
import OAI.ArithmeticGeometry.Langlands.Viaduct.Return
import OAI.ArithmeticGeometry.Langlands.Viaduct.Shadow
import OAI.ArithmeticGeometry.Langlands.Viaduct.Slice
import OAI.NumberTheory.Langlands.RankedMoments
import OAI.NumberTheory.Langlands.PairInd
import OAI.NumberTheory.Langlands.RankHomGrid
import OAI.NumberTheory.Langlands.Score.ScoreBounds

/-!
# From the scalar tests to the bridge theorem

`Pose.bridge` completes the abstract comparison argument.
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct

open NumberTheory.Langlands

open _root_.MeasureTheory Set Filter

variable [TierKit]

variable {W : Ac.{0}} [Tensor W] {C M H L : WireSys W}
variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K]
variable {Ω : Type} [TopologicalSpace Ω]
variable [H.Complete] [L.Complete]
variable {J : Joint H L Ω} {c : C.Emb M} {i : M.Emb H} {j : M.Emb L}
  {a : M.RightAct K} {g : Ω → K}

section

variable [M.Complete]

private theorem strike (p : Pose J c i j a g) (f : J.Pointwise i j a g) :
    J.Strike i := by
  intro X x t
  let z := (proj i (.ind x)).ge t
  refine ⟨z, fun ω y => ?_⟩
  have h := TierKit.opt (J.right ω)
    ((Score.bounded_ind x).l2.mapScore ((J.left ω).rankHom X)).l1 t y
  rw [f ω _ (Score.bounded_ind x).l2, RankHom.mapScore_ind,
    Score.ind_pair_ind, Score.ind_pair_ind] at h
  let u := a.act (g ω)⁻¹ z
  change _ ≤ rk (J.left ω x ⊓ J.right ω (j u)) - t * rk (j u) at h
  have e : J.right ω (j u) = J.left ω (i z) := (p.shift_inv ω z).symm
  rw [e, ← (J.left ω).app_inf, (J.left ω).rk_app,
    j.rk_app, show rk u = rk z from (a.act _).rk_app _] at h
  exact h

omit [TopologicalSpace K] [MeasurableSpace K] in
private theorem shadow (f : J.swap.Pointwise j i a (fun ω => (g ω)⁻¹)) :
    J.Shadow i a g := by
  intro X y
  have hy := Score.bounded_ind y
  refine ⟨proj j (.ind y), TierKit.bounded _ hy,
    TierKit.nonneg _ hy.l2.l1 (Score.inRange_ind _).1,
    (TierKit.mean _ hy.l2.l1).trans (Score.mean_ind _), fun F hF ω => ?_⟩
  have e : proj (J.left ω) (((J.right ω).rankHom X).mapScore (.ind y)) =
      seen i a (g ω) (proj j (.ind y)) := by
    simpa only [inv_inv] using! f ω _ hy.l2
  rw [← e, Joint.pair, Score.pair_comm, Score.pair_comm F]
  exact TierKit.major _ (hy.l2.mapScore _) hF.l2

end

omit [TierKit] in
theorem Sums.twice [M.Attained] [M.HasTransverse] [M.Independent] [H.Independent]
    (s : Sums i) : Twice i := by
  have w := additive_of_sums s
  exact ⟨w, w.laminates, w.op, w.op.laminates⟩

private theorem cylinders [M.Attained] : Cylinders i := by
  intro _ _ _ hF h Y
  exact TierKit.thin_cyl Y hF h

variable [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [BorelSpace K]
  [SecondCountableTopology K]
variable [MeasurableSpace Ω] [BorelSpace Ω] [CompactSpace Ω]
  {m : Measure Ω} [IsProbabilityMeasure m]
variable [L.Independent]

private theorem half [C.Attained] [C.HasTransverse] [M.Complete]
    (p : Pose J c i j a g) (full : m.support = univ)
    (hm : J.Test (i.comp c) m)
    (u : J.Pointwise i j a g) (w : J.swap.Pointwise j i a (fun ω => (g ω)⁻¹)) :
    J.Comparison c i j a g m ∧ J.op.Comparison c.op i.op j.op (opAct a) g m := by
  have sh := shadow w
  have hg := p.haar hm
  have onto := Pose.onto p.continuous full (by rw [hg.map_eq]; exact Measure.support_eq_univ)
  have crit (v : Measure Ω) [IsProbabilityMeasure v] :
      J.Commutes (i.comp c) (j.comp c) v ↔ v.map g = m.map g := by
    rw [← TierKit.test_iff_commute v p.agree]
    exact ⟨fun h => (p.haar h).map_eq.trans hg.map_eq.symm, p.transfer onto sh hm⟩
  have single (v : Measure Ω) [IsProbabilityMeasure v] (hv : v.map g = m.map g) :
      J.Single (i.comp c) (j.comp c) v := by
    intro _ _ _
    exact TierKit.single (p.transfer onto sh hm hv) p.agree
  constructor
  · refine ⟨hg, onto, u, crit, ?_, single,
      p.returns full onto (strike p u), p.decision onto sh⟩
    intro v _
    exact ⟨fun h => (p.haar (h.test p.agree)).map_eq.trans hg.map_eq.symm,
      fun hv => (single v hv).mean p.agree⟩
  · refine ⟨hg, onto, u.op, ?_, ?_, fun v _ hv => (single v hv).op,
      p.op.returns full onto (strike p.op u.op), p.op.decision onto (shadow w.op)⟩
    · intro v _
      exact (Joint.commutes_op (J := J) (i := i.comp c) (j := j.comp c) (v := v)).trans (crit v)
    · intro v _
      exact ⟨fun h => (p.op.haar (h.test p.op.agree)).map_eq.trans hg.map_eq.symm,
        fun hv => (single v hv).op.mean p.op.agree⟩

variable [M.Attained] [M.HasTransverse] [M.Independent] [T2Space Ω] [H.Independent]

theorem Pose.twice (p : Pose J c i j a g) (hm : J.Test (i.comp c) m)
    (s : Sums (i.comp c)) :
    Twice i :=
  (p.sums hm s cylinders).twice

structure Room (B : WireSys W) : Prop where
  countable (R : ℕ → W) (h : ∀ a, B.mass (R a) = 1) :
    ∃ X : W, B.mass X = 1 ∧
      ∃ p : ∀ a, Port (R a) X, Pairwise fun a b => (p a).Apart (p b)
  split : B.AllSplit
  transverse : UniversalTransverse B.mass

variable [FiberKit]

private theorem pinpoint (p : Pose J c i j a g) (rich : Room M)
    (full : m.support = univ) (hm : J.Test (i.comp c) m)
    (hi : Sums i) (hj : Sums j) :
    J.Pointwise i j a g := by
  intro ω X F hF
  have st : Static i L := by
    intro _ _ _ _ _ _ _ _ _ _
    exact FiberKit.fiber rich.countable rich.split rich.transverse
  have ht := p.point hm hi hj cylinders st (show ω ∈ m.support by simp [full])
  -- Identify the two copies of M via the fixed motion, then apply TierKit.point
  let J' := J.pull (fun _ : Ω => ω) continuous_const
  have e : J'.Agree i (j.comp (a.act (g ω)⁻¹)) := fun _ _ x => p.shift_inv ω x
  have test : J'.Test i (Measure.dirac ω) := by
    intro _ _ _ h1 h2 y
    have h := ht h1 h2 y
    rw [integral_dirac] at h ⊢
    exact h
  exact TierKit.point test e hF

theorem Pose.bridge [C.Attained] [C.HasTransverse]
    (p : Pose J c i j a g) (rich : Room M)
    (full : m.support = univ) (hm : J.Test (i.comp c) m)
    (si : Sums (i.comp c)) (sj : Sums (j.comp c)) :
    J.Bridge c i j a g m ∧ J.op.Bridge c.op i.op j.op (opAct a) g m := by
  have hm' := TierKit.test_swap hm p.agree
  have hi := p.sums hm si cylinders
  have hj := p.swap.sums hm' sj cylinders
  have f := pinpoint p rich full hm hi hj
  have b := pinpoint p.swap rich full hm' hj hi
  obtain ⟨a₁, a₂⟩ := half p full hm f b
  obtain ⟨b₁, b₂⟩ := half p.swap full hm' b (by simpa only [inv_inv, Joint.swap_swap] using f)
  exact ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩

end OAI.ArithmeticGeometry.Langlands.Viaduct
