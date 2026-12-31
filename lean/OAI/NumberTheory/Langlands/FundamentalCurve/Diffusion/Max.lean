module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion.Rates
import Mathlib.Tactic.Linarith

/-!
# Taking maxima of triangles
-/

@[expose] public section

noncomputable section

open Set Function MeasureTheory Filter Topology
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion

open TimeGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsMatrixLie G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

namespace Frame

variable {F : Frame G} {c : Profile G} {h : Shape(G)}

theorem Valid.approx (p : F.Valid c h) (i : Axis) :
    Approx (joint G) (fun s z => -F.billStep i h s z) (fun z => -F.bill i h z) where
  tendsto z := (p.billStep_lim i z).neg
  dom := ⟨0, integrable_zero .., fun _ _ z => neg_nonpos.mpr (p.billStep_nonneg _ _ z)⟩

end Frame

namespace Room

variable {E : Profile G → ℝ≥0∞} {w : ℝ} {S : Room E w} {F : Frame G} {c : Profile G} {C : ℝ}
variable {h k : Shape(G)} {a b : ℝ}

/-- Sup of cheap shapes is cheap (use lower bound on inf). -/
theorem Cheap.sup (p : S.Cheap F c h a) (q : S.Cheap F c k b)
    (lo : S.Lower F c C) : S.Cheap F c (h ⊔ k) (a + b + C) := by
  refine ⟨p.toValid.sup q.toValid, ?_⟩
  obtain ⟨u,hu,pu⟩ := p.bound
  obtain ⟨v,hv,qv⟩ := q.bound
  have ht := p.toValid.inf q.toValid
  have he : F.bill .y (h ⊔ k) = fun z =>
      F.bill .y h z + F.bill .y k z + -(F.bill .y (h ⊓ k) z) :=
    funext fun z => eq_sub_of_add_eq (p.toValid.bilaw q.toValid .y z)

  rw [he]
  refine ⟨_, (hu.add hv).add (ht.approx .y), ?_⟩
  intro s hs
  filter_upwards [pu s hs, qv s hs, lo.cost _ ht.toShapeBound .y s hs] with n px qy l
  obtain ⟨X,hX,pX⟩ := px
  obtain ⟨Y,hY,qY⟩ := qy
  refine ⟨X ⊓ Y, hX.sup hY p.cont q.cont, ?_⟩
  have r := l _ (hX.inf hY p.cont q.cont lo.broad)
  refine ((pX.add qY).add r).mono (by linarith only [S.submod n X Y]) ?_
  intro z
  linarith only [congrArg ((n : ℝ) * ·) (volume_law h k z)]

/-- Necessary comparison of Dirichlet bills. -/
theorem Cheap.gain (p : S.Cheap F c h a) (lo : S.Lower F c C) :
    Pays (joint G) (-a-C) (fun z => F.bill .y h z + -(F.bill .x h z)) := by
  obtain ⟨u,hu,pu⟩ := p.bound
  refine ⟨_, hu.add (p.toValid.approx .x), ?_⟩
  intro s hs
  obtain ⟨n, ⟨X,hX,pX⟩, l⟩ := ((pu s hs).and (lo.cost _ p.toShapeBound .x s hs)).exists
  exact (pX.add (l _ hX)).mono (by linarith only) fun _ => by linarith only

end Room
end OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion
