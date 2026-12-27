module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Translate.Advance
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Charts.Growth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.GermCenter


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Translate
open _root_.CategoryTheory CategoryTheory Depth P3 Vol Paired Germ Potential TopologicalSpace
open P4 Fold Charts

variable {P : Probe.{0}} [P.Saturated] {U : Opens ℂ} {g : ℂ → ℂ}
    (hg : Substitution U g) (hg' : Substitution U (fun z => g z + 1))
    (i : Precision.Index) (D : Disk) (hD : D.set ⊆ U)

private theorem lane_step {X Y : Entire (Ban ℂ P)} (f : X ⟶ Y) :
    (lane hg i D hD).map ((Entire.center (1:ℂ) 1).map f) =
    (lane hg' i D hD).map f := by
  unfold lane
  simp only [Functor.comp_map]
  refine congrArg _ (ArcCat.ext (funext fun z => Formal.ext fun k => ?_))
  erw [ArcCat.pull_coeff,ArcCat.pull_coeff,ArcCat.ofEntire_raw,ArcCat.ofEntire_raw]
  simp [ArcCat.tcoef,f.isEntire.center_center]
  rw [add_comm (1:ℂ)]

variable {Q R : Pair (EntCat (Ban ℂ P)) ℤ}

private theorem extPair {C : Type*} [Category* C] [Preadditive C]
    {r : ℤ → C} {a b : Blocks r} {ha : IsDiff a} {hb : IsDiff b}
    (e : a = b) : Pair.mk r a ha = Pair.mk r b hb := by cases e; rfl

private theorem realize_lane_step (h : Fold.Strict Ban.rank Q) (s : Speed) :
    (realize (advance Q) s).map (lane hg i D hD) =
    (realize Q s).map (lane hg' i D hD) := by
  refine extPair (Blocks.get_ext fun t j => ?_)
  rw [Blocks.map_get]
  refine Eq.trans ?_ ((realize Q s).blocks.map_get t j (lane hg' i D hD)).symm
  refine Eq.trans ?_ (lane_step hg hg' i D hD _)
  refine congrArg ((lane hg i D hD).map) (((advance_strict h).acts s t j).unique ?_)
  rw [Pair.map_blocks,Blocks.map_get]
  exact (h.acts s t j).emits.center ((realize Q s).blocks.get t j).isEntire (1:ℂ) 1

theorem advance_lengths (h : Fold.Strict Ban.rank Q) :
    lengths hg i D hD (advance Q) = lengths hg' i D hD Q := by
  let s : Speed := ⟨1, zero_lt_one⟩
  rw [← fixed_lengths _ i D hD s (advance_strict h),← fixed_lengths _ i D hD s h]
  unfold fixed
  rw [realize_lane_step hg hg' i D hD h]

theorem EqualLengths.chart_step (e : EqualLengths.{0,1} R (advance Q))
    (h : Fold.Strict Ban.rank Q) :
    lengths hg i D hD R = lengths hg' i D hD Q := by
  rw [← advance_lengths hg hg' i D hD h]
  funext j
  exact e _ (union hg i D hD) j (finite hg i D hD (advance_strict h) j).ne

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Translate
