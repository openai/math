module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spiral.Defs
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.PlacementAPI.Placement
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Marked

/-! Marked lifts and totality -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Cyclic FundamentalCurve
open scoped Flume Shuttles

variable [HaveLocale] [Flume] [Shuttles]
variable {B : Base} [B.Regular] [B.R.Grouping] [B.R.GroupingEval] [B.R.NeutralTensor]
variable {F : Type} [Field F] [NumberField F]

namespace Spiral

variable {g : Config F} {P : PlaceTower} {T : Tower B} {a : Basic F g.n g.b} (e : Spiral g P T a)

open SatakeEq

lemma lifts [Stabilizers T.K] [PlacementAPI T] (S) :
    HasLifts (motionPlacements T.K g.ι) (fun v => g.Marked S e.roots (a.roots v)) := by
  filter_upwards [PlacementAPI.lifts (T := T) g P S] with A hA
  filter_upwards [hA] with v hv f₀ hf₀
  obtain ⟨f,hf,d,hs,hd,w,rfl⟩ := hv f₀ hf₀
  exact ⟨f,hf,d,hs,w,(e.ordered d hd g.σ₀).symm⟩

end Spiral

variable (g : Config F) (P : PlaceTower) (T : Tower B)

/-- Every Satake ordering can be realized. -/
def Spiral.Total : Prop :=
  ∀ (a : Basic F g.n g.b) (r : a.Garland), ∃ e : Spiral g P T a, e.toGarland = r

theorem spiral_total (ok : ∀ (d : Donor T.K) hd, Runner (g.scope P d hd)) :
    Spiral.Total g P T := by
  intro a r
  choose run success using fun d hd => ok d hd g.d a
    (fun v => r.list v) (r.map_above d hd)
  exact ⟨⟨r,run,success⟩,rfl⟩

namespace Spiral

variable {g P T}

lemma Total.spiral (h : Total g P T) (a) : Nonempty (Spiral g P T a) :=
  (h a a.garland.some).nonempty

lemma Total.mate (h : Total g P T) {a} (e : Spiral g P T a) :
    ∃ s : Spiral g P T a.mate, ∀ (d : Donor T.K) σ i,
      s.roots d σ i = (e.roots d σ i)⁻¹ := by
  obtain ⟨s,hs⟩ := h a.mate e.toGarland.mate
  refine ⟨s, fun d σ i => ?_⟩
  rw [hs]
  rfl

end Spiral
end OAI.NumberTheory.Langlands.ArithmeticShtukas
