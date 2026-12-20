module

public import OAI.NumberTheory.BSD.C02.Rot.Site
public import OAI.NumberTheory.RankCircuits.Sharp.Tripods

/-! Seven pairs of rays. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C02

open RankCircuits EllipticRank.Star Site

namespace Site

def tip (i : Ax) (r : Ray) : scene.Y :=
  Scene.xy 0 <| WithLp.toLp _ fun j => if i = j then Hub.ray r 1 else 0

private def single (i : Ax) : Strip :=
  Scene.xy 0 (EuclideanSpace.single i 1)

private theorem norm_single (i : Ax) : ‖single i‖ = 1 := by
  simp [single, Scene.xy]

private theorem single_ne (i : Ax) : single i ≠ 0 :=
  norm_pos_iff.mp <| by rw [norm_single]; exact one_pos

private theorem y_single (c : Site.Chart) (i : Ax) :
    c.apt.y (single i) = tip i (c.pos i) := by
  simp [Chart.apt, Chart.y, single, tip, Scene.xy]
  funext j
  by_cases h : i = j
  · subst j; simp [Hub.line]
  · simp [h, Ne.symm h]

private theorem y_neg_single (c : Site.Chart) (i : Ax) :
    c.apt.y (-single i) = tip i (c.neg i) := by
  simp [Chart.apt, Chart.y, single, tip, Scene.xy, Hub.line_neg]
  funext j
  by_cases h : i = j
  · subst j; simp [Hub.line]
  · simp [h, Ne.symm h]

end Site

def tripods : Sharp.Tripods scene where
  ray := tip
  line i r s h := by
    let c : Site.Chart := ⟨fun _ => r, fun _ => s, fun _ => h⟩
    let f := LinearIsometry.toSpanSingleton ℝ _ (norm_single i)
    have hv : f 1 = single i := by
      simp only [f, LinearIsometry.toSpanSingleton_apply, one_smul]
    refine ⟨c.apt.sub f, ?_⟩
    change c.apt.y (f 1) = tip i r ∧ c.apt.y (f (-1)) = tip i s
    rw [map_neg, hv, y_single, y_neg_single]
    exact ⟨rfl, rfl⟩
  pair i j hij r s r' s' h h' := by
    let c : Site.Chart :=
      ⟨fun k => if i = k then r else r',
       fun k => if i = k then s else s',
       fun k => by split <;> assumption⟩
    refine ⟨Spectrum.Frame.ofApt c.apt, single i, single j, single_ne _, single_ne _, ?_⟩
    change c.apt.y (single i) = tip i r ∧ c.apt.y (-single i) = tip i s ∧
      c.apt.y (single j) = tip j r' ∧ c.apt.y (-single j) = tip j s'
    simp [y_single, y_neg_single, c, hij]

end OAI.NumberTheory.BSD.C02
