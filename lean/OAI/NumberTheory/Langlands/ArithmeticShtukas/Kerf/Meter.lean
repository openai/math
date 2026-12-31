module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Squeeze
public import OAI.NumberTheory.Langlands.Reservoir.Pier
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rivet
import OAI.NumberTheory.Langlands.PierLaw

/-!
## Metering X through the Y sensor
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf

open _root_.CategoryTheory LatticeModifications Cache TriCat Filter
open scoped Ac

open Reservoir PIT Topology DG

variable {I D : Type} [AddCommGroup D] {R : River I} {b : R.Boat}
  {H : Hedge b.M} {eff : D → Prop}
  {C : TriCat.{0}} {y : (H.grove.seeds eff).Rep C}
  {w d : ℝ} {x : (H.grove.seeds eff).Obj} {T : C} {q : y.obj x ⟶ T}

lemma meter {Y : DGCat.{0}} [Stable Y] {G : C ⥤ Y.triCat} (hg : TriCat.Exact G)
    (k : H.Oar) (r : Rivet y) (s : Breakwater y w)
    (h : Pier y w d x q) (lo : 0 < d) (hi : d ≤ w) :
    Metered (d/w) (G.obj (y.obj x)) (G.obj T) := by
  intro D F e P hx
  let J := G ⋙ F
  have ex : TriCat.Exact J := hg.comp e
  have p : Pier (y.post J) w d x (J.map q) :=
    fun f g hf hg => (h f g hf hg).map ex
  have r' : Rivet (y.post J) :=
    ⟨fun h => congrArg J.map (r.same h),
      fun h => (congrArg J.map (r.refl h)).trans (J.map_id _),
      fun h => (J.map_comp _ _).symm.trans (congrArg J.map (r.seq h))⟩
  have s' : Breakwater (y.post J) w := by
    intro d lo hi x
    obtain ⟨U,f,u⟩ := s d lo hi x
    exact ⟨_,J.map f,fun _ _ a b => (u _ _ a b).map ex⟩
  refine p.charge r' k s' lo hi (P := P) (p := -1/2) ?_
  filter_upwards [eventually_lt_nhds (show (-1/2:ℝ) < 0 by norm_num),
    eventually_gt_nhds (show (-1:ℝ) < -1/2 by norm_num)] with a ha ha'
  exact ⟨hx.1 ha, P.low_mono hx.2 (by linarith only [ha'])⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf
