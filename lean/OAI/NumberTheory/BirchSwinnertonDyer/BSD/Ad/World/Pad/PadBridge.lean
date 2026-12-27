module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.RoundDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.ApiClip
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky.Grade
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky.Estimates

/-! Gap and the identity shear estimate for pads. -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.Filter Filter Topology

namespace BSD.Ad.World.Pad

variable {S : World} {I : Span} {α : Type}

lemma Rated.gap_lim [Finite α] {x y : S.Pad I α} {b : ℕ → α → Band}
    {X Y : ∀ n, S.Sky (Labels (b n))} (hx : x.Rated X) (hy : y.Rated Y) :
    Tendsto (fun n => (X n).gap (Y n)) atTop (𝓝 (x.gap y)) := by
  refine (hx.len_lim.sub (hx.low hy).len_lim).congr (fun n => ?_)
  rw [Sky.netLen, Sky.netLen, Sky.len_low]
  abel

variable [Fintype α] [DecidableEq α]

private lemma view_cost (x y : S.Pad I α) (n : ℕ) :
    dist ((x.ten y).view (window _ n))
      (((x.ten y).act (shearMatrix 1)).view (window _ n)) =
        (x.view (window _ n)).disp id (y.view (window _ n)) := by
  let b := window (α ⊕ α) n
  let c := window α n
  have h : FitsBands (shearMatrix (1 : Matrix α α ℝ)) b b :=
    FitsBands.shear (PassBands.one _)
  let e : Labels c × Labels c ≃ Labels b := (Labels.bundle b).toEquiv
  let s : Equiv.Perm (Labels c × Labels c) := shear id
  have z : s.trans (e.trans h.map.toEquiv) = e := by
    apply Equiv.ext
    intro a
    change Labels.run b b (shearMatrix 1) (Labels.bundle b (a.1,a.2 - a.1)) = _
    rw [Labels.run_shear, Labels.run_one]
    change Labels.bundle b (a.1,a.2-a.1 + Labels.extract c c a.1) = _
    rw [Labels.extract_self, sub_add_cancel]; rfl
  rw [view_act h, view_ten]
  let z₀ := (x.view c).ten (y.view c)
  change dist (z₀.perm e) ((z₀.perm e).perm h.map.toEquiv) = dist z₀ (z₀.perm s)
  conv_rhs => rw [← Sky.dist_perm (e.trans h.map.toEquiv), ← Sky.perm_trans s, z, dist_comm]
  rw [Sky.perm_trans]

theorem cost_one {x y : S.Pad I α} (hx : x.Local) (hy : y.Local) :
    x.shearCost 1 y ^ 2 ≤ 2 * I.width * y.gap x := by
  apply le_of_tendsto_of_tendsto'
    (((x.ten y).val.window_conv.dist_lim
      ((x.ten y).act (shearMatrix 1)).val.window_conv).pow 2)
    (tendsto_const_nhds.mul (hy.rated_window.gap_lim hx.rated_window))
  intro n
  erw [view_cost]
  exact (x.caps_view _).shear (y.caps_view _) id

end BSD.Ad.World.Pad

end OAI.NumberTheory.BirchSwinnertonDyer
