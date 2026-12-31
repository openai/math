module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Wheeled
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Punch.ClearTack
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Breeze
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Current
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.RibSwarm

/-! A loft string is a current through Swarm batch nodes. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open _root_.CategoryTheory DG
open LatticeModifications PIT Supply Cuisine Emission

variable {I : Type} {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Theme I}
variable (x : Years K S) (U : UFrame I) (c : Seal.Mode) (F : Face) (m : S.Records)
variable {Z : Type}

open Lab Probe
open scoped Ac
variable {x U c F m} {σ : Type} [Fintype σ] {d : σ → ℕ}
  {s : Stencil σ F} {G : Graph} {r r' : ℝ} {wide : Qty → Prop}
variable {X : Punch (program x U F m) G (Line ℚ d)}
variable {a b : Stamp (x.machine m)} {R : Recipe U (x.lamp m) Z} {z : Z}

variable {w : Kite (x.machine m) a b} (l : X.Loft (x.viewer m) w) (h : X.Dot)

theorem loft_current
    (ta : Tested X a s r) (tb : Tested X b s r') (taut : X.Taut)
    (wind : w.Blows (m.station U F) (x.lamp m)) (hh : h.Live) :
    Tide.Current (m.station U F) (x.lamp m) False
      (Swarm (m.station U F) (h.plate a).tag.width)
      (h.atBatch a.batch) (h.atBatch b.batch) (l.string hh).iso := by
  obtain ⟨la,lm,rb,rm⟩ := wind _ _ (taut.draft hh)
    (taut.fits ta.toPlaced h) (taut.fits tb.toPlaced h)
  have e : (h.plate a).tag.width = h.body.tag.width := by
    change 0 + h.left.tag.width + h.right.tag.width = h.left.tag.width + h.right.tag.width
    rw [zero_add]
  rw [e]
  refine Tide.Route.trans (b := h.atBatch w.left) ?_ ?_
  · exact .edge (pull_swarm (h.reel _) la.1) (pull_swarm (h.reel _) la.2.1)
      ⟨h.leg w.la, rfl, False.elim⟩
  refine Tide.Route.trans (b := h.atBatch w.mid) ?_ ?_
  · exact .symm (.edge (pull_swarm (h.reel _) lm.1) (pull_swarm (h.reel _) lm.2.1)
      ⟨h.leg w.lm, rfl, False.elim⟩)
  refine Tide.Route.trans (b := h.atBatch w.right) ?_ ?_
  · exact .edge (pull_swarm (h.reel _) rm.1) (pull_swarm (h.reel _) rm.2.1)
      ⟨h.leg w.rm, rfl, False.elim⟩
  · exact .symm (.edge (pull_swarm (h.reel _) rb.1) (pull_swarm (h.reel _) rb.2.1)
      ⟨h.leg w.rb, rfl, False.elim⟩)

include l in
theorem lofty
    (steam : Steam x U F m)
    (ta : Tested X a s r) (tb : Tested X b s r) (taut : X.Taut)
    (wind : w.Blows (m.station U F) (x.lamp m))
    (move : Tide.Switch (m.station U F) R wide False (Swarm (m.station U F)))
    {v : G.Obj} {J} {j : (showSeed x U c F m).obj (X.seeds.obj v) ⟶ J}
    (old : ProbeAt X c s a r wide R z v j) :
    ProbeAt X c s b r wide R z v j := by
  refine Exhibits.restrict old l.matchRoll fun t live wid => ⟨wid, ?_⟩
  let h : X.Dot := ⟨v,t⟩
  exact move wid (steam.buoyant ta h live).choose_spec (steam.buoyant tb h live).choose_spec
    (loft_current l h ta tb taut wind ((h.live_iff _).mp live)) z

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
