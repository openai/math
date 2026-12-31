module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Atlasing.Realm.Recovery
import OAI.NumberTheory.Langlands.RankPP.Transport
import OAI.NumberTheory.Langlands.PP.CutsBasic
import OAI.NumberTheory.Langlands.ObsBasic

/-!
# Loading physical predicates into a reblocked word
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Atlasing

open Set
open scoped Ac

namespace Realm

open scoped ENNReal

variable (R : Realm) (X : Word)

/-- Packing a block-shaped array into the word unit. -/
def loader : IsoA (R.L.mat X) (R.L.block X Mat.one) :=
  Mat.iso ⟨fun i => ((), i), fun i => i.2, fun _ => rfl, fun _ => rfl⟩

def load (p : R.S.pred (R.L.mat X)) (hp : Supports (range (R.axis X)) p) : (R.sys X).pred Mat.one :=
  (R.desk X).wrap (R.S.map (R.loader X).hom p) ((R.context X).map _ hp)

variable {X} {p q : R.S.pred (R.L.mat X)}
variable (hp : Supports (range (R.axis X)) p) (hq : Supports (range (R.axis X)) q)

theorem view_load :
    R.view (R.load X p hp) = R.S.map (R.loader X).hom p :=
  (R.desk X).view_wrap ..

theorem load_sup {r} (hr : Supports (range (R.axis X)) r) (he : r = p ⊔ q) :
    R.load X r hr = R.load X p hp ⊔ R.load X q hq := by
  apply R.view_inj
  rw [R.view.app_sup, view_load, view_load, view_load, he, R.S.map_sup]

theorem len_load :
    R.L.size X * (R.sys X).len (R.load X p hp) = R.S.len p := by
  rw [← len_view, view_load]
  exact R.S.rk_map_hom ..

theorem dist_load :
    R.L.size X * dist (R.load X p hp) (R.load X q hq) = dist p q := by
  rw [← dist_view, view_load, view_load, R.S.dist_map_hom]

theorem cost_load (h : R.S.Gauge) :
    ENNReal.ofReal (R.L.size X) * R.height h X (R.load X p hp) = h p :=
  (R.view_cost h _).symm.trans (by rw [view_load, h.map_hom])

theorem zero_load (h : R.S.Gauge) (hp0 : h p = 0) : R.height h X (R.load X p hp) = 0 := by
  rw [← cost_load _ hp] at hp0
  exact (mul_eq_zero.mp hp0).resolve_left (R.L.factor_ne_zero X)

theorem specializes {W : R.S.Window} (g : R.Coherent W) (he : W.sp p ≤ W.sp q) :
    (R.window g X).sp (R.load X p hp) ≤ (R.window g X).sp (R.load X q hq) := by
  apply ((R.desk X).sp_le W _ _).mpr
  rw [view_load, view_load, W.sp_map_iso, W.sp_map_iso]
  exact W.dst.map_mono _ he

/-- Normalize the proxy bound from any given supported proxy. -/
theorem normalize_proxy (h : R.S.Gauge) (hw : 1 ≤ R.L.size X)
    {m δ : ℝ} (hδ : 0 ≤ δ)
    (proxy : ∃ q, Supports (range (R.axis X)) q ∧ dist p q ≤ δ ∧
      h q ≤ ENNReal.ofReal (R.L.size X * m + δ)) :
    ∃ z, R.L.size X * dist (R.load X p hp) z ≤ δ ∧ R.height h X z ≤ ENNReal.ofReal (m + δ) := by
  obtain ⟨q, hq, hd, hc⟩ := proxy
  refine ⟨R.load X q hq, (R.dist_load ..).trans_le hd, ?_⟩
  apply R.L.cancel X
  rw [cost_load, ← ENNReal.ofReal_mul (R.L.pos X).le, mul_add]
  exact hc.trans (ENNReal.ofReal_le_ofReal (add_le_add le_rfl (le_mul_of_one_le_left hδ hw)))

/-- Book costs can be read even after stabilization. -/
theorem price_load (h : R.S.Gauge) (T : R.kit.Stabilization) (d : X.Placement) :
    h p = ENNReal.ofReal (R.L.size X) * T.gauge (R.height h) (T.put d (R.load X p hp)) := by
  rw [exact_cost, cost_load]

end Realm
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Atlasing
