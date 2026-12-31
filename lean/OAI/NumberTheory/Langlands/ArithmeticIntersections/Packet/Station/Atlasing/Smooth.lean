module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Atlasing.Realm.Gear
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MobilePP.MobileMetric
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Corner.CornerSoft
import OAI.NumberTheory.Langlands.RankedLimit
import OAI.NumberTheory.Langlands.PP.Prod
import OAI.NumberTheory.Langlands.RankPP.RankLip

/-!
# Regularized gauge on all shapes, as a Height
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Atlasing

open Set
open scoped Ac

namespace Smooth

open scoped ENNReal
variable {S : Space} (h : S.Gauge) (t : ℝ≥0∞)
variable {a b : Mat}

-- Corner.soft and its submodularity, here in any shape.
def toll (x : S.pred a) : ℝ≥0∞ :=
  ⨅ y, h y + t * edist x y

theorem le (x y : S.pred a) : toll h t x ≤ h y + t * edist x y :=
  iInf_le (fun y => h y + t * edist x y) y

theorem le_self (x : S.pred a) : toll h t x ≤ h x := by simpa using le h t x x

theorem submod (x y : S.pred a) :
    toll h t (x ⊔ y) + toll h t (x ⊓ y) ≤ toll h t x + toll h t y := by
  rw [toll.eq_def h t x, ENNReal.iInf_add]
  refine le_iInf fun z => ?_
  rw [toll.eq_def h t y, ENNReal.add_iInf]
  refine le_iInf fun w => ?_
  refine (add_le_add (le h t _ (z ⊔ w)) (le h t _ (z ⊓ w))).trans ?_
  rw [add_add_add_comm, add_add_add_comm (h z), ← mul_add, ← mul_add]
  refine add_le_add (h.submod ..) (mul_le_mul_right ?_ t)
  simp only [edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg]
  exact ENNReal.ofReal_le_ofReal (dist_sup_add_dist_inf ..)

theorem zero {x : S.pred a} (hx : h x = 0) : toll h t x = 0 :=
  nonpos_iff_eq_zero.mp ((le_self h t x).trans hx.le)

theorem map (f : Mor a b) (x : S.pred a) : toll h t (S.map f x) ≤ toll h t x := by
  refine le_iInf fun y => (le h t _ (S.map f y)).trans ?_
  rw [edist_dist, edist_dist]
  exact add_le_add (h.map_le ..) (mul_le_mul_right (ENNReal.ofReal_le_ofReal (S.dist_map ..)) _)

theorem prod (x : S.pred a) (y : S.pred b) :
    toll h t (S.prod x y) = toll h t x + toll h t y := by
  apply le_antisymm
  · rw [S.prod_eq_sup]
    exact le_self_add.trans ((submod h t ..).trans (add_le_add (map ..) (map ..)))
  · have v := submod h t (S.prod x y) (S.prod ⊥ ⊤)
    rw [zero h t (show h (S.prod (⊥ : S.pred a) (⊤ : S.pred b)) = 0 from by
      rw [h.add, h.bot, h.top, add_zero]), add_zero,
      S.prod_sup_prod, S.prod_inf_prod, sup_bot_eq, sup_top_eq, inf_bot_eq, inf_top_eq] at v
    refine le_trans (add_le_add ?_ ?_) v
    · exact (congrArg (toll h t) (S.map_fst_prod _ _)).ge.trans (map ..)
    · exact (congrArg (toll h t) (S.map_snd_prod _ _)).ge.trans (map ..)

def height : S.Height where
  val := toll h t
  bot := zero _ _ h.bot
  top := zero _ _ h.top
  graph f := zero _ _ (h.graph f)
  add := prod h t
  submod := submod h t

theorem smul (g : Sym) (x : S.pred a) : height h t (g • x) = height h t x := by
  have u (k : Sym) (p : S.pred a) : height h t (k • p) ≤ height h t p := by
    refine le_iInf fun q => (le h t _ (k • q)).trans ?_
    rw [h.val_smul, edist_dist, edist_dist, S.dist_smul]
  exact le_antisymm (u g x) (by simpa using u g⁻¹ (g • x))

/-- Tolls approach physical cost. -/
theorem high (x : S.pred a) {v : ℝ≥0∞} (hv : v < h x) :
    ∃ t : ℝ≥0∞, t ≠ ∞ ∧ v < height h t x := by
  obtain ⟨c, hvc, hcx⟩ := exists_between hv
  obtain ⟨ε, hε, hεc⟩ := EMetric.mem_nhds_iff.mp (h.lsc a x _ hcx)
  obtain ⟨b, vb, t, ht, H⟩ := Corner.expensive hvc hε
  refine ⟨t, ht, vb.trans_le (le_iInf fun y => ?_)⟩
  by_contra! he
  obtain ⟨hd, hc⟩ := H _ _ he
  exact hc.not_ge (hεc (show edist y x < ε by rwa [edist_comm])).le

end Smooth
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Atlasing
