module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Opt.Variance
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Core
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.RankHomGrid
import OAI.ArithmeticGeometry.Langlands.Viaduct.Joint.Pair

/-!
# Quoting pins

Our offers are tests in the low system subject to thinness at zero, paired with high pins.
The bid at each ω is the mixed pairing. Pins use raw units: mean 1, not divided by wire mass.
-/

@[expose] public section
noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Opt

open NumberTheory.Langlands

open _root_.MeasureTheory
open scoped Ac

variable {W : Ac.{0}} [Tensor W] {H L B : WireSys W}
  {Ω : Type} [TopologicalSpace Ω]
variable [H.Complete] [L.Complete]

/-- Thin flag `F` (low) quoted against a pin `k * x` (high). -/
structure Offer (J : Joint H L Ω) (j : B.Emb L) where
  X : W
  x : H.pred X
  k : ℝ
  F : Score (L.pred X)
  nn : 0 ≤ k
  mass : k * rk x = 1
  bd : F.Bounded
  thin : Thin j F 0

namespace Offer

variable {J : Joint H L Ω} {j : B.Emb L} (o : Offer J j)

def pin : Score (H.pred o.X) := (Score.ind o.x).scale o.k

lemma pin_bd : o.pin.Bounded := (Score.bounded_ind _).scale _

lemma pin_nn : 0 ≤ o.pin := by
  simpa only [mul_zero] using! ((Score.inRange_ind o.x).scale o.nn).1

def bid (ω) := J.pair ω o.pin o.F

lemma cont : Continuous o.bid := J.continuous_pair o.pin_bd.l2 o.bd.l2

def cut (ω) : (J.world ω).pred o.X := (J.left ω) o.x
def flag (ω) := ((J.right ω).rankHom _).mapScore o.F

def variance (ω) := noise (o.flag ω) (o.cut ω) o.k

omit [H.Complete] in
lemma mass_cut (ω) : o.k * rk (o.cut ω) = 1 := by
  rw [cut, WireSys.Emb.rk_app, o.mass]

omit [H.Complete] in
lemma flag_bd (ω) : (o.flag ω).Bounded := o.bd.mapScore _

omit [H.Complete] in
lemma variance_le (ω) : o.variance ω ≤ o.k * o.F.pair o.F := by
  refine (noise_le (o.flag_bd ω).l2 _ o.nn).trans_eq ?_
  rw [flag, RankHom.pair_mapScore, WireSys.Emb.rankHom_scale, one_mul]

lemma unpin (ω) (G : Score (L.pred o.X)) :
    J.pair ω o.pin G = o.k * J.swap.pair ω G (.ind o.x) := by
  rw [Joint.pair_swap, Joint.pair, pin, RankHom.mapScore_scale, Score.scale_pair _ _ o.nn]
  rfl

lemma quote_rate (ω) (G : Score (L.pred o.X)) :
    J.pair ω o.pin G = rate (((J.right ω).rankHom _).mapScore G) (o.cut ω) o.k := by
  rw [o.unpin, Joint.pair, RankHom.mapScore_ind]
  rfl

lemma bid_rate (ω) : o.bid ω = rate (o.flag ω) (o.cut ω) o.k := o.quote_rate ..

def scale {r : ℝ} (hr : 0 ≤ r) : Offer J j where
  X := o.X
  x := o.x
  k := o.k
  nn := o.nn
  mass := o.mass
  F := o.F.scale r
  bd := by exact Score.Bounded.scale o.bd _
  thin z := by
    rw [Score.scale_pair _ _ hr]
    simpa only [zero_mul, mul_zero] using mul_le_mul_of_nonneg_left (o.thin z) hr

lemma bid_scale {r : ℝ} (hr : 0 ≤ r) :
    (o.scale hr).bid = r • o.bid := by
  funext ω
  change J.pair ω o.pin (o.F.scale r) = r * J.pair ω o.pin o.F
  rw [Joint.pair, RankHom.mapScore_scale, Score.pair_scale _ _ hr]
  rfl

omit [H.Complete] in
lemma variance_scale {r : ℝ} (hr : 0 < r) (ω) :
    (o.scale hr.le).variance ω = r ^ 2 * o.variance ω := by
  change noise (((J.right ω).rankHom _).mapScore (o.F.scale r)) (o.cut ω) o.k = _
  rw [RankHom.mapScore_scale, noise_scale _ _ _ hr]
  rfl

end Offer

def pool (J : Joint H L Ω) (j : B.Emb L) :=
  Set.range (fun o : Offer J j => o.bid)

end OAI.ArithmeticGeometry.Langlands.Viaduct.Opt
