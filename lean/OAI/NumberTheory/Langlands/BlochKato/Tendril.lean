module

public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.Trellis
public import OAI.NumberTheory.Langlands.StripClip
public import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.SunAPI
import OAI.NumberTheory.Langlands.ScoreAlgebra
import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-!
# Shifting both strip labels
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato


theorem shift_scale_comm {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    (x : Score2 L) {t} (ht : 0 ≤ t) (c : ℝ) :
    (x.addConst c).scale t = (x.scale t).addConst (t*c) := by
  obtain rfl|h := ht.eq_or_lt
  · rw [zero_mul, Score2.addConst_zero]
    apply Score2.ext
    simp only [Score2.toScore_scale, Score.scale_zero]
  apply Score2.ext
  funext z
  simp only [Score2.toScore_scale, Score2.toScore_addConst, Score.ge_scale _ h, Score.ge_addConst]
  congr 1
  field_simp

namespace World.Booth

open Descent Section Fam _root_.Filter ArithmeticIntersections Packet Mark

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} {W : World C k B E r s} [HaveMarker]
  {T : Surface (C.G k)}
  [LMS.CompletionTheory.{0}]
  (b : W.Booth T) (i : Bool) (p : T.Bad)

local notation "R" => b.F.farScope i p
local notation "φ" => logPrime p.val
local notation "Y" => W.Sea p.val
variable (V : b.F.Model → W.Sea p.val → Prop)

namespace Trellis

variable [b.F.Sound] [BasicAPI] [AxisAPI] [OrdinaryAPI] [Scope.RoomAPI]
  {b i p V}
  (L : b.Trellis i p V)
  (s' : (b.F.farScope i p).Valid)
include L
include s'


theorem scalar {t : ℝ} (ht : 0 ≤ t) :
    b.stake i p V (shift 0 (-t)) (shift 0 (t * φ)) := by
  let m : b.Room i p := (R).pt ((R).strip (-t) 0 (b.F.gen (b.viewer.bar ⊤)))
  have r := L.ext ⊤ t ht
  rw [show W.fresh.emb (⊤ : W.fresh.space.pred Mat.one) = ⊤ by rfl, W.mega.sun_top_strip _ (mul_nonneg ht (logPrime_pos _).le)] at r
  have h : b.stake i p V m (shift 0 (t * φ)) := ⟨_,r,rfl⟩
  have g : (R).Good (b.F.gen (b.viewer.bar ⊤)) := b.F.actual_gen _
  have le : shift 0 (-t) ≤ m := s'.lower_strip g (by linarith)
  have e := (L.opp s').length h
  rw [BT.rk_shift, Mega.Cell.mass, Mega.Cell.rk_zero, one_mul, zero_add] at e
  suffices m = shift 0 (-t) by rwa [← this]
  apply Eq.symm
  apply eq_of_le_of_rk_ge le
  apply le_of_eq
  rw [BT.rk_shift, s'.fm.mass, s'.rk_zero]
  apply mul_left_cancel₀ (logPrime_pos p.val).ne'
  linarith


theorem grows {x a} (h : b.Samples i p V x a) {t : ℝ} (ht : 0 ≤ t) :
    b.buds i p V ((R).pt ((R).strip (-t) 0 (b.F.gen x)))
      (W.mega.sun (W.spec p.val) a (t*φ)) := by
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
  have f : b.stake i p V ((R).pt ((R).strip (-(t+u)) 0 (b.F.gen x)))
      (W.mega.sun (W.spec p.val) a ((t+u)*φ)) :=
    ⟨_, h (t+u) (add_nonneg ht hu), rfl⟩
  have g : (R).Good (b.F.gen x) := b.F.actual_gen _
  have r := (L.opp s').inf f (L.scalar s' hu)
  rw [s'.clip_neg g ht hu, add_mul,
    W.mega.sun_clip_sup _ _ (mul_nonneg ht (logPrime_pos _).le)
      (mul_nonneg hu (logPrime_pos _).le)] at r
  rwa [mul_comm φ u]

theorem talks [Scope.SunAPI] {x a} (h : b.Samples i p V x a) :
    b.TalksTo i p x a (b.grow i p V) := by
  intro t ht
  have g : (R).Good (b.F.gen x) := b.F.actual_gen _
  have le : -t ≤ 0 := by linarith
  have hit := L.grows s' h ht
  apply relClose_of
  simp only [spindrift, Square.Viewer.spark]
  rw [(L.dual s').length hit, shift_scale_comm _ ht]
  let m := (R).pt ((R).strip (-t) 0 (b.F.gen x))
  rw [show - -(φ * rk m) = -(φ * -rk m) by ring]
  convert (L.dual s').slide hit (-rk m) using 1
  unfold m
  rw [s'.fm.rk_pt (s'.sees_strip le g), s'.height_strip le g, ← s'.sf.sun_strip g le,
      ← s'.sf.sun_add, Score2.addConst_addConst, zero_sub, neg_neg]
  ring_nf

theorem pasture [BT.AptAPI.{0}] [Scope.SunAPI] (A : b.F.Affine) :
    b.Pasture i p (b.grow i p V) where
  toSimGraph := (L.dual s').graph
  convex := (L.dual s').dom_convex
  approx := L.approx s' A
  ext u := L.talks s' (L.ext u)
  test P _ u hp hn hw d := L.talks s' (L.test P u hp hn hw d)

end Trellis
end World.Booth
end OAI.NumberTheory.Langlands.BlochKato
