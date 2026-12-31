module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.Beacon
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.Nursery
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalDisp
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.Dawn
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PFAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.WorldExists
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge.MomentsProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge.CenterLim
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Scales.ScaleLTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Scales.ScaleEval
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.StateValue

/-! Crew assembles all local decks with the generic one.

* Crew.mix: simultaneous data.
* crew: existence (requires moments for places in W, local scaling).
* Crew.conditions: full system of deck laws and compatibilities;
  last field is PF via the static PFAPI in the recovered system
  applied to the growth ladder transported by Towed. -/

open OAI.CategoryTheory.Langlands

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle
open scoped Ac
open Arith Filter

variable {I : Type} {c : Clock I} {A S : Arith}

variable {J : Ribbon A.B} {p : Passage c.U (ebb A c) S} {F : Frame c S.B}

variable {W : Set A.Place} {N : Type}
variable [Full A] [Full S] [BandAPI A] {b : Spring J p F}
variable [SlopeTensor A] [∀ v : W, v.val.Central]
variable [∀ i, SlopeTensor (ebb A c i)] [∀ v : W, ∀ i, (lock c v.val i).Central]

structure Crew (s : Skipper b W N) where
  spot : W → S.Place
  central (v) : (spot v).Central
  port (v : W) : Harbor b v.val (spot v)
  beacon (v : W) : Beacon (port v)

attribute [instance] Crew.central

namespace Crew

variable {s : Skipper b W N} (q : Crew s)

/-- Simultaneous package for D. -/
def mix [GoodModelAPI] : Mix W I N where
  world v := (q.beacon v).sea.base
  gen := s.deck
  loc v z := (q.port v).bell s ((q.beacon v).obs z) ((q.beacon v).sea.atNew z)

theorem coprime [PlaceBridgeAPI] (cp : W.Pairwise fun v u => v.Coprime u) {v u : W}
    (h : v ≠ u) : (q.spot v).Coprime (q.spot u) :=
  hook_coprime (q.port v).br (q.port u).br (cp v.2 u.2 (Subtype.coe_injective.ne h))

theorem weight (v) : (q.spot v).weight = v.val.weight :=
  tendsto_nhds_unique (q.port v).br.weight tendsto_const_nhds

end Crew

namespace Skipper

open scoped NNReal

variable (s : Skipper b W N) {K : Type}

abbrev stamp {x y : Rack I (A.boundCat W) K}
    (hx : x.Valid c.timer (genKit W)) (hy : y.Valid c.timer (genKit W)) (f : Arr x.obj y.obj) :
    Mor (s.berth x hx).gen (s.berth y hy).gen :=
  s.gush.send (node x hx) (node y hy) f

abbrev bright (x : Rack I (A.boundCat W) K)
    (hx : x.Valid c.timer (genKit W)) (u) (t : ℝ≥0) :=
  Add.add (s.dry x hx u) ((s.berth x hx).hn.scale t)

omit [SlopeTensor A] [∀ v : W, v.val.Central]
  [∀ i, SlopeTensor (ebb A c i)] [∀ v : W, ∀ i, (lock c v.val i).Central] in
theorem flare [SingAPI S.G] {x y : Rack I (A.boundCat W) K}
    (hx : x.Valid c.timer (genKit W)) (hy : y.Valid c.timer (genKit W))
    (u f z) (t : ℝ≥0)
    (g : (s.stamp hx hy f).ScoreCost (s.bright x hx u t) (s.bright y hy u t) z) :
    s.deck.call (x.place (fun _ => t) u) (y.place (fun _ => t) u) f z = 0 := by
  refine (s.ink.place_zero_iff _ u hx hy f z).mpr ?_
  unfold Ink.Vanishes
  rw [s.day.tint s.gush _ rfl, s.day.tint s.gush s.ink rfl u t y hy]
  exact g

end Skipper

namespace Crew

variable {s : Skipper b W N} (q : Crew s) {K : Type}
  {x y : Rack I (A.boundCat W) K} {f : Arr x.obj y.obj}
  [p.PairTwistRules] [GoodModelAPI]

theorem visible (hf : Safe c.timer (genKit W) x y f) (v) :
    (q.spot v).Visible (s.berth x hf.src) (s.berth y hf.tgt) (s.stamp hf.src hf.tgt f) :=
  ((q.port v).lit v.2 s.sound (nSafe hf)).1

theorem chime (hf : Safe c.timer (genKit W) x y f) (v) (z : (q.mix.world v)) (u) :
    (q.mix.loc v z).call (x.place id u) (y.place id u) (fun i => atPlace v (f i)) =
      (q.spot v).cellCall ((q.beacon v).sea.atNew z) _ _
        (s.dry x hf.src u) (s.dry y hf.tgt u)
        ((q.spot v).showing (s.berth x hf.src) (s.berth y hf.tgt) (s.stamp hf.src hf.tgt f)) := by
  unfold Skipper.stamp
  erw [((q.port v).lit v.2 s.sound (nSafe hf)).2]
  exact (q.port v).dong s _ _ hf.src hf.tgt id u _

end Crew

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle

end
end

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle
open scoped Ac
open Arith Filter

variable {I : Type} {c : Clock I} {A S : Arith}

variable {J : Ribbon A.B} {p : Passage c.U (ebb A c) S} {F : Frame c S.B}

private theorem iso_len {v : A.Place} (e : v.Eval) {X Y : A.C}
    (i : IsoA X Y) (Z : Sb X) : e.len (i.hom.push Z).obj = e.len Z.obj :=
  e.isState.iso <| (i.hom.push Z).incl_monic.iso (Z.incl_monic.seq i.hom_monic) (by simp [Mor.range_seq])

section

variable (v : A.Place) [v.Central]
  (r : {x : ℝ // 0 < x}) [(v.scale r).Central]

private def wheel [SlopeTensor A] [SlopeTensor (A.scale r)] : Wheel v r where
  map := (v.scales_scale r).lMap
  add := (v.scales_scale r).lMap_add
  seq := (v.scales_scale r).lMap_seq
  tensor := (v.scales_scale r).lMap_tensor
  atL := (v.scales_scale r).lMap_ambToL
  bound := (v.scales_scale r).hasBound_lMap

private theorem scale_call [EvalSimplex] [LocalSingAPI A] [LocalSingAPI (A.scale r)]
    {X Y : A.Bundle} (f : v.Lhom X Y) (e : v.Eval) (x y : ℝ) (h : r * x = y) :
    (v.scale r).singCall ((v.scales_scale r).eval e) ((v.scales_scale r).lMap f) y =
    r * v.singCall e f x := by
  obtain ⟨t, hf⟩ := v.exists_hasBound f
  have h' : r * (t - x) = r * t - y := by rw [mul_sub, h]
  erw [cost_image _ ((v.scales_scale r).hasBound_lMap hf), cost_image _ hf,
    (v.scales_scale r).eval_len, ← (v.scales_scale r).costImage_lMap hf rfl _ h']
  erw [iso_len]
end

variable {W : Set A.Place} {N : Type}
variable [Full A] [Full S] [BandAPI A] {b : Spring J p F}
variable [SlopeTensor A] [∀ v : W, v.val.Central]
variable [∀ i, SlopeTensor (ebb A c i)] [∀ v : W, ∀ i, (lock c v.val i).Central]

theorem crew [GoodModelAPI] [PlaceBridgeAPI] [EvalSimplex] [LocalSingAPI A]
    [∀ i, LocalSingAPI (ebb A c i)] (s : Skipper b W N) : Nonempty (Crew s) := by
  choose w h using fun v : W => hook p v.val
  refine ⟨w, fun v => (h v).some.central,
    fun v => ⟨fun _ => wheel _ _, (h v).some⟩, fun v => ?_⟩
  let δ (i) : v.val.Eval → (lock c v.val i).Eval := (v.val.scales_scale _).eval
  refine ⟨δ, ?_, (sea_exists _ (h v).some.moments δ
    (fun _ => (v.val.scales_scale _).eval.continuous)
    (fun _ => (v.val.scales_scale _).eval_mp.map_eq)).some⟩
  intro i e X Y f x
  apply scale_call v.val (speed c i) f e
  exact inv_mul_cancel_left₀ (by exact_mod_cast (c.pos i).ne') _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle

end
end

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle
open scoped Ac
open Arith Filter

variable {I : Type} {c : Clock I} {A S : Arith}

variable {J : Ribbon A.B} {p : Passage c.U (ebb A c) S} {F : Frame c S.B}

variable {W : Set A.Place} {N : Type}
variable [Full A] [Full S] [BandAPI A] {b : Spring J p F}
variable [SlopeTensor A] [∀ v : W, v.val.Central]
variable [∀ i, SlopeTensor (ebb A c i)] [∀ v : W, ∀ i, (lock c v.val i).Central]

namespace Crew

variable {s : Skipper b W N} (q : Crew s)
variable [GoodModelAPI] [p.PairTwistRules] [Nontrivial N] [SlopeTensor S]
  [PairAPI.{0}] [SingAPI S.G] [CellAPI S]

omit [GoodModelAPI] [PairAPI] in
private theorem limitfee (a b x y z r : ℝ) (h : 0 < a)
    (e : b * x + y + z ≤ a * r) :
    a⁻¹ * b * x + a⁻¹ * (z + y) ≤ r := by
  rw [mul_assoc, ← mul_add, inv_mul_le_iff₀ h]
  linarith

variable [PFAPI S] [PlaceBridgeAPI] (cp : W.Pairwise fun v u => v.Coprime u)
include cp

open Skipper _root_.MeasureTheory

theorem law : q.mix.Law c.timer where
  gen := s.sun.joint _ _
  loc v z := (q.port v).joint _ _ _
  radial := s.sun.radial _ _ (s.day.linear s.gush)
  paintless v z := (q.port v).paintless _ _ _
  continuous v _ _ _ hf := (q.port v).continuous s _ (q.beacon v).sea.continuous _ hf
  agree hf bx by' free v z _ _ := (q.port v).agree s _ _ v.2 hf bx by' free _ _
  dom hf v hb z _ _ := (q.port v).dom s _ _ v.2 hf hb _ _
  pf := by
    intro ι _ u K X Y f hf D δ d split fees a z y x r g t hz hint le gen loc
    obtain ⟨E, tow⟩ := Towed.exists_of_bound p d
    have pos := inv_pos.mpr u.total_pos
    have cp' : Pairwise fun i j => (q.spot (u.spot i)).Coprime (q.spot (u.spot j)) :=
      fun _ _ h => q.coprime cp (u.inj.ne h)
    have mp (v) : MeasurePreserving (q.beacon v).sea.atNew (q.mix.world v).law (q.spot v).law :=
      ⟨(q.beacon v).sea.continuous.measurable, (q.beacon v).sea.map⟩
    have budget : (s.berth X hf.src).Budget (s.berth Y hf.tgt) (s.stamp hf.src hf.tgt f) E :=
      s.sound.budget (nSafe hf) tow fees
    have main := PFAPI.formula (s.canvas_lay X hf.src a) (s.canvas_lay Y hf.tgt a) budget
      _ cp' (fun i => tow.split (q.port _).br (split i)) (fun i => mp (u.spot i)) hint pos
      (mul_nonneg pos.le u.bonus_nonneg) (z₀ := y) (z := x) (t₀ := g)
      (fun hg =>
        (s.ink.place_zero_iff (o := Spring.obs c W) (fun _ => 0) (lay a y)
          hf.src hf.tgt f g).mp (gen (pos_of_mul_pos_right hg pos.le)))
      (fun i => Eventually.of_forall fun w =>
        (congrFun (q.chime hf (u.spot i) w (lay a (x i))) (t i w)).symm.trans (loc i w))
    dsimp only at main
    simp only [q.weight, tow.deg] at main
    unfold Tour.wt at hz
    rw [mul_smul, ← smul_add, ← hz, inv_smul_smul₀ u.total_pos.ne'] at main
    exact s.flare hf.src hf.tgt (lay a z) f r u.color (main.mono (limitfee _ _ _ _ _ _ u.total_pos le))

variable [SingAPI A.G] [GenScrollAPI A]
variable [LocScrollAPI A] [LocalSingAPI A] [LocalSingAPI S]
  [∀ i, LocalSingAPI (ebb A c i)]

theorem conditions : q.mix.Conditions c.timer s.sun.gap where
  law := q.law cp
  gen := s.law
  gen_wire := s.sun.wire _ _ s.gush.law
  gen_cone := s.sun.cone
  gen_read _ := rfl
  gen_base := rfl
  loc v z := (q.port v).law s _ _ s.law ((q.beacon v).obs_law z)
    ((q.beacon v).rings s.ribbon z)
  loc_wire v _ := (q.port v).wire s _ _ (s.sun.wire _ _ s.gush.law)
  loc_read _ _ j := ⟨j.2, rfl⟩
  loc_base _ _ := rfl

end Crew

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle

end
end
