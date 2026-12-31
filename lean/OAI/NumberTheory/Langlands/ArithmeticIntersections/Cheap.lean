module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.SkyGood
public import OAI.NumberTheory.Langlands.EN.Geo.Sub
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.OrdFrame.Kit
public import OAI.NumberTheory.Langlands.KitFun.FromFinite
public import OAI.NumberTheory.Langlands.KitFun.Powers
public import OAI.NumberTheory.Langlands.EN.Physical
public import OAI.NumberTheory.Langlands.EN.PullSplit
public import OAI.NumberTheory.Langlands.PullControl
import OAI.NumberTheory.Langlands.EntropySplit
import OAI.NumberTheory.Langlands.EN.Geo.Embed.EmbedControl
import OAI.NumberTheory.Langlands.EN.GoodCost
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
public import OAI.NumberTheory.Langlands.EN.ReadingDefs

/-! # The whole free state geometry (fixed:retention)

Take ALL states of height zero. These give a sub-geometry including
control, split projection (intrinsic and in the ambient Geo) and its
compatibility with regrouping. In the ordinary case exactly repeat
finite alphabets to get a geometry on the finite kit with anchor speed
given by entropy. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open EN Lab WorldLaw

namespace Sky

variable {K : LabelKit} {R : Arith} (N : Sky K R) [N.Good]
variable {A B : Lab K}

local notation "ZZ" => N.world Empty.elim

def cheapest : N.gen.Sub where
  set A := {x : State N.gen A | (ZZ).height x ≤ 0}
  closed A := (height_lsc (W := ZZ) A).isClosed_preimage 0
  convex A := by
    rintro x (hx : (ZZ).height x ≤ 0) y (hy : (ZZ).height y ≤ 0) t ht ht'
    rw [← EReal.coe_zero] at hx hy
    simpa using (convex (W := ZZ) A).height hx hy ht ht'
  zero_mem A := (height_zero (W := ZZ) A).le
  push_mem e _ hx := le_trans (height_push (W := ZZ) e _).le hx
  tens_mem hx hy :=
    le_trans (height_tens (W := ZZ) _ _).le (add_nonpos hx hy)
  warm_mem t hx := le_trans (height_warm (W := ZZ) _ t).le hx

def cheap : Geo K := N.cheapest.geo

abbrev saved : N.cheap.Embed N.gen := N.cheapest.embed

theorem height_saved (x : State N.cheap A) : N.height (N.saved x) = 0 :=
  le_antisymm x.2 (height_nonneg (W := ZZ) _)

theorem speed_cheap (A) : rate N.cheap A = rate N.gen A := rfl
theorem warm_saved (x : State N.cheap A) (t) : warm (N.saved x) t = N.saved (warm x t) := rfl

instance : IsCone N.cheap := N.cheapest.cone (by
  rintro A x (hx : (ZZ).height x ≤ 0) t ht
  have ex := le_antisymm hx (height_nonneg (W := ZZ) _)
  change (ZZ).height (dilate t x) ≤ 0
  rcases ht.eq_or_lt with h|h
  · rw [← h, zero_dilate, height_zero]
  · rw [height_hom (W := ZZ) x h, ex, mul_zero])

instance : Control N.cheap := N.saved.control

theorem split_saved (x : State N.cheap (A.prod B)) :
    EN.split (N.saved x) = (N.saved (EN.split x).1, N.saved (EN.split x).2) := by
  let z := N.saved x
  have h : (ZZ).height (splitProj z) ≤ (ZZ).height z := by
    simpa [World.localCost, baseCost] using
      SplitCost.le (W := ZZ) ∅ (fun v => v.elim) (fun v => v.elim) z
  rw [splitProj, height_tens] at h
  have h' := h.trans (N.height_saved x).le
  let a : State N.cheap A :=
    ⟨_, (le_add_of_nonneg_right (height_nonneg _)).trans h'⟩
  let b : State N.cheap B :=
    ⟨_, (le_add_of_nonneg_left (height_nonneg _)).trans h'⟩
  have e := split_eq_of_min x a b (fun c d => splitProj_min z (N.saved c) (N.saved d))
  rw [e]
  rfl

instance : Split N.cheap where
  grouped x y := by
    have e := Split.grouped (N.saved x) (N.saved y)
    rw [← N.saved.map_tens, ← N.saved.map_push, split_saved, split_saved, split_saved] at e
    exact Prod.ext (Subtype.ext (congr_arg Prod.fst e)) (Subtype.ext (congr_arg Prod.snd e))

end Sky

namespace OrdFrame

open _root_.Filter Topology

variable (o : OrdFrame)

abbrev turns (n : ℕ) : KitFun finiteKit finiteKit :=
  KitFun.power (Fin (n.factorial * (o.M n : ℕ)))

private theorem tends_loop (A : Lab finiteKit) :
    Tendsto (fun n => logCard (o.turns n A) / o.R n) o.U.f (𝓝 (1 * logCard A)) := by
  refine tendsto_const_nhds.congr fun n => ?_
  change _ = logCard (Fin (n.factorial * _) → A) / _
  rw [logCard, logCard, Nat.card_fun, Nat.card_fin, Nat.cast_pow, Real.log_pow,
    Nat.cast_mul, eq_div_iff (o.R_pos n).ne', one_mul, mul_comm]
  rfl

theorem regular_loop (A) : o.labScale.family.ok (fun n => o.turns n A) :=
  LabScale.regular_of_tendsto (o.tends_loop A)

/-- Repeat each alphabet and each gate. -/
def loop : KitFun finiteKit o.kit :=
  .fromFinite o.labScale.family o.turns o.regular_loop

theorem loop_gate {A B} (f : Gate A B) :
    (o.loop A).Reps (o.loop B) (o.loop.gate f) (fun n => (o.turns n).gate f) :=
  KitFun.fromFinite_map o.labScale.family _ o.regular_loop f.toMap

theorem loop_mul (A B) :
    ((o.loop A).prod (o.loop B)).Reps (o.loop (A.prod B))
      (o.loop.mul A B) (fun n => (o.turns n).mul A B) :=
  KitFun.fromFinite_mul o.labScale.family _ o.regular_loop A B

theorem rate_loop (G : Geo o.kit) (h : ∀ A, rate G A = o.labScale.rate A) :
    HasRate (G.pull o.loop) 1 :=
  fun A => (h (o.loop A)).trans
    (tendsto_nhds_unique (o.labScale.tendsto_rate _) (o.tends_loop A))

/-- Thus prediction on `N.cheap.pull o.loop` with reading variances the entropies. -/
theorem repeated_cheap {R} (N : Sky o.kit R) [N.Good]
    (h : ∀ A, rate N.gen A = o.labScale.rate A) :
    let G := N.cheap.pull o.loop
    IsCone G ∧ HasRate G 1 ∧ Split G ∧ Control G :=
  ⟨inferInstance, o.rate_loop N.cheap h, inferInstance, inferInstance⟩

theorem saved_tag {R} (N : Sky o.kit R) [N.Good]
    {A B : Lab finiteKit} (p : Piece A B) :
    N.saved (repeated (tag (N.cheap.pull o.loop) p)) =
      repeated (tag (N.gen.pull o.loop) p) := rfl

end OrdFrame

end OAI.NumberTheory.Langlands.ArithmeticIntersections
