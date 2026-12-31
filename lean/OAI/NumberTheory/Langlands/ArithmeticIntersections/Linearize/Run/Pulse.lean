module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize.Run.Bin
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.RankPP.Transport
import OAI.NumberTheory.Langlands.Degree.DegreeProfit

/-!
# A pulse for conditioning

Label and tilt defining a slope filtration. Stability allows conditioning
directly in each of its bins, without further preparation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize

open Elim
open scoped Ac

variable {C : Ac.{0}} [Tensor C] {S : Symbols C} {W : WireSys C}
variable {I : Initial S W} {ε : ℝ} {A B : C}

namespace Run

structure Pulse (T : Run I 0) (A : C) where
  label : S.sym A
  tilt : CutTilt (T.V.pred A)

namespace Pulse

variable {T : Run I 0} (a : T.Pulse A)

/-- Tilted degree. -/
def degree : Degree (T.V.pred A) :=
  T.price.tilt a.label a.tilt

/-- Tilted product degree. -/
def up (y : S.sym B) : Degree (T.V.pred (A ⊗ₒ B)) :=
  T.price.tilt (S.tensor a.label y) (a.tilt.refMap (T.V.ten.cyl B))

/-- Profits are stable under extension to other trials. -/
def Stable : Prop :=
  ∀ (U : Run I 0) (f : T.V.Emb U.V) (_ : ∀ {B} (q : W.pred B), f (T.e q) = U.e q)
    (_ : ∀ {B} (y : S.sym B) (p : T.V.pred B), T.D y p ≤ U.D y (f p)),
    (U.price.tilt a.label (a.tilt.refMap f.app)).profit = a.degree.profit

/-- Upper bound after tensor with neutral labels. -/
def Upper : Prop :=
  ∀ {B} {y : S.sym B}, I.N y → ∀ t : ℝ, ∀ p : T.V.pred (A ⊗ₒ B),
    (a.up y).net t p ≤ ↑(W.mass B * a.degree.profit t)

end Pulse

-- Spectator

variable {T : Run I 0}

/-- Positive-mass wire with neutral label. -/
structure Watch (T : Run I 0) (B : C) where
  y : S.sym B
  hy : I.N y
  pos : 0 < T.V.mass B

namespace Watch

open WireSys

variable (w : T.Watch B)

def offer : T.Offer B := ⟨w.y, [], 0⟩

theorem proj (x : S.sym A) : (w.offer.proj x).D = T.D (S.tensor w.y x) := by
  apply Degree.ext
  intro p
  rw [Offer.D_proj]
  simp [Offer.extra, Offer.proj, offer]

/-- Corner restriction to the whole wire, with no tilt. -/
def bin : T.Bin B 0 where
  a := w.offer
  c := ⟨⊥, ⊤, by
    refine lt_of_le_of_ne bot_le ?_
    intro h
    have k := congrArg rk h
    rw [rk_bot] at k
    exact w.pos.ne k⟩
  v := 0
  lo x := by rw [proj]; simp
  hi x := by
    rw [proj, TensorPP.cyl_top, ← Degree.coe_total, T.total, I.total_tensor,
      I.N_total w.hy, T.V.rk_top, T.mass_eq, zero_mul, mul_zero]
  gap {A} {x} hx p := by
    rw [proj]
    simpa using (T.neutral (I.N_tensor w.hy hx)).1 _

theorem lo : w.bin.c.lo = ⊥ := rfl
theorem hi : w.bin.c.hi = ⊤ := rfl

theorem width : w.bin.c.width = T.V.mass B := by
  rw [Corner.width, lo, hi, rk_bot, sub_zero, T.V.rk_top]

theorem rank (p : w.bin.c.sys.pred A) :
    T.V.mass B * rk p = rk (w.bin.c.raw p) := by
  rw [← w.width, w.bin.c.width_mul_rk, lo, TensorPP.cyl_bot, rk_bot, sub_zero]

theorem amp (x : S.sym A) (t : EReal) : w.bin.amp x t = ↑(T.V.mass B) * t := by
  simp [Bin.amp, width, Bin.base, lo, show w.bin.v = 0 by rfl]

theorem raw_surjective : Function.Surjective (w.bin.c.raw (X := A)) := by
  intro p
  exact ⟨w.bin.c.grade p, w.bin.c.raw_grade_of_le p
    (by rw [lo, TensorPP.cyl_bot]; exact bot_le)
    (by rw [hi, TensorPP.cyl_top]; exact le_top)⟩

/-- Broadcast across a neutral spectator. -/
theorem raw_cast (p : T.V.pred A) :
    w.bin.c.raw (w.bin.c.cast p) = T.V.ten.lcyl B p := by
  rw [Corner.raw_cast, lo, hi, TensorPP.cyl_bot, TensorPP.top_rect, sup_bot_eq]

def emb : T.V.Emb w.bin.c.sys where
  app := w.bin.c.cast
  app_top := w.bin.c.cast_top
  app_bot := w.bin.c.cast_bot
  app_map := w.bin.c.cast_map_of_top w.hi
  app_pre := w.bin.c.cast_pre_of_bot w.lo
  app_sup p q := w.bin.c.raw_injective (by
    rw [w.bin.c.raw_sup, raw_cast, raw_cast, raw_cast, TensorPP.lcyl_sup])
  app_inf p q := w.bin.c.raw_injective (by
    rw [w.bin.c.raw_inf, raw_cast, raw_cast, raw_cast, TensorPP.lcyl_inf])
  app_cyl Y _ p := w.bin.c.cast_cyl Y p
  rk_app p := by
    apply mul_left_cancel₀ w.pos.ne'
    rw [rank, raw_cast, TensorPP.lcyl, T.V.rk_map_hom, T.V.rk_cyl, mul_comm]

theorem D_emb (x : S.sym A) (p : T.V.pred A) :
    T.D x p ≤ w.bin.D x (w.emb p) := by
  by_cases h : T.D x p = ⊥
  · exact h.le.trans bot_le
  apply w.bin.amp_le x
  change _ ≤ w.bin.amp _ (w.bin.D x (w.bin.c.cast p))
  rw [w.bin.amp_D, raw_cast, show w.bin.a = w.offer by rfl, proj, TensorPP.lcyl,
    T.D_match (S.match_tBraid x w.y), w.amp]
  have k := T.cyl x w.y h
  rwa [T.total, I.N_total w.hy, zero_mul, add_zero, mul_comm, EReal.coe_mul,
    EReal.coe_toReal ((T.D x).ne_top _) h] at k

variable {p : T.V.pred (A ⊗ₒ B)} {q : w.bin.c.sys.pred A}
    (h : w.bin.c.raw q = T.V.map (tBraid A B).hom p)

include h

theorem rk_mul : T.V.mass B * rk q = rk p := by
  rw [rank, h, T.V.rk_map_hom]

theorem inf_mul (r : T.V.pred A) :
    T.V.mass B * rk (q ⊓ w.emb r) = rk (p ⊓ T.V.ten.cyl B r) := by
  apply rk_mul
  change w.bin.c.raw (q ⊓ w.bin.c.cast r) = _
  rw [Corner.raw_inf, h, raw_cast, T.V.map_hom_inf]
  rfl

theorem bonus_mul (J : CutTilt (T.V.pred A)) :
    T.V.mass B * (J.refMap w.emb.app).bonus q = (J.refMap (T.V.ten.cyl B)).bonus p := by
  induction J with
  | nil => simp
  | cons j J ih =>
    simp only [CutTilt.refMap_cons, CutTilt.bonus_cons, mul_add]
    rw [ih, mul_left_comm, w.inf_mul h]

theorem D_mul (x : S.sym A) :
    (↑(T.V.mass B) : EReal) * w.bin.D x q = T.D (S.tensor x w.y) p := by
  rw [← w.amp x, w.bin.amp_D, h, show w.bin.a = w.offer by rfl, proj,
    T.D_match (S.match_tBraid x w.y)]

/-- Scaling of tilted net objectives. -/
theorem net_mul (a : T.Pulse A) (t : ℝ) :
    (↑(T.V.mass B) : EReal) *
      (w.bin.D a.label + (a.tilt.refMap w.emb.app).degree).net t q =
    (a.up w.y).net t p := by
  change _ = (T.D _ + (a.tilt.refMap (T.V.ten.cyl B)).degree).net t p
  have hm := EReal.coe_nonneg.mpr w.pos.le
  rw [Degree.net, Degree.net, Degree.add_apply, Degree.add_apply, CutTilt.degree_apply,
    CutTilt.degree_apply, EReal.mul_sub_of_nonneg_of_ne_top hm (EReal.coe_ne_top _),
    EReal.left_distrib_of_nonneg_of_ne_top hm (EReal.coe_ne_top _), w.D_mul h,
    ← EReal.coe_mul, ← EReal.coe_mul, w.bonus_mul h, mul_left_comm, w.rk_mul h]

end Watch

theorem Pulse.Stable.upper {a : T.Pulse A} (hs : a.Stable) : a.Upper := by
  intro B y hy t p
  rw [← T.mass_eq]
  rcases (T.V.mass_nonneg B).eq_or_lt with he | he
  · have : p = ⊥ := by
      symm
      apply eq_of_le_of_rk_ge bot_le
      apply (T.V.rk_le_mass p).trans
      rw [T.V.mass_tensor, ← he, mul_zero, rk_bot]
    rw [this, Degree.net_bot, ← he, zero_mul, EReal.coe_zero]
  · let w : T.Watch B := ⟨y, hy, he⟩
    obtain ⟨q, h⟩ := w.raw_surjective (T.V.map (tBraid A B).hom p)
    rw [← w.net_mul h, EReal.coe_mul]
    apply mul_le_mul_of_nonneg_left _ (EReal.coe_nonneg.mpr he.le)
    rw [← hs w.bin.run w.emb (fun _ => rfl) w.D_emb]
    exact Degree.net_le_profit _ _ _

end Run
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize
