module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Weight
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene.Token
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Price.BookLaw
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.PortsBasic

/-!
# Moving experiments

A moving trial retains fixed tensor entries per label in a layout where ports may move
vertically; sites for the format move in assigned apartments; scores vary.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open scoped Ac
open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
open Tensor (Format)

structure Moving (C : Ac.{0}) [Tensor C] (N L : Type) where
  A : Ports C
  B : Ports C
  S : Type
  I : Type
  [finite : Finite I]
  F : Format S I
  a : S → Apt N
  f : L → I → Mor A.obj B.obj

namespace Moving

open Analysis.Langlands

attribute [instance] finite
variable {C : Ac.{0}} [Tensor C] {N : Type} {good : C → Prop}
variable {L M : Type} (P : Moving C N L) (p : Scene C (RayStar N) good)

abbrev Positions := Config P.A.pos P.B.pos P.S P.I

def eval [Finite L] (x : P.Positions) : Probe p.data L :=
  p.token (P.A.retime x.tin) (P.B.retime x.tout) (x.format P.F P.a) x.score P.f

abbrev Valid (good : C → Prop) (x : P.Positions) : Prop :=
  Legal good (P.A.retime x.tin) (P.B.retime x.tout) P.F x.score P.f

theorem legal {x : P.Positions} (h : P.Valid good x) :
    Legal good (P.A.retime x.tin) (P.B.retime x.tout)
      (x.format P.F P.a) x.score P.f :=
  ⟨h.source, h.target, h.scores.map _, h.runs⟩

abbrev pull (r : M → L) : Moving C N M :=
  { P with f := fun l => P.f (r l) }

abbrev push (r : L → M) : Moving C N M :=
  { P with f := fun m i => gather r (fun l => P.f l i) m }

variable (Q : Moving C N L)
abbrev pair : Moving C N L where
  A := P.A ⊗ₚ Q.A
  B := P.B ⊗ₚ Q.B
  S := P.S ⊕ Q.S
  I := P.I × Q.I
  F := (P.F.map Sum.inl).prod (Q.F.map Sum.inr)
  a := Sum.elim P.a Q.a
  f := fun l i => P.f l i.1 ⊗ₐ Q.f l i.2

def joint (x : P.Positions) (y : Q.Positions) : (P.pair Q).Positions :=
  (Sum.rec x.tin y.tin, Sum.rec x.tout y.tout, Sum.elim x.coord y.coord,
    fun i => x.score i.1 + y.score i.2)

theorem joint_bary {ι : Type} [Finite ι] (w : Weight ι) (x : ι → P.Positions)
    (y : ι → Q.Positions) :
    w.bary (fun i => P.joint Q (x i) (y i)) = P.joint Q (w.bary x) (w.bary y) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  all_goals
    funext j
    simp only [joint, Weight.bary_fst, Weight.bary_snd, Weight.bary_apply]
    cases j <;> simp [Config.tin, Config.tout, Config.coord, Config.score,
      Weight.bary_fst, Weight.bary_snd, Weight.bary_apply, Weight.bary_add]

theorem joint_valid {x : P.Positions} {y : Q.Positions} (hx : P.Valid good x)
    (hy : Q.Valid good y) : (P.pair Q).Valid good (P.joint Q x y) :=
  ⟨hx.source.pair hy.source, hx.target.pair hy.target,
   (hx.scores.map _).prod (hy.scores.map _), fun _ _ => (hx.runs ..).tensor (hy.runs ..)⟩

variable [Finite L]

theorem pair_eval {x : P.Positions} {y : Q.Positions} (hx : P.Valid good x)
    (hy : Q.Valid good y) :
    (P.pair Q).eval p (P.joint Q x y) = P.eval p x * Q.eval p y := by
  have h : (P.joint Q x y).format (P.pair Q).F (P.pair Q).a =
      (x.format P.F P.a).prod (y.format Q.F Q.a) := by
    ext
    simp [joint, pair, Config.format, Config.coord, Sum.forall]
  unfold eval
  rw [h]
  exact p.token_tensor (P.legal hx) (Q.legal hy)

private theorem wmul (t : ℝ) (ht : 0 ≤ t) (a : WithBot ℝ) :
    ↑t * wExtend a = wExtend (↑t * a) := by
  cases a with
  | bot =>
    rcases ht.eq_or_lt with rfl | ht
    · simp
    rw [WithBot.mul_bot (by simpa using ht.ne')]
    exact EReal.mul_bot_of_pos (by simpa)
  | coe a => simp [← WithBot.coe_mul]

private theorem wsum {ι : Type} [Finite ι] (f : ι → WithBot ℝ) :
    wExtend (∑ᶠ i, f i) = ∑ᶠ i, wExtend (f i) := by
  let _ := Fintype.ofFinite ι
  let g : WithBot ℝ →+ EReal := ⟨⟨wExtend, rfl⟩, wExtend_add⟩
  simp only [finsum_eq_sum_of_fintype]
  exact map_sum g _ _

theorem convex (hp : p.BookLaw good) {ι : Type} [Finite ι] (w : Weight ι)
    (x : ι → P.Positions) (hx : ∀ i, P.Valid good (x i)) (hz : P.Valid good (w.bary x)) :
    (P.eval p (w.bary x)).price ≤ w.ebary (fun i => (P.eval p (x i)).price) := by
  simp_rw [eval, Weight.ebary, p.price_token (P.legal hz),
    p.price_token (P.legal (hx _)), wmul _ (w.nonneg _), ← wsum]
  exact wExtend_mono (hp.joint hz.source hz.target P.F P.a _ w x (w.bary x)
    w.nonneg w.sum rfl (fun i => (hx i).scores) (fun i => (hx i).total.runs) hz.total.runs)

end Moving
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
