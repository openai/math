module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Win
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Assemble
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.TransferLane
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Total
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.CutBound
import OAI.NumberTheory.Langlands.Sb.Prod
import OAI.CategoryTheory.Langlands.TensorScaling
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Finite linear operations on hubs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open CategoryTheory.Langlands

open Arith Filter
open scoped Ac

variable {R : Arith}

theorem Win.all_eq {v : R.Place} {a b} (h : b ≤ a) {X} (s t : Win v a b X) : s = t := by
  suffices hz : ∀ u : Win v a b X, u = ⊤ by rw [hz s, hz t]
  intro u
  by_contra hu
  have lt := strict v a b (lt_top_iff_ne_top.mpr hu)
  have hi := le (X := X) v a b ⊤
  simp [width, h] at hi
  exact (nonneg v a b u).not_gt (lt.trans_le hi)

theorem specWin [HaveSpecWin] {v : R.Place} (m : Specialization v) [m.Good]
    (a b : ℝ) : SpecWin v a b m :=
  (le_total a b).elim (HaveSpecWin.laws v m) fun h =>
    ⟨fun Z X _ => Win.all_eq (X := Z.tensor X) h _ _,
     fun X Y _ _ => Win.all_eq (X := X.bip Y) h _ _⟩

variable [HaveSpecWin] {A : Palettes R} {L : Set GField} {r s w : ℝ}

private def ampLane (h : A.Ready L) (X : R.Bundle) {Z : R.Bundle} (hz : Z.Neutral) (r : ℝ) :
    Lane (⊤ : Filter Unit) (fun _ => r) (Z.rank * r)
      (fun _ => A) A L (fun _ => X) (Z.tensor X) where
  Cut x y := y = (tLeft Z.gen).sub (x ())
  eq e f g := by rw [e,f,eventually_top.mp g ()]
  sup e f k g := by rw [e,f,k,eventually_top.mp g (), (tLeft_exact _).sub_sup]
  lower c e g := by
    rw [e, mul_assoc]
    exact Bundle.le_d_tLeft hz (eventually_top.mp g ())
  rank {x _ _} e g := by
    rw [e, mul_assoc, ← eventually_top.mp g ()]
    exact (tLeft_scales Z.gen).sb_mul (x ())
  meet {_ _ _ _ F} e f hF v a b := by
    let := h.spec hF v
    have k := specWin ((A F).spec v) a b
    unfold meetLen Palette.sp
    rw [e, f, k.amp, k.amp, ← ampWin.inf, ampWin.length]
    exact ⟨fun c g => by
             rw [mul_assoc]
             exact mul_le_mul_of_nonneg_left (eventually_top.mp g ()) (R.rank_nonneg _),
           fun c g => by
             rw [mul_assoc _ r]
             exact mul_le_mul_of_nonneg_left (eventually_top.mp g ()) (R.rank_nonneg _)⟩
  sp {_ _ _ _ F} e f hF v a b g := by
    let := h.spec hF v
    have k := specWin ((A F).spec v) a b
    unfold Palette.sp at *
    rw [e, f, k.amp, k.amp, ← inf_eq_left, ← ampWin.inf,
      inf_eq_left.mpr (eventually_top.mp g ())]

theorem Hub.works_amp [NeutralTensor R] (h : A.Ready L) {x : Hub R}
    (hx : x.Works A L r w) {Z : R.Bundle} (hz : Z.Neutral) :
    (x.amp Z).Works A L (Z.rank*r) w :=
  (ampLane h x.X hz r).works (x := fun _ => x)
    (.of_forall fun _ => hx) (fun hF => .of_forall fun _ => hF) h.bot
    (mul_nonneg (R.rank_nonneg _) hx.mult_nonneg) (hz.tensor hx.neutral)
    (by rw [mul_assoc, ← hx.rank]; exact R.rank_tensor ..)
    (fun _ => rfl) (fun _ _ => rfl)

private def bipLane (h : A.Ready L) (X : Bool → R.Bundle) (r : Bool → ℝ) :
    Lane ⊤ r (r false + r true)
      (fun _ => A) A L X ((X false).bip (X true)) where
  Cut x y := y = (x false).prod (x true)
  eq e f g := by rw [e,f,eventually_top.mp g false,eventually_top.mp g true]
  sup e f k g := by
    rw [e,f,k,eventually_top.mp g false,eventually_top.mp g true,Sb.prod_sup]
  lower c e g := by
    rw [e, add_mul]
    exact Bundle.le_d_prod (eventually_top.mp g false) (eventually_top.mp g true)
  rank {x _ _} e g := by
    rw [e, add_mul, ← eventually_top.mp g false, ← eventually_top.mp g true]
    exact (len R.G).sb_prod (x false) (x true)
  meet {_ _ _ _ F} e f hF v a b := by
    let := h.spec hF v
    have k := specWin ((A F).spec v) a b
    unfold meetLen Palette.sp
    rw [e, f, k.bip, k.bip, ← bipWin.inf, bipWin.length]
    constructor <;> intro _ g <;> rw [add_mul] <;>
      exact add_le_add (eventually_top.mp g false) (eventually_top.mp g true)
  sp {_ _ _ _ F} e f hF v a b g := by
    let := h.spec hF v
    have k := specWin ((A F).spec v) a b
    unfold Palette.sp at *
    rw [e, f, k.bip, k.bip, ← inf_eq_left, ← bipWin.inf,
      inf_eq_left.mpr (eventually_top.mp g false), inf_eq_left.mpr (eventually_top.mp g true)]

theorem Hub.works_bip (h : A.Ready L) {x y : Hub R}
    (hx : x.Works A L r w) (hy : y.Works A L s w) :
    (x.bip y).Works A L (r+s) w :=
  let z b := cond b y x
  (bipLane h (fun b => (z b).X) (fun b => cond b s r)).works (x := z) (K := fun _ => L)
    (.of_forall <| Bool.rec hx hy) (fun hF => .of_forall fun _ => hF) h.bot
    (add_nonneg hx.mult_nonneg hy.mult_nonneg) (hx.neutral.bip hy.neutral)
    (show _ = (r+s)*w by rw [add_mul, ← hx.rank, ← hy.rank]; exact R.rank_bip ..)
    (fun _ => rfl) (fun _ _ => rfl)

variable {ι : Type}

private lemma fold_hub (h : A.Ready L)
    (x : ι → Hub R) (r : ι → ℝ) (hx : ∀ i, (x i).Works A L (r i) w)
    (t : Fold ι) : (t.hub x).Works A L (t.total r) w := by
  induction t with
  | leaf i => rw [Fold.total_leaf]; exact hx i
  | pair s t hs ht => rw [Fold.total_pair]; exact Hub.works_bip h hs ht

theorem Avg.works_hub [NeutralTensor R] (h : A.Ready L)
    {x : ι → Hub R} (hx : ∀ i, (x i).Works A L r w)
    {a : Avg R ι} (ha : a.Valid) : (a.hub x).Works A L r w := by
  let := a.finite
  let := a.nonempty
  rw [← avgReal.const (ι := ι) r, ← ha.total]
  exact fold_hub h _ _ (fun i => Hub.works_amp h (hx i) ha.neutral) _

theorem avgHubAPI : Avg.HubAPI where
  amp h hx hz := Hub.works_amp h hx hz
  bip h hx hy := Hub.works_bip h hx hy
  avg h hx ha := Avg.works_hub h hx ha

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
