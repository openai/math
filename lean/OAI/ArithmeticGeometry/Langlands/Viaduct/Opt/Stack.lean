module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Opt.Offer
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Opt.Book
import OAI.NumberTheory.Langlands.ScoreTensorGrid
import OAI.NumberTheory.Langlands.Score.ScoreBounds

/-!
# Stacking offers

With `Sums` in this setting, the set of bids forms a cone (assuming a unit of mass available).
Moreover each bid can be realized with uniformly small variance by tensor replication.
-/

@[expose] public section
noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Opt

open NumberTheory.Langlands

open MeasureTheory
open scoped Ac

variable {W : Ac.{0}} [Tensor W] {H L B : WireSys W}
  {Ω : Type} [TopologicalSpace Ω]
variable [H.Complete] [L.Complete]
variable [H.Independent] [L.Independent]
variable {J : Joint H L Ω} {j : B.Emb L}

namespace Offer

variable (o r : Offer J j)

def stack (h : Sums j) : Offer J j where
  X := o.X ⊗ₒ r.X
  x := H.ten.rect o.x r.x
  k := o.k * r.k
  nn := mul_nonneg o.nn r.nn
  mass := by rw [WireSys.rk_rect, mul_mul_mul_comm, o.mass, r.mass, mul_one]
  F := (L.pair _ _).tensor o.F r.F
  bd := by exact o.bd.tensor _ r.bd
  thin := by simpa only [add_zero] using h o.bd r.bd o.thin r.thin

lemma moments_stack (h : Sums j) (ω) :
    (o.stack r h).bid ω = o.bid ω + r.bid ω ∧
    (o.stack r h).variance ω = o.variance ω + r.variance ω := by
  let P := (J.world ω).pair o.X r.X
  let f := J.right ω
  have e : (o.stack r h).flag ω = P.tensor (o.flag ω) (r.flag ω) :=
    (L.pair _ _).mapScore_tensor _ _ _ (f.rankHom _) (f.rankHom _) (f.rankHom _) (f.app_rect)
  have d : (o.stack r h).cut ω = P.rect (o.cut ω) (r.cut ω) := (J.left ω).app_rect ..
  simp only [bid_rate, variance]
  rw [e, d]
  exact tensor_pin P (o.flag_bd ω).l2 (r.flag_bd ω).l2 (o.mass_cut ω) (r.mass_cut ω)

lemma replicate (h : Sums j) (n : ℕ) :
    ∃ p : Offer J j, p.bid = o.bid ∧ ∀ ω, 2 ^ n * p.variance ω = o.variance ω := by
  induction n with
  | zero => exact ⟨o, rfl, by simp⟩
  | succ n ih =>
    obtain ⟨p, e, v⟩ := ih
    have a : (0 : ℝ) < 1 / 2 := by norm_num
    refine ⟨(p.stack p h).scale a.le, ?_, fun ω => ?_⟩
    · funext ω
      rw [bid_scale, Pi.smul_apply, smul_eq_mul, (p.moments_stack p h ω).1, e]
      ring
    · rw [variance_scale _ a, (p.moments_stack p h ω).2, pow_succ, ← v]
      ring

end Offer

lemma quiet (h : Sums j) {p} (hp : p ∈ pool J j) {a : ℝ} (ha : 0 < a) :
    ∃ o : Offer J j, o.bid = p ∧ ∀ ω, o.variance ω ≤ a := by
  obtain ⟨r, rfl⟩ := hp
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (r.k * r.F.pair r.F / a) one_lt_two
  obtain ⟨o, e, v⟩ := r.replicate h n
  refine ⟨o, e, fun ω => le_of_mul_le_mul_left ?_ (show 0 < (2 : ℝ) ^ n by positivity)⟩
  rw [v]
  exact (r.variance_le ω).trans ((div_lt_iff₀ ha).mp hn).le

lemma pool_book (h : Sums j) {X} (unit : H.mass X = 1) :
    Book (pool J j) where
  zero := by
    let o : Offer J j := ⟨X, ⊤, 1, 0, zero_le_one, (one_mul _).trans unit,
      Score.bounded_zero, (fun _ => by simp)⟩
    exact ⟨o.scale (le_refl 0), (o.bid_scale _).trans (zero_smul ..)⟩
  add := by
    rintro _ _ ⟨o, rfl⟩ ⟨r, rfl⟩
    exact ⟨o.stack r h, funext fun ω => (o.moments_stack r h ω).1⟩
  smul := by
    rintro _ _ ⟨o, rfl⟩ hr
    exact ⟨_, o.bid_scale hr⟩
  cont := by
    rintro _ ⟨o, rfl⟩
    exact o.cont

end OAI.ArithmeticGeometry.Langlands.Viaduct.Opt
