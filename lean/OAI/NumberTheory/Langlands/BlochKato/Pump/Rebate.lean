module

public import OAI.NumberTheory.Langlands.BlochKato.Pump.Fixture
import Mathlib.Tactic.LinearCombination

/-!
# Transfer: analytic core

At input intensity t and smaller output intensity u, pressure stationarity
at P gives a reserve bill settled at y=tP in `Pulse.bill`. If actual joint
activations furnish the stated rebate (see below), we infer a displacement
inequality. This is the analytic core of transfer, Paper 9 (`sr:th:11:pressure`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Pump

open FinLaw Pulse

section

variable {X : Type*} [PseudoMetricSpace X] [Zero X] [CAT0 X] [CompleteSpace X]
  {ι : Type*} {p : FinLaw ι} {s : Scale}

/--
Displacement D at output, from joint rebates. Here `t = s (-10)`, `u = s (-100)`.
Writing `y=tP`, the output signal at y is
`tu ⟨P,gP⟩_out = (u/t)‖y‖² - tu D²/2`.

Geometrically, the credit condition says the following. Suppose activations
have targets R at input and gP at output. We then ask for reserve at least
* `t v(P)` (each target R will have v at least this good, up to tiny),
* plus `u (h(P)+v(P))` (output target will already give this with h),
* plus `tu (⟨P,R⟩_in − loss)` from interaction.

Here `t² ⟨P,R⟩_in` is the input signal at y; and loss will be the drop of
contact pair from (P,R) to (gP,R).
-/
theorem rebate {I : ι → Pulse X} {Q : Pulse X} {loss : ι → ℝ}
    {h v H : Concave X} {y : X} {D : ℝ}
    (z : (0:X) ∈ v.dom) (z' : v 0 = 0)
    (bound : dist 0 y ≤ s 2)
    (avg : Adds h (fun x => p.expect (fun a => (I a).signal x)) H)
    (good : Settled H v y (s (-900)))
    (rad : dist 0 y ^ 2 ≤ H y + v y + s (-300))
    (input : ∀ a, Test (I a) h (s (-8)) (s (-1000)))
    (output : Test Q v (s (-98)) (s (-1000)))
    (pay : Q.signal y = s (-90) * dist 0 y ^ 2 - s (-110) * (D^2/2))
    (credit : ∀ a, Cross (I a) Q h v
      (v y + s (-90) * (h y + v y + (I a).signal y)
        - s (-110) * loss a - s (-500))) :
    D^2/2 ≤ p.expect loss + s (-60) := by
  have a := bill z z' (s.pos _) input output credit avg good
  simp only [expect_sub, expect_add, expect_const_mul, expect_const, pay] at a
  rw [avg.val _ good.hu] at rad

  have d : s.Cap 2 (dist (0:X) y) := ⟨dist_nonneg,bound⟩
  have b := s.cap (-1000)
  have c := b.add (s.cap (-98))
  have cost := c.sq.half.add (b.mul (((s.two.mul c).add (s.two.mul (s.cap (-8)))).add d))
  have err := ((((cost.add (s.cap (-500))).add (s.cap (-900))).add
    ((s.cap (-90)).mul (s.cap (-300))))).atMost (-170)
  rw [← show (-110:ℤ) + -60 = -170 from rfl, ← s.mul] at err
  have t := s.pos (-90)
  apply le_of_mul_le_mul_left _ (s.pos (-110))
  linear_combination a + s (-90) * rad + err

end

open EN Lab FinLaw

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {B : Surface G}
  {A A' : Lab finiteKit} {P : Spool B}

/-- The part of interaction paid at a center vs. a kick. -/
def bid (C D : ℝ) (cost : Bool → ℝ) : Option Bool → ℝ
  | none => C
  | some σ => D + cost σ

/-- Combine a loss against a gate with that against its inverse.
The losses are the amounts paid in a rebate; `comm` is the cost
of commuting gates, M its mean budget. -/
theorem dispatch {C D M δ : ℝ} {s : Scale} {k : Patrol B A}
    {loss loss' : k.I × Option Bool → ℝ} {comm : k.I → Bool → ℝ}
    (k0 : k.Ready s δ) (hD : 0 ≤ D)
    (nonneg : ∀ i σ, 0 ≤ comm i σ)
    (cost : ∀ σ, (k.p.expect fun i => comm i σ) ≤ M)
    (forward : D^2/2 ≤ (k.law δ).expect loss + s (-60))
    (back : D^2/2 ≤ (k.law δ).expect loss' + s (-60))
    (both : ∀ a, loss a + loss' a ≤
      (D + s (-20)) * (bid C D (comm a.1) a.2 + s (-20))) :
    D ≤ C + M / δ + s (-1) := by
  have nn := ((k.p.expect_nonneg fun i _ => nonneg i false).trans (cost false))
  have e := s.pos (-20)
  have b := (k.law δ).expect_mono fun a _ => both a
  rw [expect_add,expect_const_mul,expect_add,expect_const] at b
  have h : ((k.law δ).expect fun a => bid C D (comm a.1) a.2) ≤
      (1 - δ) * D + δ * C + M := by
    rw [k0.expect]
    simp only [bid,expect_add,expect_const]
    have h0 := k0.pos
    have h1 := sub_nonneg.mpr k0.hi
    linear_combination (1-δ) * (cost false + cost true) / 2 + δ * nn
  replace b := b.trans (mul_le_mul_of_nonneg_left (add_le_add_left h _) (by positivity))

  have paid : (D + s (-20)) * (δ * D - δ * C - M - 2 * s (-20)) ≤ s (-59) := by
    refine le_trans ?_ (s.two.mul (s.cap (-60))).le
    linear_combination b + forward + back + sq_nonneg (s (-20))
  have t := s.peel (le_add_of_nonneg_left hD) paid (-20)
  have n := ((s.const 3).mul (s.cap (-20))).atMost (-19)
  rw [← sub_le_iff_le_add']
  refine s.peel k0.lo (m := -19) ?_ (-1)
  rw [mul_sub,mul_add,mul_div_cancel₀ _ k0.pos.ne']
  linear_combination t + n

/-- The gate measuring h-displacement after applying g. -/
def through (g h : Gate A A) := (g.trans h).trans g.symm

lemma through_eq (g h : Gate A A) :
    through g h = (commGate g h).trans h := by ext; simp [through,commGate]

lemma through_refl (h : Gate A A) : through (.refl _) h = h := rfl

lemma through_disp {Y : Geo finiteKit} (d : Cal.Fog Y) (x) (g h : Gate A A) :
    d.gap (push g x) (push h (push g x)) ≤
      dist x (push h x) + d.gap x (push (commGate g h) x) := by
  rw [← d.iso g.symm,push_symm_push,← push_trans,← push_trans]
  change d.gap x (push (through g h) x) ≤ _
  rw [through_eq, push_trans]
  refine (d.triangle x (push h x) _).trans ?_
  rw [d.iso]
  exact add_le_add_left (d.le ..) _

/-! ## Generic transfer -/


namespace Fixture

variable {X : Type*} [PseudoMetricSpace X] [Zero X]
variable {R : Fixture P X} {s : Scale} {k : Patrol B A} {δ : ℝ}
  {p : R.Frame A} {z x : State P.Y A} {f : Concave X}

private lemma Basis.four_focus (h : R.Basis)
    (p : R.Frame A) (b g x y) (m : Gate A A) :
    let val t := R.focus p b y g (R.draw p t)
    val x - val (push m x) + (val x - val (push m.symm x)) ≤
      dist x (push m x) * b.p.expect (fun c =>
        (P.window b c).gap (push (g c) y) (push m (push (g c) y))) := by
  simp only [focus,← expect_sub,← expect_add,← expect_const_mul]
  refine expect_mono _ fun c _ => ?_
  let q a d := R.pair b.i (b.d c) (R.draw p a) (R.draw p d)
  have s (a d) : q (push m a) (push m d) = q a d := by
    simp [q,h.read,norm_push,Cal.Fog.iso]
  let w := push (g c) y
  have e := h.four p b.i (b.d c) (R.draw p x) (R.draw p (push m x)) w (push m w)
  rw [h.iso] at e
  have e' := s (push m.symm x) w
  rw [push_push_symm] at e'
  unfold Spool.window
  linear_combination e - s x w + e'

lemma error {d} (hd : s.Cap 10 d) :
    s (-1000) + √(2 * s (-1000)) * d ≤ s (-400) := by
  have e := s.cap (-1000)
  have b : s.Cap (-490) √(2 * s (-1000)) := by
    refine ⟨Real.sqrt_nonneg _, Real.sqrt_le_iff.mpr ⟨s.nn _,?_⟩⟩
    rw [s.sq]
    exact (s.two.mul e).atMost _
  exact (e.add (b.mul hd)).atMost _

theorem Hit.generic [CAT0 X] [CompleteSpace X]
    (a : R.Hit s k δ z x (s (-1000))) (h : R.Basis)
    (m) {M}
    (cost : ∀ σ, (k.p.expect fun i => P.commWindow (k.band i) x (k.gate i) m σ) ≤ M) :
    dist x (push m x) ≤ dist z (push m z) + M / δ + s (-1) := by
  let p := R.pin A
  obtain ⟨f,w,r⟩ := a.root p
  let v (t) (o : k.I × Option Bool) :=
    R.focus p (k.band o.1) (pick z x o.2) (k.fire o.1 o.2) (R.draw p t)
  let loss g o := v x o - v (push g x) o
  have rebate (g : Gate A A) :
      dist x (push g x)^2/2 ≤ (k.law δ).expect (loss g) + s (-60) := by
    have y := h.perm g a.fine
    have b := r.strong (w.mem h y)
    rw [w.read h a.fine,w.read h y,h.fee_perm,h.iso,h.norm_draw,h.norm_draw,norm_push] at b
    have d : s.Cap 10 (dist x (push g x)) := by
      have t := (dist_triangle_right x (push g x) 0).trans
        (add_le_add (h.norm a.fine) (h.norm y))
      have c := s.two.mul (s.cap 1)
      exact ((c.add c).lower t dist_nonneg).widen _
    dsimp only [loss,v]
    rw [expect_sub]
    unfold aim at b
    linear_combination b + (error d).trans ((s.cap _).atMost (-60))
  have back := rebate m.symm
  rw [← dist_push m, push_push_symm,dist_comm] at back
  refine dispatch a.ready dist_nonneg ?_ cost (rebate m) back ?_
  · exact fun _ _ => expect_nonneg _ fun _ _ => Cal.Fog.nonneg ..
  intro o
  refine (h.four_focus ..).trans (mul_le_mul
    (le_add_of_nonneg_right (s.nn _)) ?_ (expect_nonneg _ fun _ _ => Cal.Fog.nonneg ..)
    (add_nonneg dist_nonneg (s.nn _)))
  refine le_trans ?_ (le_add_of_nonneg_right (s.nn _))
  rcases o with ⟨i,_|σ⟩
  · simp only [pick,Patrol.fire,push_refl,bid]
    exact expect_le _ fun _ _ => Cal.Fog.le ..
  · simp only [pick,Patrol.fire,bid,Spool.commWindow]
    rw [← (k.band i).p.expect_const (dist ..), ← expect_add]
    exact expect_mono _ fun _ _ => through_disp ..

end Fixture
end OAI.NumberTheory.Langlands.BlochKato.Pump
