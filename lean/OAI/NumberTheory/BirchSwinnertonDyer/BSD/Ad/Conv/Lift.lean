module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Conv.Dial
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Program.Tagged

/-!
# Lifting program switches to generator dials

Each branch of the switch has a lift to a generator along an injection.
Given two such presentations, we form the quotient of the sum of the two
larger row spaces by the common smaller row space. The resulting dial
projects to that quotient. Its volume response differs from that of the
smaller switch by an explicit extra linear term. This follows by grading
by the common row space; see `payout`. We use the positive diagonal as
injection into the sum (sum-difference variant would also work; programs
are unchanged by negation).

Tensoring these quotient operations gives a similar response transformation
for the joint dial. The extra rewards cancel out of the mixed response
inequality.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Conv
open H.Row Mat Program

variable {e : Env} {A B C D : Slot} {a b : Gauge}

/-- Volume response under a varying score. -/
@[expose] public def Payoff (a : Gauge) (z : ℝ → Program e A) (F : ℝ → ℝ) : Prop :=
  ∀ t, (z t).v a - (z 0).v a = e.cash (F t)

private lemma payout {i : Op B A} {j : Op C A} {q : Op D (B + C)}
    (hi : i.Inj) (hj : j.Inj) (s : Splits (i.rows j) q)
    {x : Program e B} {y z : Program e C} (hx : x.PP a) (hy : y.PP a) (hz : z.PP a) :
    ((x.sum y).push q).v a - ((x.sum z).push q).v a =
      ((x.pull i ⊔ y.pull j).v a - (x.pull i ⊔ z.pull j).v a) +
      ((y.v a - z.v a) - ((y.pull j).v a - (z.pull j).v a)) := by
  have h := s.grade (hx.sum hy) (hx.sum hz)
  rw [pull_rows, pull_rows, v_sum hx hy, v_sum hx hz] at h
  linear_combination (norm := abel) h -
    v_inf_sup (hx.pull hi) (hy.pull hj) + v_inf_sup (hx.pull hi) (hz.pull hj)

private lemma mid_change {f : Op B A} {g : Op C B} (s : Splits f g)
    (u : BasisChange B D) : Splits (u.inv ◆ f) (g ◆ u.mat) := by
  obtain ⟨v, rfl, rfl⟩ := s
  exact ⟨u.symm.mul v, by simp, by simp⟩

private lemma tens_split {i : Op B A} {j : Op C A} {f : Op D B} {g : Op D C}
    (s : Splits (i.rows j) (f.cols g)) (E : Slot) :
    Splits ((i ⍟ (1 : Op E E)).rows (j ⍟ (1 : Op E E)))
      ((f ⍟ (1 : Op E E)).cols (g ⍟ (1 : Op E E))) := by
  rw [← BasisChange.distr_rows, ← BasisChange.distr_cols]
  exact mid_change (s.kron_right E) _

public structure Lift (e : Env) (a : Gauge) (A : Slot) where
  target : Slot
  dial : Dial e target
  i : Op dial.L A
  j : Op dial.R A
  ii : i.Inj
  ji : j.Inj
  split : Splits (i.rows j) (dial.f.cols dial.g)
  nl : (e.gen dial.left).Nice a
  nr : (e.gen dial.right).Nice a

namespace Lift

variable (X : Lift e a A)

def l := e.gen X.dial.left
def r := e.gen X.dial.right

def left := X.l.pull X.i
def right := X.r.pull X.j

lemma niceL : X.left.Nice a := X.nl.pull X.ii
lemma niceR : X.right.Nice a := X.nr.pull X.ji

lemma exists_lift {x w : Program e A} (hx : x.Nice a) (hw : w.Nice a) :
    ∃ X : Lift e a A, x = X.left ∧ w = X.right := by
  obtain ⟨B, g, ng, rfl⟩ := hx.lift
  obtain ⟨C, h, nh, rfl⟩ := hw.lift
  have hi : ((inl A B ℂ).rows (inl A C ℂ)).Inj :=
    ⟨fst A B ℂ ◆ fst _ _ _, by simp⟩
  obtain ⟨D, q, s⟩ := hi.splits
  have hs : Splits ((inl A B ℂ).rows (inl A C ℂ))
      ((q ◆ inl _ _ _).cols (q ◆ inr _ _ _)) := by
    rwa [← mm_cols, cols_inl_inr, mm_one]
  exact ⟨⟨D, ⟨_, _, _, _, hs.surj, g, h⟩, _, _, inj_inl, inj_inl, hs, ng, nh⟩, rfl, rfl⟩

def plain (t : ℝ) := X.left ⊔ X.right.shift t

lemma plain_nice (t) : (X.plain t).Nice a := X.niceL.sup (X.niceR.shift _)

def turn (t : ℝ) :=
  (X.l.sum (X.r.shift t)).push (X.dial.f.cols X.dial.g)

lemma turn_nice (t) : (X.turn t).Nice a :=
  (X.nl.sum (X.nr.shift _)).push X.split.surj

lemma fits : e.Fits a X.target := (X.turn_nice 0).pp.fits

lemma turn_eq (t) : X.turn t = e.gen (X.dial.turn t) := by
  unfold turn Dial.turn l r shift
  rw [e.push_gen _ (e.lift _ t).surj, e.sum_gen, e.push_gen _ X.split.surj]

lemma nice_l : X.l.Nice a := X.nl
lemma nice_r : X.r.Nice a := X.nr

def extra := e.mass a X.dial.R - e.mass a A

lemma payoff_turn {F} (h : Payoff a X.plain F) :
    Payoff a X.turn (fun t => F t + X.extra*t) := by
  intro t
  dsimp only [turn]
  rw [payout X.ii X.ji X.split X.nice_l.pp ((X.nice_r.shift _).pp)
    ((X.nice_r.shift _).pp), ← shift_pull, ← shift_pull]
  change ((X.plain t).v a - (X.plain 0).v a)
    + ((_ - _) - ((X.right.shift t).v a - (X.right.shift 0).v a)) = _
  rw [h, shift_zero, shift_zero, v_shift X.nice_r.pp, v_shift X.niceR.pp, extra,
    sub_mul, map_add, map_sub]
  abel

def project (B : Slot) :=
  (X.dial.f ⍟ (1 : Op B B)).cols (X.dial.g ⍟ (1 : Op B B))

lemma surj (B) : (X.project B).Surj := (tens_split X.split B).surj

def combo (z : ℝ → Program e B) (t : ℝ) :=
  ((X.l.ten (z 0)).sum (X.r.ten (z t))).push (X.project B)

lemma combo_turn (Y : Lift e b B) (t) :
    X.combo Y.turn t = e.gen (X.dial.joint Y.dial t) := by
  unfold combo l r
  rw [turn_eq, turn_eq, ten_gen, ten_gen, e.sum_gen, e.push_gen _ (X.surj _)]
  rfl

lemma right_pay {z : ℝ → Program e B} (hz : ∀ t, (z t).Nice b)
    {G} (h : Payoff b z G) {x : Program e A} (hx : x.Nice a) :
    Payoff (a*b) (fun t => x.ten (z t)) (fun t => e.mass a A * G t) := by
  intro t
  rw [hx.v_ten (hz _), hx.v_ten (hz _), add_sub_add_left_eq_sub,
    ← map_sub, h, Place.weight_cash]

lemma payoff_combo {z : ℝ → Program e B} (nz : ∀ t, (z t).Nice b)
    {G H} (hz : Payoff b z G)
    (h : Payoff (a*b) (fun t => X.left.ten (z 0) ⊔ X.right.ten (z t)) H) :
    Payoff (a*b) (X.combo z) (fun t => H t + X.extra*G t) := by
  intro t
  dsimp only [combo, project]
  rw [payout (X.ii.kron .one) (X.ji.kron .one) (tens_split X.split B)
      (X.nice_l.ten (nz _)).pp (X.nice_r.ten (nz _)).pp (X.nice_r.ten (nz _)).pp,
    ← ten_pull_left X.nice_l.pp.rep (nz _).pp.rep X.ii,
    ← ten_pull_left X.nice_r.pp.rep (nz _).pp.rep X.ji,
    ← ten_pull_left X.nice_r.pp.rep (nz _).pp.rep X.ji,
    ← left, ← right]
  have h₁ := right_pay nz hz X.nice_r t
  have h₂ := right_pay nz hz X.niceR t
  have h₃ := h t
  dsimp only at h₁ h₂ h₃
  rw [h₁, h₂, h₃, extra, sub_mul, map_add, map_sub]

lemma on_turn {y : Program e B} (hy : y.Nice b) (t) :
    Same (a*b) ((X.turn t).ten y)
      (((X.l.ten y).sum ((X.r.shift t).ten y)).push (X.project B)) := by
  have h := (X.nice_l.sum (X.nice_r.shift t)).ten_push_left hy X.split.surj
  rwa [ten_sum X.nice_l.pp.rep (X.nice_r.shift t).pp.rep hy.pp.rep, push_push,
    BasisChange.distr_cols] at h

lemma sup_ten_right {x : Program e A} {y z : Program e B}
    (hx : x.Nice a) (hy : y.Nice b) (hz : z.Nice b) :
    Same (a*b) (x.ten (y ⊔ z)) (x.ten y ⊔ x.ten z) := by
  rw [mul_comm, ← ten_swap (hy.sup hz).pp.rep hx.pp.rep,
    ← ten_swap hy.pp.rep hx.pp.rep,
    ← ten_swap hz.pp.rep hx.pp.rep, ← push_sup]
  exact (hy.ten_sup hz hx).push (BasisChange.perm _).surj

lemma expand (Y : Lift e b B) (t) :
    Same (a*b) ((X.turn 0).ten Y.left ⊔ (X.turn t).ten Y.right)
      (X.combo Y.plain t) := by
  apply ((X.on_turn Y.niceL 0).sup (X.on_turn Y.niceR t)).trans
  rw [← push_sup, ← sum_sup, shift_zero,
    shift_ten X.nice_r.pp.rep Y.niceR.pp.rep, ← ten_shift X.nice_r.pp.rep Y.niceR.pp.rep]
  unfold combo plain
  rw [shift_zero]
  exact ((sup_ten_right X.nice_l Y.niceL Y.niceR).symm.sum
    (sup_ten_right X.nice_r Y.niceL (Y.niceR.shift _)).symm).push (X.surj _)

lemma exchange (Y : Lift e b B) (t) :
    (Y.left.ten (X.turn 0) ⊔ Y.right.ten (X.turn t)).v (b*a) =
      (X.combo Y.plain t).v (a*b) := by
  rw [mul_comm b, ← ten_swap (X.turn_nice _).pp.rep Y.niceL.pp.rep,
    ← ten_swap (X.turn_nice _).pp.rep Y.niceR.pp.rep, ← push_sup]
  have h := X.expand Y t
  exact (v_perm h.left _).trans h.v

lemma payoff_joint (Y : Lift e b B)
    {F G H} (hx : Payoff a X.plain F) (hy : Payoff b Y.plain G)
    (h : Payoff (a*b)
      (fun t => X.left.ten (Y.plain 0) ⊔ X.right.ten (Y.plain t)) H) :
    Payoff (b*a) (Y.combo X.turn)
      (fun t => H t + X.extra*G t + Y.extra*(F t + X.extra*t)) := by
  have u := X.payoff_combo Y.plain_nice hy h
  refine Y.payoff_combo X.turn_nice (X.payoff_turn hx)
    (H := fun t => H t + X.extra*G t) ?_
  intro t
  dsimp only
  rw [exchange, exchange]
  exact u t

lemma response (he : Ignites e) (Y : Lift e b B)
    {F G H} (hx : Payoff a X.plain F) (hy : Payoff b Y.plain G)
    (h : Payoff (a*b)
      (fun t => X.left.ten (Y.plain 0) ⊔ X.right.ten (Y.plain t)) H) :
    Response F G H := by
  apply Response.peel X.extra
  apply Response.swap
  apply Response.peel Y.extra
  apply he.response Y.dial X.dial Y.fits X.fits
  · intro t
    simpa only [turn_eq, v_gen _ Y.fits] using Y.payoff_turn hy t
  · intro t
    simpa only [turn_eq, v_gen _ X.fits] using X.payoff_turn hx t
  · intro t
    simpa only [combo_turn, v_gen _ (Y.fits.mul X.fits)] using X.payoff_joint Y hx hy h t

end Lift

public theorem Ignites.response_pp (he : Ignites e)
    {x w : Program e A} {y z : Program e B}
    (hx : x.Nice a) (hw : w.Nice a) (hy : y.Nice b) (hz : z.Nice b)
    {F G H} (hF : Payoff a (fun t => x ⊔ w.shift t) F)
    (hG : Payoff b (fun t => y ⊔ z.shift t) G)
    (hH : Payoff (a*b)
      (fun t => x.ten (y ⊔ z.shift 0) ⊔ w.ten (y ⊔ z.shift t)) H) :
    Response F G H := by
  obtain ⟨X, rfl, rfl⟩ := Lift.exists_lift hx hw
  obtain ⟨Y, rfl, rfl⟩ := Lift.exists_lift hy hz
  exact X.response he Y hF hG hH

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Conv
