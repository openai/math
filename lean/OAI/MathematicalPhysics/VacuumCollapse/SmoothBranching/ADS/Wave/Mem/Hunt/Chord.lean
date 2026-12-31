module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFHuntDispatch
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Ruling chords

Plane and angle tests for large mixing and pure-row invariance (ADS hmem,
hcell). In circular coordinates in a common frame, a center lies on a
ruling plane. This is a graph of slopes δ and δ̄. Project away
from any such plane; the projected positions still mix by the same
matrix. This gives quantitative incidence tests:

* `Chord` is matching a linear combination of two centers with a third.
  `Chord.lines` gives the strong test on at most two planes.
* `Chord.headings` gives collinearity using also the mixing moment condition.
* `Song` records matching of four centers; this is useful in the two-mixed
  case (two fixed posts). An invariant quadratic in projected positions
  then determines each remaining angle **without** first knowing the mixer.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hunt

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Pack ZoomCalc
open scoped ComplexConjugate

variable [Zoom]

/-- Scalar slope in each of the circular coordinates
`zPlus = z₀ + i z₁`, `zMinus = z₀ - i z₁`. -/
def slope (L : Line) (minus : Bool) : KC :=
  KC.mk (L.τ/2) ((if minus then -L.β else L.β) / 2)

structure Head where
  post : Post
  θ : K

/-- Position in circular coordinates. -/
def Head.note (x : Head) (minus : Bool) : KC :=
  (2 * (x.post.f.sqrt : KC)) *
    KC.phase (x.θ + if minus then -(x.post.α/2) else x.post.α/2)

/-- Momentum. -/
def Head.mom (x : Head) (minus : Bool) : KC :=
  slope x.post.L minus * x.note minus

/-- Projection killing a ruling plane. -/
def Head.proj (x : Head) (L : Line) (minus : Bool) : KC :=
  (slope x.post.L minus - slope L minus) * x.note minus

/-- Twistor matching in one leg after a mix. -/
structure Chord (r : ℝ) (a b : KC) (x y z : Head) : Prop where
  pos (i : Bool) : Price r (a * x.note i + b * y.note i - z.note i)
  mom (i : Bool) : Price r (a * x.mom i + b * y.mom i - z.mom i)

variable {m p q r : ℝ} {x y z : Head} {L L' : Line}

theorem Apart.symm (h : Apart m L L') : Apart m L' L := by
  unfold Apart at *
  rw [← neg_sub L.τ, ← neg_sub L.β]
  exact h.neg

theorem price_slope (h : L.Valid) (i) : Price 0 (slope L i) := by
  cases i <;> simp only [slope, Bool.false_eq_true, ↓reduceIte] <;>
    zprice [h.time, h.radius]

theorem low_slope (h : Apart m L L') (i) : Low m (slope L i - slope L' i) := by
  have a : (slope L i - slope L' i).re = (L.τ-L'.τ)/2 := by
    simp [slope]
    ring
  have b : (slope L i - slope L' i).im =
      (if i then -(L.β-L'.β) else (L.β-L'.β))/2 := by
    rw [KC.sub_im]
    simp [slope]
    split <;> ring
  unfold Apart at h
  split at b <;> zprice [a,b,h]

theorem price_note (pay : Price p x.post.f) (i) :
    Price (p/2) (x.note i) := by
  unfold Head.note; zprice [pay]

theorem low_note (pos : 0 < x.post.f) (lo : Low p x.post.f) (i) :
    Low (p/2) (x.note i) := by
  unfold Head.note; zprice +sign [pos,lo]

/-- Heading times lower circular coordinate equals the upper. -/
theorem Head.tone (x : Head) :
    KC.phase x.post.α * x.note true = x.note false := by
  simp only [note, ↓reduceIte, Bool.false_eq_true]
  rw [mul_left_comm, ← KC.phase_add]
  congr 2
  ring

def heading (x : Post) : KC :=
  4 * (x.f : KC) * KC.phase x.α

private theorem price_abs_sub {z w : KC} (h : Price p (z-w)) :
    Price p (z.abs - w.abs) := by
  have l := KC.abs_add_le (z-w) w
  have r := KC.abs_add_le (-(z-w)) z
  rw [sub_add_cancel] at l
  rw [KC.abs_neg, neg_sub, sub_add_cancel] at r
  have a : |z.abs - w.abs| ≤ (z-w).abs := abs_le.mpr ⟨by linarith, by linarith⟩
  zprice +sign [h,a]

private theorem heading_abs {x : Post} (hx : 0 < x.f) : (heading x).abs = 4*x.f := by
  rw [heading, KC.abs_mul, KC.abs_phase, mul_one]
  have e : (4 : KC)*x.f = ((4*x.f : K) : KC) := by rw [KC.ofK_mul]; norm_num
  rw [e, KC.abs_ofK, abs_of_pos (by positivity)]

private theorem freq_of_heading {x y : Post} (hx : 0 < x.f) (hy : 0 < y.f)
    (h : Price p (heading x - heading y)) : Price p (x.f-y.f) := by
  have v := price_abs_sub h
  rw [heading_abs hx, heading_abs hy, ← mul_sub] at v
  zprice [v]

private theorem Head.read (x : Head) (hx : 0 < x.post.f) :
    x.note false * conj (x.note true) = heading x.post := by
  rw [← x.tone, mul_assoc, KC.mul_conj, note, KC.normSq_mul, KC.normSq_phase, mul_one]
  have e : (2 : KC) * x.post.f.sqrt = ((2 * x.post.f.sqrt : K) : KC) := by
    rw [KC.ofK_mul]
    norm_num
  rw [e, KC.normSq_ofK, mul_pow, K.sq_sqrt hx.le, KC.ofK_mul, heading]
  norm_num
  ring

private theorem near_of_heading {x y : Post} (hm : 0 ≤ m)
    (hx : Freq m x.f) (hy : Freq m y.f)
    (h : Price p (heading x - heading y)) :
    Near (p-m) x y := by
  have fq := freq_of_heading hx.pos hy.pos h
  refine ⟨price_wrapAngle_sub_iff.mpr ?_, fq.mono (by linarith)⟩
  have e : 4 * (x.f : KC) * (KC.phase x.α - KC.phase y.α) =
      heading x - heading y - 4 * ((x.f-y.f : K) : KC) * KC.phase y.α := by
    rw [heading, heading, KC.ofK_sub]; ring
  zprice [fq, e, h, hx.low]

theorem freq_close (hx : 0 < x.post.f) (hy : 0 < y.post.f)
    (px : Price p x.post.f) (py : Price p y.post.f)
    (h : ∀ i, Price r (x.note i - y.note i)) :
    Price (r+p/2) (x.post.f - y.post.f) := by
  apply freq_of_heading hx hy
  have e : heading x.post - heading y.post =
      x.note false * conj (x.note true - y.note true) +
      (x.note false - y.note false) * conj (y.note true) := by
    rw [← x.read hx, ← y.read hy, map_sub]; ring
  rw [e]
  zprice [h true, h false, price_note px false, price_note py true]

theorem angle_close (hx : 0 < x.post.f) (lo : Low q x.post.f)
    (h : ∀ i, Price r (x.note i - y.note i)) :
    Price (r-q/2) (wrapAngle (x.post.α - y.post.α)) := by
  rw [price_wrapAngle_sub_iff]
  have e : (KC.phase x.post.α - KC.phase y.post.α) * x.note true =
      x.note false - y.note false - KC.phase y.post.α * (x.note true - y.note true) := by
    rw [← x.tone, ← y.tone]; ring
  zprice [h true, h false, low_note hx lo true, e]

theorem notes_near (hx : Freq m x.post.f) (hy : Freq m y.post.f)
    (h : ∀ i, Price r (x.note i - y.note i)) :
    Near (r-m/2) x.post y.post :=
  ⟨angle_close hx.pos hx.low h,
    (freq_close hx.pos hy.pos hx.price hy.price h).mono (by linarith)⟩

/-! ## Ruling rule -/

private theorem proj_zero (h : x.post.L = L) (i) : x.proj L i = 0 := by
  simp [Head.proj,h]

theorem low_proj (h : Apart m x.post.L L) (lo : Low p (x.note false)) :
    Low (p+m) (x.proj L false) := by
  rw [Head.proj]
  zprice [low_slope h false, lo]

private theorem price_proj (hx : x.post.Mild m) (hl : L.Valid) (i) :
    Price (-m/2) (x.proj L i) := by
  rw [Head.proj]
  zprice [price_note hx.freq.price i, price_slope hx.valid i, price_slope hl i]

variable {a b : KC}

namespace Chord

theorem proj (h : Chord r a b x y z) (hl : L.Valid) (i) :
    Price r (a*x.proj L i + b*y.proj L i - z.proj L i) := by
  have e : a*x.proj L i + b*y.proj L i - z.proj L i =
      (a*x.mom i + b*y.mom i - z.mom i) -
      slope L i * (a*x.note i + b*y.note i - z.note i) := by
    unfold Head.proj Head.mom
    ring
  rw [e]
  zprice [price_slope hl i, h.pos i, h.mom i]

/-- If the second and third legs are on one ruling, a leg on
a complementary ruling must have small coefficient. -/
theorem dump (h : Chord r a b x y z) (vx : Apart m x.post.L z.post.L)
    (vz : z.post.L.Valid) (e : y.post.L = z.post.L) (lo : Low p (x.note false)) :
    Price (r-p-m) a := by
  have g := h.proj vz false
  rw [proj_zero e, proj_zero (x := z) rfl, mul_zero, add_zero, sub_zero] at g
  zprice [g, low_proj vx lo]

theorem swap (h : Chord r a b x y z) : Chord r b a y x z :=
  ⟨fun i => by rw [add_comm]; exact h.pos i, fun i => by rw [add_comm]; exact h.mom i⟩

theorem clash (h : Chord r a b x y z) (vx : x.post.L.Valid)
    (gap : Apart m z.post.L x.post.L) (lo : Low p (z.note false)) (room : p+m < r)
    (e : y.post.L = x.post.L) : False := by
  have g := h.proj vx false
  rw [proj_zero (x := x) rfl, proj_zero e, mul_zero, mul_zero, add_zero, zero_sub] at g
  zprice [g, low_proj gap lo, room]

/-- With at most two possible rulings, one input with non-small
coefficient must be on the output ruling. -/
theorem lines (h : Chord r a b x y z)
    (vx : x.post.L.Valid) (vz : z.post.L.Valid)
    (two : x.post.L = y.post.L ∨ x.post.L = z.post.L ∨ y.post.L = z.post.L)
    (sp : Split m x.post.L z.post.L)
    (lx : Low p (x.note false)) (lz : Low p (z.note false)) (la : Low q a)
    (room : p+m < r) (room' : p+m+q < r) :
    x.post.L = z.post.L := by
  rcases sp with e | sp
  · exact e
  rcases two with e | e | e
  · exact (h.clash vx sp.symm lz room e.symm).elim
  · exact e
  · exfalso; zprice [h.dump sp vz e lx, la, room']

/-- If the first input is away from the output ruling, the second
coefficient must be substantial. -/
theorem spill (h : Chord r a b x y z)
    (hx : x.post.Mild m) (hy : y.post.Mild m) (hz : z.post.Mild m)
    (gap : Apart m z.post.L x.post.L) (room : 3*m/2 < r) :
    Low (2*m) b := by
  have g := h.proj hx.valid false
  rw [proj_zero (x := x) rfl, mul_zero, zero_add] at g
  zprice [g, low_proj gap (low_note hz.freq.pos hz.freq.low false), room, price_proj hy hx.valid false]

/-- Moment test, on a common ruling. Here the last input is the
moment bound in circular coordinates; on a common ruling the actual
moment is a constant multiple (involving the ruling's radius). -/
theorem headings (h : Chord r a b x y z) (hm : 0 ≤ m) (pa : Price 0 a)
    (hx : Freq m x.post.f) (hy : Freq m y.post.f) (hz : Freq m z.post.f)
    (moment : Price r (conj (x.note false) * y.note false - conj (x.note true) * y.note true)) :
    Price (r-2*m) (wrapAngle (x.post.α-z.post.α)) ∧
    Price (r-2*m) (wrapAngle (y.post.α-z.post.α)) := by
  rw [price_wrapAngle_sub_iff, price_wrapAngle_sub_iff]
  have py : Price (r-m) (KC.phase y.post.α - KC.phase x.post.α) := by
    have e : conj (x.note false) * y.note false - conj (x.note true) * y.note true =
        conj (x.note false) * y.note true * (KC.phase y.post.α - KC.phase x.post.α) := by
      rw [← y.tone]
      have e : conj (x.note true) = conj (x.note false) * KC.phase x.post.α := by
        rw [← x.tone, map_mul, mul_comm, ← mul_assoc, KC.mul_conj, KC.normSq_phase]
        simp
      rw [e]; ring
    rw [e] at moment
    zprice [moment, low_note hx.pos hx.low false, low_note hy.pos hy.low true]
  have pz : Price (r-2*m) (KC.phase y.post.α - KC.phase z.post.α) := by
    have e : z.note true * (KC.phase y.post.α - KC.phase z.post.α) =
        (a*x.note false + b*y.note false - z.note false) -
        KC.phase y.post.α * (a*x.note true + b*y.note true - z.note true) +
        a*x.note true*(KC.phase y.post.α-KC.phase x.post.α) := by
      rw [← z.tone, ← y.tone, ← x.tone]; ring
    zprice [e, low_note hz.pos hz.low true, h.pos false, h.pos true, pa, hm, price_note hx.price true, py]
  exact ⟨by simpa using pz.sub (py.mono (by linarith)), pz⟩

end Chord

/-! ## Two-mixed rule -/

/-- Four-leg matching after one mix: (x,y) ≈ q (w,z). -/
structure Song (r : ℝ) (a b : KC) (x y w z : Head) : Prop where
  left : Chord r a (-conj b) w z x
  right : Chord r b (conj a) w z y

private def ratio (L L' : Line) : KC :=
  (slope L false - slope L' false) * conj (slope L true - slope L' true)

private def test (L : Line) (x : Post) : KC :=
  ratio x.L L * heading x

private theorem test_zero {x : Post} (h : x.L = L) : test L x = 0 := by
  simp [test, ratio, h]

private theorem projected (hx : x.post.Mild m) (L : Line) :
    test L x.post = x.proj L false * conj (x.proj L true) := by
  rw [test, ← x.read hx.freq.pos, Head.proj, Head.proj, map_mul, ratio]
  ring

private theorem unitary (h : a * conj a + b * conj b = 1) (x y u v : KC) :
    (a*x+ -conj b*y)*conj (a*u+ -conj b*v) +
    (b*x+conj a*y)*conj (b*u+conj a*v) =
    x*conj u + y*conj v := by
  simp only [map_add, map_mul, map_neg, starRingEnd_self_apply]
  linear_combination (x*conj u + y*conj v) * h

private theorem chord_test (h : Chord r a b x y z) (hl : L.Valid)
    (pa : Price 0 a) (pb : Price 0 b)
    (hx : x.post.Mild m) (hy : y.post.Mild m) (hz : z.post.Mild m) :
    Price (r-m/2) (test L z.post -
      (a*x.proj L false + b*y.proj L false)*conj (a*x.proj L true + b*y.proj L true)) := by
  rw [projected hz]
  let u i := a*x.proj L i + b*y.proj L i
  change Price _ (_ - u false * conj (u true))
  rw [show z.proj L false * conj (z.proj L true) - u false * conj (u true) =
    -(u false - z.proj L false) * conj (u true) -
      z.proj L false * conj (u true - z.proj L true) by rw [map_sub]; ring]
  unfold u
  zprice [price_proj hx hl true, price_proj hy hl true, price_proj hz hl false,
    h.proj hl false, h.proj hl true, pa, pb]

private theorem conserve {w} (h : Song r a b x y w z) (hl : L.Valid)
    (pa : Price 0 a) (pb : Price 0 b) (unit : a * conj a + b * conj b = 1)
    (hx : x.post.Mild m) (hy : y.post.Mild m)
    (hw : w.post.Mild m) (hz : z.post.Mild m) :
    Price (r-m/2) (test L x.post + test L y.post - (test L w.post + test L z.post)) := by
  rw [projected hw, projected hz, ← unitary unit, add_sub_add_comm]
  exact (chord_test h.left hl pa (by zprice [pb]) hw hz hx).add
    (chord_test h.right hl pb (by zprice [pa]) hw hz hy)

private def Predict (r m : ℝ) (o : Socket) (A B C D : Post) : Prop :=
  Apart m C.L D.L ∧ C.Mild m ∧ D.Mild m ∧ ∀ L, L.Valid →
    Price (r-m/2) (o.order (fun a b c d =>
      test L a + test L b - (test L c + test L d)) A B C D)

variable {X Y W Z : Head} {o : Socket} {k : ℝ}

private theorem mixed_gap (g : SplitTwo m X.post.L Y.post.L W.post.L Z.post.L)
    (h : o.order (Song r a b) X Y W Z)
    (hx : X.post.Mild m) (hy : Y.post.Mild m)
    (hw : W.post.Mild m) (hz : Z.post.Mild m)
    (la : Low 0 a) (lb : Low k b) (room : 3*m/2 < r) (cut : 3*m/2 + k < r) :
    Apart m W.post.L Z.post.L ∧ Low (2*m) b := by
  have lx := low_note hx.freq.pos hx.freq.low false
  have ly := low_note hy.freq.pos hy.freq.low false
  cases o with
  | second =>
    change Song _ _ _ X Y W Z at h
    refine ⟨?_, ?_⟩
    · rcases g.cd with e | e
      · exact (h.left.clash hw.valid g.ac lx (by linarith) e.symm).elim
      · exact e
    · zprice [h.left.spill hw hz hx g.ac room]
  | third =>
    change Song _ _ _ X W Y Z at h
    rcases g.cd with e | gap
    · exfalso
      zprice [h.right.dump g.bc hw.valid e.symm ly, lb, cut]
    · exact ⟨gap, h.right.swap.spill hz hy hw gap room⟩
  | fourth =>
    change Song _ _ _ X W Z Y at h
    refine ⟨?_, ?_⟩
    · rcases g.cd with e | e
      · exfalso
        zprice [h.right.swap.dump g.bc hw.valid e.symm ly, la, room]
      · exact e
    · zprice [h.left.spill hz hy hx g.ad room]

private theorem test_near {C E : Post} (eq : C.L = E.L) (gap : Apart m C.L L)
    (hc : C.Mild m) (he : E.Mild m) (hm : 0 ≤ m)
    (h : Price (r-m/2) (test L C - test L E)) :
    Near (r-4*m) C E := by
  rw [test, test, ← eq, ← mul_sub] at h
  have lo : Low (2*m) (ratio C.L L) := by
    rw [ratio]; zprice [low_slope gap false, low_slope gap true]
  rw [show r-4*m = r-3*m-m by ring]
  exact near_of_heading hm hc.freq he.freq (by zprice [lo,h,hm])

private theorem unique {A B C D E F : Post} (hs : Predict r m o A B C D)
    (ht : Predict r m o A B E F)
    (ec : C.L = E.L) (ed : D.L = F.L) (hm : 0 ≤ m) :
    Near (r-4*m) C E ∧ Near (r-4*m) D F := by
  obtain ⟨gap, hc, hd, h⟩ := hs
  obtain ⟨_, he, hf, g⟩ := ht
  constructor
  · refine test_near ec gap hc he hm ?_
    have u := (h _ hd.valid).sub (g _ hd.valid)
    cases o <;> simp only [Socket.order, test_zero (x := D) rfl, test_zero ed.symm] at u
    · simpa using u.neg
    · simpa using u
    · simpa using u
  · refine test_near ed gap.symm hd hf hm ?_
    have u := (h _ hc.valid).sub (g _ hc.valid)
    cases o <;> simp only [Socket.order, test_zero (x := C) rfl, test_zero ec.symm] at u
    all_goals simpa using u.neg

/-- Localization angles independent of the choice of mixer, provided
the two mixed posts and two pure rulings are fixed. Also, the off-diagonal
entry is relatively large. -/
theorem song_mixed (o : Socket) {A B : Post} {C D : Line}
    (g : SplitTwo m A.L B.L C D)
    (hm : 0 ≤ m) (room : 3*m/2 < r) (cut : 3*m/2+k < r) :
    ∃ P Q : Post, ∀ {X Y W Z : Head}, X.post = A → Y.post = B →
      W.post.L = C → Z.post.L = D →
      X.post.Mild m → Y.post.Mild m → W.post.Mild m → Z.post.Mild m →
      ∀ {a b : KC}, Price 0 a → Price 0 b → Low 0 a → Low k b →
        a * conj a + b * conj b = 1 → o.order (Song r a b) X Y W Z →
        Low (2*m) b ∧ Near (r-4*m) W.post P ∧ Near (r-4*m) Z.post Q := by
  let F (v : Post × Post) :=
    v.1.L = C ∧ v.2.L = D ∧ Predict r m o A B v.1 v.2
  let : Nonempty (Post × Post) := ⟨(A,B)⟩
  refine ⟨(Classical.epsilon F).1, (Classical.epsilon F).2, ?_⟩
  rintro X Y W Z rfl rfl rfl rfl hx hy hw hz a b pa pb la lb u h
  obtain ⟨gap, low⟩ := mixed_gap g h hx hy hw hz la lb room cut
  have pred : Predict r m o X.post Y.post W.post Z.post := by
    refine ⟨gap, hw, hz, fun L hl => ?_⟩
    cases o
    · exact conserve h hl pa pb u hx hy hw hz
    · exact conserve h hl pa pb u hx hw hy hz
    · exact conserve h hl pa pb u hx hw hz hy
  obtain ⟨ew, ez, pred'⟩ :=
    Classical.epsilon_spec (p := F) ⟨⟨_, _⟩, rfl, rfl, pred⟩
  exact ⟨low, unique pred pred' ew.symm ez.symm hm⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hunt
