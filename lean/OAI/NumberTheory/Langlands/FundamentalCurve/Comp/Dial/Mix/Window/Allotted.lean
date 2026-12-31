module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Dial.Mix.Small.TicketBox

/-! Allotting numerical parameters uniformly in a range of weights. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Dial.Mix
open ArithmeticIntersections Arith FundamentalCurve.Toric
variable {B : Base} {L : ℝ} {G : Type} {Y : Yard B L} {σ : Shirt Y G}
  {p q : Nat.Primes} {s : Spin} (m : Mix σ p q s)


structure Window (m : Mix σ p q s) (lo hi : ℝ) where
  t : Dial
  bins : ℕ
  pos : 0 < bins
  price : t.price = s.u^30
  low : 0 < lo
  top : lo ≤ hi
  bounded : (t.ratio*hi)*s.u^11 ≤ 1/(100*D s)
  many : 4/(bins:ℝ) ≤ t.ratio*lo
  n : ℕ
  finish : n*t.step = 1/D s
  tiny : t.step ≤ (t.ratio*lo / s.u^20) / s.u^2
  thin : (m.E/(t.ratio*lo)) * (s.d * stride s.k t.n) < m.E*m.y/bins

namespace Window

private lemma big_nat (x : ℝ) {y : ℝ} (h : 0 < y) :
    ∃ n : ℕ, 0 < n ∧ x/n < y := by
  obtain ⟨n,p⟩ := exists_nat_gt (max 0 (x/y))
  obtain ⟨a,b⟩ := max_lt_iff.mp p
  exact ⟨n,Nat.cast_pos.mp a,(div_lt_iff₀ a).mpr (by rw [mul_comm]; exact (div_lt_iff₀ h).mp b)⟩

variable {lo hi : ℝ}

lemma make (l : 0 < lo) (u : lo ≤ hi) : Nonempty (m.Window lo hi) := by
  have d := m.dp
  have t := m.up
  have h := l.trans_le u
  let R := 1/(100*D s)/(hi*s.u^11)
  have p : 0 < R := by unfold R; positivity
  obtain ⟨b,bp,bz⟩ := big_nat 4 (mul_pos p l)

  obtain ⟨n,np,nz⟩ := big_nat (1/D s) (show 0 < R*lo/s.u^20/s.u^2 by positivity)
  obtain ⟨N,Sp,Sz⟩ := big_nat ((m.E/(R*lo))*(s.d*(1/2^s.k)))
    (div_pos (mul_pos m.ep m.yp) (Nat.cast_pos.mpr bp))
  refine ⟨⟨⟨1/D s/n,R,s.u^30,N,by positivity,p,by positivity,⟨Sp.ne'⟩⟩,
    b,bp,rfl,l,u,?_,bz.le,n,?_,nz.le,?_⟩⟩
  · rw [mul_assoc]
    exact (div_mul_cancel₀ _ (by positivity)).le
  · exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr np.ne')
  · apply lt_of_eq_of_lt _ Sz
    dsimp only
    rw [stride]
    ring

variable {m} (w : m.Window lo hi)

def mesh := w.t.ratio*lo

lemma mp : 0 < w.mesh := mul_pos w.t.ratio_pos w.low

lemma Rhi : w.t.ratio*hi ≤ 1/(100*D s) :=
  (le_mul_of_one_le_right (mul_pos w.t.ratio_pos (w.low.trans_le w.top)).le
    (one_le_pow₀ m.one)).trans w.bounded

lemma pad : w.t.pad s hi ≤ 4/(100*D s) := by
  rw [Dial.pad,Dial.cap,w.price]
  rw [show 4/(100*D s) = 4*(1/(100*D s)) by ring]
  linarith only [w.Rhi,w.bounded,m.cap]


lemma last {C} (k : m.Small C) :
    2*w.t.pad s hi + σ.mass k.box < 1/D s := by
  rw [k.mass]
  calc
    _ ≤ 2*(4/(100*D s))+1/(100*D s) :=
      add_le_add (mul_le_mul_of_nonneg_left w.pad (by norm_num))
        ((div_le_self k.pos.le (one_le_pow₀ m.one)).trans k.bound)
    _ < _ := by have := m.dp; field_simp; norm_num

variable {C : ℝ}

lemma step (k : m.Small C) (l : w.mesh ≤ C) :
    w.t.step ≤ σ.mass k.box / s.u^2 := by
  rw [k.mass]
  exact w.tiny.trans (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right l (pow_pos m.up _).le)
    (sq_nonneg _))

lemma fee (k : m.Small C) (l : w.mesh ≤ C) :
    2*(σ.quote k.box s.d s.A (x s) 3 w.mesh + 200*s.u^4)/s.T +
      w.t.step/(σ.mass k.box) ≤ 1/s.u := by
  have := m.up
  have a : 0 < σ.mass k.box := k.mass.symm ▸ div_pos k.pos (pow_pos m.up _)
  calc
    _ ≤ 2*(s.u^4+200*s.u^4)/s.u^6+(σ.mass k.box/s.u^2)/(σ.mass k.box) := by
      unfold Spin.T
      gcongr
      · exact k.ticket l
      · exact w.step k l
    _ = 403/s.u^2 := by field_simp; ring
    _ ≤ _ := by field_simp; linarith [m.big]

lemma fine (k : m.Small C) (l : w.mesh ≤ C) :
    k.box.band.upper * (s.d * stride s.k w.t.n) < m.E*m.y/w.bins := by
  rw [k.hi,mul_comm _ m.E,mul_one_div]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left m.ep.le w.mp l)
    (by unfold stride; positivity)) w.thin

lemma expensive (k : m.Small C) :
    k.box.band.upper * (4*(C*s.u^11)) ≤ w.t.price*((x s/4)/2) := by
  have := k.pos
  have := m.up
  rw [k.hi,w.price,x]
  field_simp
  linarith [m.e3,m.pow (n:=9) (by decide)]

lemma offer {c} (u : lo ≤ c) (v : c ≤ hi) :
    Nonempty (Offer w.t σ p q w.mesh s hi (w.t.ratio*c)) := by
  have l : w.mesh ≤ w.t.ratio*c := mul_le_mul_of_nonneg_left u w.t.ratio_pos.le
  let k : m.Small (w.t.ratio*c) :=
    ⟨w.mp.trans_le l,(mul_le_mul_of_nonneg_left v w.t.ratio_pos.le).trans w.Rhi⟩
  obtain ⟨r,a⟩ := k.rows
  have up := m.up
  have dp := m.dp
  have cp := k.pos
  have ap := zero_lt_two.trans_le m.ok.A
  have small : w.t.step ≤ w.t.ratio*c := by
    apply (w.step k l).trans
    rw [k.mass]
    exact (div_le_self (div_pos k.pos (pow_pos m.up _)).le (one_le_pow₀ m.one)).trans
      (div_le_self k.pos.le (one_le_pow₀ m.one))

  exact ⟨{
    I := k.box
    mass := k.mass
    next := k.next
    span := k.span
    n := w.n
    W := 1/D s
    finish := w.finish
    last := w.last k
    x := x s
    xp := m.xp
    sx := m.x1.trans (by linarith [m.ok.A])
    tiny := by rw [x,←add_div]; gcongr; norm_num
    d := x s/4
    h := m.E*m.y/w.bins
    bins := w.bins
    bz := w.pos
    pace := by rw [k.high_age]
    thin := w.fine k l
    price := w.expensive k
    slack := by rw [k.high_age]; linarith [m.ease,m.xp]
    step := by
      have h := div_le_self (mul_pos m.ep m.yp).le (show 1 ≤ (w.bins:ℝ) by exact_mod_cast w.pos)
      linarith [m.ease]
    fat := m.fat
    width := 1+2*(s.A:ℝ)*(w.t.ratio*c)
    η := _
    excess := k.width
    nz := by positivity
    wp := by positivity
    wide := by rw [k.lo,one_div,div_inv_eq_mul]; linarith [mul_pos ap cp]
    budget := 200*s.u^4
    rows := r
    safe i := k.safe (r.sub i)
    err := 30
    ez := by norm_num
    pay i := k.pay (r.sub i) small (a i)
    total i := k.total (r.sub i) (w.many.trans l)
    limit := w.fee k l
  }⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Dial.Mix.Window
