module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Cataly.Top
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Cataly.Assemble.Planner
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Trop.Trop
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Growth.Grow
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.RadixAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Splice.SpliceAPI

/-!
### Assembling the layers

We start at height h with one block per worker; iterate the assembly step; then:

* close remaining calls exactly (small height),
* output the resulting blocks with settings tensor obtained by the
  pushforward along the planner function,
* record the total loss, absorbed giving half of the original price gap.

This yields catalytic tag elimination under growth assumptions at a
single size (`Align.elim`). Finally we discharge these assumptions
by choosing the constants, applying the Layer, splice and terminal
tag results and verifying eventual growth bounds. The result
`catalytic` gives `eventually_elim`.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Cataly.Assemble

noncomputable section

variable {s : Size} {i : ℕ}

/-! ### Iteration -/

lemma Size.Going.device (g : s.Going i) : Nonempty (Layer.Device (s.cfg i)) :=
  s.layer _ _ _ g.height (s.g_le i) g.tall
    (dy_iff.mp (s.dy_g (i+1))) g.cap_pos g.space

variable {z : Port s}

def Reached (x : z.W → ℚ) (i : ℕ) : Prop :=
  s.OK i ∧ ∃ h : Hard z i, ∃ q : Plan h, ∀ v : Fin s.T → z.A,
    s.Err (s.T^600 + i)
      (fun a => ∏ k, x (z.deal v a k)) (fun a => q.val (z.deal v a))

lemma iterate (x : z.W → ℚ) (hx : Tagged (s.g 0) (s.v 0) (s.w 0) x) :
    ∃ i, Reached x i ∧ s.g i ≤ s.n^3 := by
  classical
  have a : Reached x 0 := by
    obtain ⟨h,q,e⟩ := start x hx
    exact ⟨s.ok_zero,h,q,fun _ => by simp_rw [e]; exact .refl _⟩
  let i := Nat.findGreatest (Reached x) s.n
  have b : Reached x i := Nat.findGreatest_spec (Nat.zero_le _) a
  refine ⟨i,b, le_of_not_gt fun tall => ?_⟩
  obtain ⟨ok,h,q,e⟩ := b
  have g : s.Going i := ⟨ok,tall⟩
  refine Nat.findGreatest_is_greatest (Nat.lt_succ_self i) g.next.bound ?_
  obtain ⟨box⟩ := g.device
  obtain ⟨h',q',e'⟩ := step q g box
  exact ⟨g.next,h',q',fun v => ((e v).trans (e' v)).mono (by omega)⟩

/-! ### Specialization and estimates -/

/-- Align abstract size to top-level parameters, with final slack
and exact tag elimination available. -/
structure Align (s : Size) (p : Params) : Prop where
  k : p.k = s.k
  T : p.T = s.T
  P : p.P = s.P
  n : p.n = s.n
  F : hpow p.n p.a = s.F
  third : hpow p.n (3*p.a) = s.F^3
  seventh : hpow p.n (7*p.a) = s.F^7
  tenth : hpow p.n (10*p.a) = s.F^10
  twentieth : hpow p.n (20*p.a) = s.F^20
  room : p.H * s.D^s.n ∣ s.T
  tiny : s.T^600 ≤ p.tiny
  slack : 4 ≤ s.δ * (s.n : ℝ)
  tag : ∀ g v, 1 ≤ g → g ≤ v →
    Easy (s.n * 2^g * v * g) (TagTape.wt (g := g) (w := v))

namespace Align
variable {p : Params} (a : Align s p)
include a

lemma init (x : z.W → ℚ)
    (hx : Tagged p.h (p.h * hpow p.n p.a) (p.P * hpow p.n (3*p.a)) x) :
    Tagged (s.g 0) (s.v 0) (s.w 0) x := by
  rw [a.P,a.F,a.third, show p.h = s.g 0 by simp [Params.h,a.n,Size.g]] at hx
  obtain ⟨y,hw,e⟩ := hx
  refine ⟨y,hw.mono ?_,e⟩
  simp only [Size.w,Size.x,Size.j,pow_zero,mul_one]
  trop [s.basic]

lemma easy (h : Hard z i) (short : s.g i ≤ s.n^3) :
    Easy (s.n^2001 * s.w i) h.closed := by
  apply h.easy_closed short
  rw [Size.R, ← mul_assoc s.n]
  exact a.tag _ _ (s.g_pos i) (s.g_le_v i)

lemma S : p.S = s.T * s.P * s.F^10 := by rw [Params.S,a.T,a.P,a.tenth]
lemma S_bits : p.S < 2^s.T := by rw [a.S]; trop [s.highT,s.basic]

variable (ok : s.OK i)
include ok

lemma S_load : s.n * s.W i ≤ p.S := by rw [a.S]; trop [s.basic,ok.vol]

lemma parallel : p.H ∣ s.r i := by
  have h : p.H * s.j i ∣ s.r i * s.j i :=
    (mul_dvd_mul_left _ ok.j_dvd).trans (ok.shape.symm ▸ a.room)
  exact (Nat.mul_dvd_mul_iff_right (s.dy_j i).pos).mp h

lemma total : Fintype.card (s.Blk i) * (s.n^2001 * s.w i) ≤
    p.T * p.P * hpow p.n (7*p.a) := by
  rw [s.card_Blk,a.T,a.P,a.seventh]
  trop [s.basic,ok.vol]

lemma thin (h : Hard z i) : Thin p.tiny h.O :=
  h.thin.mono (by trop [s.Tbig,ok.shape,a.tiny])

lemma planner : ((i+1)*s.T^500 + (i+1)*s.T^500) + (i+1)*s.T^500 ≤ p.tiny := by
  trop [s.basic,ok.bound,a.tiny]

lemma relax {Slot : Type} [Finite Slot] {x y : Rail s.k Slot → ℚ}
    (e : s.Err (s.T^600 + i) x y) :
    Approx ((2-s.δ/2)*p.E)
      ((p.T*p.P*hpow p.n (20*p.a) : ℕ) : ℤ) ((p.T*p.P*hpow p.n p.a : ℕ) : ℤ) x y := by
  refine Approx.mono e ?_ ?_ ?_
  · have d : 0 < s.δ := pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num) a.slack)
      (Nat.cast_nonneg _)
    have h : ((s.T^600 + i : ℕ) : ℝ) * (2 * s.k) ≤
        s.δ/2 * s.k * ((s.T*s.P : ℕ) : ℝ) := by
      trop only [s.basic,ok.bound,d,a.slack]
    rw [Size.priceBase,Params.E,a.k,a.T,a.P,Nat.cast_mul s.k]
    linarith only [h]
  · rw [Size.denom,a.T,a.P,a.twentieth]
    trop [s.basic]
  · rw [Size.prec,a.T,a.P,a.F,le_sub_iff_add_le]
    trop [s.basic,ok.bound]

lemma count (h : Hard z i) :
    Fintype.card (Desc p (s.Blk i) h.J h.O) ≤ 2^p.tiny := by
  let D := Desc p (s.Blk i) h.J h.O
  have t : Thin s.T (Fin p.T) :=
    .fin (by rw [a.T]; exact Nat.lt_two_pow_self.le)
  have e : Fits (s.T+s.T) (fun d : D => d.exponent) := by
    have b (d : D) := d.abs_exponent.trans_lt a.S_bits
    exact Fits.of_comap _ _ ((Fits.nat fun d => by have := b d; omega).pair
      (.nat fun d => by have := b d; omega))
  refine Thin.card (Fits.of_comap Desc.raw Desc.inj ?_)
  have v := (Thin.pi fun _ => t).fits (fun d : D => d.perm)
  have o := (Thin.pi fun _ => h.thin).fits (fun d : D => d.opt)
  refine (v.pair (o.pair e)).mono ?_
  rw [Fintype.card_prod,s.card_Blk,h.card]
  trop [s.Tbig,ok.shape,a.tiny]

end Align

/-! ### Final descriptor and blocks -/

/-- This record update lets us get the dimension and worker count
definitionally equal on the two sides of `Align`. -/
def Size.reframe (s : Size) (k T : ℕ) (hk : k = s.k) (ht : T = s.T) : Size :=
  { s with
    k := k
    T := T
    basic := by rw [hk,ht]; exact s.basic
    mid := by rw [ht]; exact s.mid
    dyT := by rw [ht]; exact s.dyT
    linkage := by rw [hk]; exact s.linkage
    room := by rw [ht]; exact s.room
    layer := by rw [hk]; exact s.layer
    splice := by rw [hk]; exact s.splice }

lemma Size.reframe_eq {k T : ℕ} (hk : k = s.k) (ht : T = s.T) :
    s.reframe k T hk ht = s := by subst k T; rfl

/-- Dispatch planning paths to descriptor labels. -/
lemma Plan.dispatch {h : Hard z i} (q : Plan h) {D : Type} [Fintype D] [View D]
    {label : q.Path → D} (w : Runs ((i+1)*s.T^500) label) :
    ∃ desc : D → ℚ,
      Easy ((i+1)*s.T^500 + (i+1)*s.T^500 + (i+1)*s.T^500) desc ∧
      ∀ f : D → ℚ, ∑ d, desc d * f d =
        ∑ y, if q.act y then f (label y) else 0 := by
  classical
  have r : Runs ((i+1)*s.T^500) (fun y => decide (q.act y = true)) := by
    simp only [Bool.decide_eq_true]
    exact Reads.map q.run Wired.id.fst
  refine ⟨_,(q.box.easy.filter_runs r).map_runs w,fun f => ?_⟩
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp

namespace Align
variable {p : Params} (a : Align s p)

def frame := s.reframe p.k p.T a.k a.T

lemma normalized : Align a.frame p := by rw [frame,Size.reframe_eq]; exact a

lemma blocks {z : Port a.frame} {h : Hard z i} (q : Plan h) (ok : a.frame.OK i)
    (short : a.frame.g i ≤ a.frame.n^3) :
    ∃ b : Blocks p z.W, b.val = q.val := by
  let D := Desc p (a.frame.Blk i) h.J h.O
  let label (y : q.Path) : D :=
    ⟨Function.uncurry (q.atW y),q.opt y,q.exp y,q.perm y,
      (q.bound y).trans (a.normalized.S_load ok)⟩
  have w : Runs ((i+1)*a.frame.T^500) label := by
    exact reads_comap Desc.raw Desc.inj (Reads.map q.run
      (.pair (.pi fun t : a.frame.Blk i × h.J =>
        (Wired.id.snd.snd.app t.1).snd.snd.app t.2)
        (.pair (.pi fun b => (Wired.id.snd.snd.app b).snd.fst) Wired.id.snd.fst)))
  obtain ⟨desc,e,k⟩ := q.dispatch w
  let b : Blocks p z.W := {
    I := a.frame.Blk i
    J := h.J
    O := h.O
    dvd := by rw [Size.card_Blk]; exact a.normalized.parallel ok
    shape := by rw [Size.card_Blk,h.card]; exact ok.shape
    ker := h.closed
    cost := _
    easy := a.normalized.easy h short
    size := a.normalized.total ok
    desc := desc
    easy_desc := e.mono (a.normalized.planner ok)
    thin := a.normalized.thin ok h
    count := a.normalized.count ok h
  }
  refine ⟨b,funext fun x => ?_⟩
  exact k (fun d => 2^d.exponent * ∏ i, h.closed (d.opt i,fun j => x (d.perm (i,j))))

include a in
/-- Catalytic elimination at any size satisfying the layer, separation
and slack assumptions. -/
theorem elim : Elim p (s.δ/2) := by
  intro Slot A _ _ _ slot x hx
  classical
  let z : Port a.frame := {
    Slot := Slot
    A := A
    card := slot.trans a.normalized.P
  }
  obtain ⟨j,⟨ok,h,q,e⟩,short⟩ := iterate (z := z) x (a.normalized.init (z := z) x hx)
  obtain ⟨b,w⟩ := a.blocks q ok short
  refine ⟨b,fun v => ?_⟩
  erw [w]
  exact a.normalized.relax ok (e v)

end Align
end

/-! ### Growth specialization -/

open Filter

-- Powers up to 4000 on variable bases.
set_option exponentiation.threshold 4000

lemma scales (k C B b : ℕ) {a : ℚ} (ha : 0 < a) (ha' : a < 1) (hb : 100 < (b:ℚ)*a) :
    ∀ᶠ n in large,
      let p : Params := ⟨k,a,0,0,n⟩
      let F := hpow n a
      let D : ℕ := 2^(n^2)
      n ≤ F ∧ (n^4000 ≤ F ∧ F ≤ p.T ∧ p.T^4000 ≤ p.P) ∧
      (p.P^8 < 2^((2^n)^2) ∧ (2^n)^2 ≤ p.T ∧
        2^(2^n) * (2^n * F) ≤ p.P * F^3) ∧
      (16 * B^100 * (C * F^5)^k ≤ D ∧ 2^(100*n) ≤ F^b) ∧
      (p.H * 2^(n^3) ∣ p.T ∧ p.T^600 ≤ p.tiny) ∧
      (hpow n (3*a) = F^3 ∧ hpow n (7*a) = F^7 ∧ hpow n (10*a) = F^10 ∧
        hpow n (20*a) = F^20) := by
  grow

lemma large_ge (x : ℕ) : ∀ᶠ n in large, x ≤ n :=
  (eventually_ge_atTop x).filter_mono large_le_atTop

lemma large_slack {δ : ℝ} (hd : 0 < δ) : ∀ᶠ n : ℕ in large, 4 ≤ δ * (n:ℝ) := by
  obtain ⟨m,h⟩ := exists_nat_gt (4 / δ)
  exact (large_ge m).mono fun _ t =>
    ((div_lt_iff₀' hd).mp (h.trans_le (Nat.cast_le.mpr t))).le

public theorem catalytic (k : ℕ) (h : Step k) (a : ℚ) (ha : 0 < a)
    (ha' : a < 1) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ n in large, ∀ s c, Elim ⟨k,a,s,c,n⟩ d := by
  -- Choose the step size 2^b to make 2^100 growth per step affordable.
  obtain ⟨b,hb⟩ := exists_nat_gt (max (20:ℚ) (100/a))
  rw [max_lt_iff,div_lt_iff₀ ha] at hb
  have b20 : 20 ≤ b := by exact_mod_cast hb.1.le
  have bp : 0 < b := lt_of_lt_of_le (by decide) b20
  obtain ⟨C,M,powC,pm,ev⟩ :=
    Layer.eventually_exists h ha ha' (Nat.pow_le_pow_right (by decide) b20)
      (dy_iff.mp (.bit b))
  have dyC := dy_iff.mpr powC
  obtain ⟨δ,hd,L,splice⟩ := Splice.existence h.pos pm dyC.pos
  obtain ⟨K,tag⟩ := easy_tag
  -- Now freeze the outer allowance, large enough for structural constants.
  obtain ⟨B,evB,kB,CB,ZB⟩ := (ev.and ((eventually_ge_atTop k).and
    ((eventually_ge_atTop C).and (eventually_ge_atTop (2^100))))).exists
  refine ⟨δ/2,half_pos hd,?_⟩
  filter_upwards [scales k C B b ha ha' hb.2, evB,
    large_ge B, large_ge L, large_ge K, large_ge matchConst,
    large_dvd bp, large_slack hd] with n hy layer Bn Ln Kn mat dvd slack
  obtain ⟨NF,sep,⟨high,mid,init⟩,⟨link,rate⟩,⟨room,tiny⟩,third,seventh,tenth,twentieth⟩ := hy
  intro t c
  let p : Params := ⟨k,a,t,c,n⟩
  have room' : p.H * (2^(n^2))^n ∣ p.T := by
    rw [← pow_mul]; exact room
  have LF : L ≤ hpow n a := Ln.trans NF
  let s : Size := {
    k := k
    C := C
    M := M
    B := B
    Z := 2^100
    b := b
    δ := δ
    n := n
    T := p.T
    P := p.P
    F := hpow n a
    D := 2^(n^2)
    basic := ⟨⟨⟨h.pos,kB⟩,dyC.pos,CB⟩,⟨⟨le_rfl,ZB⟩,Bn⟩,sep⟩
    high := high
    mid := mid
    initial := init
    dyT := .bit _
    dyP := .bit _
    dyF := .bit _
    dyD := .bit _
    dyC := dyC
    dyZ := .bit _
    linkage := link
    room := (dvd_mul_left ..).trans room'
    pos := bp
    aligned := dvd
    rate := by rw [← pow_mul]; exact rate
    layer := layer
    splice := fun ℓ hℓ => splice ℓ (LF.trans hℓ)
    matcher := mat
  }
  refine @Align.elim s p
    ⟨rfl,rfl,rfl,rfl,rfl,third,seventh,tenth,twentieth,room',tiny,slack,?_⟩
  exact fun g v h1 h2 => (tag g v h1 h2).mono
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ Kn)))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Cataly.Assemble
