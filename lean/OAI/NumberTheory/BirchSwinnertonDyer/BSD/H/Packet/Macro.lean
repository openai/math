module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Dyadic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Port

noncomputable section

/-!
Reach arbitrary large multiplicities by raising from a somewhat smaller
dyadic multiplicity. There is enough freedom to tune width and tag using
a ternary relay; the overshoot of multiplicity can be treated just like
a small endpoint fee.

The result is a port with cheap service on average across each wave
of fixed slope bound L (here 2000; allows speed .001).
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet

open Real Filter

/-! ### Approximating a large number from above by smooth numbers -/

private def gap (i j : ℕ) := i * log 3 + j * log 2

private lemma exp_gap (i j) : exp (gap i j) = 3^i * 2^j := by
  rw [gap,exp_add,exp_nat_mul,exp_nat_mul,exp_log (by norm_num),exp_log (by norm_num)]

private lemma unique {i j k l} (h : gap i j = gap k l) : i = k := by
  have e : 3^i * 2^j = 3^k * 2^l := by
    exact_mod_cast show (3:ℝ)^i * 2^j = 3^k * 2^l by rw [← exp_gap,h,exp_gap]
  have d := congrArg (fun n => n.factorization 3) e
  simpa [Nat.factorization_mul,Nat.factorization_pow,
    Nat.prime_three.factorization,Nat.prime_two.factorization] using d

private lemma near {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    ∃ n : ℕ, 0 ≤ x - n*a ∧ x - n*a < a := by
  refine ⟨⌊x/a⌋₊,sub_nonneg.mpr ((le_div_iff₀ ha).mp (Nat.floor_le (by positivity))),?_⟩
  linarith only [(div_lt_iff₀ ha).mp (Nat.lt_floor_add_one (x/a))]

private lemma tiny_gap {δ : ℝ} (hd : 0 < δ) :
    ∃ i j k l, 0 < gap k l - gap i j ∧ gap k l - gap i j ≤ δ := by
  choose a lo hi using fun i : ℕ => near (by positivity : 0 < log 2)
    (by positivity : 0 ≤ i * log 3)
  let f i := i * log 3 - a i * log 2
  obtain ⟨x,_,φ,hp,t⟩ := isCompact_Icc.tendsto_subseq (x := f)
    (fun i => ⟨lo i,(hi i).le⟩)
  obtain ⟨n,h⟩ := Metric.cauchySeq_iff.mp t.cauchySeq δ hd
  have d := h n le_rfl (n+1) (by omega)
  rw [Real.dist_eq, abs_lt] at d
  let i := φ n
  let k := φ (n+1)
  have ne : gap i (a k) ≠ gap k (a i) :=
    mt unique (hp (Nat.lt_succ_self n)).ne
  change -δ < f i - f k ∧ f i - f k < δ at d
  unfold f at d
  rcases lt_or_gt_of_ne ne with l|l <;>
    refine ⟨_,_,_,_,sub_pos.mpr l, ?_⟩ <;>
    unfold gap <;> linarith only [d]

private lemma dense {δ : ℝ} (hd : 0 < δ) (j0 : ℕ) :
    ∀ᶠ x : ℝ in atTop, ∃ r s, j0 ≤ s ∧ x ≤ gap r s ∧ gap r s ≤ x+δ := by
  obtain ⟨i,j,k,l,a,b⟩ := tiny_gap hd
  let d := gap k l - gap i j
  let N := ⌈log 2 / d⌉₊
  have nz : log 2 ≤ N*d := (div_le_iff₀ a).mp (Nat.le_ceil _)
  let base := N * gap i j + j0 * log 2
  filter_upwards [eventually_ge_atTop base] with x hx
  obtain ⟨z,h,g⟩ := near (by positivity : 0 < log 2) (sub_nonneg.mpr hx)
  obtain ⟨n,u,v⟩ := near (show 0 < d from a) h
  have hn : n+1 ≤ N := by
    exact_mod_cast (show n < N from Nat.cast_lt.mp
      (lt_of_mul_lt_mul_right (lt_of_le_of_lt (sub_nonneg.mp u) (g.trans_le nz)) a.le))
  let r := (N-(n+1))*i + (n+1)*k
  let s := (N-(n+1))*j + (n+1)*l + z + j0
  have eq : gap r s = base + z * log 2 + (n + 1 : ℝ) * d := by
    unfold r s base d gap
    push_cast [hn]
    ring
  refine ⟨r,s,Nat.le_add_left ..,?_,?_⟩ <;>
    linarith only [eq,u,v,show d ≤ δ from b]

private lemma overshoot {ε : ℝ} (he : 0 < ε) {P : ℕ → Prop} (h : ∀ᶠ k in atTop, P k) :
    ∀ᶠ m : ℕ in atTop, ∃ k r : ℕ,
      P k ∧ (∃ i : ℕ, k = 2^i) ∧ (∃ j : ℕ, r = 3^j) ∧
      (m:ℝ) ≤ r*k ∧ (r:ℝ)*k ≤ (1+ε)*m := by
  obtain ⟨n,hp⟩ := eventually_atTop.1
    ((tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < 2)).eventually h)
  filter_upwards [eventually_gt_atTop 0, (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (dense (log_pos (by linarith : 1 < 1+ε)) n)] with m hm near
  obtain ⟨i,j,p,g,q⟩ := near
  have l : exp (log m) = m := exp_log (by positivity)
  refine ⟨_,_,hp _ p,⟨_,rfl⟩,⟨i,rfl⟩,?_,?_⟩
  · push_cast
    rw [← exp_gap,← l]
    exact exp_le_exp.mpr g
  · push_cast
    rw [← exp_gap]
    apply (exp_le_exp.mpr q).trans_eq
    rw [exp_add, Function.comp_apply, l, exp_log (by positivity), mul_comm]

/-! ### Ternary spool -/

private structure Bridge (τ : Dial) (C : ℕ) (R : ℝ) where
  p : Port τ
  t : Port τ
  r : ℕ
  N : ℝ
  v : ℕ
  overhead : ℕ
  ε : ℝ
  power : ∃ i : ℕ, p.m = 2^i
  tri : ∃ j : ℕ, r = 3^j
  pos : 0 < ε
  tiny : ε ≤ τ.η
  low : (t.m:ℝ) ≤ (r:ℝ)*p.m
  high : (r:ℝ)*p.m ≤ (1+ε)*t.m
  room : (ε + 1/N)*3 < τ.η / exp 2000
  base : 10000 * exp R ≤ N
  cost : C ≤ N
  tail : 1/N ≤ τ.η
  ternary : v * log 3 + R ≤ N
  slack : 4 * N ^ C ≤ 3 ^ overhead
  source : p.n = 3^v
  target : t.n = 3^(r*(v+overhead))
  width : t.width ≤ p.width + 10000 * τ.η * τ.T

private lemma slack_small (C : ℕ) {x : ℝ} (hx : 0 < x) :
    ∀ᶠ k : ℝ in atTop, slack C (k^2) ≤ x*k := by
  filter_upwards [eventually_ge_atTop (10 / x), eventually_ge_atTop 1,
    isLittleO_log_id_atTop.bound (by positivity : 0 < x / (8*(C+1)))] with k hk hk1 f
  have lg := log_nonneg hk1
  have kp : 0 ≤ k := by linarith
  rw [Real.norm_of_nonneg lg,id_eq, Real.norm_of_nonneg kp,
      div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at f
  rw [slack,log_pow]
  apply (Nat.ceil_lt_add_one (by positivity)).le.trans
  push_cast
  linarith only [lg,f,(div_le_iff₀ hx).mp hk]

private lemma bridge (τ : Dial) (C : ℕ) (R : ℝ) :
    ∀ᶠ m in atTop, ∃ b : Bridge τ C R, b.t.m = m := by
  have d := τ.η_pos
  let ε := min τ.η (τ.η / exp 2000 / 8)
  have he : 0 < ε := by unfold ε; positivity
  have tiny : ε ≤ τ.η := min_le_left ..
  have sd : Tendsto (fun k : ℕ => (k:ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  have large (u : ℝ) := sd.eventually (eventually_ge_atTop u)
  have pass := (large (10000 * exp R)).and ((large C).and ((large (1/ε)).and
    (tendsto_natCast_atTop_atTop.eventually ((slack_small C d).and
      ((eventually_ge_atTop τ.T).and (eventually_ge_atTop (τ.T*log 3 + |R|)))))))
  filter_upwards [overshoot he pass,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop τ.T)] with m app hm
  obtain ⟨k,r,⟨base,cost,prec,sl,hk,top⟩,power,tri,low,high⟩ := app
  obtain ⟨p,t,rfl,pn,rfl,tn,wid⟩ := Port.pair hm hk low
    (high.trans (by gcongr)) sl
  have tail : 1/(p.m:ℝ)^2 ≤ ε := (div_le_iff₀' (pow_pos p.pos _)).mpr ((div_le_iff₀ he).mp prec)
  refine ⟨⟨p,t,r,_,_,_,ε,power,tri,he,tiny,low,high,?_,base,cost,
    tail.trans tiny,?_,slack_width C (pow_pos p.pos _) (by norm_num),pn,tn,wid⟩,rfl⟩
  · linarith only [tail,he,show ε ≤ τ.η / exp 2000 / 8 from min_le_right ..]
  · rw [Nat.cast_mul]
    change (p.m:ℝ) * τ.T * _ + _ ≤ _
    linarith only [mul_le_mul_of_nonneg_left top p.pos.le,
      le_mul_of_one_le_left (abs_nonneg R) (τ.one.trans hk), le_abs_self R]

variable {τ : Dial} {S : Surface} {C : ℕ} {R : ℝ}

namespace Bridge
variable (b : Bridge τ C R)

private lemma twice : (b.r:ℝ) * b.p.m ≤ 2*b.t.m :=
  b.high.trans (by gcongr; linarith [b.tiny,τ.tiny])

private lemma transport (h : Rig S C R) (w : Wave) (hL : w.L = 2000)
    {x y} (room : Room (w.I x) (w.I y) w.L τ.η) :
    w.B S b.t.m b.t.n τ.T x ≤
      b.r * w.B S b.p.m b.p.n τ.T y + 300000 * S.d * b.t.m := by
  have rp : 0 < (b.r:ℝ) := by obtain ⟨j,e⟩ := b.tri; rw [e]; positivity
  obtain ⟨mass,len⟩ := (w.mild x).widen (w.mild y) τ.η_pos.le room.left_le room.right_le
  let c := Sector.full w.e
  have rel : b.p.Relay b.t (w.I y) (w.I x) c c b.r 1 := by
    refine ⟨w.mild y,w.mild x,rp,by norm_num,?_,?_,b.width,?_,?_⟩
    · linarith only [mass,τ.η_pos]
    · linarith only [len,τ.η_pos]
    · rw [Port.vol_full,Port.vol_full,mul_one]
      exact (mul_le_of_le_one_left b.t.pos.le (by linarith [τ.η_pos])).trans b.low
    · rw [Port.vol_full,Port.vol_full]; exact b.twice
  have van : b.t.vol c = b.t.m := b.t.vol_full w.e
  suffices b.t.bill S w.a τ.T (w.I x) c ≤
      b.r * b.p.bill S w.a τ.T (w.I y) c + 300000 * S.d * b.t.vol c by
    rw [van] at this
    exact this
  apply rel.transfer S w.pos τ.pos.le le_rfl (by simp)
  have np : 0 < b.N := lt_of_lt_of_le (by positivity) b.base
  obtain ⟨l,r⟩ := w.spool room b.p.mp b.t.mp b.pos.le np (by rw [hL]; exact b.room)
    b.low b.high
  let g : Spool C R 3 b.p.m := {
    e := w.e, m := b.r, v := b.v, b := b.overhead
    I := w.band b.p.m y, J := w.band b.t.m x
    N := b.N, prime := Or.inr rfl, power := b.tri, base := b.base, cost := b.cost
    ternary := by intro; simpa using b.ternary
    width := by simpa using b.slack
    left := l, right := r }
  intro q hq
  have slot : b.p.req w.a (w.I y) c = g.slot := by
    rw [Port.req,b.source]; rfl
  obtain ⟨q',t,ht,en⟩ := h.raise g (slot ▸ hq)
  refine ⟨q',?_,ht,?_⟩
  · rw [Port.req,b.target]
    refine S.restamp t ⟨⟨le_rfl,le_rfl⟩,?_⟩
    change b.t.m ≤ b.r * b.p.m
    exact_mod_cast b.low
  rw [mul_one,van]
  apply (sub_le_iff_le_add.mp en).trans
  apply add_le_add le_rfl
  change b.r / b.N ≤ _
  have large : 2 ≤ (b.p.m:ℝ) := by linarith [b.p.large,τ.large]
  have count : (b.r:ℝ) ≤ b.t.m := by
    linarith only [b.twice,mul_le_mul_of_nonneg_left large rp.le]
  rw [div_eq_mul_one_div,mul_comm]
  exact mul_le_mul (b.tail.trans ((le_mul_of_one_le_right τ.η_pos.le τ.one).trans
    (le_mul_of_one_le_right (mul_nonneg τ.η_pos.le τ.pos.le) S.one_le_d)))
    count rp.le (mul_nonneg (mul_nonneg τ.η_pos.le τ.pos.le) S.pos.le)

end Bridge

@[expose] public section

def macroCost (C : ℕ) := 300000 + 4002 * dyadicCost C

lemma macroCost_pos (C) : 0 < macroCost C := by
  have := dyadicCost_pos C
  unfold macroCost; positivity

def Port.Smooth (p : Port τ) (S : Surface) (C : ℕ) (R : ℝ) : Prop :=
  ∀ w : Wave, w.L = 2000 →
    w.total S 1 p.m p.n τ.T ≤ macroCost C * S.d * R * p.m

theorem Rig.smooth (h : Rig S C R) (τ : Dial) :
    ∀ᶠ m in atTop, ∃ p : Port τ, p.m = m ∧ p.Smooth S C R := by
  filter_upwards [bridge τ C R] with m near
  obtain ⟨b,rfl⟩ := near
  refine ⟨b.t,rfl,fun w hw => ?_⟩
  have mid : w.total S 1 b.t.m b.t.n τ.T ≤
      b.r * w.total S 2 b.p.m b.p.n τ.T + 1 * (300000 * S.d * b.t.m) := by
    refine integral_shift_le (by norm_num)
      (w.integral' S (by constructor <;> norm_num) τ.pos.le b.t.mp b.t.safe)
      (w.integral' S Schedule.two τ.pos.le b.p.mp b.p.safe)
      (w.nonneg S τ.pos.le _ b.p.safe) τ.η_pos.le (by linarith [τ.tiny])
      (Nat.cast_nonneg b.r) ?_
    intro x hx hi
    exact b.transport h w hw (w.next hx τ.η_pos.le (by linarith [τ.tiny]))
  have k : DyadicLimit b.p.m τ.T := by
    intro x hx hm
    calc
      _ ≤ x^3 := b.p.large.trans hm
      _ ≤ exp x ^ 3 := by gcongr; linarith [add_one_le_exp x]
      _ ≤ _ := by rw [← exp_nat_mul,exp_le_exp]; push_cast; linarith
  have slot := h.dyadic w b.power b.p.safe τ.pos.le k
  have C0 := dyadicCost_pos C
  have d := S.pos
  have R0 : 0 < R := by linarith [h.grain]
  have L : R + w.L ≤ 2001 * R := by linarith [h.grain]
  unfold macroCost
  linear_combination
    mid + (b.r:ℝ) * slot +
    (b.r * dyadicCost C * S.d * b.p.m) * L +
    (dyadicCost C * S.d * (2001*R)) * b.twice +
    (300000 * S.d * b.t.m) * h.grain

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet
