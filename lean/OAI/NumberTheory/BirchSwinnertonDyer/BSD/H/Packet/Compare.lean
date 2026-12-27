module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Schedule

@[expose] public section
noncomputable section

/-!
Single-step comparison and integration.

For each x, apply the rig's trade to target x and shifted slot y.
In the bill increment, the surcharge on the slot is effectively a bit
lower (mass change), handled by pairing bills. The other errors, such
as radix digestion of the oversized output packet, are summable.

Integrate to dispose of the varying shift.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Schedule

open Real

variable (p : Schedule)

def side (v : ℕ) := 2 ^ (p.m * v)

lemma side_pos (v) : 0 < p.side v := pow_pos (by decide) _

lemma dvd {v} (hv : 0 < v) : 2^p.m ∣ p.side v :=
  pow_dvd_pow _ (le_mul_of_one_le_right (by omega) hv)

def radix (z o : ℕ) : ℕ := (2^p.r z + 11) * 2^(p.m * (p.b z - o))

lemma radix_two (z o) : 2 ≤ p.radix z o :=
  le_trans (le_trans (by decide : 2 ≤ 11) (Nat.le_add_left ..))
    (le_mul_of_one_le_right (Nat.zero_le _) (one_le_pow₀ (by decide)))

lemma spare {z o} (offset : o ≤ p.b z) (v) :
    (2^p.r z + 10) * p.side (v + p.b z) ≤ (p.radix z o - 1) * p.side (v + o) := by
  have hp : 0 < 2^(p.m * (p.b z - o)) := by positivity
  have r : (2^p.r z + 10) * 2^(p.m * (p.b z - o)) ≤ p.radix z o - 1 := by
    rw [radix,show (2^p.r z + 11) = (2^p.r z + 10)+1 from rfl,add_mul _ 1,one_mul]
    omega
  apply le_trans _ (Nat.mul_le_mul_right _ r)
  rw [side,side,mul_assoc,← pow_add,← mul_add,
    show p.b z - o + (v+o) = v+p.b z by omega]

lemma digits {z o} (offset : o ≤ p.b z) :
    log (p.radix z o) ≤ (p.r z + p.m * ((p.b z:ℝ)-o)) * log 2 + 11 * p.δ z := by
  have q := p.Q_pos z
  have d : log (p.Q z + 11) - log (p.Q z) ≤ 11 * p.δ z := by
    rw [← log_div (by positivity) q.ne']
    apply (log_le_sub_one_of_pos (by positivity)).trans_eq
    rw [add_div,div_self q.ne',δ]
    ring
  rw [Q,log_pow] at d
  unfold radix
  push_cast
  rw [log_mul (by positivity) (by positivity),log_pow,Nat.cast_mul,Nat.cast_sub offset]
  linarith only [d]

def pair (v : ℕ) (s y : ℝ) :=
  p.S.pair (p.w.req 1 (2^v) y) p.w.a s

variable {p} {z v o n : ℕ} {s t : ℝ}

lemma Step.compare (h : p.Step z v o n s t)
    {x y} (room : Room (p.w.I x) (p.w.I y) p.w.L (p.δ z)) :
    p.w.B p.S p.m (p.side (v+o)) t x - p.w.B p.S p.m (p.side (v+o)) s x ≤
      p.m * (p.pair v t y - p.pair v s y) + p.wage/z := by
  obtain ⟨low, gap, len⟩ := p.w.diff p.S room (p.δ_pos z).le
  obtain ⟨l,r⟩ := p.w.spool room (show 0 < 1 by decide) p.pos le_rfl
    (p.N_pos z) (p.room z) (r := p.m) (by simp) (by simp)
  have fp := (p.w.floor_pos p.S x).le
  let g : Spin p.C p.R := {
    e := p.w.e
    m := p.m
    v := v
    b := p.b z
    I := p.w.band 1 y
    J := p.w.band p.m x
    N := p.N z
    prime := Or.inl rfl
    power := p.power
    base := p.base z
    cost := (p.fine h.scale).trans (p.precision z)
    ternary := by simp
    width := by simpa using p.width z
    left := l
    right := r
    a := p.w.a
    pos := p.w.pos
    mild := ⟨_,p.w.mild x,rfl⟩
    r := p.r z
    rp := p.rp h.scale
    fine := p.fine h.scale
    precision := p.precision z
    P := p.w.floor p.S x + s
    P' := p.w.floor p.S x + t
    prices := ⟨add_nonneg fp h.nonneg, add_le_add le_rfl h.le⟩
    n := n
    limit := h.limit
    earn := fun hn => ⟨(h.earn hn).1, (h.earn hn).2.trans (le_add_of_nonneg_left fp)⟩ }
  have slot : g.slot.Regular :=
    p.w.regular (m := 1) (n := 2^v) (by decide) (by positivity) Nat.prime_two
      (pow_dvd_pow _ h.wide) y
  have tg (N) : g.target.resize N = p.w.req p.m N x := by
    rw [Spool.target,mul_one]
    rfl
  have ft : p.S.floor g.target g.a = p.w.floor p.S x := by
    change p.S.floor (g.target.resize 0) p.w.a = _
    rw [tg,p.w.floor_req p.S p.pos]
  have fs : p.S.floor g.slot g.a = p.w.floor p.S y :=
    p.w.floor_req p.S (by decide : 0 < 1) (2^v) y
  have narrow : p.side (v+o) ≤ g.side := by
    change p.side (v+o) ≤ p.side (v+p.b z)
    unfold side
    gcongr
    exact h.offset
  have reg : (g.target.resize (p.side (v+o))).Regular := by
    rw [tg]
    exact p.w.regular p.pos (p.side_pos _) Nat.prime_two
      (p.dvd (Nat.add_pos_left h.wide _)) _
  have full : g.enlarged.Regular := by
    rw [Spin.enlarged,tg]
    exact p.w.regular p.pos (mul_pos (by positivity) g.side_pos) Nat.prime_two
      (dvd_mul_of_dvd_right (p.dvd (Nat.add_pos_left h.wide (p.b z))) _) _
  have trade := p.rig.trade g slot narrow (p.radix_two z o) (p.spare h.offset v)
    reg full h.nonneg h.gap (by rw [ft]) (by rw [ft])
    (by rw [ft,fs]; exact low)
    (by rw [ft,fs]; exact gap.trans (add_le_add le_rfl h.scale_gap))
  rw [tg] at trade
  apply trade.trans
  apply add_le_add le_rfl
  rw [Spin.loss,g.qval]
  refine h.error (p.w.floor_le p.S x) ?_ (p.digits h.offset)
  change (p.w.req _ _ _).U _ - p.m * (p.w.req 1 (2^v) y).U _ - p.S.d * n * _ ≤ _
  rw [p.w.ideal p.S p.pos,p.w.ideal p.S (by decide : 0 < 1),side]
  push_cast
  rw [log_pow,log_pow]
  push_cast
  linear_combination (p.m:ℝ) * len

end Schedule

open Filter Real MeasureTheory intervalIntegral Topology

namespace Wave
variable (w : Wave) (S : Surface)

/-- Total bill of a wave segment. -/
def total (l : ℝ) (m n : ℕ) (s : ℝ) :=
  ∫ x in (0:ℝ)..l, w.B S m n s x

variable {m n : ℕ} {s l : ℝ} (hl : l ∈ Set.Icc 0 3) (hs : 0 ≤ s) (hm : 0 < m)
include hs

lemma persistent (m) (hn : 0 < n) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ x, w.B S m n s x ≤ w.B S m N s x + ε := by
  have err : Tendsto (fun N : ℕ => s * (S.d * (2*n/N))) atTop (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x := (2*n:ℝ))).div_atTop
      tendsto_natCast_atTop_atTop).const_mul S.d).const_mul s
  filter_upwards [eventually_gt_atTop 0,err.eventually (gt_mem_nhds he)] with N hp e x
  have h := S.bill_narrow (r := w.req m N x) w.pos.le hs hp hn
  rw [w.share,one_mul] at h
  exact h.trans (add_le_add le_rfl e.le)

include hl hm

lemma integral' (hn : 0 < n) : IntervalIntegrable (w.B S m n s) volume 0 l :=
  (w.integral S hs hm hn).mono_set (by
    rw [Set.uIcc_of_le hl.1, Set.uIcc_of_le (by norm_num)]
    exact Set.Icc_subset_Icc le_rfl hl.2)

lemma total_upper (hn : 0 < n) {x : ℝ} (h : ∀ y, w.B S m n s y ≤ x) :
    w.total S l m n s ≤ l * x := by
  apply (integral_mono hl.1 (w.integral' S hl hs hm hn) intervalIntegrable_const h).trans
  simp

lemma total_mono (hn : 0 < n) {t} (ht : s ≤ t) :
    w.total S l m n s ≤ w.total S l m n t :=
  integral_mono hl.1 (w.integral' S hl hs hm hn) (w.integral' S hl (hs.trans ht) hm hn)
    (fun _ => S.bill_mono w.pos.le hs ht hn)

lemma total_persistent (hn : 0 < n) {x} (hx : x < w.total S l m n s) :
    ∀ᶠ N in atTop, x < w.total S l m N s := by
  let ε := (w.total S l m n s - x)/4
  have he : 0 < ε := by unfold ε; linarith
  filter_upwards [eventually_gt_atTop 0,w.persistent S hs m hn he] with N hp e
  have hi := w.integral' S hl hs hm hp
  have i := integral_mono hl.1 (w.integral' S hl hs hm hn) (hi.add intervalIntegrable_const) e
  rw [integral_add hi intervalIntegrable_const,intervalIntegral.integral_const,sub_zero,smul_eq_mul] at i
  change w.total S l m n s ≤ w.total S l m N s + l * ε at i
  unfold ε at *
  linarith only [i, mul_le_mul_of_nonneg_right hl.2 he.le, he]

lemma total_close {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {g : ℕ → ℝ} {u} (hg : Tendsto g atTop (𝓝 u))
    (le : ∀ᶠ v in atTop, w.total S l m (N v) s ≤ g v)
    (n) (hn : 0 < n) : w.total S l m n s ≤ u := by
  by_contra! k
  obtain ⟨x,hx,xk⟩ := exists_between k
  obtain ⟨v,low,p,q⟩ := ((hN.eventually (w.total_persistent S hl hs hm hn xk)).and
    (le.and (hg.eventually (gt_mem_nhds hx)))).exists
  exact q.not_ge (low.le.trans p)

def ceiling (l : ℝ) (m : ℕ) (s : ℝ) :=
  ⨆ n : {n : ℕ // 0 < n}, w.total S l m n s

lemma total_tendsto {u} (h : ∀ n, 0 < n → w.total S l m n s ≤ u) :
    Tendsto (fun n => w.total S l m n s) atTop (𝓝 (w.ceiling S l m s)) := by
  have : Nonempty {n : ℕ // 0 < n} := ⟨⟨1,by decide⟩⟩
  rw [tendsto_order]
  constructor
  · intro x hx
    obtain ⟨n,hn⟩ := exists_lt_of_lt_ciSup hx
    exact w.total_persistent S hl hs hm n.prop hn
  · intro x hx
    filter_upwards [eventually_gt_atTop 0] with n hp
    exact lt_of_le_of_lt (le_ciSup (by use u; rintro _ ⟨k,rfl⟩; exact h k k.prop)
      (show {n : ℕ // 0 < n} from ⟨n,hp⟩)) hx

end Wave

namespace Schedule
variable (p : Schedule)

/-- Target total. -/
def F (n : ℕ) (s : ℝ) := p.w.total p.S 2 p.m n s

/-- Slot pair total. -/
def G (v : ℕ) (s : ℝ) := ∫ x in (0:ℝ)..3, p.pair v s x

lemma two : (2:ℝ) ∈ Set.Icc 0 3 := by constructor <;> norm_num

lemma pair_integral (v) {s} (hs : 0 ≤ s) :
    IntervalIntegrable (p.pair v s) volume 0 3 := by
  have i {r} (h : 0 ≤ r) := p.w.integral p.S (m := 1) (n := 2^v) h (by decide) (by positivity)
  exact (i hs).add (i (by positivity : 0 ≤ s/2))

variable {p} {z v o n : ℕ} {s t : ℝ}

/-- Integrated step comparison. -/
lemma Step.transfer (h : p.Step z v o n s t) :
    p.F (p.side (v+o)) t - p.F (p.side (v+o)) s ≤
      p.m * (p.G v t - p.G v s) + 2 * (p.wage/z) := by
  have i {r} (hr : 0 ≤ r) := p.w.integral' p.S two hr p.pos (p.side_pos (v+o))
  have st := h.nonneg.trans h.le
  unfold F Wave.total G
  rw [← integral_sub (i st) (i h.nonneg),
    ← integral_sub (p.pair_integral v st) (p.pair_integral v h.nonneg)]
  have δ := (p.δ_pos z).le
  have top : 2 + p.δ z ≤ 3 := by linarith [p.δ_one z]
  refine integral_shift_le two.1 ((i st).sub (i h.nonneg))
    ((p.pair_integral v st).sub (p.pair_integral v h.nonneg)) ?_ δ top
    (Nat.cast_nonneg p.m) ?_
  · intro x
    exact sub_nonneg.mpr (p.S.pair_mono p.w.pos.le h.nonneg h.le
      (by exact pow_pos (by decide : 0 < 2) v))
  · intro x hx upper
    exact h.compare (p.w.next hx δ (by linarith))

variable (p)

lemma unit (hs : 0 ≤ s) (hn : 0 < n) (x) :
    p.w.B p.S 1 n s x ≤ 14 * p.R := by
  have one : 0 < 1 := by decide
  obtain ⟨q,hq,d,a⟩ := p.rig.unit p.w.e _ (p.w.two one x) n hn
  apply (p.S.bill_le p.w.pos.le hs hq).trans
  rw [Surface.cost,posPart_eq_zero.mpr d,mul_zero,add_zero]
  rw [p.w.band_a one,Nat.cast_one,one_mul,mul_right_comm] at a
  have low := mul_le_mul_of_nonneg_left (p.w.mild x).lower
    (mul_nonneg p.w.pos.le (p.S.X_nonneg hq))
  linarith only [a,low,p.rig.grain]

lemma G_nonneg (hs : 0 ≤ s) (v) : 0 ≤ p.G v s :=
  integral_nonneg (by norm_num) fun x _ => add_nonneg
    (p.w.nonneg p.S hs 1 (by positivity : 0 < 2^v) x)
    (p.w.nonneg p.S (by positivity : 0 ≤ s/2) 1 (by positivity) x)

lemma three : (3:ℝ) ∈ Set.Icc 0 3 := by constructor <;> norm_num

lemma slot_le (hs : 0 ≤ s) (n) (hn : 0 < n) :
    p.w.total p.S 3 1 n s ≤ 3 * (14 * p.R) :=
  p.w.total_upper p.S three hs (by decide) hn (p.unit hs hn)

def cap (s) := p.w.ceiling p.S 3 1 s + p.w.ceiling p.S 3 1 (s/2)

lemma cap_le (hs : 0 ≤ s) : p.cap s ≤ 84 * p.R := by
  have : Nonempty {n : ℕ // 0 < n} := ⟨⟨1,by decide⟩⟩
  have k {r} (h : 0 ≤ r) : p.w.ceiling p.S 3 1 r ≤ 3*(14*p.R) :=
    ciSup_le fun n => p.slot_le h _ n.prop
  unfold cap
  linarith only [k hs,k (by positivity : 0 ≤ s/2)]

lemma G_tendsto (hs : 0 ≤ s) : Tendsto (fun v => p.G v s) atTop (𝓝 (p.cap s)) := by
  have k {r} (h : 0 ≤ r) := p.w.total_tendsto p.S three h (by decide : 0 < 1) (p.slot_le h)
  have half : 0 ≤ s/2 := by positivity
  refine (((k hs).add (k half)).comp (tendsto_pow_atTop_atTop_of_one_lt
    (by decide : 1 < (2:ℕ)))).congr' (.of_forall fun v => ?_)
  have i {r} (h : 0 ≤ r) := p.w.integral p.S h (by decide : 0 < 1) (by positivity : 0 < 2^v)
  exact (integral_add (i hs) (i half)).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Schedule
