module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.LoomChoir
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.DetLayout
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorJSysTabCount
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.MacroDrum
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Campaign
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.Reserve.Adjustment

/-!
# Spectra of reserve trains

We now verify the gaps on the plane oscillator spectrum. This
includes stability: we only require that the momentum choices of
the grid construction be followed very closely in the local frame.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.Reserve

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped DPrice

section
open ZoomCalc Plane Det
open Finset

variable [Zoom]

def polar (q : K) : K := |q| / q

theorem polar_pos {q : K} (h : 0 < q) : polar q = 1 := by
  rw [polar, abs_of_pos h, div_self h.ne']

theorem polar_neg {q : K} (h : q < 0) : polar q = -1 := by
  rw [polar, abs_of_neg h, neg_div, div_self h.ne]

theorem polar_discrete {q : K} (h : q ≠ 0) : polar q = 1 ∨ polar q = -1 :=
  (lt_or_gt_of_ne (Ne.symm h)).imp polar_pos polar_neg

/-- Twice the oscillator contribution up to the angle. -/
def tax (r : Reed) := polar r.q * (2 * r.level + 1)

/-- Zeroth-order terms in the discrepancy. -/
def duty (p : Plane) (r : Reed) :=
  r.spin * p.Ω + tax r * (p.Φ / 2)

theorem key_eq (p : Plane) (r : Reed) :
    p.baseKey r = -(p.c * (Coord.cone r.1) + duty p r) := by
  unfold baseKey duty tax polar Coord.cone Coord.q Coord.b Reed.q Reed.B
  ring

theorem keys_eq {A : Type} (p : Plane) (a : A → Reed) (I : Finset A) :
    ∑ i ∈ I, p.baseKey (a i) =
      -(p.c * ∑ i ∈ I, Coord.cone (a i).1 + ∑ i ∈ I, duty p (a i)) := by
  simp only [key_eq, sum_neg_distrib, sum_add_distrib, mul_sum]

def labels {A : Type} (p : Plane) (a : A → Reed) (I : Finset A) :=
  ∑ i ∈ I, (p.baseNote (a i)).lab

theorem discrepancy {A : Type} (p : Plane) (a : A → Reed) (I : Finset A)
    (n : Note) (e : n.1 = (labels p a I).1) :
    p.Λ n = n.key - (labels p a I).2 -
      p.c * variance (fun i => (a i).1) I +
      (duty p n.flat - ∑ i ∈ I, duty p (a i)) := by
  have E : n.flat.1 = ∑ i ∈ I, (a i).1 := e.trans (Prod.fst_sum ..)
  have K : (labels p a I).2 = ∑ i ∈ I, p.baseKey (a i) := Prod.snd_sum ..
  rw [Λ, key_eq, E, K, keys_eq, variance]; ring

theorem satellite_duty {r : Reed} (hq : 0 < r.q) (hs : r.spin = -1) (hl : r.level = 0)
    (p : Plane) : duty p r = p.κ := by
  rw [duty, tax, hs, hl, polar_pos hq, κ]
  ring

theorem duty_match {r v : Reed} (hp : polar r.q = polar v.q) (spin : r.spin = v.spin)
    (level : r.level = v.level) (p : Plane) :
    duty p r = duty p v := by
  rw [duty, duty, tax, tax, hp, spin, level]

theorem polar_int (q : K) : IntK (polar q) ∧ Price 0 (polar q) := by
  by_cases e : q = 0
  · simp only [polar, e, div_zero]
    exact ⟨.zero, .zero⟩
  rcases polar_discrete e with p|p <;> rw [p]
  · exact ⟨.one, .one⟩
  · exact ⟨.neg .one, .neg .one⟩

theorem two_int : IntK 2 := by rw [← one_add_one_eq_two]; exact .add .one .one

theorem sum_int {A : Type} {f : A → K} {I : Finset A} (h : ∀ i ∈ I, IntK (f i)) :
    IntK (∑ i ∈ I, f i) := sum_induction _ IntK (fun _ _ => IntK.add) .zero h

private theorem shout {N : ℕ} (I : Finset (Quire N)) {x : K} (hx : x = 1 ∨ x= -1)
    (a : Score N) (v : ∀ i, (a i).Valid) :
    ∃ f, (turn I f : K) = x - ∑ i ∈ I, (a i).spin := by
  let p (x : K) := decide (x = 1)
  have good (x : K) (h : x = 1 ∨ x= -1) : (parity (p x) : K) = x := by
    rcases h with rfl|rfl <;> norm_num [p, parity]
  refine ⟨fun o => o.elim (p x) (fun i => p (a i).spin), ?_⟩
  simp only [turn, Option.elim_some, Option.elim_none, Int.cast_sub, Int.cast_sum, good x hx,
    good _ (v _).spin]

variable [Request] [Design] [Forecast] {N : ℕ} {s : Stage}

private theorem tax_int {r : Reed} (i : IntK r.level) (p : Price (-s.bandR) r.level) :
    IntK (tax r) ∧ Price (-s.bandR) (tax r) := by
  obtain ⟨u, b⟩ := polar_int r.q
  refine ⟨u.mul ((two_int.mul i).add .one), ?_⟩
  rw [tax]
  dprice s.weight_pos [b, p]

/-- Read the grid sieve conclusion as an oscillator gap. -/
theorem oscillator (hs : s.Valid) (a : Score N) (v : ∀ i, (a i).Valid)
    (level : ∀ i, Price (-s.bandR) (a i).level) (I : Finset (Quire N))
    (o : ∀ f, OpenGap s (knock s (variance (fun i => (a i).1) I) (turn I f))) :
    s.Gap (labels s.toPlane a I) (s.ny (s.v 230.451)) := by
  intro i hi pl
  let l := labels s.toPlane a I
  let n := l.note i
  let T := tax n.flat - ∑ j ∈ I, tax (a j)
  obtain ⟨f, t⟩ := shout I (show n.flat.spin = 1 ∨ n.flat.spin = -1 from hi.spin) a v
  let z := -(2 * s.Q * (n.key - l.2) + s.P * T)
  have eq : 2 * s.Q * s.Λ n =
      knock s (variance (fun j => (a j).1) I) (turn I f) - z + s.Q * s.detune * T := by
    rw [discrepancy _ a I n rfl, knock, t, ← q_detune hs]
    simp only [duty, sum_add_distrib, ← sum_mul]
    unfold z l T
    ring
  obtain ⟨k, p⟩ := tax_int (r := n.flat) hi.int pl
  have costs (j) := tax_int (v j).int (level j)
  have iz : IntK z :=
    (((two_int.mul hs.int_Q).mul hi.twist).add (hs.int_P.mul
      (k.sub (sum_int (fun j _ => (costs j).1))))).neg
  have cost : Price (-s.bandR) T := p.sub (.sum (fun j _ => (costs j).2))
  have low : Low (s.ny 4) (2 * s.Q * s.Λ n) := by
    rw [eq]
    apply (o f z iz).add
    dprice s.weight_pos [hs.Q_price, hs.detune_price, cost]
  change Low _ (s.Λ n)
  have nz : 2 * s.Q ≠ 0 := mul_ne_zero two_ne_zero hs.Q_pos.ne'
  rw [← mul_div_cancel_left₀ (s.Λ n) nz]
  dprice s.weight_pos [low, Q_exact hs]

/-! ## Charges on the principal scale -/

theorem n_plus (s : Stage) : Plus (-s.bandN) s.n := by
  have h : Plus (s.fy (-s.β)) s.n := .mon _
  rwa [show -s.bandN = s.fy (-s.β) by eprice [s.weight_pos]]

section
variable {x y : K} {r : ℝ}

omit [Request] [Design] [Forecast] in
theorem shadow_near (h : Shadows x r) (d : High 0 (y - x)) : Shadows y r := by
  simpa using d.shadows.add h

omit [Request] [Design] [Forecast] in
theorem app_near (h : Appreciable x) (d : High 0 (y - x)) : Appreciable y := by
  obtain ⟨r, hr, n⟩ := h
  exact ⟨r, shadow_near hr d, n⟩

theorem scale_diff (d : Price 0 (y - x)) (s : Stage) : High 0 (y / s.n - x / s.n) := by
  rw [← sub_div]
  dprice s.weight_pos [d, (n_plus s).toExactPrice]

theorem scale_price (h : Limited (x / s.n)) : Price (-s.bandN) x := by
  simpa [div_mul_cancel₀ _ (n_plus s).ne] using h.price.mul (n_plus s).price

theorem scale_exact (h : Appreciable (x / s.n)) : ExactPrice (-s.bandN) x := by
  simpa [div_mul_cancel₀ _ (n_plus s).ne] using h.exactPrice.mul (n_plus s).toExactPrice

theorem ratio_limited (h : Limited (x / s.n)) (k : Appreciable (y / s.n)) :
    Limited (x / y) := by
  simpa only [← div_eq_mul_inv, div_div_div_cancel_right₀ (n_plus s).ne] using h.mul k.inv.limited

end

/-! ## Near a split -/

abbrev tolerance (s : Stage) := s.ny (s.v 230.456)

omit [Request] [Design] [Forecast] in
theorem site_sum {A : Type} (x : A → Coord) (I : Finset A) (d : K) :
    Coord.site (∑ i ∈ I, x i) d = ∑ i ∈ I, (x i).site d := by
  ext <;> simp [Coord.site, Coord.b, Coord.q, Prod.fst_sum, Prod.snd_sum, mul_sum, sum_sub_distrib]

abbrev acoustics (a : Score N) (i : Quire N) : Coord := (a i).1
abbrev here (a : Score N) (d : K) (i : Quire N) := (acoustics a i).site d
abbrev total (a : Score N) (I : Finset (Quire N)) : Coord := ∑ i ∈ I, acoustics a i

variable {j : Jig N}

structure Performance (t : ℝ) (c : Split s j) (a : Score N) (d : K) : Prop where
  ok : c.OK t
  safe : c.Safe
  scale (k) : Appreciable ((c.X k).q / s.n)
  close (i) : Price (tolerance s) (here a d i - c.legs i)
  valid (i) : (a i).Valid
  satellite (i) : (a (.inr i)).spin = -1 ∧ (a (.inr i)).level = 0
  level (i) : Limited ((a i).level / s.n)

namespace Performance

variable {t : ℝ} {c : Split s j} {a : Score N} {d : K} (h : Performance t c a d)
include h

omit h in
private theorem slack (s : Stage) : s.bandN < tolerance s := by eprice [s.weight_pos]

omit h in
private theorem tiny (s : Stage) : 0 < tolerance s := by eprice [s.weight_pos]

theorem close_sum (I) :
    Price (tolerance s) ((total a I).site d - c.total I) := by
  rw [total, site_sum, Split.total, ← sum_sub_distrib]
  exact Price.sum (fun i _ => h.close i)

theorem ne (i) : (acoustics a i).q ≠ 0 :=
  ((h.ok.leg_bound i).near (slack s) (h.close i)).ne

theorem variance_eq {I} (hi : Minority I) :
    variance (acoustics a) I = variance (here a d) I := by
  have n : (total a I).q ≠ 0 :=
    ((h.ok.total_bound hi).near (slack s) (h.close_sum I)).ne
  rw [variance_center _ _ d, variance]
  unfold here
  rw [← site_sum, Coord.site_cone n]
  simp only [Coord.site_cone (h.ne _)]

theorem gap (hs : s.Valid) {I} (hi : Minority I) (np : ¬ j.train.IsPrefix I) :
    s.Gap (labels s.toPlane a I) (s.ny (s.v 230.451)) := by
  refine oscillator hs a h.valid (fun i => (scale_price (h.level i)).mono
    (by eprice [s.weight_pos])) I (fun f => ?_)
  rw [h.variance_eq hi]
  exact h.ok.knock_move hs (fun i => (h.close i).mono (by eprice [s.weight_pos]))
    hi _ (h.safe.gap hs h.ok hi np f)

theorem sat_close (i) : High 0 ((a (.inr i)).q - (c.sat i).q) :=
  (h.close (.inr i)).snd.high (tiny s)

theorem sat_pos (i) : 0 < (a (.inr i)).q :=
  ((h.ok.sat_plus i).near (h.sat_close i)).pos

theorem sat_app (i) : Appreciable (a (.inr i)).q :=
  app_near (h.ok.sat_app i) (h.sat_close i)

variable {k : Principal}

theorem owner_pos (hk : Owned k) : 0 < (a (.inl k)).q := by
  refine h.ok.positive_near (x := here a d (.inl k)) hk ?_
  simpa using! ((h.close (.inl k)).mono (tiny s).le).add (h.ok.leaf k)

theorem chain_close (k T) :
    Price 0 ((total a (singletonAt k T)).site d - c.X k) := by
  have p := (h.close_sum (singletonAt k T)).mono (tiny s).le
  rw [Split.total_one] at p
  simpa using p.add (h.ok.load k T)

theorem chain_pos (hk : Owned k) (m) :
    0 < (total a (j.train.chain k m)).q := by
  rw [chain_eq]
  exact (h.ok.positive_near hk (h.chain_close k (row j k m)) : 0 < (Coord.site _ d).q)

theorem chain_scale (k m) :
    Appreciable ((total a (j.train.chain k m)).q / s.n) := by
  rw [chain_eq]
  exact app_near (h.scale k) (scale_diff (h.chain_close k (row j k m)).snd s)

omit h [Zoom] [Request] [Design] [Forecast] in
private theorem minority {T : Finset (Fin N)} (ht : T.Nonempty) :
    Minority (singletonAt k T) := by
  rw [Minority, singletonAt, card_disjSum, card_singleton]
  have := card_pos.mpr ht
  refine ⟨by omega, ?_⟩
  simp [Quire.count, Finset.filter_eq']

private theorem variance_tiny {I} (hi : Minority I) :
    High (prefixGap s) (variance (acoustics a) I - c.V I) := by
  rw [h.variance_eq hi]
  exact (h.ok.variance_move (slack s) h.close hi).high (by eprice [s.weight_pos])

theorem variance_row (k) (v : Fin (N + 1)) :
    High (prefixGap s)
      (variance (acoustics a) (j.train.chain k v.val) - (row j k v.val).card * χ s) := by
  rw [chain_eq]
  rcases (row j k v.val).eq_empty_or_nonempty with e|p
  · rw [e, variance, sum_singletonAt, sum_singletonAt]
    simp
  rw [← h.ok.V_row k v]
  exact h.variance_tiny (minority p)

/-- Error in the cumulative attachment discrepancy. -/
private theorem error (k) (v : Fin (N + 1)) :
    let m : K := (row j k v.val).card
    High (prefixGap s)
      (m * s.κ + s.c * variance (acoustics a) (j.train.chain k v.val)
        - m * mon (prefixGap s)) := by
  dsimp only
  rw [← χ_eq h.ok.bounds, mul_add, add_sub_add_left_eq_sub, mul_left_comm _ s.c, ← mul_sub]
  simpa using h.ok.bounds.c.price.mul_high (h.variance_row k v)

private theorem merge (hk : Owned k) (m) :
    s.Λ (Train.merge (s.baseNote ∘ a) k (j.train.chain k m)) =
      -((row j k m).card * s.κ + s.c * variance (acoustics a) (j.train.chain k m)) := by
  let I := j.train.chain k m
  let n := Train.merge (s.baseNote ∘ a) k I
  have sum : ∑ i ∈ I, duty s.toPlane (a i) =
      duty s.toPlane (a (.inl k)) + (row j k m).card * s.κ := by
    rw [show I = _ from chain_eq j k m, sum_singletonAt]
    simp [satellite_duty (h.sat_pos _) (h.satellite _).1 (h.satellite _).2]
  have coord : n.flat.1 = total a I := Prod.fst_sum (f := fun i => (s.baseNote (a i)).lab) (s := I)
  have pos : 0 < n.flat.q := by rw [Reed.q, coord]; exact h.chain_pos hk m
  have duty_eq : duty s.toPlane n.flat = duty s.toPlane (a (.inl k)) :=
    duty_match ((polar_pos pos).trans (polar_pos (h.owner_pos hk)).symm) rfl rfl _
  change s.Λ n = _
  rw [discrepancy _ a I n rfl, show n.key = (labels s.toPlane a I).2 by rfl,
    sub_self, sum, duty_eq]
  unfold acoustics I
  ring

theorem child (i : Fin N) :
    ExactPrice (prefixGap s) (s.Λ (j.train.child (s.baseNote ∘ a) i)) := by
  rw [Train.child, Train.through, h.merge (Split.owner j i)]
  refine (transfer ?_ (h.error _ i.succ)).neg
  have m := card_pos.mpr
    (show (row j (j.train i) i.succ.val).Nonempty from ⟨i, by simp⟩)
  exact ((Plus.mon _).left (Plus.of_shadow (.natCast _) (Nat.cast_pos.mpr m))).toExactPrice

variable (i : Fin N)

omit h [Request] [Design] [Forecast] in
private theorem diff (j : Jig N) (a : Score N) (i) :
    total a (j.train.through i) - total a (j.train.before i) = acoustics a (.inr i) := by
  rw [j.train.through_eq, total, sum_insert (j.train.notMem_before _), total, add_sub_cancel_right]

omit h [Request] [Design] [Forecast] in
private theorem delta (j : Jig N) (a : Score N) (i) :
    (j.train.bond a i).δ = (a (.inr i)).q :=
  congrArg Prod.snd (diff j a i)

omit h [Request] [Design] [Forecast] in
private theorem offset (j : Jig N) (a : Score N) (i) :
    (total a (j.train.before i)).offset (total a (j.train.through i)) =
      variance (acoustics a) (j.train.through i) - variance (acoustics a) (j.train.before i) := by
  rw [Coord.offset, diff, variance, variance, j.train.through_eq,
    sum_insert (j.train.notMem_before _)]
  unfold total; ring

private theorem prev_pos : 0 < (total a (j.train.before i)).q :=
  h.chain_pos (Split.owner j i) _

private theorem next_pos : 0 < (total a (j.train.through i)).q :=
  h.chain_pos (Split.owner j i) _

private theorem step_pos : 0 < (j.train.bond a i).δ := by
  rw [delta]; exact h.sat_pos _

theorem bond_gap :
    ExactPrice (prefixGap s) ((j.train.bond a i).Gap s) := by
  have e : (j.train.bond a i).Gap s =
      s.κ + s.c * (total a (j.train.before i)).offset (total a (j.train.through i)) := by
    rw [Coord.offset_eq (h.prev_pos i).ne' (h.next_pos i).ne' (h.step_pos i).ne']
    rw [Bond.Gap, mul_assoc, mul_div_assoc, mul_assoc]; rfl
  rw [e, offset]
  refine transfer (.mon _) ?_
  have b := h.error (j.train i) i.castSucc
  have z := h.error (j.train i) i.succ
  simp only [Fin.val_succ, Fin.val_castSucc, row_next, card_insert_of_notMem
    (show i ∉ row j (j.train i) i.val by simp), Nat.cast_add, Nat.cast_one] at b z
  convert z.sub b using 1
  unfold Train.through Train.before; ring

theorem bond {u : ℝ} (pos : 0 < u) :
    (j.train.bond a i).Valid s u (prefixGap s) := by
  let z := j.train.bond a i
  have p : Appreciable (z.1.q / s.n) := h.chain_scale _ _
  have q : Appreciable (z.2.q / s.n) := h.chain_scale _ _
  have r : Appreciable z.δ := (delta ..).symm ▸ h.sat_app i
  have l : Limited (z.2.level / z.2.q) :=
    ratio_limited (h.level (.inl (j.train i))) q
  have v := h.valid (.inl (j.train i))
  refine ⟨⟨v.spin, v.int, v.nonneg⟩, ⟨v.spin, v.int, v.nonneg⟩, h.prev_pos i,
    sub_pos.mp (h.step_pos i), ?_, p.limited, r.inv.limited, rfl, le_rfl, l,
    Or.inl ⟨rfl, ?_⟩, h.bond_gap i⟩
  · have tiny : High 0 (z.δ / z.1.q) := by dprice s.weight_pos [r.price, scale_exact p]
    exact tiny.shadows.lt (.real u) pos
  · rw [mul_div_right_comm]
    exact l.mul r.limited

/-- The reserve pole layout, even after a small momentum change. -/
theorem train (hs : s.Valid) {u : ℝ} (pos : 0 < u) :
    j.train.Valid s u a where
  satellite := h.satellite
  bond i := h.bond i pos
  child := h.child
  gap _ p q := h.gap hs ⟨p, q⟩

end Performance

end

/-!
# Building reserve interactions

Here we install five chief frequencies and split them. The order:

1. Start with a Latin square of shapes. The chief momenta are
   common throughout the square.
2. Adjust momenta and split; still common. The adjustment takes
   care of the plane discrepancy, assuming zero oscillator levels,
   as well as ensuring train gaps.
3. With appropriate levels, multiples of the stage denominator
   and shared across rows/columns, these give the pre-chirp scores.
4. After chirping (with levels still multiples of that denominator),
   one more momentum tweak, very small, takes care of the remaining
   discrepancy. This tweak can depend on all levels in the line.
   So we do it without changing the train attachments.

The interaction here is still alone (no mates) and in local
coordinates.
-/

section
open scoped ZoomCalc.ZMove
open ZoomCalc Plane Det

open Finset

def highSign (i : Principal) : ℤˣ := if i = 1 ∨ i = 4 then -1 else 1

def orientation {N : ℕ} : Quire N → ℤˣ := Sum.elim highSign (fun _ => 1)

def sign {F : Type} [Ring F] (e : ℤˣ) : F := (e : ℤ)

@[simp] theorem sign_one {F : Type} [Ring F] : sign 1 = (1 : F) := by simp [sign]
@[simp] theorem sign_neg {F : Type} [Ring F] (e) : sign (-e) = -(sign e : F) := by simp [sign]

variable [Zoom]

theorem sign_shadow (e) : Shadows (sign e : K) (sign e : ℝ) := .intCast _

theorem sign_price (e) : Price 0 (sign e : K) := .intCast _

theorem sign_polar {e : ℤˣ} {q : K} (h : 0 < sign e * q) : polar q = sign e := by
  rcases Int.units_eq_one_or e with rfl|rfl
  · rw [sign_one, one_mul] at h
    rw [sign_one, polar_pos h]
  · simp only [sign_neg, sign_one, neg_one_mul, neg_pos] at *
    exact polar_neg h

omit [Zoom] in
theorem high_owner {i} (h : Owned i) : highSign i = 1 := by
  rcases h with rfl|rfl <;> rfl

variable [Request] [Design] [Forecast] {s : Stage}

def gauge (s : Stage) := 10 * (s.storeCap + 1)

section
variable [Stencil]

/-- Desired shadow. -/
structure Elite (s : Stage) (w : Shape ℝ 0) : Prop extends Arranged s.model w where
  template : Template s.model w
  ahead : Ahead w
  distinct : Macro.Distinct (gauge s) w

def Prime (s : Stage) (v : Shape K 0) : Prop :=
  ∃ w, Elite s w ∧ Shadows v w

theorem Prime.near {v v'} (h : Prime s v) (d : High 0 (v' - v)) : Prime s v' := by
  obtain ⟨w, g, k⟩ := h
  exact ⟨w, g, shadows_carry k d⟩

namespace Elite

variable {w : Shape ℝ 0} (h : Elite s w)
include h

theorem signed (i) : 0 < sign (highSign i) * (w (.inl i)).q := by
  rcases h.ahead with ⟨a, b, c, d, e, _⟩
  fin_cases i <;> simp [highSign] <;> assumption

theorem pair {i k : Principal} (n : i ≠ k) : (w (.inl i)).q + (w (.inl k)).q ≠ 0 := by
  have c : Quire.count ({.inl i, .inl k} : Finset (Quire 0)) ≤ 2 := by
    rw [Quire.count, show filter _ univ = {i, k} by ext; simp]
    simp [n]
  simpa [n] using h.charge_ne _ (by simp) c

end Elite

namespace Prime

variable {v : Shape K 0} (h : Prime s v)
include h

theorem signed (i) : 0 < sign (highSign i) * (v (.inl i)).q := by
  obtain ⟨w, g, k⟩ := h
  exact ((sign_shadow _).mul (k.apply _).fst.fst).pos (g.signed i)

theorem charge (i) : Appreciable (v i).q := by
  obtain ⟨w, g, k⟩ := h
  exact ⟨_, (k.apply i).fst.fst, g.charge i⟩

theorem pair {i k : Principal} (n : i ≠ k) :
    Appreciable ((v (.inl i)).q + (v (.inl k)).q) := by
  obtain ⟨w, g, z⟩ := h
  exact ⟨_, (z.apply _).fst.fst.add (z.apply _).fst.fst, g.pair n⟩

theorem owner {i} (n : Owned i) : 0 < (v (.inl i)).q := by
  simpa [high_owner n] using h.signed i

theorem pitch (i) : Limited (v i).y := by
  obtain ⟨w, g, k⟩ := h
  exact (k.apply i).fst.snd.fst.limited

theorem sep {i k : Principal} (n : i ≠ k) :
    Appreciable ((v (.inl i)).y - (v (.inl k)).y) := by
  obtain ⟨w, g, z⟩ := h
  exact ⟨_, (z.apply _).fst.snd.fst.sub (z.apply _).fst.snd.fst,
    sub_ne_zero.mpr (fun e => n (Sum.inl.inj (g.pitch e)))⟩

end Prime

theorem Prime.tall {a : Score 0} (h : Prime s (a.shape s)) (i) : Tall s (a i) := by
  obtain ⟨w, g, k⟩ := h
  exact ⟨w i, k.apply i, g.charge i, g.action i⟩

end

/-! ## Payloads at two stages -/

variable {N : ℕ} {j : Jig N}

abbrev Notes := Principal → K

/-- Total duty and energy bill, assuming zero levels.
First paid mod the integers, then adjusted for nonzero levels. -/
def bill (s : Stage) (N : ℕ) (X : Hub) (spin : Notes) :=
  s.c * (energy X + N * χ s) +
  ((∑ i, (spin i * s.Ω + sign (highSign i) * (s.Φ / 2))) + N * s.κ)

def due (l : Notes) : K := ∑ i, sign (highSign i) * l i

structure Payload (s : Stage) (j : Jig N) where
  c : Split s j
  spin : Notes
  level : Notes

namespace Payload
variable (p : Payload s j)

def tone : Quire N → K × K :=
  Sum.elim (fun i => (p.spin i, p.level i)) (fun _ => (-1, 0))

/-- Local score. -/
def start : Score N := fun i => (p.c.legs i, p.tone i)

/-- After fusing attachments. -/
def top : Score 0 :=
  Sum.elim (fun i => (p.c.X i, p.spin i, p.level i)) Fin.elim0

def socket (i : Fin N) : Bond := j.train.bond p.start i

theorem terminal : j.train.terminalScore p.start = p.top := by
  funext i
  cases i with
  | inl k => exact Prod.ext (p.c.total_full k) rfl
  | inr i => exact Fin.elim0 i

section
variable [Stencil]

structure Ready (t : ℝ) : Prop where
  ok : p.c.OK t
  safe : p.c.Safe
  balance : ∑ i, p.c.X i = 0
  valid (i) : (p.top i).Valid
  prime : Prime s (p.top.shape s)

structure Staged (t : ℝ) : Prop extends p.Ready t where
  paid : IntK (bill s N p.c.X p.spin)
  count (i) : IntK (p.level i / s.Q)

structure Cleared (t : ℝ) : Prop extends p.Ready t where
  paid : IntK (bill s N p.c.X p.spin + due p.level * s.Φ)

namespace Ready
variable {p} {t : ℝ} (h : p.Ready t)
include h

theorem playable : p.top.Playable s := by
  obtain ⟨w, g, k⟩ := h.prime
  exact ⟨h.valid, w, g.template, k⟩

theorem scale (i) : Appreciable ((p.c.X i).q / s.n) :=
  h.prime.charge (.inl i)

theorem level_scale (i) : Limited (p.level i / s.n) := by
  obtain ⟨w, g, k⟩ := h.prime
  have a : Limited ((p.level i + 1 / 2) / |(p.c.X i).q|) := (k.apply (.inl i)).snd.limited
  have b : Limited (|(p.c.X i).q|/s.n) := by
    simpa only [abs_div, abs_of_pos (n_pos s)] using
      (show Limited (|(p.c.X i).q / s.n|) from (k.apply (.inl i)).fst.fst.abs.limited)
  have c : High 0 ((1 / 2) / s.n) := by dprice s.weight_pos [(n_plus s).toExactPrice]
  simpa only [← mul_div_assoc, div_mul_cancel₀ _ (abs_ne_zero.mpr (h.ok.charge i).ne_zero),
    ← sub_div, add_sub_cancel_right] using (a.mul b).sub c.shadows.limited

theorem start_valid (i) : (p.start i).Valid := by
  cases i with
  | inl i =>
    have v := h.valid (.inl i)
    exact ⟨v.spin, v.int, v.nonneg⟩
  | inr i => exact ⟨.inr rfl, .zero, le_refl (0 : K)⟩

theorem start_level (i) : Limited ((p.start i).level / s.n) := by
  cases i with
  | inl i => exact h.level_scale i
  | inr i => change Limited (0 / s.n); rw [zero_div]; exact .zero

theorem start_balance : ∑ i, acoustics p.start i = 0 :=
  p.c.total_all.trans h.balance

theorem signed (i) : 0 < sign (orientation i) * (p.start i).q := by
  cases i with
  | inr i =>
    rw [show orientation (.inr i) = 1 by rfl, sign_one, one_mul]
    exact (h.ok.sat_plus i).pos
  | inl i =>
    change 0 < sign (highSign i) * (p.c.leaf i).q
    by_cases o : Owned i
    · rw [high_owner o, sign_one, one_mul]
      exact h.ok.positive_near o (h.ok.leaf i)
    · rw [Split.other p.c o]
      exact (div_pos_iff_of_pos_right (n_pos s)).mp (by rw [mul_div_assoc]; exact h.prime.signed i)

private theorem duty_hi (i) :
    duty s.toPlane (p.start (.inl i)) =
      (p.spin i * s.Ω + sign (highSign i) * (s.Φ / 2)) +
      sign (highSign i) * p.level i * s.Φ := by
  rw [duty, tax, sign_polar (h.signed _)]
  change p.spin i * s.Ω + sign (highSign i) * (2 * p.level i + 1) * _ = _
  ring

theorem keys :
    ∑ i, s.baseKey (p.start i) =
      -(bill s N p.c.X p.spin + due p.level * s.Φ) := by
  have lo (i) : duty s.toPlane (p.start (.inr i)) = s.κ :=
    satellite_duty (h.ok.sat_plus i).pos rfl rfl _
  have cone : ∑ i, Coord.cone (p.start i).1 = energy p.c.X + N * χ s := h.ok.sum_cone
  rw [keys_eq, cone, Fintype.sum_sum_type]
  simp only [bill, due, h.duty_hi, lo, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [sum_add_distrib, ← sum_mul]; ring

end Ready

theorem Cleared.keys {p : Payload s j} {t : ℝ} (h : p.Cleared t) :
    IntK (∑ i, s.baseKey (p.start i)) := by rw [h.toReady.keys]; exact h.paid.neg

end

end Payload

variable {A R B S : Type} [Reps A R] [Reps B S]

omit [Zoom] [Request] [Design] [Forecast] in
theorem follow {C T : Type} [Reps C T] {f : A → B} {g : B → C}
    (h : Lifts g) (l : Lifts f) : Lifts (fun a => g (f a)) :=
  h.comp l (fun _ _ => trivial)

namespace Payload

structure Stream (t : ℝ) (p : A → Payload s j) : Prop where
  family : Split.Family t (fun a => (p a).c)
  spin : Lifts (fun a => (p a).spin)
  level : Lifts (fun a => (p a).level)

namespace Stream

variable {t : ℝ} {p : A → Payload s j} (h : Stream t p)
include h

theorem pull {f : B → A} (l : Lifts f) : Stream t (fun b => p (f b)) :=
  ⟨⟨fun _ => h.family.ok _, (follow h.family.X l : _), (follow h.family.u l : _)⟩,
    (follow h.spin l : _), (follow h.level l : _)⟩

theorem start : Lifts (fun a => (p a).start) := by
  refine .pi fun i => (h.family.legs.apply i).pair ?_
  cases i with
  | inl i => exact (h.spin.apply i).pair (h.level.apply i)
  | inr i => exact .const _

theorem top : Lifts (fun a => (p a).top) := by
  refine .pi ?_
  rintro (i|i)
  · exact (h.family.X.apply i).pair ((h.spin.apply i).pair (h.level.apply i))
  · exact Fin.elim0 i

end Stream

/-! ## Finishing -/

def shift (s : Stage) (l : Notes) := -(due l * s.detune) / s.c

def chirp (p : Payload s j) (u : Notes) : Payload s j :=
  ⟨p.c.finalFit (shift s (p.level + u)), p.spin, p.level + u⟩

private theorem top_chirp (p : Payload s j) (u) (i) :
    p.top.chirp u (.inl i) = (p.c.X i, p.spin i, p.level i + u i) := by
  unfold Score.chirp top
  simp

namespace Staged

variable [Stencil] {p : Payload s j} {u : Notes} {t : ℝ} (h : p.Staged t) (hs : s.Valid)
    (k : ∀ i, Step s (u i))
include h hs k

private theorem shift_tiny : Price (s.ny 12) (shift s (p.level + u)) := by
  have d : Price (-s.bandN) (due (p.level + u)) := by
    refine Price.sum fun i _ => ?_
    rw [Pi.add_apply]
    dprice s.weight_pos [sign_price (highSign i), scale_price (h.level_scale i), (k i).price]
  unfold shift
  dprice s.weight_pos [d, hs.detune_price, h.ok.bounds.c.exactPrice]

private theorem recoil :
    Recoil p.c.X (p.chirp u).c.X (shift s (p.level + u)) (s.ny 12) :=
  h.ok.fit_recoil (h.shift_tiny hs k)

theorem close :
    Price (s.ny 2) ((p.chirp u).top - p.top.chirp u) := by
  rintro (i|i)
  · rw [Pi.sub_apply, top_chirp]
    refine ⟨((h.recoil hs k).shift i).mono (by eprice [s.weight_pos]), ?_⟩
    change Price _ ((p.spin i, p.level i + u i) - _)
    erw [sub_self]; exact .zero
  · exact Fin.elim0 i

private theorem prime' : Prime s ((p.chirp u).top.shape s) := by
  refine h.prime.near (Price.high (p:=s.ny 0.3) ?_ ?_)
  · rintro (i|i)
    · refine (h.prime.tall (.inl i)).lip (p := s.ny 0.3) (ny_pos s (by norm_num))
        ⟨((h.recoil hs k).shift i).mono (by eprice [s.weight_pos]), ⟨?_, ?_⟩⟩ ?_
      · change Price _ (p.spin i - p.spin i)
        rw [sub_self]; exact .zero
      · change Price _ ((p.level i + u i) - p.level i)
        rw [add_sub_cancel_left]
        exact (k i).price.mono (by eprice [s.weight_pos])
      · change Price _ (p.spin i - p.spin i)
        rw [sub_self]; exact .zero
    · exact Fin.elim0 i
  · exact ny_pos s (by norm_num)

private theorem ready : (p.chirp u).Ready t where
  ok := h.ok.fit (h.shift_tiny hs k)
  safe := h.ok.fit_safe hs h.safe (h.shift_tiny hs k)
  balance := (h.recoil hs k).total.trans h.balance
  valid := by
    rintro (i|i)
    · have v : (p.top.chirp u (.inl i)).Valid :=
        (h.prime.tall _).chirp_valid hs (h.valid _) (k i)
      rw [top_chirp] at v
      exact ⟨v.spin, v.int, v.nonneg⟩
    · exact Fin.elim0 i
  prime := h.prime' hs k

theorem clear : (p.chirp u).Cleared t := by
  have d : IntK (due (p.level + u) / s.Q) := by
    rw [due, sum_div]
    refine sum_int (fun i _ => ?_)
    rw [mul_div_assoc, Pi.add_apply, add_div]
    exact (IntK.intCast _).mul ((h.count i).add (k i).1)
  refine ⟨h.ready hs k, ?_⟩
  change IntK (bill s N (p.chirp u).c.X p.spin + due (p.level + u) * s.Φ)
  convert h.paid.add (d.mul hs.int_P) using 1
  rw [bill, bill, (h.recoil hs k).energy, add_right_comm (energy _), mul_add s.c, shift,
    mul_div_cancel₀ _ h.ok.bounds.c.ne, Stage.detune]
  ring

end Staged

theorem Stream.chirp [Stencil] {p : A → Payload s j} {t : ℝ} {u : A → Notes}
    (h : Stream t p) (hs : s.Valid) (g : ∀ a, (p a).Staged t)
    (l : Lifts u) (k : ∀ a i, Step s (u a i)) :
    Stream t (fun a => (p a).chirp (u a)) := by
  have d : Lifts (fun a => shift s ((p a).level + u a)) := by
    unfold shift due
    simp only [div_eq_mul_inv]
    zmove [l, h.level]
  exact ⟨h.family.finalFit d (fun a => (g a).shift_tiny hs (k a)), h.spin, h.level.add l⟩

/-- Sockets after chirp use the pre-chirp train and the one chirped
level of that principal branch. -/
theorem chirp_socket (p : Payload s j) (u) (i) :
    (p.chirp u).socket i =
      let k := j.train i
      let t := (p.spin k, p.level k + u k)
      ((p.c.before i, t), (p.c.through i, t)) := by
  have g : p.c.Tie (p.chirp u).c := p.c.fit_tie _
  exact Prod.ext
    (Prod.ext (((p.chirp u).c.total_before _).trans (g.chain (Split.owner _ _) _)) rfl)
    (Prod.ext (((p.chirp u).c.total_through _).trans (g.through _)) rfl)

end Payload

/-! ## Latin squares -/

def hub (s : Stage) (v : Shape K 0) : Hub :=
  fun i =>
    let a := v (.inl i)
    (a.y * (a.q * s.n), a.q * s.n)

def voice (v : Shape K 0) : Notes := fun i => (v (.inl i)).spin

/-- Desired level; error of order Q (or even √n) does not
significantly change action. -/
def want (s : Stage) (v : Shape K 0) (i) :=
  (v (.inl i)).I * |(hub s v i).q|

theorem hub_total {v : Shape K 0} (h : v.Balanced) (s : Stage) :
    ∑ i, hub s v i = 0 := by
  have p := h.pitch
  have q := h.charge
  simp only [Fintype.sum_sum_type, sum_of_isEmpty, add_zero] at p q
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_sum, hub, ← mul_assoc, mul_comm (Leg.y _) (Leg.q _),
        ← sum_mul, p, zero_mul, Prod.fst_zero]
  · simp [Prod.snd_sum, hub, ← sum_mul, q]

namespace Prime
variable [Stencil] {v : Shape K 0} (h : Prime s v)
include h

theorem hub_pitch (i) : (hub s v i).pitch = (v (.inl i)).y :=
  mul_div_cancel_right₀ _ (mul_ne_zero (h.charge _).ne (n_plus s).ne)

theorem sound : Sound s (hub s v) where
  charge _ := by
    simpa using! (h.charge _).exactPrice.mul (n_plus s).toExactPrice
  positive _ o := mul_pos (h.owner o) (n_plus s).pos
  pair i k n := by
    change ExactPrice _ (_ * s.n + _ * s.n)
    rw [← add_mul]
    simpa using (h.pair n).exactPrice.mul (n_plus s).toExactPrice
  pitch i := by rw [h.hub_pitch]; exact (h.pitch _).price
  sep i k n := by rw [h.hub_pitch, h.hub_pitch]; exact h.sep n

end Prime

structure Aligned (s : Stage) (v : Shape K 0) (Y : Hub) (N : ℕ) : Prop where
  q (i) : (Y i).q = (hub s v i).q
  close (i) : Price 0 (Y i - hub s v i)
  total : ∑ i, Y i = 0
  paid : IntK (bill s N Y (voice v))

namespace Aligned

variable {v : Shape K 0} {Y : Hub}

theorem move {v'} (h : Aligned s v Y N) (e : ∀ i, (v' i).1 = (v i).1) :
    Aligned s v' Y N := by
  have u : hub s v' = hub s v := by funext i; simp only [hub, Leg.q, Leg.y, e]
  have w : voice v' = voice v := by funext i; simp only [voice, Leg.spin, e]
  exact ⟨u.symm ▸ h.q, u.symm ▸ h.close, h.total, w.symm ▸ h.paid⟩

end Aligned

/-- Install levels after the hub and split have been aligned. -/
structure Keys (s : Stage) (v : Shape K 0) (l : Notes) : Prop where
  count (i) : IntK (l i / s.Q)
  want (i) : Price (s.ny (-0.5)) (l i - Reserve.want s v i)

def follows (s : Stage) (v : Shape K 0) (p : Payload s j) : Prop :=
  Price (s.ny 0.2) (p.top.shape s - v)

theorem launch [Stencil] (hs : s.Valid) {v : Shape K 0} (b : v.Balanced) (h : Prime s v)
    {p : Payload s j} {t : ℝ}
    (ok : p.c.OK t) (safe : p.c.Safe) (r : Aligned s v p.c.X N)
    (spin : p.spin = voice v) (k : Keys s v p.level) :
    follows s v p ∧ p.Staged t := by
  have ph : follows s v p := by
    rintro (i|i)
    · have pitch := (h.sound.large i).shift (r.close i)
      rw [h.hub_pitch] at pitch
      refine ⟨⟨?_, ⟨pitch.mono (by eprice [s.weight_pos]), ?_⟩⟩, ?_⟩
      · change Price _ ((p.c.X i).q / s.n - (v _).q)
        rw [r.q]
        change Price _ (_ * s.n / s.n - _)
        rw [mul_div_cancel_right₀ _ (n_plus s).ne, sub_self]; exact .zero
      · change Price _ (p.spin i - voice v i)
        rw [spin, sub_self]; exact .zero
      · change Price _ ((p.level i + 1 / 2) / |(p.c.X i).q| - (v (.inl i)).I)
        rw [r.q, div_sub' (abs_ne_zero.mpr (h.sound.charge i).ne_zero),
          mul_comm (|_|), add_sub_right_comm]
        change Price _ ((p.level i - want s v i + _) / _)
        dprice s.weight_pos [k.want i, h.sound.charge i]
    · exact Fin.elim0 i
  have g : Prime s (p.top.shape s) := h.near (Price.high ph (by eprice [s.weight_pos]))
  refine ⟨ph, ⟨⟨ok, safe, r.total, ?_, g⟩, by rw [spin]; exact r.paid, k.count⟩⟩
  rintro (i|i)
  · refine ⟨?_, ?_, (g.tall _).level_pos.le⟩
    · change p.spin i = 1 ∨ p.spin i = -1
      rw [spin]; exact b.spin _
    · simpa [div_mul_cancel₀ _ hs.Q_pos.ne'] using! (k.count i).mul hs.int_Q
  · exact Fin.elim0 i

section
variable {v : A → Shape K 0}

theorem hub_lifts (s : Stage) (l : Lifts v) : Lifts (fun a => hub s (v a)) := by
  unfold hub Leg.q Leg.y
  zmove [l]

omit [Request] [Design] [Forecast] in
theorem voice_lifts (l : Lifts v) : Lifts (fun a => voice (v a)) :=
  .pi fun _ => (l.apply _).fst.snd.snd

theorem bill_lifts (l : Lifts v) (h : ∀ a, Sound s (hub s (v a))) (N : ℕ) :
    Lifts (fun a => bill s N (hub s (v a)) (voice (v a))) := by
  have e : Lifts (fun a => energy (hub s (v a))) :=
    LiftsOn.sum fun i _ => Coord.lifts_cone.comp ((hub_lifts s l).apply i)
      (fun a _ => ((h a).charge i).ne_zero)
  unfold bill
  zmove [e, voice_lifts l]

end

omit [Request] [Design] [Forecast] in
theorem half_price {x : K} (h : |x| ≤ 1 / 2) : Price 0 x := by
  refine Price.of_abs_le ?_ (h.trans (le_abs_self _))
  exact (show Plus 0 (1 / 2 : K) from Plus.one.div₀ Plus.two).price

private theorem bill_recoil {X Y : Hub} {z} (spin) (b : s.toPlane.Bounds)
    (r : Recoil X Y ((z - bill s N X spin) / s.c) 0) :
    bill s N Y spin = z := by
  rw [bill, r.energy, add_right_comm (energy _), mul_add s.c, mul_div_cancel₀ _ b.c.ne, bill]
  abel

theorem align [Stencil] [DiscreteZ A] {t : ℝ} (g : j.Good t)
    (hs : s.Valid) (b : s.toPlane.Bounds)
    {v : A → Shape K 0} (l : Lifts v) (P : ∀ a, Prime s (v a)) (bal : ∀ a, (v a).Balanced) :
    ∃ c : A → Split s j, Split.Family t c ∧ (∀ a, (c a).Safe) ∧
      ∀ a, Aligned s (v a) (c a).X N := by
  let f a := bill s N (hub s (v a)) (voice (v a))
  have sound (a) := (P a).sound
  have lf : Lifts f := bill_lifts l sound N
  obtain ⟨z, lz, hz⟩ := rounded lf
  let d a := (z a - f a) / s.c
  have ld : Lifts d := (lz.sub lf).div (.const _) (fun _ _ => b.c.ne)
  have pd (a) : Price 0 (d a) := by
    have p := half_price (hz a).2
    rw [← neg_sub] at p
    unfold d
    dprice s.weight_pos [p.neg, b.c.exactPrice]
  obtain ⟨c, k, safe, r⟩ := g.adjust b hs sound pd (hub_lifts s l) ld
  refine ⟨c, k, safe, fun a => ⟨(r a).q, (r a).shift,
    (r a).total.trans (hub_total (bal a) s), ?_⟩⟩
  rw [bill_recoil _ b (r a)]
  exact (hz a).1

private theorem fit_levels [DiscreteZ A] (hs : s.Valid)
    {v : A → Shape K 0} (l : Lifts v) :
    ∃ f : A → Notes, Lifts f ∧ ∀ a, Keys s (v a) (f a) := by
  have fit (i) := rounded
    (show Lifts (fun a => want s (v a) i / s.Q) from
      ((l.apply (.inl i)).snd.mul ((hub_lifts s l).apply i).snd.abs).div
        (.const _) (fun _ _ => hs.Q_pos.ne'))
  choose z lz hz using fit
  refine ⟨fun a i => z i a * s.Q, .pi fun i => (lz i).mul (.const _), fun a => ⟨?_, ?_⟩⟩
  · intro i
    rw [mul_div_cancel_right₀ _ hs.Q_pos.ne']
    exact (hz i a).1
  · intro i
    have p := half_price (hz i a).2
    nth_rw 1 [← neg_sub, ← div_mul_cancel₀ (want s (v a) i) hs.Q_pos.ne']
    rw [← sub_mul]
    dprice s.weight_pos [p, hs.Q_price]

variable [Stencil]

/-- Input: square-indexed prime shapes, as in a Macro display. -/
structure Octave (s : Stage) (v : A × Line → Shape K 0) : Prop where
  lifts : Lifts v
  prime (x) : Prime s (v x)
  balanced (x) : (v x).Balanced
  stack (a l l' i) : (v (a, l) i).1 = (v (a, l') i).1
  cell (a) (l l' : Line) (i) :
    l.cell i = l'.cell i → v (a, l) (.inl i) = v (a, l') (.inl i)

/-- Pre-chirp placements on these squares. -/
structure Chorus (t : ℝ) (v : A × Line → Shape K 0)
    (p : A × Line → Payload s j) : Prop extends Payload.Stream t p where
  staged (x) : (p x).Staged t
  follows (x) : follows s (v x) (p x)
  socket (a) (l l' : Line) (i) (u : Cell → K) :
    l.cell (j.train i) = l'.cell (j.train i) →
      ((p (a, l)).chirp (u ∘ l.cell)).socket i =
      ((p (a, l')).chirp (u ∘ l'.cell)).socket i

namespace Octave
variable [DiscreteZ A] {v : A × Line → Shape K 0}
    (h : Octave s v) (hs : s.Valid)
include h hs

private theorem levels :
    ∃ f : A × Line → Notes, Lifts f ∧ (∀ x, Keys s (v x) (f x)) ∧
      ∀ a (l l' : Line) i, l.cell i = l'.cell i → f (a, l) i = f (a, l') i := by
  obtain ⟨g, lg, k⟩ := fit_levels hs h.lifts
  let go i (x : A × Line) := (x.1, (x.2.cell i).line false)
  have lift (i) : Lifts (go i) :=
    .pair (.fst .id) (LiftsOn.id.snd.standard (fun l : Line => (l.cell i).line false))
  refine ⟨fun x i => g (go i x) i, .pi fun i => (follow lg (lift i)).apply i,
    fun x => ⟨fun i => (k _).count i, fun i => ?_⟩, ?_⟩
  · have e : v (go i x) (.inl i) = v x (.inl i) :=
      h.cell _ _ _ _ ((x.2.cell i).line_cell false)
    simpa only [want, hub, e] using (k (go i x)).want i
  · intro a l l' i e
    simp only [go, e]

/-- Produce a stream of staged payloads approximating these shapes. -/
theorem chorus {t : ℝ} (b : s.toPlane.Bounds) (g : j.Good t) :
    ∃ p : A × Line → Payload s j, Chorus t v p := by
  let l : Line := (false, 0)
  have start : Lifts (fun a => v (a, l)) := (follow h.lifts (.pair .id (.const l)) : _)
  obtain ⟨c, f, safe, r⟩ := align g hs b start (fun _ => h.prime _) (fun _ => h.balanced _)
  obtain ⟨n, u, k, e⟩ := h.levels hs
  let p (x : A × Line) : Payload s j := ⟨c x.1, voice (v x), n x⟩
  have m (x) := launch hs (h.balanced x) (h.prime x) (p := p x) (f.ok _) (safe _)
    ((r x.1).move (h.stack x.1 x.2 l)) rfl (k x)
  have fst : Lifts (Prod.fst : A × Line → A) := .fst .id
  refine ⟨p, ⟨⟨⟨fun x => f.ok x.1, (follow f.X fst : _), (follow f.u fst : _)⟩,
    voice_lifts h.lifts, u⟩, fun x => (m x).2, fun x => (m x).1, ?_⟩⟩
  intro a l l' i u d
  simp only [Payload.chirp_socket, p, voice, Function.comp_apply, h.cell _ _ _ _ d, e _ _ _ _ d, d]

end Octave

end

/-!
# Sampling for reserve

We collect a large stream of reserve interactions. This will
ensure coverage for detection, including matching rows and columns
by their attachment bonds.
-/

open ZoomCalc Plane Det

variable [Zoom]

/-! ## Finite choices on tablets -/

omit [Zoom] in
theorem switch {A R I T B S : Type} [Reps A R] [Reps I T] [Reps B S]
    [Nonempty I] [Countable I] [DiscreteZ I] {f : A → I} (h : Lifts f)
    {g : I → A → B} (k : ∀ i, Lifts (g i)) :
    Lifts (fun a => g (f a) a) :=
  LiftsOn.glue (fun i a => i = f a)
    (fun i => ((LiftsOn.const i).eq h).detect) (fun _ _ => ⟨_, rfl⟩)
    (fun i => ((k i).mono (Set.subset_univ _)).congr (fun a ha => by rw [ha.2]))

theorem tab_finite (A : Type) {R} [Reps A R] [Tabular A] [Finite A] :
    Price 0 (tabCard A) := by
  let := Fintype.ofFinite A
  rw [tabCard_fintype]
  exact Price.natCast _

/-! ## The strip

The chirp trials (actual positions and replication later).
-/

variable [Request] [Design] [Forecast] {N : ℕ}

structure Strip (s : Stage) (j : Jig N) where
  Tape : Tablet
  payload : Tape → Payload s j

variable {s : Stage} {j : Jig N}

/-- Rows paired with columns for their sockets. -/
def Lace (p : Line → Payload s j) : Prop :=
  ∃ e : Equiv.Perm (Fin 5 × Fin N), ∀ x,
    (p (false, x.1)).socket x.2 = (p (true, (e x).1)).socket (e x).2

namespace Strip
variable (r : Strip s j)

def pair : ∀ n, (Line → Score n) → Prop
  | 0, g => ∃ f : Line → r.Tape, Lace (r.payload ∘ f) ∧ ∀ l, (r.payload (f l)).top = g l
  | _ + 1, _ => False

structure Good [Stencil] [Chime] (t : ℝ) : Prop extends Payload.Stream t r.payload where
  cleared (i) : (r.payload i).Cleared t
  sounded (i) (a : Score 0) : (∀ k, (a k).Valid) → Price (s.ny 2) (a - (r.payload i).top) →
    a.Sounded s
  campaign : Campaign s r.pair
  size : Price (s.ny (-300)) (tabCard r.Tape)
  nonempty : Nonempty r.Tape

end Strip

/-! ## Covering all target angles -/

section
open scoped Topology
open Macro

omit [Request] [Design] [Forecast] in
private theorem balanced {v : Shape K N} {w : Shape ℝ N} (h : v.Balanced) (g : Shadows v w) :
    w.Balanced where
  spin i := by
    have p : Shadows (v i).spin (w i).spin := (g.apply i).fst.snd.snd
    rcases h.spin i with e|e <;> rw [e] at p
    · exact .inl (p.uniq .one)
    · exact .inr (p.uniq (.neg .one))
  charge := by
    refine Shadows.uniq (a := ∑ i, (v i).q) (.sum (fun i _ => (g.apply i).fst.fst)) ?_
    rw [h.charge]; exact .zero
  pitch := by
    refine Shadows.uniq (a := ∑ i, (v i).q * (v i).y) (.sum (fun i _ =>
      (g.apply i).fst.fst.mul (g.apply i).fst.snd.fst)) ?_
    rw [h.pitch]; exact .zero

variable [Stencil] [StencilLaw] [DrumTheory]

private theorem page (hs : s.Valid) (d : Drum s) (r : ℝ) :
    ∃ f : {f : d.Digit × Line → Shape K 0 // Octave s f},
      ∀ᶠ t in 𝓝 r, ∀ u, Model.SameAngle u t → Coverage s (fun a l => f.val (a, l)) u := by
  obtain ⟨w, e, h, rfl, p⟩ := DrumTheory.distinct s.model r (gauge s) hs.frame.plane.model_jcond
  let U := {v : Shape ℝ 0 | v.Balanced → Elite s v}
  have k : U ∈ 𝓝 w := by
    filter_upwards [p, (patterns hs).persist ⟨e, h⟩] with v g f b
    exact ⟨(patterns hs).arranged (f b), f b, g.1, g.2⟩
  obtain ⟨x, c⟩ := d.show_rot h k
  refine ⟨⟨fun y => x.rot y.1 y.2, ⟨?_, ?_, fun y => x.balanced _ _, x.stack, x.cell⟩⟩, c⟩
  · exact switch (g := fun l y => x.rot y.1 l) (.snd .id) (fun l =>
      (follow x.lifts (.fst .id)).apply l)
  · rintro ⟨a, l⟩
    obtain ⟨v, hv, g⟩ := x.shadow a l
    exact ⟨v, hv (balanced (x.balanced a l) g), g⟩

private theorem cover (hs : s.Valid) (d : Drum s) :
    ∃ (A : Tablet) (v : A × Line → Shape K 0), Nonempty A ∧
      Price (s.ny (-100)) (tabCard A) ∧ Octave s v ∧
      ∀ r, Coverage s (fun a l => v (a, l)) r := by
  obtain ⟨n, f, c⟩ := DrumTheory.finite_cover _ (page hs d)
  have : Nonempty (Fin n) := (c 0).nonempty
  have := d.nonempty
  let A := Tablet.of (Fin n × d.Digit)
  refine ⟨A, fun x => (f x.1.1).val (x.1.2, x.2), inferInstance, ?_, ?_, ?_⟩
  · change Price _ (tabCard (Fin n × d.Digit))
    rw [tabCard_prod]
    simpa using (tab_finite (Fin n)).mul d.size
  · refine ⟨?_, fun _ => (f _).property.prime _, fun _ => (f _).property.balanced _,
      fun a => (f a.1).property.stack a.2, fun a => (f a.1).property.cell a.2⟩
    exact switch (g := fun i x => (f i).val (x.1.2, x.2)) (.fst (.fst .id)) (fun i =>
      follow (f i).property.lifts (.pair (.snd (.fst .id)) (.snd .id)))
  · intro r
    obtain ⟨i, w, e, w₀, h, k, b, g, m⟩ := c r
    refine ⟨w, e, w₀, h, k, b, g, fun v I p q u z => ?_⟩
    obtain ⟨a, l⟩ := m v I p q u z
    exact ⟨(i, a), l⟩

end

/-! ## Chirp trials -/

omit [Zoom] [Request] [Design] [Forecast] in
private theorem lace_cell (j : Jig N) :
    ∃ e : Equiv.Perm (Fin 5 × Fin N), ∀ x,
      (e x).2 = x.2 ∧
      Line.cell (false, x.1) (j.train x.2) = Line.cell (true, (e x).1) (j.train x.2) := by
  refine ⟨⟨fun x => (x.1 - j.train x.2, x.2), fun x => (x.1 + j.train x.2, x.2), ?_, ?_⟩, ?_⟩
  · intro x; simp
  · intro x; simp
  · intro x; simp [Line.cell]

private theorem step_zero (s : Stage) : Step s 0 := by
  constructor
  · rw [zero_div]; exact .zero
  · rw [abs_zero]; exact K.sqrt_nonneg _

namespace Trials
open Macro
variable [Stencil] [Chime]

/-- All copies play. Every chirp vector good on a square
is tried there on some copy. -/
structure Visit (s : Stage) {A C : Tablet} (f : A × Line → Score 0)
    (cut : A × Line → K) (u : A × C → Cell → K) : Prop where
  plays (x) : (f x).Plays s (cut x)
  lifts : Lifts u
  step (y i) : Step s (u y i)
  sounded (a c l) : Low (s.ny 0.00001)
    (ping s ((f (a, l)).chirp (u (a, c) ∘ l.cell)) (cut (a, l)))
  hit (a) (w : Cell → K) : (∀ i, Step s (w i)) →
    (∀ l, Low 0 (ping s ((f (a, l)).chirp (w ∘ l.cell)) (cut (a, l)))) →
    ∃ c, u (a, c) = w

private theorem visit [ChoirTheory] (hs : s.Valid) (d : Drum s) {A : Tablet}
    {f : A × Line → Score 0} (lift : Lifts f) (p : ∀ x, (f x).Playable s) :
    ∃ cut u, Visit (A := A) (C := d.Chirp) s f cut u := by
  let G := A.prod d.Chirp
  let I := G.prod (.of Line)
  let t : Choir I G Cell :=
    ⟨Prod.fst, fun _ => 0,
      fun n => match n with
        | 0 => fun x => f (x.1.1, x.2)
        | _ + 1 => fun _ => 0,
      fun x => x.2.cell, fun y => d.step y.2⟩
  have k : t.Valid s := by
    refine ⟨.fst .id, fun g => ?_, .const _, ?_, ?_, ?_, fun x => x.2.injective,
      fun i => (follow d.step_lifts (.snd .id)).apply i, fun _ => d.step_ok _⟩
    · refine (Set.finite_range (fun l : Line => ((g, l) : I))).subset ?_
      intro x h
      exact ⟨x.2, Prod.ext (Eq.symm h) rfl⟩
    · rintro (_|n)
      · exact (follow lift (.pair (.fst (.fst .id)) (.snd .id))).mono (Set.subset_univ _)
      · exact .const _
    · rintro n i (rfl : 0 = n); exact p _
    · intro i c
      exact LiftsOn.id.snd.standard (fun l : Line => l.cell i = c)
  obtain ⟨z, u, h⟩ := ChoirTheory.perform t hs k
  obtain ⟨b, _⟩ := d.step_covers _ (fun _ => step_zero s)
  let cut (x : A × Line) := z ((x.1, b), x.2)
  have e (x : I) : cut (x.1.1, x.2) = z x := h.same (n := 0) rfl rfl rfl
  refine ⟨cut, u, fun x => h.plays (n := 0) (i := ((x.1, b), x.2)) rfl,
    .pi h.lifts, h.step, ?_, ?_⟩
  · intro a c l
    rw [show cut (a, l) = z ((a, c), l) from e ((a, c), l)]
    exact h.ping (n := 0) (i := ((a, c), l)) rfl
  · intro a w step low
    obtain ⟨c, rfl⟩ := d.step_covers w step
    refine ⟨c, h.prefer (a, c) ?_⟩
    rintro n ⟨y, l⟩ (rfl : y = (a, c)) (rfl : 0 = n)
    rw [← e]
    exact low l

variable [StencilLaw] [DrumTheory] [ChoirTheory]

/-- The Latin trials for reserve detection. -/
theorem strip (hs : s.Valid) (b : s.toPlane.Bounds) {t : ℝ} (g : j.Good t) :
    ∃ r : Strip s j, r.Good t := by
  obtain ⟨d⟩ := DrumTheory.roll s hs
  obtain ⟨A, v, ne, m, k, cov⟩ := cover hs d
  obtain ⟨p, h⟩ := k.chorus hs b g
  obtain ⟨cut, u, visit⟩ := visit hs d (A := A) h.top (fun x => (h.staged x).playable)
  let I := (A.prod d.Chirp).prod (.of Line)
  let index (x : I) := (x.1.1, x.2)
  let chirp (x : I) := u x.1 ∘ x.2.cell
  let q x := (p (index x)).chirp (chirp x)
  have ls : Lifts chirp := by
    refine .pi fun i => ?_
    exact switch (g := fun l x => u x.1 (Line.cell l i)) (.snd .id)
      (fun l => (follow visit.lifts (.fst .id)).apply _)
  have step (x i) : Step s (chirp x i) := visit.step _ _
  have st : Payload.Stream t q :=
    (h.pull (f := index) (.pair (.fst (.fst .id)) (.snd .id))).chirp
      hs (fun _ => h.staged _) ls step
  have clear (x) : (q x).Cleared t := (h.staged _).clear hs (step x)
  let r : Strip s j := ⟨I, q⟩
  refine ⟨r, st, clear, ?_, ?_, ?_, ?_⟩
  · intro x a valid e
    change Price _ (a - (q x).top) at e
    refine ChoirTheory.sounded _ _ _ a hs (visit.plays (index x)) (step x)
      (visit.sounded x.1.1 x.1.2 x.2) valid ?_
    rw [← neg_sub]
    apply Price.neg
    simpa [q] using! e.add ((h.staged (index x)).close hs (step x))
  · intro t
    obtain ⟨w, e, w₀, m, r', bal, sh, z⟩ := cov t
    refine ⟨0, w, e, w₀, m, r', bal, sh, ?_⟩
    intro y a yb ys empty ash
    obtain ⟨i, approx⟩ := z y a yb ys empty ash
    refine ⟨fun l => (p (i, l)).top, fun l => cut (i, l), fun _ => visit.plays _, ?_, ?_⟩
    · intro l
      have d : Price _ _ := h.follows (i, l)
      simpa using! (d.add (approx l)).mono
        (show s.ny 0.1 ≤ _ by eprice [s.weight_pos])
    · intro m k _ low
      obtain ⟨c, rfl⟩ := visit.hit i m k low
      let f (l : Line) : r.Tape := ((i, c), l)
      refine ⟨fun l => (q (f l)).top, ⟨f, ?_, fun _ => rfl⟩, fun _ => (clear _).playable,
        fun l => (h.staged _).close hs (step (f l))⟩
      obtain ⟨e, k⟩ := lace_cell j
      refine ⟨e, fun x => ?_⟩
      rw [(k x).1]
      exact h.socket i _ _ _ (u (i, c)) (k x).2
  · change Price _ (tabCard ((A × d.Chirp) × Line))
    rw [tabCard_prod, tabCard_prod]
    dprice s.weight_pos [m, d.size_chirp, tab_finite Line]
  · obtain ⟨c, _⟩ := d.step_covers _ (fun _ => step_zero s)
    exact ⟨((ne.some, c), (false, 0))⟩

end Trials

/-! ## Replication and positioning -/

open scoped ZoomCalc.Tablet in
private theorem bins (s : Stage) :
    ∃ B : Tablet, Nonempty B ∧ ExactPrice (-repFee s) (tabCard B) := by
  let x := mon (-repFee s)
  let z := Zed.floor x
  have err : Price 0 (z.val - x) := by
    rw [← neg_sub]; apply Price.neg
    exact Price.one.of_le (sub_nonneg.mpr (K.floor_le x))
      ((sub_lt_iff_lt_add'.mpr (K.lt_floor_add_one x)).le)
  have v : Plus (-repFee s) z.val :=
    (Plus.mon _).near (err.high (by eprice [s.weight_pos]))
  have w : Plus (-repFee s) (z.val + z.val + 1) := by
    apply (v.add v).near
    rw [add_sub_cancel_left]
    exact Price.one.high (by eprice [s.weight_pos])
  have nz : 0 ≤ z := v.pos.le
  refine ⟨Tablet.of z.set, ⟨⟨0, by simp [nz]⟩⟩, ?_⟩
  change ExactPrice _ (tabCard z.set)
  rw [Zed.card_set, max_eq_left w.pos.le]
  exact w.toExactPrice

structure Script (s : Stage) (j : Jig N) where
  strip : Strip s j
  bin : Tablet
  ticket : (bin × Node s × strip.Tape) → Zed
  aim : Node s → ℝ

namespace Script
variable (r : Script s j)

/-- Each station is for one tape interaction, at one node
and with one replication number. -/
abbrev Station := r.bin × Node s × r.strip.Tape

def payload (x : r.Station) := r.strip.payload x.2.2

def pin (i : Node s) := K.real (r.aim i)

def d (x : r.Station) :=
  mon (-s.belt) * r.pin x.2.1 + (r.ticket x).val * mon (s.ny (-12))

variable [Stencil] [Chime]

structure Valid (t : ℝ) : Prop where
  good : r.strip.Good t
  copies : Nonempty r.bin
  many : ExactPrice (-repFee s) (tabCard r.bin)
  ticket : Lifts r.ticket
  ticket_inj : Function.Injective r.ticket
  ticket_bound (x) : |(r.ticket x).val| ≤ tabCard r.Station
  aim : Function.Injective r.aim
  target (i) : |r.aim i - (-0.5)| < 0.01

theorem exists_valid [StencilLaw] [DrumTheory] [ChoirTheory]
    (hs : s.Valid) (b : s.toPlane.Bounds) {t : ℝ} (g : j.Good t) :
    ∃ r : Script s j, r.Valid t := by
  obtain ⟨r, k⟩ := Trials.strip hs b g
  obtain ⟨B, ne, m⟩ := bins s
  let A := B × Node s × r.Tape
  obtain ⟨f, l, i, e, _⟩ := exists_tab_rank (A := A) (.const 0)
  have bound (x) : |(f x).val| ≤ tabCard A := by
    have h : f x ∈ Set.range f := ⟨x, rfl⟩
    rw [e] at h
    rw [abs_of_nonneg (show 0 ≤ (f x).val from h.1)]
    exact h.2.le
  let E := (Set.Ioo (-0.51) (-0.49) : Set ℝ)
  let : Infinite E := (Set.Ioo_infinite (by norm_num : (-0.51 : ℝ)< -0.49)).to_subtype
  let z := Infinite.natEmbedding E
  refine ⟨⟨r, B, f, fun i => (z i.val).val⟩, k, ne, m, l, i, bound,
    Subtype.val_injective.comp (z.injective.comp Fin.val_injective), ?_⟩
  intro i
  have h : -0.51 < (z i.val).val ∧ (z i.val).val < -0.49 := (z i.val).property
  change |(z i.val).val - (-0.5)| < _
  rw [abs_lt]
  constructor <;> linarith only [h.1, h.2]

namespace Valid
variable {r} {t : ℝ} (h : r.Valid t)
include h

theorem stream : Payload.Stream t r.payload :=
  h.good.pull (.snd (.snd .id))

theorem cleared (x) : (r.payload x).Cleared t := h.good.cleared x.2.2

theorem station : Nonempty r.Station :=
  ⟨(h.copies.some, 0, h.good.nonempty.some)⟩

theorem count : Price (headcount s) (tabCard r.Station) := by
  unfold Station
  rw [tabCard_prod, tabCard_prod]
  dprice s.weight_pos [h.many.price, tab_finite (Node s), h.good.size]

theorem roomy : Roomy r.pin := .real h.aim

theorem position : Lifts r.d :=
  ((LiftsOn.const _).mul (LiftsOn.id.snd.fst.standard r.pin)).add
    ((Zed.lifts_val_iff.mpr h.ticket).mul (.const _))

theorem near (x) : Det.near s (r.pin x.2.1) (r.d x) := by
  have cost := h.count.of_abs_le ((h.ticket_bound x).trans (le_abs_self _))
  change Price (tiny s) (mon s.belt * r.d x - r.pin _)
  rw [Script.d, mul_add, ← mul_assoc, ← mon_add, add_neg_cancel, mon_zero, one_mul,
    add_sub_cancel_left]
  dprice s.weight_pos [cost]

theorem seat (x) : Shadows (mon s.belt * r.d x) (r.aim x.2.1) :=
  shadow_near (.real _) (Price.high (h.near x) (by eprice [s.weight_pos]))

theorem sits (x) : Sits s (r.d x) := (h.seat x).price

theorem cost (x) : Price (-s.belt) (r.d x) := by
  rw [← mul_div_cancel_left₀ (r.d x) (mon_pos s.belt).ne']
  dprice s.weight_pos [(h.seat x).price]

theorem identify {x y} (p : Price (s.ny (-11)) (r.d x - r.d y)) : x = y := by
  have small : High 0 (mon s.belt * r.d x - mon s.belt * r.d y) := by
    rw [← mul_sub]
    dprice s.weight_pos [p]
  have e := h.aim ((h.seat x).uniq (shadow_near (h.seat y) small))
  apply h.ticket_inj
  rw [Script.d, Script.d, e, add_sub_add_left_eq_sub, ← sub_mul] at p
  refine Zed.val_injective (sub_eq_zero.mp (int_high ((r.ticket x).int.sub (r.ticket y).int) ?_))
  rw [← mul_div_cancel_right₀ ((r.ticket x).val - (r.ticket y).val) (mon_pos (s.ny (-12))).ne']
  dprice s.weight_pos [p]

theorem location {x} {q : K} (p : Price 0 (q - r.d x)) :
    |mon s.belt * q - Team.reserve.middle| < 0.01 := by
  have small : High 0 (mon s.belt * q - mon s.belt * r.d x) := by
    rw [← mul_sub]
    dprice s.weight_pos [p]
  rw [show Team.reserve.middle = K.real (-0.5) by
        norm_num [Team.middle]; rw [map_ofNat, one_div],
    show (0.01 : K) = K.real 0.01 by norm_num; rw [map_ofNat, one_div]]
  exact ((shadow_near (h.seat x) small).sub (.real _)).abs.lt
    (.real _) (h.target _)

end Valid
end Script

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.Reserve
