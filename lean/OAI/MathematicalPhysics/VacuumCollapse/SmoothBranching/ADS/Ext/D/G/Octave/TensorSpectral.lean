module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.TensorTheory

/-!
# Transition kernels: decoding by sectors

For the tensor step on the transition waves
(ADS dann, bchirp; F.C). A complete decomposition argument by
sectors:

* At any sector we can project a field in a pale space.
* Having projections in a closed linear space implies membership
  (for periodic, liftable fields with spectral cutoff).
* Hence we can test membership in pale spaces just by finding
  witnesses there for the individual sectors (without requiring
  joint liftability of the witness family).

We do **not** have unrestricted clock translations.
The panel conditions let us perform exactly the splits needed.

Then, the oscillator closure, via the cipher argument.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Octave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open DSL ZoomCalc Lyre Head Hull

variable [Request] [Design] [Forecast] [Zoom] [E.Size]
variable {m : Menu} {σ α β ρ : Type} {ι : α → Type}
variable [LinearOrder α]

namespace Console

variable {c : Console m β ρ} {u : Stop m ι}
  {V : FieldSpace β ι ρ} {η : K}
  {y z w : Sheet β ι ρ} {k r : Tone m}

/-! ## Combining decompositions -/

open Classical

/-- Fragment: a part selected by a spectral cut. -/
structure Fragment (u : Stop m ι) (y : Sheet β ι ρ)
    (P : Tone m → Prop) (z : Sheet β ι ρ) : Prop where
  signal : u.Signal z
  coeff {k : Tone m} : CartInt k → u.coeff z k = if P k then u.coeff y k else 0

namespace Fragment

variable {P Q : Tone m → Prop}

theorem modes (f : Fragment u y P z) :
    u.Modes z (fun k => P k ∧ u.coeff y k ≠ 0) := by
  intro i hi n
  rw [f.coeff hi] at n
  split at n
  · exact ⟨by assumption, n⟩
  · exact (n rfl).elim

theorem make (s : u.Signal y) (gz : Good z) (lz : u.Loop z)
    (e : ∀ ⦃i⦄, CartInt i → u.coeff z i = if P i then u.coeff y i else 0) :
    Fragment u y P z := by
  refine ⟨⟨gz, lz, ?_⟩, @e⟩
  obtain ⟨p, hp⟩ := s.grid
  refine ⟨p, ?_⟩
  intro i hi n
  rw [e hi] at n
  split at n
  · exact hp i hi n
  · exact (n rfl).elim

theorem thenAnd (f : Fragment u y P z) (g : Fragment u z Q w) :
    Fragment u y (fun i => P i ∧ Q i) w := by
  refine ⟨g.signal, fun {i} hi => ?_⟩
  by_cases qi : Q i <;> simp [g.coeff hi, f.coeff hi, qi]

theorem iff (f : Fragment u y P z) (e : ∀ i, P i ↔ Q i) :
    Fragment u y Q z := (funext fun i => propext (e i)) ▸ f

theorem all (s : u.Signal y) :
    Fragment u y (fun _ => True) y := ⟨s, fun _ => (ite_eq_left trivial).symm⟩

end Fragment

/-- Decomposition for an equivalence relation on keys. -/
structure Split (u : Stop m ι) (V : FieldSpace β ι ρ)
    (R : Tone m → Tone m → Prop) : Prop where
  rel : Equivalence R
  pick : ∀ ⦃y⦄, u.Signal y → V y → ∀ ⦃k⦄, CartInt k →
    ∃ z, V z ∧ Fragment u y (R · k) z
  join : ∀ ⦃y⦄, u.Signal y → ∀ ⦃W : FieldSpace β ι ρ⦄, Stable W →
    (∀ k, CartInt k → u.coeff y k ≠ 0 → ∀ z, Fragment u y (R · k) z → W z) → W y

namespace Split

variable {R S : Tone m → Tone m → Prop}

theorem iff (a : Split u V R) (e : ∀ i j, R i j ↔ S i j) :
    Split u V S := (funext fun i => funext fun j => propext (e i j)) ▸ a

theorem all [FourierTheory] (u : Stop m ι) (V : FieldSpace β ι ρ) :
    Split u V (fun _ _ => True) where
  rel := ⟨fun _ => trivial, fun h => h, fun h _ => h⟩
  pick _ s hy _ _ := ⟨_, hy, .all s⟩
  join := by
    intro y s W v p
    by_cases n : y = 0
    · subst y; exact v.zero
    obtain ⟨k, hk, h⟩ := Stop.exists_coeff s.good s.loop n
    exact p k hk h y (.all s)

theorem and (a : Split u V R) (b : Split u V S) :
    Split u V (fun i j => R i j ∧ S i j) where
  rel :=
    ⟨fun _ => ⟨a.rel.refl _, b.rel.refl _⟩, fun e => ⟨a.rel.symm e.1, b.rel.symm e.2⟩,
      fun e f => ⟨a.rel.trans e.1 f.1, b.rel.trans e.2 f.2⟩⟩
  pick _ s hy _ hk := by
    obtain ⟨z, hz, f⟩ := a.pick s hy hk
    obtain ⟨_, hw, g⟩ := b.pick f.signal hz hk
    exact ⟨_, hw, f.thenAnd g⟩
  join _ s _ v p := by
    apply a.join s v
    intro k _ _ z f
    apply b.join f.signal v
    intro r hr n w g
    obtain ⟨e, n⟩ := f.modes r hr n
    refine p r hr n w ((f.iff ?_).thenAnd g)
    exact fun _ => ⟨fun h => a.rel.trans h (a.rel.symm e), fun h => a.rel.trans h e⟩

theorem finite [FourierTheory] {I : Type} [Fintype I]
    {p : I → Tone m → Tone m → Prop} (a : ∀ h, Split u V (p h)) :
    Split u V (fun i j => ∀ h, p h i j) := by
  suffices ∀ s : Finset I, Split u V (fun i j => ∀ h ∈ s, p h i j) from
    (this Finset.univ).iff (by simp)
  intro s
  induction s using Finset.induction with
  | empty => exact (all u V).iff (by simp)
  | @insert h _ _ ih => exact ((a h).and ih).iff (by simp)

end Split

variable [FourierTheory]

private theorem Fragment.call {I : Type} {label : Tone m → I} {W : FieldSpace β ι ρ}
    (v : Stable W) {a : I} (f : Fragment u y (fun i => label i = a) z)
    (p : ∀ k, CartInt k → u.coeff y k ≠ 0 →
      ∀ w, Fragment u y (fun i => label i = label k) w → W w) :
    W z := by
  by_cases n : z = 0
  · subst z; exact v.zero
  obtain ⟨k, hk, g⟩ := Stop.exists_coeff f.signal.good f.signal.loop n
  obtain ⟨rfl, h⟩ := f.modes k hk g
  exact p k hk h z f

omit [FourierTheory] in
private theorem Fragment.other {p : Tone m → Bool}
    (f : Fragment u y (fun i => p i = false) z) (s : u.Signal y) :
    Fragment u y (fun i => p i = true) (y - z) := by
  refine .make s (fun b => (s.good b).sub (f.signal.good b))
    (s.loop.map₂ f.signal.loop (· - ·)) ?_
  intro i hi
  cases h : p i <;> simp [Stop.coeff_sub, f.coeff hi, h]

theorem Split.binary {p : Tone m → Bool} (v : Stable V)
    (h : ∀ y, u.Signal y → ∃ z, Fragment u y (fun i => p i = false) z ∧
      (V y → V z)) :
    Split u V (fun i j => p i = p j) where
  rel := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  pick y s hy k _ := by
    obtain ⟨_, f, vz⟩ := h y s
    cases p k
    · exact ⟨_, vz hy, f⟩
    · exact ⟨_, v.sub hy (vz hy), f.other s⟩
  join y s _ a b := by
    obtain ⟨z, f, _⟩ := h y s
    exact sub_add_cancel y z ▸ a.add ((f.other s).call a b) (f.call a b)

/-! ## Sector split -/

variable [IntegrationTheory] [HullTheory] [Finite α] [∀ a, Finite (ι a)] [Finite ρ]

private theorem tune (s : u.Signal y) (A) (hk : CartInt k) :
    Fragment u y (fun i => strip A i = k) (u.tune A k y) := by
  refine ⟨s.tune A hk, ?_⟩
  intro i hi
  rw [u.coeff_tune A s.good s.loop hk hi]
  by_cases e : k = strip A i
  · rw [ite_eq_left e, ite_eq_left e.symm]
  · rw [ite_eq_right e, ite_eq_right (Ne.symm e)]

namespace Pale

variable (v : c.Pale u η V)
include v

omit [FourierTheory] [HullTheory] [Finite α] [∀ a, Finite (ι a)] [Finite ρ] in
theorem tuned (hy : V y) (h) (k) :
    V (u.tune (pegs {h}) k y) :=
  u.mem_tune _ k v.crew.toStable ((v.panel h).knot hy)

private theorem split_knot (h) :
    Split u V (fun i j => ((score i).hard h).knot = ((score j).hard h).knot) := by
  let A := pegs {h}
  have t : Split u V (fun i j => strip A i = strip A j) :=
    { rel := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
      pick := fun _ s hy _ hk => ⟨_, v.tuned hy h _, tune s A (strip_cartInt A hk)⟩
      join := fun _ s _ a p => s.rejoin A a (fun _ hk => (tune s A hk).call a p) }
  exact t.iff (fun i j => by simp [A, strip_pegs])

variable [ArcTheory] [ChirpPair.CloudTheory]

/-- Project to harmonic zero by subtracting generator-of-primitive. -/
theorem maskMean (hy : V y) {h} (b : u.Blank h y) :
    V (u.maskMean h y) := by
  let p := u.prim h y
  let z := (u.mask h).gen p
  have vp : V p := (v.panel h).mask .prim hy b
  have bp : u.Blank h p := by
    intro ξ
    have k : u.Knob c.band h (u.prim h : Sheet β ι ρ → _) := .prim
    rw [k.turn, b ξ]
  have vz : V z := (v.panel h).mask .gen vp bp
  have sub := v.crew.sub hy vz
  suffices u.maskMean h y = y - z from this.symm ▸ sub
  apply u.ext_coeff (u.good_maskMean (v.crew.good hy) h)
    (u.loop_maskMean (v.coat hy).loop h) (v.crew.good sub) (v.coat sub).loop
  intro i hi
  rw [u.coeff_maskMean (v.crew.good hy) (v.coat hy).loop h hi, Stop.coeff_sub,
    u.coeff_gen h (v.crew.good vp) (v.coat vp).loop (v.crew.hol vp) (v.crew.good vz) hi,
    u.coeff_prim h (v.crew.good hy) (v.coat hy).loop hi, smul_smul]
  split
  · next he => simp [he]
  · rw [mul_inv_cancel₀, one_smul, sub_self]
    next ne => simp [KC.I_ne_zero, K.pi_ne_zero, ne]

private theorem split_play (h) :
    Split u V (fun i j => (score i h).play = (score j h).play) := by
  refine .binary v.crew.toStable ?_
  intro y s
  let A := pegs {h}
  let z := u.tune A 0 y
  have f := tune s A CartInt.zero
  refine ⟨u.maskMean h z, ?_, fun hy => v.maskMean (v.tuned hy h _)
    (Stop.skip_tune A s.good s.loop)⟩
  have g : Fragment u z (fun i => i (pin h .mask) = 0) (u.maskMean h z) := by
    refine .make f.signal (u.good_maskMean f.signal.good h)
      (u.loop_maskMean f.signal.loop h) ?_
    intro i hi
    rw [u.coeff_maskMean f.signal.good f.signal.loop h hi]
    by_cases e : i (pin h .mask) = 0
    · rw [ite_eq_left e, ite_eq_left e]
    · rw [ite_eq_right e, ite_eq_right e]
  refine (f.thenAnd g).iff (fun i => ?_)
  rw [← Bool.not_eq_true, row_play, strip_pegs_zero, pin_mask (k := i), not_or, not_not]

theorem split : Split u V Like :=
  ((Split.finite v.split_knot).and (Split.finite v.split_play)).iff
    (fun _ _ => ⟨fun a => ⟨a.1, a.2⟩, fun b => ⟨b.knots, b.play⟩⟩)

/-! ## Decoding -/

variable [ClockTheory] (f : c.Framed)
include f

omit [FourierTheory] [IntegrationTheory] [HullTheory] [Finite α]
  [∀ a, Finite (ι a)] [Finite ρ] [ArcTheory] [ChirpPair.CloudTheory] in
theorem signal (hy : V y) : u.Signal y := (v.coat hy).signal (v.crew.good hy) f.issued

theorem project (hy : V y) (k) :
    ∃ w, V w ∧ Sector u k w ∧ Agree u k w y := by
  by_cases e : ∃ r, CartInt r ∧ Like r k
  · obtain ⟨r, hr, l⟩ := e
    obtain ⟨_, vw, b⟩ := v.split.pick (v.signal f hy) hy hr
    exact ⟨_, vw, fun i hi n => (b.modes i hi n).1.trans l,
      fun i hi q => (b.coeff hi).trans (ite_eq_left (q.trans l.symm))⟩
  · exact ⟨_, v.crew.zero,
      fun _ _ n => (n (u.coeff_zero _)).elim,
      fun i hi q => (e ⟨i, hi, q⟩).elim⟩

theorem decode (gy : Good y) (ly : u.Loop y)
    (h : ∀ k, CartInt k → u.coeff y k ≠ 0 → ∃ w, V w ∧ Agree u k w y) : V y := by
  have sy : u.Signal y := by
    obtain ⟨p, hp⟩ := ClockTheory.weight_bounded f.issued.entropy
    obtain ⟨q, hq⟩ := exists_price (rest m η)
    refine ⟨gy, ly, min p q, ?_⟩
    intro k hk n
    obtain ⟨_, vw, a⟩ := h k hk n
    rw [← a k hk (.refl k)] at n
    rcases ((v.coat vw).modes k hk n).2 with rfl | t
    · exact hq.mono (min_le_right ..)
    · exact (hp k t.mem hk).mono (min_le_left ..)
  apply v.split.join sy v.crew.toStable
  intro k hk n z b
  obtain ⟨_, vw, a⟩ := h k hk n
  obtain ⟨t, vt, d⟩ := v.split.pick (v.signal f vw) vw hk
  suffices t = z from this ▸ vt
  refine d.signal.ext b.signal ?_
  intro i hi
  rw [d.coeff hi, b.coeff hi]
  split
  · exact a i hi (by assumption)
  · rfl

/-- Induct on an active input, reducing to active sectors. -/
theorem induct (hy : c.On u V y)
    {W : FieldSpace β ι ρ} (s : Stable W)
    (h : ∀ k, CartInt k → c.Has k → whistle k = η →
      ∀ z, V z → Sector u k z → W z) :
    W y := by
  have sy := v.signal f hy.1
  apply v.split.join sy s
  intro k hk n z b
  apply h k hk (hy.2 k hk n) (((v.coat hy.1).modes k hk n).1) z _
    (fun i hi t => (b.modes i hi t).1)
  obtain ⟨w, vw, d⟩ := v.split.pick sy hy.1 hk
  exact (d.signal.ext b.signal (fun _ hi => (d.coeff hi).trans (b.coeff hi).symm)) ▸ vw

end Pale

end Console

/-! ## Multiplier approximation -/

section
omit [Request] [Design] [Forecast] [E.Size] [LinearOrder α]
variable [IntegrationTheory] [GenericTheory]
variable [Finite α] [∀ a, Finite (ι a)] [Finite ρ]

open Filter

/-- Approximate a ground multiplier on support. -/
theorem approx_mul
    {P} {V : FieldSpace β ι ρ} (v : Crew P V)
    {y} (hy : V y) (a : Ground β ρ)
    (h : ∀ t, ∃ p, P p ∧ ∀ b z, y b z ≠ 0 → Price t (p b z.2 - a b z.2)) :
    V (a.inert * y) := by
  choose p hp e using h
  refine v.limNet (l := atTop) ?_ (fun t => v.mul (hp t) hy)
  intro b r q
  let d : Site ι ρ := Cart.coord.symm (fun _ => mon (q - 1))
  obtain ⟨w, hw⟩ := (boxZ (-d) d).compact_set.exists_price_image
    ((v.lifts hy b).mono (Set.subset_univ _))
  refine (eventually_ge_atTop (r - w)).mono ?_
  intro t ht z hz
  change Price r (p t b z.2 * y b z - a b z.2 * y b z)
  rw [← sub_mul]
  by_cases n : y b z = 0
  · rw [n, mul_zero]; exact .zero
  refine ((e t b z n).mul (hw z ?_)).mono (sub_le_iff_le_add.mp ht)
  rw [boxZ_set]
  intro i
  simp only [d, map_neg, LinearEquiv.apply_symm_apply, Pi.neg_apply]
  exact Set.mem_uIcc.mpr (.inl (abs_le.mp
    (((Cart.price_iff.mp hz i).high (sub_lt_self _ one_pos)).abs_lt_mon.le)))

/-- Invert a multiplier which is close to one on support. -/
theorem small_inv
    {P} {V : FieldSpace β ι ρ} (v : Crew P V) (s : Coeffs P)
    {y} (hy : V y) {a : Ground β ρ} (ha : P a) {q} (hq : 0 < q)
    (h : ∀ b z, y b z ≠ 0 → Price q (1 - a b z.2)) :
    V ((a⁻¹).inert * y) := by
  refine approx_mul v hy _ ?_
  intro t
  obtain ⟨n, hn⟩ := exists_nat_gt (t / q)
  have p (i : ℕ) : P ((1 - a) ^ i) := by
    induction i with
    | zero => rw [pow_zero]; exact s.one
    | succ i ih => rw [pow_succ]; exact s.mul ih (s.sub s.one ha)
  refine ⟨_, s.sum (u := Finset.range n) (fun i _ => p i), ?_⟩
  intro b z r
  simp only [Finset.sum_apply, Pi.pow_apply, Pi.sub_apply, Pi.one_apply, Pi.inv_apply]
  have e := h b z r
  have l := ExactPrice.one.sub (e.high hq)
  rw [sub_sub_cancel] at l
  have g := geom_sum_mul_neg (1 - a b z.2) n
  rw [sub_sub_cancel] at g
  rw [(eq_mul_inv_iff_mul_eq₀ l.ne_zero).mpr g, sub_mul, one_mul,
    sub_right_comm, sub_self, zero_sub]
  exact ((e.pow n).mul l.inv.price).neg.mono
    (by simpa using ((div_lt_iff₀ hq).mp hn).le)

end

/-! ## Ground coupons -/

namespace Console

variable {c : Console m β ρ} {k : Tone m}

namespace Coupon

variable (f : c.Framed) {g h : Coord K → K}
include f

theorem const (a : K) : c.Coupon k (fun _ => a) :=
  ⟨_, f.basis.const a, fun _ _ _ _ => rfl⟩

theorem add (g₁ : c.Coupon k g) (h₁ : c.Coupon k h) :
    c.Coupon k (fun a => g a + h a) := by
  obtain ⟨_, u, e⟩ := g₁
  obtain ⟨_, v, d⟩ := h₁
  exact ⟨_, f.basis.add u v, fun a ha b z => by simp [e a ha, d a ha]⟩

theorem mul (g₁ : c.Coupon k g) (h₁ : c.Coupon k h) :
    c.Coupon k (fun a => g a * h a) := by
  obtain ⟨_, u, e⟩ := g₁
  obtain ⟨_, v, d⟩ := h₁
  exact ⟨_, f.basis.mul u v, fun a ha b z => by simp [e a ha, d a ha]⟩

theorem sum {I : Type} {s : Finset I} {g : Coord K → I → K}
    (h : ∀ i, c.Coupon k (fun a => g a i)) :
    c.Coupon k (fun a => ∑ i ∈ s, g a i) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact const f 0
  | @insert _ _ hs ih => simp only [Finset.sum_insert hs]; exact add f (h _) ih

end Coupon

theorem Framed.square (f : c.Framed) (hk : c.Has k) : c.Coupon k (c.kit.q (score k)) := by
  have w := f.paid k hk
  have u i j : c.Coupon k (fun a => c.kit.upper (score k) a i j) := by
    simp only [Kit.upper, Matrix.mul_apply, Matrix.transpose_apply]
    exact .sum f (fun _ => .mul f (w.frame _ _) (w.frame _ _))
  have p i : c.Coupon k (fun a => c.kit.p (score k) a i) := by
    simp only [Kit.p, Roll.model]
    cases (score k).pattern
    case single =>
      simp only [Roll.plane, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine .sum f (fun _ => .mul f (.const f _) ?_)
      simp only [Roll.ray, div_eq_mul_inv, Matrix.mulVec, dotProduct]
      fin_cases i
      · exact .const f _
      · exact .const f _
      · exact .const f _
      · exact .mul f
          (.sum f (fun _ => .mul f (.const f _) (.sum f (fun _ => .mul f (u _ _) (.const f _)))))
          (.const f _)
    all_goals exact .const f _
  have g i j : c.Coupon k (fun a => SW.Rosen.metric (c.kit.upper (score k) a) i j) := by
    fin_cases i
    · exact .const f _
    · fin_cases j
      · exact .const f _
      · exact u 0 0
      · exact u 0 1
      · exact .const f _
    · fin_cases j
      · exact .const f _
      · exact u 1 0
      · exact u 1 1
      · exact .const f _
    · exact .const f _
  unfold Kit.q SW.sq Matrix.mulVec dotProduct
  exact .sum f (fun _ => .mul f (p _) (.sum f (fun _ => .mul f (g _ _) (p _))))

/-! ## Working on a sector -/

variable {j : Tone m}

namespace Like

variable (c)

theorem face (l : Like j k) (e : whistle j = whistle k) :
    c.face j = c.face k := by
  change c.skin.face _ _ = c.skin.face _ _
  simp only [Skin.face, e, l.play]

theorem coord (l : Like j k) : c.atCoord j = c.atCoord k := by
  unfold atCoord Kit.atCoord Kit.wing
  rw [l.anchor]

theorem patches (l : Like j k) (e : whistle j = whistle k) :
    c.patches j = c.patches k := by
  simp only [Console.patches, Skin.patches, Skin.face, Kit.wing, e, l.anchor, l.play]

end Like

/-- Working on a sector, designated by a key from the range. -/
structure Strike (c : Console m β ρ) (u : Stop m ι)
    (η : K) (V : FieldSpace β ι ρ) where
  framed : c.Framed
  pale : c.Pale u η V
  key : Tone m
  has : c.Has key
  wh : whistle key = η

variable {u : Stop m ι} {η : K} {V : FieldSpace β ι ρ}

namespace Strike

variable (r : c.Strike u η V) {y : Sheet β ι ρ}

/-- Space restricted to this sector. -/
abbrev line : FieldSpace β ι ρ := fun z => V z ∧ Sector u r.key z

theorem active (hy : r.line y) : c.Active u y :=
  (r.pale.coat hy.1).active hy.2 r.has.play

/-- Indices to test. -/
structure Entry where
  k : Tone m
  has : c.Has k
  eq : whistle k = whistle r.key
  like : Like k r.key
  b : β
  θ : Clocks ι
  v : ρ → K

def cipher : Cipher m r.Entry where
  skin := c.skin
  key i := i.k
  scope i := c.patches i.k

theorem issued : r.cipher.Issued :=
  ⟨r.framed.issued, fun i => i.has, fun _ => Set.Subset.rfl⟩

theorem static : r.cipher.Static where
  alike i j := i.like.trans j.like.symm
  whistle i j h := j.eq.trans (i.eq.symm.trans h)

abbrev Stamp := r.cipher.Stamp

theorem loc (p : r.Stamp) : p.x = c.atCoord r.key p.a :=
  congrFun (p.i.like.coord c) p.a

theorem here (p : r.Stamp) : p.a ∈ c.patches r.key := by
  rw [← p.i.like.patches c p.i.eq]
  exact p.mem

def mark (w : Sheet β ι ρ) (p : r.Stamp) : KC :=
  u.coeff w p.i.k p.i.b (p.i.θ, p.i.v, p.x)

theorem mark_mul (a : Ground β ρ) (p : r.Stamp) :
    r.mark (a.inert * y) p = a p.i.b (p.i.v, p.x) * r.mark y p := by
  rw [mark, coeff_mul]; rfl

/-- This single face contains the support of the sector. -/
theorem face [FourierTheory] (hy : r.line y) {b z} (n : y b z ≠ 0) :
    z.2.2 ∈ c.face r.key := by
  have g := r.pale.coat hy.1
  obtain ⟨i, hi, e⟩ := witness (r.pale.crew.good hy.1) g.loop n
  have t : u.coeff y i ≠ 0 := fun d => e (by rw [d]; rfl)
  rw [← (hy.2.like hi t).face c ((g.modes i hi t).1.trans r.wh.symm)]
  exact g.face i (r.active hy i hi t) b z e

variable [Finite α] [∀ a, Finite (ι a)] [Finite ρ]
  [FourierTheory] [IntegrationTheory] [HullTheory] [ArcTheory]
  [ChirpPair.CloudTheory]

theorem pale_line : c.Pale u η r.line := r.pale.modes _

/-- Arrays of opportunity values, as seen from the sector. -/
def box : r.cipher.VType where
  carrier := {t | ∃ w, r.line w ∧ ∀ p, r.mark w p = t p}
  zero_mem' := ⟨_, r.pale_line.crew.zero, fun p => by rw [mark, Stop.coeff_zero]; rfl⟩
  add_mem' := by
    rintro _ _ ⟨_, hy, ey⟩ ⟨_, hz, ez⟩
    refine ⟨_, r.pale_line.crew.add hy hz, fun p => ?_⟩
    rw [mark, Stop.coeff_add, Pi.add_apply, Pi.add_apply, Pi.add_apply, ← ey, ← ez]
    rfl
  smul_mem' := by
    rintro a _ ⟨_, hy, ey⟩
    refine ⟨_, r.pale_line.crew.smul a hy, fun p => ?_⟩
    rw [mark, Stop.coeff_smul, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, ← ey]
    rfl

open Lyre.Cipher

theorem mult {f} (h : c.Coupon r.key f) :
    MultK r.box (fun p => f p.a) := by
  obtain ⟨a, ha, e⟩ := h
  rintro _ ⟨_, hy, ey⟩
  refine ⟨_, r.pale_line.crew.mul ha hy, fun p => ?_⟩
  rw [mark_mul, ey, r.loc, e p.a (r.here p)]

/-- The geometric series argument on a sector. -/
theorem inverse [GenericTheory] {f} (h : c.Coupon r.key f)
    {q} (hq : 0 < q) (d : ∀ a ∈ c.patches r.key, Price q (1 - f a)) :
    MultK r.box (fun p => (f p.a)⁻¹) := by
  obtain ⟨a, ha, e⟩ := h
  rintro _ ⟨w, hy, ey⟩
  have close b z (n : w b z ≠ 0) : Price q (1 - a b z.2) := by
    obtain ⟨j, hj, loc⟩ := r.has.cover (r.face hy n)
    rw [← Prod.eta (p := z.2), ← loc, e j hj]
    simpa using (d j hj).ofK
  refine ⟨_, small_inv r.pale_line.crew r.framed.basis.toCoeffs hy ha hq close, fun p => ?_⟩
  rw [mark_mul, ey, r.loc, Pi.inv_apply, Pi.inv_apply, e p.a (r.here p), ← KC.ofK_inv]

private theorem change_mult {a b : r.Stamp → K}
    (h : MultK r.box a) (e : ∀ p, a p = b p) :
    MultK r.box b := funext e ▸ h

theorem inv_square [GenericTheory] (n : ¬r.cipher.Sec) :
    MultK r.box (fun p => p.q⁻¹) := by
  let g := c.kit.q (score r.key)
  let d := c.kit.flat (score r.key)
  have t : (score r.key).sec = false :=
    Bool.eq_false_iff.mpr (fun h => n (fun i => i.like.sec.trans h))
  have s a ha : d ≠ 0 ∧ Price c.skin.fee (g a / d - 1) :=
    ((r.framed.issued.responds _ r.has).free a ha).perturbed t
  have h : MultK r.box (fun p => (g p.a * d⁻¹)⁻¹) :=
    r.inverse ((r.framed.square r.has).mul r.framed (.const r.framed _))
      r.framed.issued.fee (fun a ha => by
        rw [← div_eq_mul_inv, ← neg_sub]
        exact (s a ha).2.neg)
  refine r.change_mult (h.mul (.const d⁻¹)) ?_
  intro p
  change (g p.a * d⁻¹)⁻¹ * d⁻¹ = (c.kit.q (score p.i.k) p.a)⁻¹
  rw [mul_inv, mul_assoc, inv_inv, mul_inv_cancel₀ (s _ (r.here p)).1, mul_one,
    p.i.like.q]

private def first (b : β) : r.Entry :=
  ⟨r.key, r.has, rfl, .refl _, b, 0, 0⟩

private theorem harmonic (b : β) (h)
    (n : ∀ i, (r.cipher.r i h).play ∧ h ∉ (r.cipher.r i).pegs) :
    MultK r.box (fun p => (p.r.mask h)⁻¹) := by
  rintro _ ⟨w, hy, ey⟩
  obtain ⟨_, vw, s, e⟩ := r.pale.recip hy.1 hy.2 (n (r.first b)).2
  refine ⟨_, ⟨vw, s⟩, fun p => ?_⟩
  rw [mark, e p.i.k p.i.has.1, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, ← KC.ofK_inv]
  exact congrArg (_ * ·) (ey p)

private theorem torque (b : β) (s : r.cipher.Sec)
    (n : ∀ i, r.cipher.η i ≠ 0)
    (d : ∀ i, (r.cipher.r i).driver = none) :
    MultK r.box (fun p => (p.η * p.kit.torque p.h p.a)⁻¹) := by
  let i := r.first b
  have h := r.mult ((r.framed.paid _ r.has).torque (s i) (n i) (d i))
  refine r.change_mult ((MultK.const (whistle r.key)⁻¹).mul h) (fun p => ?_)
  change _ = (whistle p.i.k * c.kit.torque (score p.i.k).anchor p.a)⁻¹
  rw [mul_inv, p.i.eq, p.i.like.anchor]

/-- This verifies all multipliers for the cipher. -/
theorem keys [GenericTheory] (b : β) : Keys r.box := by
  suffices KeysBase r.box from this.keys r.issued r.static
  have P := r.framed.paid _ r.has
  have jac (p : r.Stamp) : c.b.jac (score r.key).anchor p.a = p.jac := by
    rw [← p.i.like.anchor]; rfl
  have fr (p : r.Stamp) : c.kit.frame (score r.key) p.a = p.frame := by
    unfold Kit.frame Kit.wing
    rw [← p.i.like.anchor]; rfl
  have low (p : r.Stamp) : c.kit.lower (score r.key) p.a = p.lower := by
    unfold Kit.lower Kit.upper
    rw [fr]; rfl
  have q (p : r.Stamp) : c.kit.quarter (score r.key) p.a = p.quarter := by
    unfold Kit.quarter; rw [low]; rfl
  exact {
    cut := r.change_mult (r.mult P.cut) (fun p => congrArg c.kit.cut (r.loc p).symm)
    jac i j := r.change_mult (r.mult (P.jac i j)) (fun p => by rw [jac])
    inv i j := r.change_mult (r.mult (P.inv i j)) (fun p => by rw [jac])
    det := r.change_mult (r.mult P.det) (fun p => by rw [jac])
    frame i j := r.change_mult (r.mult (P.frame i j)) (fun p => by rw [fr])
    lower i j := r.change_mult (r.mult (P.lower i j)) (fun p => by rw [low])
    quarter := r.change_mult (r.mult P.quarter) q
    quarterInv := r.change_mult (r.mult P.quarterInv) (fun p => by rw [q])
    sq := r.inv_square
    harmonic := r.harmonic b
    torque := r.torque b
  }

theorem stream [Axis.RingTheory] (a : c.Blue u η V) (b : β) :
    Cipher.Stream r.box := by
  rintro p o f ⟨_, hy, ey⟩
  obtain ⟨_, vz, s, d⟩ := a.stream _ _ r.has r.wh (p (r.first b)) rfl _ hy.1 hy.2 o
  refine ⟨_, ⟨vz, s⟩, ?_⟩
  rintro ⟨i, t, ht⟩
  rw [mark]
  refine (d i.k i.has i.eq i.like _ ht i.b i.θ i.v).trans ?_
  exact carry_congr r.framed.issued i.has (p i)
    (fun x hx => ey ⟨i, x, hx⟩) o ht

end Strike

/-! ## Playing on the whole packet -/

def Present (c : Console m β ρ) (u : Stop m ι) (η : K) (y : Sheet β ι ρ) : Prop :=
  ∀ k, CartInt k → ∀ b z, u.coeff y k b z ≠ 0 →
    c.Has k ∧ whistle k = η ∧ z.2.2 ∈ c.face k

section Scalar

variable {y : Sheet β ι ρ}

theorem Pale.present (v : c.Pale u η V) (hy : c.On u V y) : c.Present u η y := by
  intro k hk b z n
  have nk : u.coeff y k ≠ 0 := fun e => n (by rw [e]; rfl)
  have t := hy.2 k hk nk
  exact ⟨t, ((v.coat hy.1).modes k hk nk).1, (v.coat hy.1).face k t b z n⟩

private theorem Present.some (h : c.Present u η y) (hk : CartInt k) (n : u.coeff y k ≠ 0) :
    c.Has k ∧ whistle k = η ∧ Nonempty β := by
  contrapose! n
  funext b z
  by_contra p
  have t := h k hk b z p
  exact (n t.1 t.2.1).false b

variable [Finite α] [∀ a, Finite (ι a)] [Finite ρ]
  [FourierTheory] [IntegrationTheory] [HullTheory] [ArcTheory]
  [ChirpPair.CloudTheory] [ClockTheory]

theorem Strike.heard (r : c.Strike u η V) (hy : V y) :
    r.mark y ∈ r.box := by
  obtain ⟨_, vw, s, e⟩ := r.pale.project r.framed hy r.key
  exact ⟨_, ⟨vw, s⟩, fun p => by rw [mark, e p.i.k p.i.has.1 p.i.like]; rfl⟩

theorem Pale.hear (v : c.Pale u η V) (f : c.Framed) (g : Good y) (l : u.Loop y)
    (h : c.Present u η y)
    (p : ∀ (r : c.Strike u η V), β → r.mark y ∈ r.box) :
    c.On u V y := by
  refine ⟨v.decode f g l ?_, fun _ hk n => (h.some hk n).1⟩
  intro k hk n
  obtain ⟨t, e, ⟨b⟩⟩ := h.some hk n
  let r : c.Strike u η V := ⟨f, v, k, t, e⟩
  obtain ⟨w, hw, eq⟩ := p r b
  have a := v.present ⟨hw.1, r.active hw⟩
  refine ⟨w, hw.1, fun i hi q => ?_⟩
  funext b z
  rcases z with ⟨θ, z, x⟩
  by_cases u' : c.Has i ∧ whistle i = η ∧ x ∈ c.face i
  · obtain ⟨d, hd, rfl⟩ := u'.1.cover u'.2.2
    exact eq ⟨⟨i, u'.1, u'.2.1.trans e.symm, q, b, θ, z⟩, d, hd⟩
  · exact (not_ne_iff.mp (fun n => u' (a i hi b _ n))).trans
      (not_ne_iff.mp (fun n => u' (h i hi b _ n))).symm

end Scalar

open Axis

abbrev entry (y : MFields β ι ρ) (i j : Fin 4) : Sheet β ι ρ :=
  fun b z => y b z i j

/-- Unfold to work with all spectators as parameters at once. -/
def tray (u : Stop m ι) (y : MFields β ι ρ) (b : β) :
    Tone m × (Clocks ι × (ρ → K)) × K4 → KM :=
  fun z => y b (u.set z.2.1.1 z.1, z.2.1.2, z.2.2)

/-- One mode and one choice of spectators. -/
def note (u : Stop m ι) (y : MFields β ι ρ) (k : Tone m) (b : β)
    (d : Clocks ι × (ρ → K)) : MF :=
  fun x => Clock.mode (tray u y b) k (d, x)

theorem tray_play (L : Kernel (Fin (dim m))) (y : MFields β ι ρ) (b) :
    tray u (u.play L y) b = Lyre.play L (tray u y b) := by
  funext z
  change u.view (u.play L y) b z.2.1.1 z.2.1.2 (z.1, z.2.2) = _
  rw [u.view_play]
  rfl

theorem note_entry (y : MFields β ι ρ) (b d x i j) :
    note u y k b d x i j = u.coeff (entry y i j) k b (d.1, d.2, x) :=
  Clock.mode_entry (tray u y b) k (d, x) i j

structure Plays (c : Console m β ρ) (u : Stop m ι) (η : K)
    (y : MFields β ι ρ) : Prop where
  band (b) : Clock.Band {k | c.Has k ∧ whistle k = η} (tray u y b)
  face (k : Tone m) : c.Has k → ∀ b d, c.plan.OnFace k (note u y k b d)

variable {y : MFields β ι ρ}

theorem Pale.plays (v : c.Pale u η V) (f : c.Framed) (hy : c.Part u V y) :
    c.Plays u η y where
  band b :=
    { lifts := .matrix fun i j => (v.crew.lifts (hy i j).1 b).comp
        (.pair (u.liftsOn_set LiftsOn.id.snd.fst.fst LiftsOn.id.fst)
          (.pair LiftsOn.id.snd.fst.snd LiftsOn.id.snd.snd))
        (fun _ _ => trivial)
      periodic := fun z ξ k hk => Matrix.ext fun i j =>
        (v.coat (hy i j).1).loop b (z.1.1, z.1.2, z.2) ξ k hk
      spectrum := by
        intro k hk n
        funext z
        ext i j : 1
        change note u y k b z.1 z.2 i j = 0
        rw [note_entry]
        by_contra p
        have t := v.present (hy i j) k hk b _ p
        exact n ⟨t.1, t.2.1⟩ }
  face k hk b d x hx := by
    refine ⟨c.skin.width (score k) (whistle k), ?_⟩
    intro z hz
    show note u y k b d z = 0
    ext i j : 1
    rw [note_entry]
    by_contra n
    have t := (v.present (hy i j) k hk.1 b _ n).2.2
    exact hx ((f.issued.responds k hk).face t (by rw [disc_eq hz]; exact mem_disc_self))

namespace Plays

variable (p : c.Plays u η y)
include p

theorem good (i j) : Good (entry y i j) := by
  intro b
  refine (((p.band b).lifts.entry i j).comp (f := fun z : Site ι ρ =>
      (u.dialAt z.1, (z.1, z.2.1), z.2.2))
    (.pair (u.liftsOn_dialAt LiftsOn.id.fst)
      (.pair (.pair LiftsOn.id.fst LiftsOn.id.snd.fst) LiftsOn.id.snd.snd))
    (fun _ _ => trivial)).congr ?_
  intro z _
  simp only [tray, Stop.set_dialAt]

theorem loop (i j) : u.Loop (entry y i j) :=
  fun b z ξ k hk => congrArg (fun a : KM => a i j)
    ((p.band b).periodic ((z.1, z.2.1), z.2.2) ξ k hk)

theorem present (i j) : c.Present u η (entry y i j) := by
  intro k hk b z n
  have ne : note u y k b (z.1, z.2.1) z.2.2 ≠ 0 := by
    intro e
    exact n ((note_entry y b (z.1, z.2.1) z.2.2 i j).symm.trans
      (congrArg (fun a : KM => a i j) e))
  have t : c.Has k ∧ whistle k = η :=
    by_contra fun h => ne (congrFun ((p.band b).spectrum k hk h) _)
  refine ⟨t.1, t.2, ?_⟩
  by_contra hx
  exact ne ((p.face k t.1 b _).eq_zero hx)

omit p in
private theorem bounded (f : c.Framed) :
    Clock.Bounded {k | c.Has k ∧ whistle k = η} := by
  obtain ⟨r, h⟩ := f.issued.calibrated.bounded
  exact ⟨r, fun k hk => h k hk.1.mem⟩

variable [ClockTheory]
  {L : Kernel (Fin (dim m))}

theorem lifts_note (k b d) : Lifts (note u y k b d) :=
  (ClockTheory.lifts_mode (p.band b).lifts k).comp (.pair (.const _) .id) (fun _ _ => trivial)

theorem response (f : c.Framed) (l : Nylon L) (hk : CartInt k) (b d) :
    note u (u.play L y) k b d = L k (note u y k b d) := by
  unfold note
  rw [tray_play, l.mode (p.band b) (bounded f) hk]
  rfl

theorem play (f : c.Framed) (l : Nylon L)
    (a : ∀ k, c.Has k → ∀ z, c.plan.OnFace k z → Lifts z →
      c.plan.OnFace k (L k z)) :
    c.Plays u η (u.play L y) where
  band b := by rw [tray_play]; exact l.band (p.band b) (bounded f)
  face k hk b d := by
    rw [p.response f l hk.1]
    exact a k hk _ (p.face k hk b d) (p.lifts_note k b d)

end Plays

namespace Strike

variable (r : c.Strike u η V)

def test (y : MFields β ι ρ) (i : r.Entry) : MF :=
  note u y i.k i.b (i.θ, i.v)

private theorem test_entry (p : r.Stamp) (i j) :
    r.test y p.i p.x i j = r.mark (entry y i j) p :=
  note_entry ..

end Strike

variable [Finite α] [∀ a, Finite (ι a)] [Finite ρ]
  [FourierTheory] [IntegrationTheory] [HullTheory] [ArcTheory]
  [ChirpPair.CloudTheory] [ClockTheory]

open Lyre.Cipher

private theorem play (v : c.Pale u η V) (f : c.Framed)
    {L : Kernel (Fin (dim m))} (l : Nylon L)
    (a : ∀ k, c.Has k → ∀ z, c.plan.OnFace k z → Lifts z →
      c.plan.OnFace k (L k z))
    (act : ∀ (r : c.Strike u η V), β → ∀ z, Test r.box z → (∀ i, Lifts (z i)) →
      Test r.box (fun i => L i.k (z i)))
    (hy : c.Part u V y) :
    c.Part u V (u.play L y) := by
  have p := v.plays f hy
  have o := p.play f l a
  intro i j
  apply v.hear f (o.good i j) (o.loop i j) (o.present i j)
  intro r b
  have t : Test r.box (r.test y) := by
    intro i j
    dsimp only
    simp only [r.test_entry]
    exact r.heard (hy i j).1
  have e : r.test (u.play L y) = fun k => L k.k (r.test y k) :=
    funext fun k => p.response f l k.has.1 k.b _
  have t' : Test r.box (r.test (u.play L y)) :=
    e.symm ▸ act r b _ t (fun _ => p.lifts_note ..)
  simpa only [r.test_entry] using t' i j

variable [GenericTheory]

theorem Pale.buzz (v : c.Pale u η V) (f : c.Framed) (w : c.Wired)
    (hy : c.Part u V y) : c.Part u V (u.play c.kit.buzz y) := by
  refine play v f w.buzz ?_ (fun r b _ t _ => (r.keys b).buzz r.issued t) hy
  intro k hk z g _ x hx
  refine (g x hx).mono ?_
  intro d (n : z d = 0)
  show c.kit.buzz k z d = 0
  calc
    _ = c.kit.buzz k 0 d := by unfold Kit.buzz Kernel.localOp; rw [n]; rfl
    _ = 0 := by rw [(w.buzz.linear k hk.1).map_zero]; rfl

theorem Blue.full [RingTheory] (v : c.Blue u η V) (f : c.Framed) (w : c.Wired) :
    c.Full u V where
  C := play v.toPale f w.C
    (fun k hk _ g l => (f.issued.calibrated.respects k hk g l).1)
    (fun r b _ t l => (r.keys b).run r.issued (r.stream v b) t l .C)
  T := play v.toPale f w.T
    (fun k hk _ g l => (f.issued.calibrated.respects k hk g l).2)
    (fun r b _ t l => (r.keys b).run r.issued (r.stream v b) t l .T)

end Console

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Octave
