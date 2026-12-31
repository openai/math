module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Maker.Sig

/-!
# Offering a node

Place one node (across a whole table) with earlier rays available.
Combines

* the node test,
* payment offers made up of cut contributions (approximations
  to incoming phases), cash and carry to the older ray,
* extra offsets to be tested (older rays),
* screen and storm tests,
* velocity boxes from the geometric placement.

Produces new packets observable in the atlas. Geometry of the boxes
is external to this local construction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Maker

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide G.Head

variable [Request] [Design] [Forecast] [Zoom]

open Atlas Place.Bazaar Voltage
open scoped Matrix

variable {b : Book}

/-! ## Order -/

section
omit [Zoom]
variable {m : Menu} {n n' : Node m}

/-- A rank for ordering nodes in a job. -/
def rank (n : Node m) :=
  n.date.val * Fintype.card (Node m) + (Fintype.equivFin _ n).val

def Older (n' n : Node m) : Prop :=
  n'.job = n.job ∧ rank n' < rank n

lemma rank_lt (h : n'.date < n.date) : rank n' < rank n := by
  have g := Nat.mul_le_mul_right (Fintype.card (Node m))
    (show n'.date.val+1 ≤ n.date.val from h)
  rw [Nat.succ_mul] at g
  exact (Nat.add_lt_add_left (Fintype.equivFin _ n').isLt _).trans_le
    (g.trans (Nat.le_add_right ..))

lemma rank_inj : Function.Injective (rank (m := m)) := by
  intro n n' e
  have ed : n.date = n'.date := by
    rcases lt_trichotomy n.date n'.date with h|h|h
    · exact ((rank_lt h).ne e).elim
    · exact h
    · exact ((rank_lt h).ne e.symm).elim
  rw [rank, rank, ed] at e
  exact (Fintype.equivFin _).injective (Fin.ext (Nat.add_left_cancel e))

lemma Older.date (h : Older n' n) : n'.date ≤ n.date :=
  le_of_not_gt fun k => h.2.not_gt (rank_lt k)

lemma Older.trans {n''} (h : Older n'' n') (g : Older n' n) : Older n'' n :=
  ⟨h.1.trans g.1, h.2.trans g.2⟩

lemma rank_order (hj : n'.job = n.job) (hne : n' ≠ n) : Older n' n ∨ Older n n' :=
  (lt_or_gt_of_ne (rank_inj.ne hne)).imp (fun h => ⟨hj, h⟩) (fun h => ⟨hj.symm, h⟩)

lemma prev_older {u} (hu : n.prev? = some u) : Older u.1.node n :=
  ⟨prev_job hu, rank_lt (Node.prior_lt hu)⟩

lemma copied_date {e : Ask m} {r} (hr : e.copy? = some r) : r.node.date < e.node.date := by
  obtain ⟨_, hu, rfl⟩ := copied hr
  exact Node.prior_lt hu

lemma copied_older {e : Ask m} {r} (hr : e.copy? = some r) : Older r.node e.node := by
  obtain ⟨_, hu, rfl⟩ := copied hr
  exact prev_older hu

abbrev Past (n : Node m) := {r : Ray m // Older r.node n}

end

/-! ## Carrying and packing the chirp -/

open MvPolynomial

section
omit [Forecast]

/-- Add the chirps at retained orders. -/
def blend (τ : K) : Song.Line K →ₗ[K] Glass.XS K where
  toFun u := ∑ k ∈ Finset.Icc 1 height, τ^k • u k
  map_add' := by intros; simp [smul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro c u
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl (fun k _ => smul_comm _ c _)

lemma blend_congr (τ) {u v : Song.Line K} (h : ∀ k, 1 ≤ k → k ≤ height → u k = v k) :
    blend τ u = blend τ v :=
  Finset.sum_congr rfl (fun k hk =>
    congrArg _ (h k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2))

omit [Zoom] in
lemma freq_pos : 0 < Rung.freq := by eprice []

/-- Insert a chirp at order freq. -/
def insertChirp (τ : K) (p : Glass.XS K) : Song.Line K :=
  fun k => if k = Rung.freq then (τ^k)⁻¹ • p else 0

lemma blend_insert {τ} (hz : τ ≠ 0) (p) : blend τ (insertChirp τ p) = p := by
  have h : Rung.freq ∈ Finset.Icc 1 height :=
    Finset.mem_Icc.mpr ⟨freq_pos, by unfold height; omega⟩
  simp [blend, insertChirp, h, smul_smul, hz]

end

variable {m : Menu}

lemma chirp (τ) (l : Line m) : blend τ l.curve = l.chirp τ :=
  total τ l

/-- Pack the payments of a Kays table as signatures. -/
def package {n : Node m} (q : Kays n) (τ ω : K) (k : Index m) (e : Edge n.kind) : Sig :=
  (ω • q.mom k e, ω • blend τ (q.curve k e), ![q.a k e, 0, q.u k e, q.s k e])

lemma axial_package {n : Node m} (q : Kays n) (τ ω k e) :
    axial τ (package q τ ω k e) =
      ω * (q.mom k e 0 + τ^3*q.mom k e 1) / τ^13 + q.a k e := by
  simp [package, axial]
  ring

lemma paid {n : Node m} {q : Kays n} {L τ ω coin}
    (hp : q.Paid L τ ω coin) (k e) :
    dims.bill (fun i => key τ ω (L i) k) e = package q τ ω k e := by
  have ch : dims.bill (fun i => (L i).level k • (L i).chirp τ) e =
      blend τ (q.curve k e) := by
    simp only [← chirp, ← map_smul, Dim.bill, ← map_sum]
    apply blend_congr
    intro d hd hd'
    simpa only [Dim.bill, Finset.sum_apply, Pi.smul_apply] using hp.curve k e hd hd'
  simp only [Dim.bill, package, key, ← hp.mom, ← hp.a, ← hp.u, ← hp.s, ← ch]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [Prod.fst_sum, mul_smul, Finset.smul_sum]
  · simp only [Prod.snd_sum, Prod.fst_sum, mul_smul, Finset.smul_sum]
  · funext j; fin_cases j <;> simp [Prod.snd_sum, Finset.sum_apply]

/-! ## Kays

Choice of all right-hand sides for the chirp, momentum and shear
payments in the test. All signatures are absolute (total, physical);
Kays divides chirp and momentum by the node frequency.
-/

abbrev Voices (b : Book) := Ray b.page → Line b.page

def bid (p : Voices b) (n : Node b.page) : Chit b.page K :=
  n.prev?.elim 0 (fun u => (p u.1).level)

lemma bid_copied {e : Ask b.page} {r} (hr : e.copy? = some r) (p) :
    bid p e.node = (p r).level := by
  obtain ⟨_, hu, rfl⟩ := copied hr
  rw [bid, hu]
  rfl

/-- Portion of the signature due which can occur only on copy digits
at the Cut root. -/
def gift (d : Reward m) (e : Ask m) (k : Index m) :=
  d.sig (e.invoice (chip k))

section
variable (a : Atlas b) (n : Node b.page)

/-- Old ray's frequency relative to the current node. -/
def rate (r : Ray b.page) := b.boost r.node.date / b.boost n.date

def bidVector (p : Voices b) (e : Edge n.kind) : KV 4 × Song.Line K :=
  (n.ask e).copy?.elim 0 (fun r => rate n r • ((p r).momentum, (p r).curve))

def share (c : a.Cell) (p : Voices b) (k : Index b.page) (e : Edge n.kind) : KV 4 :=
  ![if k = (n.date, .cash) then a.currency c else 0, 0, 0, 0] + (carry a p (n.ask e) k).2.2

/-- Offers for a Test placement. -/
def offers (c : a.Cell) (p : Voices b) (d : Reward b.page) : Kays n where
  cutMom u e := (a.freq n)⁻¹ • (gift d (n.ask e) (n.date, u)).1
  cutChirp u e := (a.freq n)⁻¹ •
    insertChirp a.lamp.τ (gift d (n.ask e) (n.date, u)).2.1
  bid := bid p n
  bidMom e := (bidVector n p e).1
  bidChirp e := (bidVector n p e).2
  a k e := share a n c p k e 0
  u k e := share a n c p k e 2
  s k e := share a n c p k e 3

lemma rate_eq (r) : a.freq n * rate n r = a.freq r.node := by
  unfold rate freq
  field_simp [(Maker.boost n.date).2.ne_zero]

lemma bid_mom (p k e) :
    a.freq n • bid p n k • (bidVector n p e).1 =
      (carry a p (n.ask e) k).1 := by
  unfold carry bidVector
  cases hr : (n.ask e).copy? with
  | none => simp
  | some r =>
    rw [show bid p n = _ from bid_copied hr p]
    change _ • _ • rate n r • _ = _
    rw [smul_comm _ (rate n r), ← mul_smul, rate_eq, ← mul_smul]
    rfl

lemma bid_chirp (p k e) :
    a.freq n • blend a.lamp.τ (bid p n k • (bidVector n p e).2) =
      (carry a p (n.ask e) k).2.1 := by
  unfold carry bidVector
  cases hr : (n.ask e).copy? with
  | none => simp
  | some r =>
    rw [show bid p n = _ from bid_copied hr p]
    change _ • blend _ (_ • rate n r • (p r).curve) = _
    rw [smul_comm _ (rate n r), map_smul, map_smul, chirp,
      ← mul_smul, rate_eq, ← mul_smul]
    rfl

lemma share_pack (c p d k e) :
    let q := offers a n c p d
    ![q.a k e, 0, q.u k e, q.s k e] = share a n c p k e := by
  funext j
  fin_cases j <;> try rfl
  change 0 = 0 + (carry a p (n.ask e) k).2.2 1
  rw [zero_add]
  unfold carry
  cases (n.ask e).copy? <;> rfl

end

variable [FrameTheory] {i : Program b} {a : Atlas b} {c : a.Cell}
  {n : Node b.page} {d : Reward b.page} {p : Voices b}

/-- Setting for one active cell. -/
structure Supply (i : Program b) (a : Atlas b) (n : Node b.page) (c : a.Cell)
    (p : Voices b) (d : Reward b.page) : Prop extends Stage i a, Promised i a c n.job d where
  past (r : Ray b.page) : Older r.node n → Tuned a c r (p r)

lemma Stage.freq_ne (h : Stage i a) (n) : a.freq n ≠ 0 :=
  mul_ne_zero h.tariff.base.low.ne_zero (boost _).2.ne_zero

lemma Stage.inv_freq (h : Stage i a) (n) : Price (Rung.freq*b.d) (a.freq n)⁻¹ := by
  simpa [freq] using (h.tariff.base.low.mul (h.tariff.boost_low n.date)).inv

namespace Supply

section
variable [Wire] (h : Supply i a n c p d)
include h

lemma zero (u e) (hn : ¬ (n.kind = .cut ∧ Kays.Mark u)) :
    (offers a n c p d).cutMom u e = 0 ∧ (offers a n c p d).cutChirp u e = 0 := by
  have hz := h.sig_void (n.ask e) (n.date,u) (fun k => hn k.2)
  simp only [offers, gift, hz]
  constructor
  · simp
  · funext k
    simp [insertChirp]

lemma cut_mom (k : Index b.page) (e) :
    a.freq n • (if k.1 = n.date then (offers a n c p d).cutMom k.2 e else 0) =
    (gift d (n.ask e) k).1 := by
  split
  · next hk =>
    simp only [offers, smul_inv_smul₀ (h.freq_ne n)]
    rw [← hk, Prod.eta]
  · next hk =>
    rw [smul_zero, gift, h.sig_void _ k (fun k => hk k.1)]
    rfl

lemma cut_chirp (k : Index b.page) (e) :
    a.freq n • blend a.lamp.τ
      (if k.1 = n.date then (offers a n c p d).cutChirp k.2 e else 0) =
    (gift d (n.ask e) k).2.1 := by
  split
  · next hk =>
    simp only [offers, map_smul, smul_inv_smul₀ (h.freq_ne n),
      blend_insert h.clear.pos.ne']
    rw [← hk, Prod.eta]
  · next hk =>
    rw [map_zero, smul_zero, gift, h.sig_void _ k (fun k => hk k.1)]
    rfl

lemma target (k e) :
    package (offers a n c p d) a.lamp.τ (a.freq n) k e =
      due a c d ((n.ask e).invoice (chip k)) + carry a p (n.ask e) k := by
  rw [package, h.due_chip, Kays.mom, Kays.curve, share_pack, smul_add, map_add,
    smul_add, h.cut_mom, h.cut_chirp]
  simp only [offers, bid_mom, bid_chirp]
  rfl

lemma lattice (k e) :
    let q := offers a n c p d
    let τ := a.lamp.τ
    IntK ((a.freq n * (q.mom k e 0 + τ^3*q.mom k e 1) / τ^13 + q.a k e) / a.currency c) := by
  dsimp only
  rw [← axial_package, h.target, map_add, add_div]
  refine (h.due_lattice (h.currency_ne c) _ _).add ?_
  unfold carry
  cases hr : (n.ask e).copy? with
  | none => simp
  | some r => exact (h.past _ (copied_older hr)).lattice k

lemma bond {L coin} (hp : (offers a n c p d).Paid L a.lamp.τ (a.freq n) coin) :
    Bond a c d p L :=
  fun k e => (paid hp k e).trans (h.target k e)

end
end Supply

/-! ## Size and support of offers -/

section
omit [FrameTheory]

lemma rate_exact (n : Node b.page) (r) :
    Price (((n.date.val : ℝ) - r.node.date.val) * b.i 16) (rate n r) := by
  unfold rate Book.boost
  exact ((ExactPrice.mon _).price.div (ExactPrice.mon _).low).mono (by linarith only)

lemma rate_small (r : Ray b.page) (hr : r.node.date < n.date) :
    Price (b.i 16) (rate n r) := by
  apply (rate_exact n r).mono
  have h : (r.node.date.val : ℝ) + 1 ≤ n.date.val := by
    exact_mod_cast (show r.node.date.val + 1 ≤ n.date.val from hr)
  exact le_mul_of_one_le_left (i_pos _).le (by linarith only [h])

lemma rate_bound (r : Ray b.page) (hr : Older r.node n) : Price 0 (rate n r) :=
  (rate_exact n r).mono (mul_nonneg
    (sub_nonneg.mpr (by exact_mod_cast (show r.node.date.val ≤ n.date.val from hr.date)))
    (i_pos _).le)

/-- The reward is entirely affordable at all dates. -/
lemma affordable :
    b.i 40 ≤ Rung.freq*b.d + budget b ∧
    b.i 40 ≤ Rung.freq*b.d + (-(Rung.freq*(b.d/5)) + budget b) := by
  unfold budget
  have hd : b.i 40 ≤ b.d/100 := by eprice [b.yr.pos]
  have gf : b.d ≤ Rung.freq*b.d :=
    le_mul_of_one_le_left d_pos.le (by exact_mod_cast freq_pos)
  constructor <;> linarith only [hd, gf, d_pos (b := b)]

lemma no_bid {e : Edge n.kind} (he : ¬ dims.Feature e) :
    bidVector n p e = 0 := by
  have hx : (n.ask e).copy? = none := ite_eq_right he
  rw [bidVector, hx]
  rfl

lemma no_share (c) (k) {e} (he : ¬ dims.Feature e) :
    share a n c p k e = ![if k = (n.date, .cash) then a.currency c else 0, 0, 0, 0] := by
  have hx : (n.ask e).copy? = none := ite_eq_right he
  simp [share, carry, hx]

end

namespace Supply
variable (h : Supply i a n c p d)
include h

lemma cut_price (u e) : Price (b.i 40) ((offers a n c p d).cutMom u e) :=
  ((h.inv_freq n).smul ((h.bounty _).mom (request_price _ _))).mono affordable.1

lemma cut_curve (u e k) :
    let P := (offers a n c p d).cutChirp u e k
    P.totalDegree ≤ Song.cap k ∧ ∀ v, Price (b.i 40) (P.coeff v) := by
  simp only [offers, insertChirp, gift, Pi.smul_apply]
  split
  · next hk =>
    subst k
    refine ⟨(totalDegree_smul_le ..).trans
      ((totalDegree_smul_le ..).trans (h.bounty _).degree), fun v => ?_⟩
    rw [coeff_smul, coeff_smul]
    exact ((h.inv_freq n).smul (((h.clear.price.pow _).inv.price).smul
      ((h.bounty _).poly (request_price _ _) v))).mono affordable.2
  · simp

lemma early (k) (hk : n.date ≤ k.1) : bid p n k = 0 := by
  unfold bid
  cases hr : n.prev? with
  | none => rfl
  | some u =>
    exact ((h.past _ (prev_older hr)).visible k
      (fun hv => ((Node.prior_lt hr).trans_le hk).not_ge hv.1)).1

lemma bid_bound : Price 0 (bid p n) := by
  unfold bid
  cases hr : n.prev? with
  | none => exact Price.zero
  | some u => exact (h.past _ (prev_older hr)).level

lemma bid_price (e) : Price (0.5*b.i 16) (bidVector n p e).1 := by
  unfold bidVector
  cases hr : (n.ask e).copy? with
  | none => exact Price.zero
  | some r =>
    exact ((rate_small _ (copied_date hr)).smul (h.past _ (copied_older hr)).momentum).mono
      (by eprice [b.yr.pos])

lemma bid_curve (e) {k} (hk : 1 ≤ k) (hk' : k ≤ height) :
    let P := (bidVector n p e).2 k
    P.totalDegree ≤ Song.cap k ∧ ∀ v, Price (0.5*b.i 16) (P.coeff v) := by
  unfold bidVector
  cases hr : (n.ask e).copy? with
  | none => simp
  | some r =>
    have g := (h.past _ (copied_older hr)).curve hk hk'
    refine ⟨(totalDegree_smul_le ..).trans g.1, fun v => ?_⟩
    change Price _ (AddMonoidAlgebra.coeff (rate n r • _) v)
    rw [coeff_smul]
    exact ((rate_small _ (copied_date hr)).smul (g.2 v)).mono (by eprice [b.yr.pos])

lemma share_zero (k) (hk : n.date ≤ k.1) (hcash : k ≠ (n.date, .cash)) (e) :
    share a n c p k e = 0 := by
  rw [share, ite_eq_right hcash]
  have hc : carry a p (n.ask e) k = 0 := by
    unfold carry
    cases hr : (n.ask e).copy? with
    | none => rfl
    | some r =>
      exact (h.past _ (copied_older hr)).key_zero
        (fun hv => ((copied_date hr).trans_le hk).not_ge hv.1) _ _
  simp [hc]

lemma carry_price (k e u) :
    Price (b.i 16) ((carry a p (n.ask e) k).2.2 u / b.boost n.date) := by
  unfold carry
  cases hr : (n.ask e).copy? with
  | none => simp
  | some r =>
    let x := (strike a r (p r) k).2.2 u
    change Price _ (x / _)
    have g := h.past _ (copied_older hr)
    have hx : Price 0 (x / b.boost r.node.date) := by
      unfold x
      fin_cases u
      · exact g.shearA k
      · simp [strike, key]
      · exact g.shearX k
      · exact g.shearS k
    simpa only [rate, div_mul_div_cancel₀ (boost r.node.date).2.ne_zero, zero_add] using
      hx.mul (rate_small _ (copied_date hr))

lemma share_price (k e u) :
    Price (0.5*b.i 16) (share a n c p k e u / b.boost n.date) := by
  rw [share, Pi.add_apply, add_div]
  refine Price.add ?_ ((h.carry_price k e u).mono (by eprice [b.yr.pos]))
  have cash : Price (-b.i 0) (if k = (n.date, .cash) then a.currency c else 0) := by
    split
    · exact h.currency_price _
    · exact Price.zero
  exact (((price4 cash .zero .zero .zero).apply u).div (boost _).2).mono
    (by eprice [b.yr.pos])

variable [Wire]

lemma valid : Kays.Valid b (offers a n c p d) a.lamp.τ (a.freq n)
    (a.currency c) (a.currency c) where
  cut_zero := h.zero
  cut_price u e := (h.cut_price u e).apply
  cut_curve u e _ _ _ := h.cut_curve u e _
  early := h.early
  bounded := h.bid_bound.apply
  bid_zero e he := by simp [offers, no_bid he]
  bid_price e := (h.bid_price e).apply
  bid_curve := h.bid_curve
  foil t e _ := by
    simp [offers, h.share_zero (n.date, .foil t) le_rfl (by simp)]
  absent k e hk := by
    have gt : n.date < k.1 := lt_of_not_ge hk
    simp [offers, h.share_zero k gt.le (fun he => (show k.1 ≠ n.date from gt.ne') (by rw [he]))]
  fabric k f s := by
    simp [offers, no_share _ _ (dims.not_feature_stitch f s)]
  price_a k e := h.share_price k e 0
  price_u k e := h.share_price k e 2
  price_s k e := h.share_price k e 3
  lattice := h.lattice

end Supply

/-- Payments in the fabric are specially prescribed. -/
def Cloth (a : Atlas b) (c : a.Cell) {n : Node b.page} (L : Lines n) : Prop :=
  ∀ (f : dims.Fiber n.kind) (s : dims.Stripe) (k),
    let e := dims.stitch f s
    dims.bill (fun i => (L i).level k • (L i).momentum) e = 0 ∧
    (∀ j, 1 ≤ j → j ≤ height → dims.bill (fun i => (L i).level k • (L i).curve j) e = 0) ∧
    dims.bill (fun i => (L i).shearA k) e = (if k = (n.date, .cash) then a.currency c else 0) ∧
    dims.bill (fun i => (L i).shearX k) e = 0 ∧
    dims.bill (fun i => (L i).shearS k) e = 0

omit [FrameTheory] in
lemma cloth {q : Kays n} {L τ ω coin} (g : Kays.Valid b q τ ω coin (a.currency c))
    (hp : q.Paid L τ ω coin) : Cloth a c L := by
  intro f s k
  dsimp only
  have hn : n.kind ≠ .cut := by
    intro e
    rw [e] at f
    exact Empty.elim f
  obtain ⟨m, r⟩ := g.cut_zero k.2 (dims.stitch f s) (fun h => hn h.1)
  obtain ⟨x, y⟩ := g.bid_zero _ (dims.not_feature_stitch f s)
  rw [hp.mom, hp.a, hp.u, hp.s]
  refine ⟨by simp [Kays.mom, m, x], fun j lo hi => ?_, g.fabric k f s⟩
  rw [hp.curve _ _ lo hi]
  simp [Kays.curve, r, y]

/-! ## Place a node -/

/-- A range of slopes. -/
structure Span where
  center : K
  radius : K

structure Span.Good (s : Span) : Prop where
  center : Price 0 s.center
  pos : 0 < s.radius
  radius : Low 0 s.radius

def Box (n : Node m) := Leg n.kind → Span

def InBox {n : Node m} (s : Box n) (L : Lines n) : Prop :=
  ∀ i, |(L i).vX - (s i).center| < (s i).radius

/-- X and Z of the optional older ray, for the screen probe. -/
def previous (p : Voices b) (n : Node b.page) :=
  n.prev?.map (fun t => ((p t.1).vX, (p t.1).vZ))

/-- Offset for the speed test. -/
def offset (n : Node b.page) (r : Ray b.page) (l : Line b.page) (x : Chit b.page K) :=
  (rate n r * (x ⬝ᵥ l.level)) • l.momentum

/-- A successful placement. -/
structure Placed (i : Program b) (a : Atlas b) (n : Node b.page) (c : a.Cell)
    (p : Voices b) (d : Reward b.page) (L : Lines n) : Prop where
  credit (k) : Credit a c d (n.ray k) (L k)
  bond : Bond a c d p L
  conserved (e) : dims.bill (fun k => (L k).pilot • (L k).momentum) e = 0
  cloth : Cloth a c L
  optic : n.kind = .star →
    Optic b n L a.scale a.charge (indices n.job).2 (indices n.job).1
  speed : Speed b n L 0
  offset (r : Ray b.page) : Older r.node n →
    ∀ x, Small b x → Speed b n L (offset n r (p r) x)
  tuned : (i.o.screen (previous p n)).Tuned b L
  stable : (i.o.storm (a.lensAt c).tc).Stable b a.lamp.τ n.date L (a.form c) (a.currency c)

namespace Placed
variable {L : Lines n}

lemma update (g : Placed i a n c p d L) (t) : Placed i (Maker.update a t) n c p d L :=
  ⟨fun k => (g.credit k).update t, g.bond, g.conserved, g.cloth, g.optic, g.speed,
    g.offset, g.tuned, g.stable⟩

lemma change (g : Placed i a n c p d L) {p' : Voices b}
    (eq : ∀ r : Ray b.page, Older r.node n → p r = p' r) : Placed i a n c p' d L :=
  { g with
    bond := g.bond.change (fun _ hu => eq _ (prev_older hu))
    offset r hr := by rw [← eq r hr]; exact g.offset r hr
    tuned := by
      have same : previous p n = previous p' n := by
        unfold previous
        cases hu : n.prev? with
        | none => rfl
        | some u => simp [eq u.1 (prev_older hu)]
      rw [← same]
      exact g.tuned }

lemma prepared (g : Placed i a n c (a.line c) d (a.lines c n)) : a.Prepared i.o c n :=
  ⟨g.conserved, g.optic, g.speed, g.tuned, g.stable, g.cloth⟩

lemma before (g : Placed i a n c (a.line c) d (a.lines c n))
    {n'} (hn : Older n' n) : a.Before c n' n :=
  ⟨hn.date, fun k => g.offset (n'.ray k) hn⟩

end Placed

namespace Stage
variable (h : Stage i a)
include h

lemma storm (c) : (i.o.storm (a.lensAt c).tc).Valid := by
  simpa only [lensAt, h.array.tc _ (h.eye c)] using h.assay.storm _ (h.eye c)

lemma read_storm : Storm.Readable (fun c => i.o.storm (a.lensAt c).tc) := by
  have ht : ∀ c, (a.lensAt c).tc = _ := fun c => h.array.tc _ (h.eye c)
  simp only [ht]
  exact h.assay.readable _ h.read.y h.eye

lemma screen (v) : (i.o.screen v).Valid := by
  intro k
  cases k with
  | star => exact h.assay.star
  | cut => exact h.assay.cut _
  | square => exact h.assay.cloth
  | _ =>
    intro j
    change totalDegree 0 ≤ _
    simp

lemma charge (t) : Price 0 (a.charge t) := by
  unfold Atlas.charge
  simpa using h.tariff.hush.price.pow _

lemma tiny : Price (b.i 40) a.scale :=
  h.tariff.scale.price.mono scale_price

lemma read_currency : Lifts a.currency :=
  h.lift_frequency .id (.const _)

end Stage

omit [FrameTheory] in
lemma price_indices (j : Job b.page) :
    Price 0 (indices j).1 ∧ Price 0 (indices j).2 := by
  cases j with
  | star =>
    simp only [indices]
    constructor <;> zprice []
  | _ => exact ⟨Price.zero, Price.zero⟩

/-- Test instance given prescribed slope boxes. -/
def cask (i : Program b) (a : Atlas b) (n : Node b.page) (c : a.Cell)
    (p : Voices b) (d : Reward b.page) (s : Box n) : Cask n 2 2 (Past n) where
  center k := (s k).center
  radius k := (s k).radius
  targetX := (indices n.job).2
  targetZ := (indices n.job).1
  g := a.form c
  coin := a.currency c
  cash := a.currency c
  kays := offers a n c p d
  older r j := (rate n r * (p r).level j) • (p r).momentum
  screen := i.o.screen (previous p n)
  storm := i.o.storm (a.lensAt c).tc

lemma cask_offset (s : Box n) (r : Past n) (x) :
    (cask i a n c p d s).offset r x = offset n r (p r) x := by
  simp only [Cask.offset, cask, offset, dotProduct, Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← mul_smul, mul_left_comm]

/-- Write in the constants and ticks. -/
def ink (d : Reward b.page) (L : Lines n) : Lines n :=
  Bazaar.write L (fun k j => d.extra (bit (n.ray k) j)) (fun k j => d.tick (bit (n.ray k) j))

namespace Supply
variable [Wire] (h : Supply i a n c p d)
include h

lemma sound {s : Box n} (hs : ∀ k, (s k).Good) :
    (cask i a n c p d s).Sound b a.lamp.τ (a.freq n) where
  center k := (hs k).center
  radius k := ⟨(hs k).pos, (hs k).radius⟩
  targetX := (price_indices _).2
  targetZ := (price_indices _).1
  flat := flat a c
  coeff j u v hj := ⟨form_degree a c .., h.toStage.coeff c j u v hj⟩
  coin_ne := h.currency_ne c
  coin := (h.currency_price c).mono (by eprice [b.yr.pos])
  kays := h.valid
  older r j k := by
    have g := h.past _ r.2
    have w := ((rate_bound _ r.2).mul (g.level.apply j)).smul g.momentum
    simpa only [cask, zero_add] using w.apply k
  screen := h.screen _
  storm := h.storm _

lemma finish {s : Box n} {L}
    (g : (cask i a n c p d s).Placed b a.lamp.τ (a.freq n) a.scale a.charge (ink d L)) :
    Placed i a n c p d (ink d L) where
  credit k := by
    refine ⟨⟨g.x k, g.z k, g.pilot k, g.close k, g.shearA k, g.shearX k,
      ?_, g.curve k, g.null k, ?_⟩, fun _ => rfl, fun _ => rfl⟩
    · intro j hj
      obtain ⟨m, v, x⟩ := g.visible k j hj
      exact ⟨m, v, x, h.dark hj⟩
    · intro j; rw [axial_key]; exact g.paid.lattice k j
  bond := h.bond g.paid
  conserved := g.conserved
  cloth := cloth h.valid g.paid
  optic := g.optic
  speed := g.speed
  offset r hr x hx := by simpa only [cask_offset] using g.offset ⟨r,hr⟩ x hx
  tuned := g.tuned
  stable := g.stable

end Supply

/-! ## Offering across the calendar -/

/-- Ready to place a node, knowing older voices on this job. -/
structure Desk (i : Program b) (a : Atlas b) (R : Rewards a)
    (n : Node b.page) (p : a.Cell → Voices b) : Prop extends Stage i a, Promises i a R where
  tuned {c : a.Cell} : a.works c n.job → ∀ r : Ray b.page, Older r.node n → Tuned a c r (p c r)
  lines (r) : LineOK (fun c => p c r) Set.univ

/-- Boxes with readable centers and radii. -/
structure Ranges (a : Atlas b) (n : Node b.page) (s : a.Cell → Box n) : Prop where
  center (k) : Lifts fun c => (s c k).center
  radius (k) : Lifts fun c => (s c k).radius
  good {c : a.Cell} : a.works c n.job → ∀ k, (s c k).Good

lemma Stage.works_read (h : Stage i a) (j) : Lifts (fun c => a.works c j) :=
  h.read.works.apply j

namespace Desk
variable {R : Rewards a} {P : a.Cell → Voices b}
  (h : Desk i a R n P)
include h

lemma supply (g : a.works c n.job) : Supply i a n c (P c) (R c n.job) :=
  ⟨h.toStage, h.promised g, h.tuned g⟩

lemma read_bid : Lifts (fun c => bid (P c) n) := by
  unfold bid
  cases n.prev? with
  | none => exact .const _
  | some u => exact (h.lines _).level

lemma read_bidMom (e) : Lifts (fun c => (bidVector n (P c) e).1) := by
  unfold bidVector
  cases (n.ask e).copy? with
  | none => exact .const _
  | some r => exact (LiftsOn.const _).smul (h.lines _).momentum

lemma read_bidChirp (e v k) :
    Lifts (fun c => ((bidVector n (P c) e).2 k).coeff v) := by
  unfold bidVector
  cases (n.ask e).copy? with
  | none => exact .const _
  | some r =>
    change Lifts (fun c => (rate n r • (P c r).curve k).coeff v)
    simp only [coeff_smul]
    exact (LiftsOn.const _).smul ((h.lines _).curve ..)

lemma read_carry (e k) :
    Lifts (fun c => (carry a (P c) e k).2.2) := by
  unfold carry
  cases e.copy? with
  | none => exact .const _
  | some r =>
    exact lift4 ((h.lines _).shearA.apply k) (.const _)
      ((h.lines _).shearX.apply k) ((h.lines _).shearS.apply k)

lemma read_share (k e) : Lifts (fun c => share a n c (P c) k e) := by
  refine (lift4 ?_ (.const _) (.const _) (.const _)).add (h.read_carry _ _)
  by_cases hk : k = (n.date, .cash)
  · simpa [hk] using h.read_currency
  · simp only [hk, ↓reduceIte]
    exact .const _

lemma read_offers : Kays.Readable (fun c => offers a n c (P c) (R c n.job)) where
  cutMom _ _ j := ((LiftsOn.const _).smul (h.mom _ _)).apply j
  cutChirp _ _ k v := by
    simp only [offers, insertChirp, Pi.smul_apply, coeff_smul]
    refine (LiftsOn.const _).smul ?_
    by_cases hk : k = Rung.freq
    · simp only [hk, ↓reduceIte, coeff_smul]
      exact (LiftsOn.const _).smul (h.poly _ _ v)
    · simp only [hk, ↓reduceIte]
      exact .const _
  bid := h.read_bid.apply
  bidMom e := (h.read_bidMom e).apply
  bidChirp e k v := h.read_bidChirp e v k
  a k e := (h.read_share k e).apply 0
  u k e := (h.read_share k e).apply 2
  s k e := (h.read_share k e).apply 3

lemma read_screen : Screen.Readable (fun c => i.o.screen (previous (P c) n)) := by
  intro k j v
  cases k with
  | cut =>
    unfold previous
    cases n.prev? with
    | none => simp only [Assay.screen, Option.map_none]; exact .const _
    | some u => exact ((h.lines _).x.pair (h.lines _).z).post (h.assay.read j v)
  | _ => simp only [Assay.screen]; exact .const _

lemma read_cask {s} (g : Ranges a n s) :
    Cask.Readable (fun c => cask i a n c (P c) (R c n.job) (s c)) where
  center := g.center
  radius := g.radius
  targetX := .const _
  targetZ := .const _
  g := h.lift_form
  coin := h.read_currency
  cash := h.read_currency
  kays := h.read_offers
  older _ k :=
    (((LiftsOn.const _).mul ((h.lines _).level.apply k)).smul (h.lines _).momentum).apply
  screen := h.read_screen
  storm := h.read_storm

end Desk

/-! ## Readability outside the schedule

Lines not in service get replaced by a fixed zero line. In particular
chirp degree caps now hold over the entire table.
-/

open Classical in
def roster (a : Atlas b) (n : Node b.page) (L : a.Cell → Lines n) (c : a.Cell) : Lines n :=
  if a.works c n.job then L c else fun _ => void b.page

omit [FrameTheory] in
lemma roster_yes (g : a.works c n.job) (L) : roster a n L c = L c :=
  ite_eq_left g

section
omit [Request] [Design] [Forecast] [Zoom] [FrameTheory]

/-- Lifting when using dummy data off service. -/
lemma lift_replace {A B X Y T : Type} [Reps A B] [Reps X Y]
    {v w : A → T} {s : A → Prop} (hs : Lifts s)
    (h : ∀ a, s a → w a = v a) (hn : ∃ t, ∀ a, ¬s a → w a = t)
    (f : T → X) (hf : LiftsOn (fun a => f (v a)) {a | s a}) :
    Lifts (fun a => f (w a)) := by
  obtain ⟨t, gt⟩ := hn
  apply hs.split
  · exact (hf.mono (fun _ ha => ha.2)).congr (fun _ ha => congrArg f (h _ ha.2).symm)
  · exact (LiftsOn.const (f t)).congr (fun _ ha => congrArg f (gt _ ha.2).symm)

end

lemma Stage.lift_roster {L : a.Cell → Lines n} (h : Stage i a) (k)
    (g : LineOK (fun c => L c k) {c | a.works c n.job}) :
    LineOK (fun c => roster a n L c k) Set.univ := by
  have rep {X Y : Type} [Reps X Y] (f : Line b.page → X) :=
    lift_replace (h.works_read n.job) (v := fun c => L c k) (w := fun c => roster a n L c k)
      (by intros; rw [roster_yes (by assumption)])
      ⟨void _, fun _ he => by simp [roster, he]⟩ f
  refine ⟨rep _ g.x, rep _ g.z, rep _ g.pilot, fun j v =>
    rep (fun l => (l.curve j).coeff v) (g.curve j v),
    rep _ g.level, rep _ g.shearA, rep _ g.shearX, rep _ g.extra, rep _ g.tick, ?_⟩
  intro c _ j lo hi
  rw [roster]
  split
  · next e => exact g.cap _ e lo hi
  · simp [void]

/-- Lay lines for this node on the entire table. We get
exact local placements on active cells, in the boxes, and the results
can be lifted. -/
lemma Desk.place [Test] [Wire] {R P} (h : Desk i a R n P)
    {s} (g : Ranges a n s) :
    ∃ L : a.Cell → Lines n, (∀ k, LineOK (fun c => L c k) Set.univ) ∧
      ∀ c, a.works c n.job →
        Placed i a n c (P c) (R c n.job) (L c) ∧ InBox (s c) (L c) := by
  obtain ⟨L, read, put⟩ := Test.place b f_pos n a.lamp.τ (a.freq n) a.scale
    h.tariff.scale.low.ne_zero h.tiny a.charge h.charge _ _ (h.works_read n.job)
    _ (h.read_cask g) (fun _ e => (h.supply e).sound (g.good e))
  let M := fun c => ink (R c n.job) (L c)
  have ready c (e : a.works c n.job) :
      Placed i a n c (P c) (R c n.job) (M c) ∧ InBox (s c) (M c) :=
    have gl : (cask i a n c (P c) (R c n.job) (s c)).Placed b a.lamp.τ (a.freq n)
        a.scale a.charge (M c) := put c e _ _
    ⟨(h.supply e).finish gl, gl.box⟩
  refine ⟨roster a n M, fun k => h.lift_roster k ?_,
    fun c e => by rw [roster_yes e]; exact ready c e⟩
  exact {
    x := (read.vX k).mono (Set.subset_univ _)
    z := (read.vZ k).mono (Set.subset_univ _)
    pilot := (read.pilot k).mono (Set.subset_univ _)
    curve j v := (read.curve k j v).mono (Set.subset_univ _)
    level := .pi (fun j => (read.level k j).mono (Set.subset_univ _))
    shearA := .pi (fun j => (read.shearA k j).mono (Set.subset_univ _))
    shearX := .pi (fun j => (read.shearX k j).mono (Set.subset_univ _))
    extra := .pi (fun _ => (h.extra _ _).mono (Set.subset_univ _))
    tick := .pi (fun _ => (h.tick _ _).mono (Set.subset_univ _))
    cap c e _ lo hi := (((ready c e).1.credit k).curve lo hi).1 }

/-! ## Inductively laying out the atlas

A design brief for geometry. At each node, knowing all previously laid
nodes (centers and lines), a range for each slope can be set to ensure
the local guarantees, concerning only this node and older lines. If the
brief works it can be realized over the whole table. Then, if geometry
also infers layout clearance from the local guarantees, all requirements
of the atlas can be achieved.

The setting still has the same sheet, clocks and charting throughout;
`layout` updates just the ray data.
-/

/-- Center pair (X,s). -/
abbrev Pin := K × K

/-- (center, slope). -/
abbrev Stick := Pin × K

/-- One tile at node n simultaneously across the table. -/
structure Tile (a : Atlas b) (n : Node b.page) where
  pin : a.Cell → Pin
  lines : a.Cell → Lines n

abbrev Plan (a : Atlas b) := (n : Node b.page) → Tile a n

namespace Plan
variable (t : Plan a)

abbrev voices (c : a.Cell) : Voices b := fun r => (t r.node).lines c r.leg

def stick (c : a.Cell) (r : Ray b.page) : Stick :=
  ((t r.node).pin c, (voices t c r).vX)

def roll (c : a.Cell) : Turf b.page :=
  ⟨fun n => ((t n).pin c).1, fun n => ((t n).pin c).2, t.voices c⟩

def layout := update a t.roll

end Plan

structure Tile.OK (t : Tile a n) : Prop where
  pin : Lifts t.pin
  lines (k) : LineOK (fun c => t.lines c k) Set.univ

/-- Geometric local guarantees: read from the new pin and slopes and
the past sticks. -/
abbrev Brief (a : Atlas b) :=
  (n : Node b.page) → a.Cell → (Past n → Stick) → Pin → (Leg n.kind → K) → Prop

namespace Brief
variable (w : Brief a) (t : Plan a)

/-- Local guarantee at one tile (active cells only). -/
def At (n : Node b.page) : Prop :=
  ∀ {c}, a.works c n.job →
    w n c (fun r => t.stick c r) ((t n).pin c) (fun k => ((t n).lines c k).vX)

/-- Guarantee can be achieved at a new node. -/
def Playable : Prop :=
  ∀ (n : Node b.page) (t : Plan a),
    (∀ r, Lifts (fun c => t.stick c r)) →
    (∀ n', Older n' n → w.At t n') →
    ∃ (pin : a.Cell → Pin) (s : a.Cell → Box n),
      Lifts pin ∧ Ranges a n s ∧ ∀ c, a.works c n.job →
        ∀ v, (∀ k, |v k - (s c k).center| < (s c k).radius) →
        w n c (fun r => t.stick c r) (pin c) v

end Brief

/-- Local guarantees, including placements and geometric specs. -/
def Laid (i : Program b) (R : Rewards a) (w : Brief a) (t : Plan a)
    (n : Node b.page) : Prop :=
  w.At t n ∧ ∀ c, a.works c n.job →
    Placed i a n c (t.voices c) (R c n.job) ((t n).lines c)

/-- Complete placements. -/
structure Campaign (i : Program b) (R : Rewards a) (w : Brief a) (t : Plan a) : Prop
    extends Stage i a, Promises i a R where
  read_tile (n : _) : (t n).OK
  laid (n : _) : Laid i R w t n

/-- Global requirements the geometric guarantees should imply. -/
def Clear (a : Atlas b) : Prop :=
  ∀ {c j}, a.works c j → a.TurfOK c j ∧ a.Gap c j

variable {R : Rewards a} {w : Brief a} {t t' : Plan a}

section
omit [FrameTheory]

def Tile.default (a : Atlas b) (n) : Tile a n :=
  ⟨fun _ => (0,0), fun _ _ => void _⟩

lemma Tile.ok (a : Atlas b) (n) : (Tile.default a n).OK := by
  refine ⟨.const _, fun _ =>
    ⟨.const _, .const _, .const _, fun _ _ => .const _,
      .const _, .const _, .const _, .const _, .const _, ?_⟩⟩
  intro c hc k hk hk'
  simp [Tile.default, void]

lemma lifts_stick (g : ∀ n, (t n).OK) (r) : Lifts (fun c => t.stick c r) :=
  (g _).pin.pair ((g _).lines r.leg).x

lemma voices_eq (eq : ∀ n', Older n' n → t n' = t' n') (c)
    (r : Ray b.page) (hr : Older r.node n) :
    t.voices c r = t'.voices c r := by
  unfold Plan.voices
  rw [eq _ hr]

lemma sticks_eq (eq : ∀ n', Older n' n → t n' = t' n') (c) :
    (fun r : Past n => t.stick c r) = (fun r : Past n => t'.stick c r) := by
  funext r
  unfold Plan.stick
  rw [voices_eq eq _ _ r.2, eq _ r.2]

end

lemma Laid.change (h : Laid i R w t n) (eq : ∀ n', Older n' n → t n' = t' n')
    (e : t n = t' n) : Laid i R w t' n := by
  constructor
  · intro c hc
    rw [← sticks_eq eq, ← e]
    exact h.1 hc
  · intro c hc
    rw [← e]
    exact (h.2 _ hc).change (voices_eq eq c)

section
variable [Test] [Wire] (h : Stage i a) (money : Promises i a R) (play : w.Playable)
include h money play

lemma lay_one (oks : ∀ n', (t n').OK)
    (past : ∀ n', Older n' n → Laid i R w t n') :
    ∃ u : Plan a, (∀ n', n' ≠ n → u n' = t n') ∧
      (∀ n', (u n').OK) ∧ Laid i R w u n := by
  obtain ⟨pin, s, lifted, ranges, win⟩ := play n t (lifts_stick oks)
    (fun n' hn => (past n' hn).1)
  have desk : Desk i a R n t.voices := by
    refine ⟨h, money, ?_, fun r => (oks r.node).lines r.leg⟩
    intro c hc r hr
    have e := (past r.node hr).2 c (by rw [hr.1]; exact hc)
    exact (e.credit r.leg).toTuned
  obtain ⟨L, read, placed⟩ := desk.place ranges
  let u : Plan a := Function.update t n ⟨pin, L⟩
  have new : u n = ⟨pin, L⟩ := Function.update_self ..
  have old : ∀ n', n' ≠ n → u n' = t n' := fun _ hn => Function.update_of_ne hn ..
  have before : ∀ n', Older n' n → t n' = u n' :=
    fun _ hn => (old _ (ne_of_apply_ne rank hn.2.ne)).symm
  refine ⟨u, old, ?_, ?_, ?_⟩
  · intro n'
    by_cases he : n' = n
    · rw [he, new]; exact ⟨lifted, read⟩
    · rw [old _ he]; exact oks _
  · intro c hc
    rw [new, ← sticks_eq before]
    exact win c hc _ (placed c hc).2
  · intro c hc
    rw [new]
    exact (placed c hc).1.change (voices_eq before c)

/-- Realize a playable brief. -/
lemma campaign : ∃ t, Campaign i R w t := by
  have aux (k : ℕ) : ∃ u : Plan a, (∀ n, (u n).OK) ∧
      ∀ n, rank n < k → Laid i R w u n := by
    induction k with
    | zero => exact ⟨Tile.default a, Tile.ok a, fun _ hk => (Nat.not_lt_zero _ hk).elim⟩
    | succ k ih =>
      obtain ⟨t, oks, laid⟩ := ih
      by_cases g : ∃ n : Node b.page, rank n = k
      · obtain ⟨n, rfl⟩ := g
        obtain ⟨u, old, oks', placed⟩ := lay_one (n := n) h money play oks
          (fun n' hn => laid n' hn.2)
        have before : ∀ n', rank n' < rank n → t n' = u n' :=
          fun _ hn => (old _ (ne_of_apply_ne rank hn.ne)).symm
        refine ⟨u, oks', fun n' hn => ?_⟩
        rcases (Nat.lt_succ_iff_lt_or_eq.mp hn) with lt|eq
        · exact (laid n' lt).change (fun _ e => before _ (e.2.trans lt)) (before n' lt)
        · rw [rank_inj eq]; exact placed
      · exact ⟨t, oks, fun n hn => laid n ((Nat.lt_succ_iff_lt_or_eq.mp hn).resolve_right
          (fun e => g ⟨n, e⟩))⟩
  obtain ⟨t, oks, laid⟩ := aux (Finset.univ.sup (rank (m := b.page)) + 1)
  exact ⟨t, h, money, oks, fun n => laid n
    (Nat.lt_succ_iff.mpr (Finset.le_sup (f := rank) (Finset.mem_univ n)))⟩

end

/-! ## Reading the plan -/

namespace Campaign
variable (g : Campaign i R w t)
include g

lemma at_node (n) : w.At t n := (g.laid n).1

lemma placed (hc : a.works c n.job) :
    Placed i t.layout n c (t.layout.line c) (R c n.job) (t.layout.lines c n) :=
  ((g.laid n).2 c hc).update t.roll

lemma ray (r : Ray b.page) (hc : a.works c r.node.job) :
    Tuned t.layout c r (t.layout.line c r) :=
  ((g.placed hc).credit r.leg).toTuned

lemma settled {j} (hc : a.works c j) : Settled i t.layout c j (R c j) where
  toPromised := (g.promised hc).update t.roll
  credit r e := by
    subst j
    exact (g.placed hc).credit _
  bond _ e := by
    subst j
    exact (g.placed hc).bond

lemma line (r) : LineOK (fun c => t.layout.line c r) Set.univ :=
  (g.read_tile r.node).lines _

lemma readable : t.layout.Readable where
  toReadable := g.read
  x := .pi (fun n => (g.read_tile n).pin.fst)
  s := .pi (fun n => (g.read_tile n).pin.snd)
  vX := .pi (fun r => (g.line r).x)
  vZ := .pi (fun r => (g.line r).z)
  pilot := .pi (fun r => (g.line r).pilot)
  level := .pi (fun r => (g.line r).level)
  shearA := .pi (fun r => (g.line r).shearA)
  shearX := .pi (fun r => (g.line r).shearX)
  extra := .pi (fun r => (g.line r).extra)
  tick := .pi (fun r => (g.line r).tick)
  curve k v := .pi (fun r => (g.line r).curve k v)

lemma visible : Visible i t.layout where
  toStage := g.toStage.update _
  ray := g.readable
  cap c r := (g.line r).cap c (Set.mem_univ _)

/-- Once the global geometry requirements have been checked, we get all
the guarantees of `Atlas.Record`. -/
lemma record [Wire] [Chirp] (cl : Clear t.layout) :
    t.layout.Record i.s i.o i.tests := by
  have v := g.visible
  exact {
    toVenue := ⟨v.toFieldOK, v.toSheetOK, v.ray, fun h => (cl h).1, v.lit, v.y_eq⟩
    toActive := v.toActive
    toBells := v.bells
    ready := g.ready
    tariff := v.tariff
    view := v.view
    meter := v.meter
    sprite := v.sprite
    furnishes := ⟨i.tc, g.family, v.readable, v.array⟩
    cap := v.cap
    light := v.light
    gap h := (cl h).2
    receipt h := (g.settled h).receipt v.toStage
    change h := (g.settled h).change v.toStage
    remnant h := (g.settled h).remnant v.toStage
    line r h := (g.ray r h).ready
    prepared n h := (g.placed h).prepared
    order := by
      intro c n n' hc eq ne
      rcases rank_order eq (Ne.symm ne) with l|r
      · exact .inr ((g.placed hc).before l)
      · have hc' : a.works c n'.job := eq.symm ▸ hc
        exact .inl ((g.placed hc').before r)
  }

end Campaign

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Maker
