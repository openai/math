module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.TestLaunch

/-!
# Pace of the words

Placement construction (ADS annuli, F.D3).

* Mixing code, momentum pay, optics.
* Reaching pace: longitude and mass tests, shift estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Fairground

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open ZoomCalc

open Dim Place.Bazaar Voltage Filter Finset
open scoped Matrix
variable [Request] [Design] [Forecast] [Zoom]
variable {b : Book} {n : Node b.page} {P H : ℕ} {O : Type}

-- Avoid repeated negative synthInstance searches.

scoped instance (m : Menu) : Nonempty (Index m) := ⟨(0, .head)⟩

structure Scene (b : Book) (n : Node b.page) (P H : ℕ) (O : Type)
    extends Cask n P H O where
  ready : Ready b n.kind
  τ : K
  ω : K
  q : K
  ne : q ≠ 0
  tiny : Price (b.i 40) q
  charge : Tag → K
  small : Price 0 charge
  ok : toCask.Sound b τ ω

lemma Scene.pos (s : Scene b n P H O) : 0 < b.f := s.ready.pos

structure Reads {α β : Type} [Reps α β] (s : α → Scene b n P H O) : Prop
    extends Cask.Readable (fun c => (s c).toCask) where
  τ : Lifts fun c => (s c).τ
  ω : Lifts fun c => (s c).ω
  q : Lifts fun c => (s c).q
  charge (t) : Lifts fun c => (s c).charge t

variable {α β : Type} [Reps α β]

section
variable {α' β' : Type} [Reps α' β'] {f : α' → α}

omit [Forecast] in
lemma pull_tempest {k : Kind} {s : α → Tempest k H} (h : Tempest.Readable s)
    (g : Lifts f) : Tempest.Readable (s ∘ f) :=
  have u : Lifts (fun a : α' × K => (f a.1, a.2)) :=
    (LiftsOn.id.fst.post g).pair LiftsOn.id.snd
  ⟨fun i v => u.post (h.delta i v), fun i j => u.post (h.ref i j)⟩

lemma pull_kays {s : α → Kays n} (h : Kays.Readable s)
    (g : Lifts f) : Kays.Readable (s ∘ f) :=
  ⟨fun _ _ _ => g.post (h.cutMom ..), fun _ _ _ _ => g.post (h.cutChirp ..),
   fun _ => g.post (h.bid ..), fun _ _ => g.post (h.bidMom ..),
   fun _ _ _ => g.post (h.bidChirp ..), fun _ _ => g.post (h.a ..),
   fun _ _ => g.post (h.u ..), fun _ _ => g.post (h.s ..)⟩

lemma pull_cask {s : α → Cask n P H O} (h : Cask.Readable s)
    (g : Lifts f) : Cask.Readable (s ∘ f) :=
  ⟨fun _ => g.post (h.center ..), fun _ => g.post (h.radius ..),
   g.post h.targetX, g.post h.targetZ, fun _ _ _ _ => g.post (h.g ..),
   g.post h.coin, g.post h.cash, pull_kays (f := f) h.kays g,
   fun _ _ _ => g.post (h.older ..), fun _ _ _ => g.post (h.screen ..),
   pull_tempest (f := f) h.storm.1 g, pull_tempest (f := f) h.storm.2 g⟩

lemma Reads.pull {s : α → Scene b n P H O} (h : Reads s)
    (g : Lifts f) : Reads (s ∘ f) :=
  ⟨pull_cask (f := f) h.toReadable g, g.post h.τ, g.post h.ω, g.post h.q,
    fun _ => g.post (h.charge ..)⟩

end

/-! ## Mixing matrix -/

def Public {m : Menu} (n : Node m) (j) := n.Live j ∧ tagAt n.date j = none

instance {m : Menu} (n : Node m) : DecidablePred (Public n) := fun _ => by
  unfold Public; infer_instance

def serial {m : Menu} (j : Index m) : ℕ := (Fintype.equivFin _ j).val

def code (b : Book) (n : Node b.page) : Chit b.page K :=
  fun j => if Public n j then mon ((serial j : ℝ) * (2 * b.i 4)) else 0

lemma code_price (hb : 0 < b.f) : Price 0 (code b n) := by
  intro j; unfold code; split
  · apply (Price.mon _).mono
    exact mul_nonneg (by positivity) (by eprice [hb])
  · exact .zero

lemma code_low (h : Ready b n.kind) {x} (hx : Small b x)
    (live : ∃ j, Public n j ∧ x j ≠ 0) :
    Low (b.i 7) (x ⬝ᵥ code b n) := by
  classical
  let u := univ.filter fun j => Public n j ∧ x j ≠ 0
  have : u.Nonempty := by simpa [Finset.Nonempty, u] using live
  obtain ⟨j, hj, minimal⟩ := exists_min_image u serial this
  let v (j : Index b.page) := (serial j : ℝ) * (2 * b.i 4)
  have hn : 0 < b.i 4 := by eprice [h.pos]
  have low : Low (v j) (x j * code b n j) := by
    obtain ⟨_, jp, jne⟩ := mem_filter.mp hj
    rw [code, ite_eq_left jp]
    change Low (v j) (_ * mon (v j))
    zprice [low_of_int (hx j).1 jne]
  unfold dotProduct
  rw [← add_sum_erase _ _ (mem_univ j)]
  refine (low.add (High.sum ?_)).mono ?_
  swap
  · unfold v
    exact le_trans (mul_le_mul_of_nonneg_right (by
      exact_mod_cast (Fintype.equivFin _ j).isLt.le) (by positivity)) h.digits
  intro i hi
  rw [code]
  split
  next hpi =>
    by_cases zi : x i = 0
    · rw [zi, zero_mul]; exact .zero
    have lt : serial j < serial i := lt_of_le_of_ne
      (minimal _ (mem_filter.mpr ⟨mem_univ _, hpi, zi⟩)) fun eq =>
        (mem_erase.mp hi).1 ((Fintype.equivFin _).injective (Fin.ext eq.symm))
    apply ((hx i).2.mul (Price.mon _)).high
    unfold v
    have : (serial j : ℝ) + 1 ≤ serial i := by exact_mod_cast lt
    nlinarith
  rw [mul_zero]; exact .zero

def volume (b : Book) : dims.Channel → K
  | .head => 1
  | .mix => mon (b.i 13)
  | .foil _ => mon (b.i 14)
  | _ => mon (2 * b.i 13)

lemma volume_ne (b : Book) (γ) : volume b γ ≠ 0 :=
  by cases γ; exact one_ne_zero; all_goals exact (mon_pos _).ne'

lemma volume_price (hb : 0 < b.f) (γ) :
    Price (if γ = .head then 0 else b.i 13) (volume b γ) ∧ Low (b.i 14) (volume b γ) := by
  cases γ <;> simp [volume] <;> ezprice [hb]

def Slanted (k : Kind) := k = .pair ∨ k = .loom
instance : DecidablePred Slanted := fun _ => by unfold Slanted; infer_instance

def slant (b : Book) (k : Kind) (y : Tag → K) (t : Tag) :=
  if Slanted k then mon (b.i 13) * y t else 0

/-- Single current digit. -/
def here {m : Menu} (n : Node m) (d : Dot) (a : K) : Chit m K :=
  fun j => if j = (n.date, d) then a else 0

variable (s : Scene b n P H O)

/-- Mixing matrix. -/
def piece (y : Tag → K) : dims.Channel → Chit b.page K
  | .head => here n .head 1
  | .mix => mon (b.i 13) • code b n
  | .knot => here n .knot (mon (2 * b.i 13))
  | .tick => here n .tick (mon (2 * b.i 13))
  | .foil t => here n (.foil t) (mon (b.i 14)) + here n .head (slant b n.kind y t)
  | .bid => mon (2 * b.i 13) • s.kays.bid

lemma dot_here {m : Menu} (n : Node m) (x : Chit m K) d a :
    x ⬝ᵥ here n d a = x (n.date, d) * a := by simp [dotProduct, here]

lemma dot_head (x y) : x ⬝ᵥ piece s y .head = x (n.date, .head) := by
  simp [piece, dot_here]

lemma piece_hidden (y i j) (h : ¬ (n.ray i).Sees j)
    (γ) (hold : dims.Holds (dims.part i) γ) :
    piece s y γ j = 0 := by
  have v : ¬ Public n j := fun a => h ⟨a.1, by change held _ (tagAt n.date j); rw [a.2]; trivial⟩
  have head : j ≠ (n.date, .head) := by rintro rfl; exact v ⟨le_rfl, rfl⟩
  have knot : j ≠ (n.date, .knot) := by rintro rfl; exact v ⟨le_rfl, rfl⟩
  have tick : j ≠ (n.date, .tick) := by rintro rfl; exact v ⟨le_rfl, rfl⟩
  have bid := s.ok.kays.early j (not_lt.mp fun gt => h (Ray.sees_earlier gt))
  cases γ
  case foil t =>
    have foil : j ≠ (n.date, .foil t) := by rintro rfl; exact h ((Ray.sees_foil _ _).mpr hold)
    simp [piece, here, head, foil]
  all_goals simp [piece, here, head, knot, tick, code, v, bid]

lemma piece_foil (y t γ) : piece s y γ (n.date, .foil t) =
    if γ = .foil t then mon (b.i 14) else 0 := by
  have bid := s.ok.kays.early (n.date, .foil t) le_rfl
  cases γ <;> simp [piece, here, code, Public, tagAt_foil, bid, eq_comm]

  congr 1; simp only [eq_iff_iff]; constructor
  · rintro rfl; rfl
  · intro h; cases h; rfl

section
lemma price_here {m : Menu} (n : Node m) (d : Dot) {a u} (h : Price u a) :
    Price u (here n d a) := by intro; rw [here]; split; exact h; exact .zero

omit [Request] [Design] [Forecast] in
lemma dot_price {I : Type} [Fintype I] {x y : I → K} {u v}
    (hx : Price u x) (hy : Price v y) : Price (u + v) (x ⬝ᵥ y) :=
  .sum fun _ _ => Price.mul (hx _) (hy _)
end

lemma piece_small {y} (hy : Price 0 y) (γ) :
    Price (if γ = .head then 0 else b.i 13) (piece s y γ) := by
  have hb := s.pos
  cases γ <;> simp only [piece, reduceCtorEq, ↓reduceIte]
  · exact price_here _ _ (by zprice [])
  · ezprice [hb, code_price (n := n) hb]
  · exact price_here _ _ (by ezprice [hb])
  · exact price_here _ _ (by ezprice [hb])
  · rename_i t
    refine (price_here _ _ (by ezprice [hb])).add (price_here _ _ ?_)
    unfold slant; split <;> ezprice [hb, hy t]
  · have : Price 0 s.kays.bid := s.ok.kays.bounded
    ezprice [hb, this]

lemma piece_price {y} (hy : Price 0 y) : Price 0 (piece s y) := fun γ =>
  (piece_small s hy γ).mono (by split; exact le_rfl; eprice [s.pos])

variable {s}
lemma Reads.write_piece {s : α → Scene b n P H O} (h : Reads s) {D}
    {F : Page α (dims.Handle n.kind) K D} (γ j) :
    Writes F 1 (fun w => piece (s w.1) (unpack w.2).turn γ j) := by
  cases γ
  case foil =>
    refine Writes.add (.const _) (.cond (fun _ => ?_) (fun _ => .const _))
    exact .cond (fun _ => .scale (.const _) (.coord _)) (fun _ => .const _)
  case bid => exact .scale (.const _) (.backdrop (h.kays.bid j))
  all_goals exact .const _

/-! ## Routing targets through the mixing matrix -/

section
variable {V : Type}

def send [Zero V] (cut : Dot → V) (bid : V) : dims.Channel → V
  | .head | .mix => 0
  | .knot => cut .knot
  | .tick => cut .tick
  | .foil t => cut (.foil t)
  | .bid => bid

omit [Forecast] [Zoom] in
lemma send_zero [Zero V] (cut : Dot → V) (bid : V)
    (hc : ∀ d, cut d = 0) (hb : bid = 0) (γ) : send cut bid γ = 0 := by
  cases γ <;> simp [send, hc, hb]

variable [AddCommGroup V] [Module K V]

def target (b : Book) (cut : Dot → V) (bid : V) (γ) :=
  (volume b γ)⁻¹ • send cut bid γ

lemma target_zero (cut : Dot → V) (bid : V)
    (hc : ∀ d, cut d = 0) (hb : bid = 0) (γ) : target b cut bid γ = 0 := by
  rw [target, send_zero _ _ hc hb, smul_zero]

lemma routed (s : Scene b n P H O) (cut : Dot → V) (bid : V)
    (hc : ∀ d, ¬ (n.kind = .cut ∧ Kays.Mark d) → cut d = 0)
    (y j) :
    ∑ γ, piece s y γ j • target b cut bid γ =
    (if j.1 = n.date then cut j.2 else 0) + s.kays.bid j • bid := by
  have nz (a) := (mon_pos a).ne'
  have foil t : piece s y (.foil t) j • target b cut bid (.foil t) =
      if j = (n.date, .foil t) then cut (.foil t) else 0 := by
    by_cases h : n.kind = .cut
    · simp [piece, here, slant, h, Slanted, target, volume, send, smul_smul, ite_mul, ite_smul, nz]
    · simp [target, send, hc _ (mt And.left h)]
  rw [total_channel]
  simp_rw [foil]
  have mul (t) (x : K) : mon t * x * (mon t)⁻¹ = x :=
    by rw [mul_comm (mon t), mul_assoc, mul_inv_cancel₀ (nz _), mul_one]
  simp only [piece, here, target, volume, send, Pi.smul_apply, smul_eq_mul, smul_smul,
    ite_mul, mul, smul_zero, mul_inv_cancel₀ (nz _), zero_mul, ite_smul, one_smul, zero_smul]
  rcases j with ⟨d, j⟩
  by_cases e : d = n.date
  · subst d
    have a := hc .head (by simp [Kays.Mark])
    have b' := hc .cash (by simp [Kays.Mark])
    have c := hc .echo (by simp [Kays.Mark])
    cases j <;> simp [a, b', c, add_comm]
  · simp [e]

end

omit [Forecast] [Zoom] in
lemma seats {k : Kind} {V : Type} [AddCommGroup V]
    {x : Leg k → V} {y : Edge k → V}
    (hy : dims.Balanced y)
    (h : ∀ a : dims.Seat k, dims.bill x a.val = y a.val) (e) :
    dims.bill x e = y e :=
  congrFun ((dims.balanced_bill x).eq hy (fun _ p => h ⟨_, p⟩)) e

omit [Forecast] [Zoom] in
lemma routed_balance {k : Kind} {V : Type} [AddCommGroup V] (y : Edge k → V)
    (h : k ≠ .cut → ∀ e, ¬dims.Feature e → y e = 0) :
    dims.Balanced y := by
  by_cases p : k = .cut
  · subst k; intro f; cases f
  exact dims.balanced_of_feature _ (h p)

/-! ## The carrier -/

variable (s)

def momGoal (γ) (e : Edge n.kind) :=
  target b (fun d => s.kays.cutMom d e) (s.kays.bidMom e) γ

lemma momGoal_zero (h : n.kind ≠ .cut) (γ e) (he : ¬dims.Feature e) :
    momGoal s γ e = 0 :=
  target_zero _ _ (fun _ => (s.ok.kays.cut_zero _ _ (mt And.left h)).1)
    (s.ok.kays.bid_zero e he).1 _

def profit : dims.Channel → K
  | .head | .mix => s.q
  | .foil t => s.q * s.charge t / mon (b.i 14)
  | .knot | .tick | .bid => 0

def due : Dues n.kind := fun γ =>
  Sum.elim (fun p => momGoal s γ p.1.val p.2 / gauge b p.2) (fun _ => profit s γ)

lemma due_small : Price (0.4 * b.i 16) (due s) := by
  have hb := s.pos
  rintro γ (⟨e, i⟩ | star)
  · have v : Price (0.5 * b.i 16)
        ((send (fun d => s.kays.cutMom d e.val) (s.kays.bidMom e.val) γ) i) := by
      cases γ
      case bid => exact s.ok.kays.bid_price _ _
      all_goals first | exact .zero | exact (s.ok.kays.cut_price _ _ _).mono (by eprice [hb])
    simp only [due, momGoal, target, Sum.elim_inl, Pi.smul_apply, smul_eq_mul]
    ezprice [hb, v, (volume_price hb γ).2, (gauge_price hb i).2]
  · change Price _ (profit s γ)
    cases γ
    case foil t => rw [profit]; ezprice [hb, s.tiny, s.small t]
    all_goals rw [profit]; ezprice [hb, s.tiny]

lemma due_price : Price 0 (due s) := (due_small s).mono (by eprice [s.pos])

lemma Reads.due {s : α → Scene b n P H O} (h : Reads s) :
    Given (fun c => Fairground.due (s c)) := by
  rintro γ (⟨e, i⟩ | star)
  · simp only [Fairground.due, momGoal, target, Sum.elim_inl, Pi.smul_apply, smul_eq_mul]
    refine LiftsOn.div (LiftsOn.mul (.const _) ?_) (.const _) (fun _ _ => gauge_ne _ _)
    cases γ
    case bid => exact h.kays.bidMom _ _
    all_goals first | exact .const _ | exact h.kays.cutMom _ _ _
  · change Lifts fun c => profit (s c) γ
    cases γ
    case foil => exact (h.q.mul (h.charge _)).div (.const _) (fun _ _ => (mon_pos _).ne')
    all_goals first | exact h.q | exact .const _

variable (p : Hand n.kind)

abbrev weights := p.wt (thin b) (due s)

def merge (f : dims.Channel → Leg n.kind → K) (i) (j) :=
  ∑ γ, piece s p.turn γ j * f γ i

lemma dot_merge (x : Chit b.page K) (f i) :
    x ⬝ᵥ merge s p f i = ∑ γ, (x ⬝ᵥ piece s p.turn γ) * f γ i := by
  simp only [dotProduct, merge, mul_sum, sum_mul, mul_assoc]
  rw [sum_comm]

def level := merge s p (weights s p)

lemma merge_hidden {f : dims.Channel → Leg n.kind → K} (hf : ∀ γ, Shows γ (f γ))
    (i j) (h : ¬(n.ray i).Sees j) :
    merge s p f i j = 0 := by
  apply sum_eq_zero; intro γ _
  by_cases t : dims.Holds (dims.part i) γ
  · rw [piece_hidden s _ _ _ h _ t, zero_mul]
  · rw [hf γ i t, mul_zero]

lemma level_hidden (i j) (h : ¬(n.ray i).Sees j) : level s p i j = 0 :=
  merge_hidden s p (p.shows _ _) i j h

section
variable {V : Type} [AddCommGroup V] [Module K V]

lemma bill_merge (v : Leg n.kind → V) (f j e) :
    dims.bill (fun i => merge s p f i j • v i) e =
    ∑ γ, piece s p.turn γ j • dims.bill (fun i => f γ i • v i) e := by
  simp only [bill, merge, sum_smul, smul_sum, mul_smul]
  rw [sum_comm]
end

lemma close (hp : Floats b p) (i j) :
    Price (b.i 13)
      (level s p i j - if j = (n.date, .head) then pilot b p i else 0) := by
  rw [level, merge, ← add_sum_erase _ _ (mem_univ .head), add_sub_right_comm]
  apply Price.add
  · rw [piece, here]
    split
    · rw [one_mul]
      exact (hp.wt_gap (due_small s) .head i).mono (by eprice [s.pos])
    · rw [zero_mul, sub_self]; exact .zero
  · apply Price.sum; intro γ h
    have := piece_small s hp.turn γ j
    rw [ite_eq_right (mem_erase.mp h).1] at this
    exact (this.mul (hp.wtPrice (due_price s) γ i)).mono (by simp)

lemma Reads.write_level {s : α → Scene b n P H O} (h : Reads s) (i j) :
    Writes (page (thin b) univ) (1 + dims.dW n.kind)
      (fun w => level (s w.1) (unpack w.2) i j) := by
  unfold level merge
  exact .sum (fun _ _ => .mul (h.write_piece _ _)
    (write_wt (thin b) univ (g := fun c => Fairground.due (s c)) h.due _ (mem_univ _) i))

structure Track (L : Lines n) : Prop where
  uses : Uses b p L
  level (i) : (L i).level = Fairground.level s p i

variable {s p}

section
variable {k : Kind}

def raw (b : Book) (p : Hand k) i := Dim.pitch (p.x i) (thin b * p.z i)
def tuneNote (b : Book) (p : Hand k) i := note (thin b) (p.x i) (p.z i)

lemma raw_at (b : Book) (p : Hand k) (i j) :
    raw b p i j = gauge b j * tuneNote b p i j :=
  pitch_eq ..

lemma note_price {p : Hand k} (hp : Floats b p) : Price 0 (tuneNote b p) := by
  intro i j
  fin_cases j <;> simp [tuneNote, note] <;> zprice [hp.priceH, hp.x i, hp.z i]

lemma raw_price {p : Hand k} (hp : Floats b p) : Price 0 (raw b p) := by
  intro i j
  fin_cases j <;> simp [raw, Dim.pitch] <;> zprice [hp.priceH, hp.x i, hp.z i]

lemma write_raw {D} {F : Page α (dims.Handle k) K D} (b : Book) (i j) :
    Writes F 2 (fun w => raw b (unpack w.2) i j) := by
  simp_rw [raw_at]
  exact .scale (.const _) (.note (.coord _) (.coord _) _ _)

lemma bill_raw {p : Hand k} (hp : Floats b p) (g γ) (a : dims.Seat k) j :
    dims.bill (fun i => p.wt (thin b) g γ i • raw b p i) a.val j =
    gauge b j * g γ (.inl (a, j)) := by
  have e := mat_seat (thin b) p.x p.z γ (p.shows (thin b) g γ) a j
  rw [p.momentum _ _ _ (hp.nz γ)] at e
  simp [e, bill, raw_at, mul_sum, tuneNote, mul_left_comm]

end

lemma paid_level (s : Scene b n P H O) (hp : Floats b p) (j e) :
    dims.bill (fun i => level s p i j • raw b p i) e = s.kays.mom j e := by
  have each γ : dims.bill (fun i => weights s p γ i • raw b p i) e = momGoal s γ e := by
    refine seats (routed_balance _ (fun hk => momGoal_zero s hk γ)) ?_ e
    intro a; funext r
    unfold weights
    rw [bill_raw hp]
    exact mul_div_cancel₀ _ (gauge_ne _ _)
  simp_rw [level, bill_merge, each]
  exact routed s _ _ (fun d h => (s.ok.kays.cut_zero d e h).1) _ _

variable {L : Lines n}

lemma Track.pilot (t : Track s p L) (i) : (L i).pilot = Fairground.pilot b p i :=
  (t.uses i).2.2

lemma Track.cost (t : Track s p L) (i) : (L i).cost = tuneNote b p i 3 := by
  rw [Line.cost, (t.uses i).1, (t.uses i).2.1, add_comm]
  rfl

lemma Track.mom (t : Track s p L) (i) : (L i).momentum = raw b p i := by
  rw [Line.momentum, (t.uses i).1, (t.uses i).2.1, t.cost]
  rfl

lemma Track.conserved (t : Track s p L) (hp : Floats b p) (e) :
    dims.bill (fun i => (L i).pilot • (L i).momentum) e = 0 := by
  refine seats (dims.balanced_const _) ?_ e
  intro a; funext j
  simp_rw [t.pilot, t.mom, Fairground.pilot, bill_raw hp]
  simp

/-! ## Optics -/

def payout (s : Scene b n P H O) (x : Chit b.page K) :=
  tone n s.charge x + mon (b.i 13) * (x ⬝ᵥ code b n)

lemma mix_close {x} (hx : Small b x) (hb : 0 < b.f) :
    Price (b.i 12) (mon (b.i 13) * (x ⬝ᵥ code b n)) := by
  have h : Price (-b.i 4) x := fun i => (hx i).2
  ezprice [hb, dot_price h (code_price (n := n) hb)]

lemma payout_low (s : Scene b n P H O) {x} (hx : Small b x)
    (hd : n.Dated x) (nz : x ≠ 0) (rh : Rich n s.charge x) :
    Low (1.1 * b.i 13) (payout s x) ∧
    Price 0 ((x (n.date, .head)) / payout s x) ∧
    Price 0 (mon (b.i 13) * (x ⬝ᵥ code b n) / payout s x) := by
  have hb := s.pos
  rcases rh with ⟨ht, fee⟩ | ⟨head, foil⟩
  · unfold payout
    ezprice [hb, ht, fee, mix_close (n := n) hx hb]
  have eq : payout s x = mon (b.i 13) * (x ⬝ᵥ code b n) := by
    simp [payout, tone, head, foil]
  have low : Low (1.1 * b.i 13) (payout s x) := by
    have v : Low (b.i 7) (x ⬝ᵥ code b n) := by
      apply code_low s.ready hx
      obtain ⟨j, jne⟩ := Function.ne_iff.mp nz
      have live : n.Live j := by_contra fun h => jne (hd j h)
      cases h : tagAt n.date j
      · exact ⟨j, ⟨live, h⟩, jne⟩
      · rw [tagAt_some.mp h] at jne
        exact (jne (foil _)).elim
    rw [eq]; ezprice [hb, v]
  rw [head, ← eq, div_self low.ne_zero, zero_div]
  exact ⟨low, .zero, by zprice []⟩

lemma pieces_paid (s : Scene b n P H O) (star : n.kind = .star)
    {x} (hx : Small b x) (hd : n.Dated x) (nz : x ≠ 0) (rh : Rich n s.charge x) (y γ) :
    Price 0 ((x ⬝ᵥ piece s y γ) / payout s x) := by
  obtain ⟨low, head, mix⟩ := payout_low s hx hd nz rh
  have hb := s.pos
  have h : Price (-b.i 4) x := fun i => (hx i).2
  cases γ <;> simp [piece, dot_here, dotProduct_add, dotProduct_smul, slant, Slanted, star]
  · exact head
  · exact mix
  · ezprice [hb, h (n.date, .knot), low]
  · ezprice [hb, h (n.date, .tick), low]
  · rename_i t; ezprice [hb, h (n.date, .foil t), low]
  · have bnd : Price 0 s.kays.bid := s.ok.kays.bounded
    ezprice [hb, dot_price h bnd, low]

lemma payout_profit (s : Scene b n P H O) (star : n.kind = .star) x y :
    ∑ γ, (x ⬝ᵥ piece s y γ) * profit s γ = payout s x * s.q := by
  have foil t : (x ⬝ᵥ piece s y (.foil t)) * profit s (.foil t) =
      (s.charge t * x (n.date, .foil t)) * s.q := by
    simp [piece, dotProduct_add, dot_here, slant, Slanted, star, profit]
    have := (mon_pos (b.i 14)).ne'
    field_simp
  rw [total_channel]
  simp_rw [foil]
  simp [piece, dot_here, dotProduct_smul, profit, payout, tone, ← sum_mul]
  ring

set_option backward.isDefEq.respectTransparency.types false in
lemma Track.payout_eq (t : Track s p L) (hp : Floats b p) (star : n.kind = .star) x :
    half n L x 0 / s.q = payout s x := by
  have profit_eq γ :
      tab (.inr ⟨(), star⟩) (weights s p γ) = profit s γ := by
    rw [← mat_star (thin b) p.x p.z γ (p.shows (thin b) (due s) γ)]
    rw [p.momentum _ _ _ (hp.nz γ)]
    rfl
  rw [div_eq_iff s.ne, ← payout_profit s star x p.turn]
  simp_rw [← profit_eq]
  simp only [Bazaar.half, t.level, Fairground.level, dot_merge, Finset.sum_apply, tab, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro i _
  simp only [touches, Sum.elim_inr]
  split <;> simp [Line.momentum]

lemma Track.paid (t : Track s p L) (hp : Floats b p) (star : n.kind = .star)
    {x} (hx : Small b x) (hd : n.Dated x) (nz : x ≠ 0) (rh : Rich n s.charge x) j :
    Price 0 (half n L x j / gauge b j / payout s x) := by
  simp only [Bazaar.half, t.mom, Finset.sum_apply, sum_div]
  apply Price.sum; intro i _
  split
  · simp only [Pi.smul_apply, smul_eq_mul, raw_at, t.level, Fairground.level, dot_merge,
      sum_mul, sum_div]
    apply Price.sum; intro γ _
    have h := pieces_paid s star hx hd nz rh p.turn γ
    rw [mul_div_assoc, mul_assoc, mul_div_cancel_left₀ _ (gauge_ne b j)]
    rw [mul_div_right_comm]
    zprice [h, hp.wtPrice (due_price s) γ i, note_price hp i j]
  · simp

def aim (s : Scene b n P H O) : dims.Stand n.kind → K
  | (.inl _, _) => 0
  | (.inr _, j) => ![0, s.targetZ, s.targetX, 0] j

abbrev Launched (s : Scene b n P H O) :=
  Deck.Launch (b.i 7) (thin b) s.center s.radius (aim s)

set_option backward.isDefEq.respectTransparency.types false in
lemma Track.pilotHalf (t : Track s p L) (a : Optical n.kind) j :
    Bazaar.pilotHalf n L j =
    gauge b j * p.pilotBox (thin b) (.inr a, j) := by
  simp only [Bazaar.pilotHalf, t.pilot, Fairground.pilot, t.mom, Finset.sum_apply,
    Deck.pilotBox, span_apply _ _ _ _ (p.shows (thin b) 0 .head),
    Stop.box, tab, touches, mul_sum]
  apply sum_congr rfl; intro i _
  simp [raw_at, tuneNote, mul_ite, ite_apply]
  split; ring; rfl

theorem Track.optic (t : Track s p L) (hp : Launched s p) (star : n.kind = .star) :
    Optic b n L s.q s.charge s.targetX s.targetZ := by
  let a : Optical n.kind := ⟨(), star⟩
  have hb := s.pos
  constructor
  · rw [t.pilotHalf a]
    have h := congrFun (p.momentum _ 0 _ (hp.toOpen.nz .head)) (.inr a)
    change p.pilotBox _ (.inr a, 0) = 0 at h
    rw [h, mul_zero]
  · rw [t.pilotHalf a, gauge, ite_eq_right (by decide), one_mul]
    exact (hp.aim (.inr a, 2)).mono (by eprice [hb])
  · rw [t.pilotHalf a, gauge, ite_eq_left rfl, mul_div_cancel_left₀ _ (thin_ne _)]
    exact (hp.aim (.inr a, 1)).mono (by eprice [hb])
  · intro x hx
    rw [t.payout_eq hp.toOpen star, payout, add_sub_cancel_left]
    exact mix_close hx hb
  · intro x hx hd nz rh
    rw [t.payout_eq hp.toOpen star]
    have h := t.paid hp.toOpen star hx hd nz rh
    refine ⟨(payout_low s hx hd nz rh).1.mono (by eprice [hb]), ?_, h 1⟩
    intro j; specialize h j
    rw [div_right_comm] at h
    have := h.mul (gauge_price hb j).1
    rwa [div_mul_cancel₀ _ (gauge_ne _ _), zero_add] at this

abbrev Accepted (s : Scene b n P H O) (p : Hand n.kind) :=
  Sound b (due s) p

theorem enter [Lace] {C : Tablet} {s : C → Scene b n P H O} (h : Reads s)
    (hr : Ready b n.kind) :
    ∃ l, Play b C n.kind l ∧ ∀ᶠ t in l,
      Launched (s t.1) (unpack t.2) ∧ Accepted (s t.1) (unpack t.2) := by
  have l (i) : Lifts (fun c => aim (s c) i) := by
    rcases i with ⟨_ | _, j⟩
    · exact .const _
    fin_cases j
    · exact .const _
    · exact h.targetZ
    · exact h.targetX
    · exact .const _
  have fee (c) : Price 0 (aim (s c)) := by
    rintro ⟨_ | _, j⟩
    · exact .zero
    fin_cases j
    · exact .zero
    · exact (s c).ok.targetZ
    · exact (s c).ok.targetX
    · exact .zero
  obtain ⟨l, pl, launch⟩ := start hr h.center h.radius l (fun _ => (s _).ok.center)
    (fun _ => (s _).ok.radius) fee (by rintro _ (⟨_, _⟩ | _) <;> rfl)
  exact ⟨l, pl, launch.and (pl.sound h.due (fun _ => due_price _))⟩

end

/-!
# Reaching pace

Speed tests at a packet placement (ADS, annuli, F.D3).
We work on the rational chart through momentum solve, using
the homogeneous model for speed and the mixing code.

* Hem (or row-pair) mismatch lets us activate homogeneous
  solutions. This witnesses quantitative nonvanishing.
* Movements in the foil digits can themselves be transferred to
  movements on the chart, so get the relative estimates from
  the same sampler.
-/

open ZoomCalc

open Dim Place.Bazaar Voltage Filter Finset
open scoped Matrix
variable [Request] [Design] [Forecast] [Zoom]
variable {b : Book} {n : Node b.page} {P H : ℕ} {O : Type}

omit [Forecast] [Zoom] in
lemma spare [Lace] (k : Kind) (t : Option Tag) (S : Finset Part) (h : S.card ≤ 100) :
    ∃ b : dims.Bag k t, ∀ i ∈ b.set, dims.part i ∉ S := by
  obtain ⟨b, _, hb⟩ := dims.packAvoid k (fun _ : Unit => t)
    (le_trans (by simp) dims.big) S h
  exact ⟨b (), hb ()⟩

omit [Forecast] in
private lemma none_single (k : Kind) (v : Leg k) {t} (bag : dims.Bag k t)
    (z : Edge k → K) (a : K)
    (zero : ∀ i ∈ bag.set, dims.load z i + (if dims.hem i then a else 0) = 0) :
    dims.load z v + (if dims.hem v then a else 0) = 0 := by
  by_cases hk : k = .star
  · subst k
    have eq (i : Leg .star) : dims.load z i = dims.load z v := by
      apply sum_congr rfl; intro e _
      rw [ite_eq_left (by rfl), ite_eq_left (by rfl)]
    obtain ⟨l, hl, left⟩ := bag.left
    obtain ⟨r, hr, right⟩ := bag.right
    have a1 := zero l hl; have a2 := zero r hr
    rw [eq, ite_eq_left ⟨rfl, left⟩] at a1
    rw [eq, ite_eq_right (show ¬dims.hem r from mt And.right right)] at a2
    split <;> assumption
  simp only [hem, hk, false_and, ↓reduceIte, add_zero] at zero ⊢
  obtain ⟨x, hx, h⟩ := bag.solve .clear _ (dims.balanced_bit v (1 : K)) (fun _ h => False.elim h)
  have : ∑ i, x i * dims.load z i = 0 :=
    sum_eq_zero fun i _ => by
      by_cases ht : x i = 0
      · rw [ht, zero_mul]
      · rw [zero i (hx ht).1, mul_zero]
  calc
    _ = ∑ e, dims.bill x e * z e := by simp [load, h]
    _ = ∑ i, x i * dims.load z i := by
      simp [bill_eq, load, sum_mul, mul_sum]
      rw [sum_comm]
    _ = _ := this

omit [Zoom] in
lemma sees {m : Menu} (n : Node m) (i j) :
    (n.ray i).Sees j ↔ n.Live j ∧ dims.vis (dims.part i) (tagAt n.date j) := by
  change (_ ∧ held _ (tagAt n.date j)) ↔ _
  cases tagAt n.date j <;> rfl

theorem single [Lace] {m : Menu} (n : Node m) (v : Leg n.kind) (x : Chit m K)
    (visible : (n.ray v).Visible x) (nz : x ≠ 0) :
    ¬ ∀ j, Hem n (Pi.single v x) j := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp nz
  have seen : (n.ray v).Sees j := by_contra fun z => hj (visible j z)
  intro all
  obtain ⟨z, a, h⟩ := all j
  change ∀ i, _ → _ = _ + if dims.hem i then a else 0 at h
  obtain ⟨bag, res⟩ := spare n.kind (tagAt n.date j) {dims.part v} (by simp)
  apply hj
  have e := h v seen
  rw [Pi.single_eq_same] at e
  rw [e]
  apply none_single _ _ bag
  intro i hi
  have ne : i ≠ v := by rintro rfl; exact res i hi (mem_singleton_self _)
  rw [← h i ((sees ..).mpr ⟨seen.1, bag.visible i hi⟩), Pi.single_eq_of_ne ne]
  rfl

variable (s : Scene b n P H O) (p : Hand n.kind)

/-- Homogeneous weights. -/
abbrev dry (b : Book) {k : Kind} (p : Hand k) := p.wt (thin b) 0

def thrust (y : Word n) (f : dims.Channel → Leg n.kind → K) : KV 4 :=
  ∑ i, (y i ⬝ᵥ merge s p f i) • raw b p i

def rod (y : Word n) (o : KV 4) := thrust s p y (dry b p) + o

/-! ## Earnings -/

variable (y : Word n)

def Can (debt : dims.Channel → K) (push : KV 4) :=
  ∃ f, Price 0 f ∧ (∀ γ, Shows γ (f γ)) ∧
    (∀ γ, p.M (thin b) γ *ᵥ f γ = Sum.elim (fun _ => 0) (fun _ => debt γ)) ∧
    thrust s p y f = push

lemma thrust_zero : thrust s p y 0 = 0 := by simp [thrust, dot_merge]

lemma thrust_add (f g) : thrust s p y (f + g) = thrust s p y f + thrust s p y g := by
  simp only [thrust, dot_merge, Pi.add_apply, mul_add, sum_add_distrib, add_smul]

variable {s p y}

lemma Can.add {a c v w} (g : Can s p y a v) (h : Can s p y c w) :
    Can s p y (a + c) (v + w) := by
  obtain ⟨f, pf, vf, df, rfl⟩ := g
  obtain ⟨f', pf', vf', df', rfl⟩ := h
  refine ⟨f + f', pf.add pf', fun γ i e => by simp [vf γ i e, vf' γ i e], ?_, thrust_add ..⟩
  intro γ; rw [Pi.add_apply, Matrix.mulVec_add, df, df']
  funext r; cases r <;> simp

lemma Can.zero : Can s p y 0 0 :=
  ⟨0, .zero, fun _ _ _ => rfl, (by
    intro; rw [Pi.zero_apply, Matrix.mulVec_zero]
    funext r; cases r <;> rfl), thrust_zero ..⟩

lemma Can.neg {v} (g : Can s p y 0 v) : Can s p y 0 (-v) := by
  obtain ⟨f, pf, vf, df, rfl⟩ := g
  refine ⟨-f, pf.neg, fun γ i e => by simp [vf γ i e], ?_, ?_⟩
  · intro γ; rw [Pi.neg_apply, Matrix.mulVec_neg, df]
    funext r; cases r <;> simp
  · rw [eq_neg_iff_add_eq_zero, ← thrust_add, neg_add_cancel, thrust_zero]

section
variable {k : Kind}

structure Starter (b : Book) (p : Hand k) : Prop extends Deck.Budget 0 p where
  turnZero : p.turn = 0
  right (γ) : p.M (thin b) γ * p.t γ = 1

lemma ignite [Lace] (b : Book) (S : Finset Part) (hs : S.card ≤ 100)
    (x : Leg k → K) (hx : Price 0 x) :
    ∃ p, Starter b p ∧ ∀ i, dims.part i ∈ S → p.x i = x i ∧ p.z i = 0 := by
  obtain ⟨u, v, ⟨t⟩, hu, hv, agree⟩ := reserve wide S hs x 0 hx .zero
  choose T inv fee using t.full purse_one (thin b)
  exact ⟨{(0 : Hand k) with x := u, z := v, t := T},
    ⟨⟨hu, hv, .zero, fee, .zero, .zero, .zero, .zero, .zero⟩, rfl, inv⟩, agree⟩

end

lemma redeem (hp : Starter b p) {v} (h : Can s p y 0 v) (o) :
    ∃ p', Deck.Budget (-b.i 7) p' ∧ early b univ p' = 1 ∧ rod s p' y o = v + o := by
  obtain ⟨f, pf, vf, df, rfl⟩ := h
  let p' : Hand n.kind := {p with f}
  have fee : Deck.Budget 0 p' := {hp.toBudget with f := pf}
  refine ⟨p', Deck.budget (u := p'.pack) (fee.price.mono (by eprice [s.pos])),
    Deck.free _ _ _ (fun _ _ => hp.right _), ?_⟩
  have eq : dry b p' = f := funext fun γ => p'.fixed (thin b) 0 γ (vf γ) (by
    change p.M _ _ *ᵥ f _ = _
    rw [df]; funext r; cases r <;> rfl)
  rw [rod, eq]
  rfl

section
variable {k : Kind}

structure Token (k : Kind) where
  γ : dims.Channel
  x : Leg k → ℤ
  showOn (i) : x i ≠ 0 → dims.Holds (dims.part i) γ
  bill : dims.bill x = 0

namespace Token
omit [Forecast] [Zoom]

def empty (γ : dims.Channel) : Token k :=
  ⟨γ, 0, fun _ h => (h rfl).elim, by funext; simp [Dim.bill]⟩

def half (t : Token k) := ∑ i, if dims.hem i then t.x i else 0

def legs (t : Token k) := Function.support t.x

def Spends (t : Token k) (S : Finset Part) :=
  ∀ i ∈ t.legs, dims.part i ∈ S

lemma Spends.mono {t : Token k} {S T} (h : t.Spends S) (sub : S ⊆ T) : t.Spends T :=
  fun _ hi => sub (h _ hi)

lemma Spends.disjoint {t u : Token k} {S T} (h : t.Spends S) (g : u.Spends T)
    (d : Disjoint S T) : Disjoint t.legs u.legs :=
  Set.disjoint_left.mpr fun _ hi hj => disjoint_left.mp d (h _ hi) (g _ hj)

lemma mint [Lace] (t : Token k) (S : Finset Part) (hs : S.card ≤ 100) :
    ∃ u : Token k, u.γ = t.γ ∧ u.half = -t.half ∧
      ∃ T, u.Spends T ∧ Disjoint S T ∧ T.card ≤ 2 := by
  by_cases hk : k = .star
  swap
  · exact ⟨empty t.γ, rfl, by simp [half, hem, hk], ∅, fun _ h => (h rfl).elim,
      by simp, by simp⟩
  subst k
  obtain ⟨bag, safe⟩ := spare .star t.γ.tag S hs
  obtain ⟨i, hi, l⟩ := bag.left
  obtain ⟨j, hj, r⟩ := bag.right
  let x (v) := (if v = i then - t.half else 0) + (if v = j then t.half else 0)
  have supp v (h : x v ≠ 0) : v = i ∨ v = j := by contrapose! h; simp [x, h.1, h.2]
  have vis v (h : x v ≠ 0) : dims.Holds (dims.part v) t.γ := by
    apply (Channel.vis ..).mp; apply bag.visible; rcases supp v h with rfl | rfl <;> assumption
  have bill : dims.bill x = 0 := by
    funext e
    have all i : dims.On e i := rfl
    simp [bill_eq, all, x, sum_add_distrib]
  refine ⟨⟨t.γ, x, vis, bill⟩, rfl, ?_, {dims.part i, dims.part j}, ?_, ?_, card_le_two⟩
  · simp [half, ← sum_filter, x, sum_add_distrib, hem, l, r]
  · intro v hv; rcases supp v hv with rfl | rfl <;> simp
  · simp [safe _ hi, safe _ hj]

end Token

def Token.debt (t : Token k) (γ : dims.Channel) : K :=
  if γ = t.γ then t.half else 0

def Token.SetAt (t : Token k) (p : Hand k) (a : K) :=
  ∀ i ∈ t.legs, p.x i = a ∧ p.z i = 0

end

variable (s y)

def Token.gain (t : Token n.kind) :=
  ∑ i, (y i ⬝ᵥ piece s 0 t.γ) * (t.x i : K)

lemma spend (hp : Starter b p) {t : Token n.kind} {a}
    (h : t.SetAt p a) : Can s p y t.debt (t.gain s y • Dim.pitch a 0) := by
  let f γ i : K := if γ = t.γ then t.x i else 0
  have fee : Price 0 f := by intro γ i; unfold f; split <;> zprice []
  have vis (γ) : Shows γ (f γ) := by
    intro i e
    unfold f; split
    · subst γ
      rw [show t.x i = 0 from by_contra fun z => e (t.showOn i z), Int.cast_zero]
    rfl
  refine ⟨f, fee, vis, ?_, ?_⟩
  · intro γ
    by_cases u : γ = t.γ
    swap
    · have : f γ = 0 := funext fun _ => ite_eq_right u
      rw [this, Matrix.mulVec_zero]
      funext r; cases r <;> simp [Token.debt, u]
    subst γ
    funext r; rcases r with ⟨e, j⟩ | star
    · rw [mat_seat _ _ _ _ (vis _)]
      have eq i : f t.γ i * note (thin b) (p.x i) (p.z i) j =
          (t.x i : K) * note (thin b) a 0 j := by
        by_cases z : t.x i = 0
        · simp [f, z]
        simp [f, (h i z).1, (h i z).2]
      simp only [Dim.bill, eq, ← sum_mul, ← Int.cast_sum]
      change ((dims.bill t.x e.val : ℤ) : K) * _ = 0
      simp [t.bill]
    · rw [mat_star _ _ _ _ (vis _)]
      simp [tab, touches, f, Token.debt, Token.half, hem, star.property, apply_ite]
  · simp only [thrust, dot_merge, Token.gain, sum_smul, hp.turnZero]
    apply sum_congr rfl; intro i _
    simp only [f, mul_ite, mul_zero, ite_smul, zero_smul, sum_ite_eq', mem_univ, ↓reduceIte]
    by_cases z : t.x i = 0
    · simp only [z, Int.cast_zero, mul_zero, zero_smul]
    simp only [raw, (h i z).1, (h i z).2, mul_zero]

omit [Request] [Design] [Forecast] in
lemma int_sum {I : Type} {x : I → K} {u : Finset I} (h : ∀ i ∈ u, IntK (x i)) :
    IntK (∑ i ∈ u, x i) := by
  classical
  induction u using Finset.induction with
  | empty => rw [sum_empty]; exact .zero
  | @insert i u hi ih =>
      rw [sum_insert hi]
      exact (h _ (mem_insert_self ..)).add (ih fun _ hj => h _ (mem_insert_of_mem hj))

def Admits (x : Leg n.kind → ℤ) : Prop :=
  ∃ t : Token n.kind, t.x = x ∧ Low (b.i 14) (t.gain s y)

lemma admits (hy : ∀ i, Small b (y i)) {x j} (live : n.Live j)
    (g : dims.Profit (tagAt n.date j) (fun i => y i j) x) :
    Admits s y x := by
  let z : Chit b.page K := fun j => ∑ i, (x i : K) * y i j
  have zz : z j ≠ 0 := by simpa [z, zsmul_eq_mul] using g.2.2
  have small : Small b z := fun j =>
    ⟨int_sum (fun _ _ => (IntK.intCast _).mul (hy _ j).1),
      Price.sum (fun _ _ => ((Price.intCast _).mul (hy _ j).2).mono (by simp))⟩
  have via (γ : dims.Channel) (eq : γ.tag = tagAt n.date j)
      (low : Low (b.i 14) (z ⬝ᵥ piece s 0 γ)) : Admits s y x := by
    refine ⟨⟨γ, x, fun i h => (Channel.vis ..).mp (by rw [eq]; exact g.1 i h), g.2.1⟩, rfl, ?_⟩
    convert low using 1
    simp [Token.gain, z, dotProduct, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl; intros; apply sum_congr rfl; intros; ring
  cases h : tagAt n.date j with
  | none =>
    apply via .mix (by rw [h]; rfl)
    have c := code_low s.ready small ⟨j, ⟨live, h⟩, zz⟩
    simp [piece, dotProduct_smul]
    ezprice [s.pos, c]
  | some t =>
    apply via (.foil t) (by rw [h]; rfl)
    simp [piece, dotProduct_add, dot_here, slant, ← tagAt_some.mp h]
    zprice [low_of_int (small j).1 zz]

lemma push_long [Lace] (hy : ∀ i, Small b (y i)) (loss : ¬ ∀ j, Hem n y j) :
    ∃ p, Starter b p ∧ ∃ v, Can s p y 0 v ∧ Low (b.i 14) (v 0) := by
  obtain ⟨j, hj⟩ := not_forall.mp loss
  have live : n.Live j := by_contra fun z => hj ⟨0, 0, fun _ w => (z w.1).elim⟩
  have hem : ¬dims.InHem (tagAt n.date j) (fun i => y i j) := by
    rintro ⟨c, z, h⟩
    exact hj ⟨z, c, fun i w => sub_eq_iff_eq_add.mp
      (h i (Set.mem_univ _) ((sees ..).mp w).2)⟩
  obtain ⟨S, hs, x, supp, g, half⟩ := dims.earn hem
  obtain ⟨t, rfl, low⟩ := admits s y hy live g
  obtain ⟨p, hp, on⟩ := ignite (k := n.kind) b S (by omega) 0 .zero
  have debt : t.debt = 0 := by funext; simp [Token.debt, Token.half, half]
  have h := spend s y hp (t := t) (a := 0) (fun i hi => on i (supp hi))
  rw [debt] at h
  exact ⟨p, hp, _, h, by simpa [Dim.pitch]⟩

def planePair (a c : K) : KV 4 := a • Dim.pitch 0 0 + c • Dim.pitch 1 0

omit [Request] [Design] [Forecast] in
lemma plane_sq (a c : K) : square (planePair a c) = -(a * c) := by
  simp [square, planePair, Dim.pitch]; ring

lemma plane_choose {s : Scene b n P H O} {y : Word n} {a c d f}
    (h : Can s p y 0 (planePair a c)) (g : Can s p y 0 (planePair d f))
    (ha : Low (b.i 14) a) (hf : Low (b.i 14) f) :
    ∃ v, Can s p y 0 v ∧ Low (2 * b.i 14) (square v) := by
  by_cases hc : Low (b.i 14) c
  · exact ⟨_, h, by rw [plane_sq]; zprice [ha, hc]⟩
  by_cases hd : Low (b.i 14) d
  · exact ⟨_, g, by rw [plane_sq]; zprice [hd, hf]⟩
  have eq : planePair a c + planePair d f = planePair (a + d) (c + f) := by
    simp only [planePair, add_smul]; abel
  have r := h.add g
  rw [add_zero, eq] at r
  exact ⟨_, r, by rw [plane_sq]; zprice [ha, hf, hc, hd]⟩

omit [Forecast] in
private lemma debt_clear {k : Kind} {t u : Token k} (h : u.γ = t.γ) (g : u.half = -t.half) :
    t.debt + u.debt = 0 := by
  funext γ
  by_cases e : γ = t.γ <;> simp [Token.debt, h, g, e]

lemma plane_launch [Lace] {t u : Token n.kind} {S : Finset Part} (hs : S.card ≤ 10)
    (ht : t.Spends S) (hu : u.Spends S) (d : Disjoint t.legs u.legs)
    (lt : Low (b.i 14) (t.gain s y)) (lu : Low (b.i 14) (u.gain s y)) :
    ∃ p, Starter b p ∧ ∃ v, Can s p y 0 v ∧ Low (2 * b.i 14) (square v) := by
  classical
  obtain ⟨f, ef, hf, T, sf, dT, cT⟩ := Token.mint t S (by omega)
  have ct := card_union_le S T
  obtain ⟨g, eg, hg, R, sg, dR, cR⟩ := Token.mint u (S ∪ T) (by omega)
  let x : Leg n.kind → K := fun i => if i ∈ t.legs ∪ g.legs then 0 else 1
  have hx : Price 0 x := by intro; unfold x; split <;> zprice []
  obtain ⟨p, hp, on⟩ := ignite b (S ∪ T ∪ R) (by have := card_union_le (S ∪ T) R; omega) x hx
  have zero {w : Token n.kind} (hw : w.Spends (S ∪ T ∪ R)) (sub : w.legs ⊆ t.legs ∪ g.legs) :
      w.SetAt p 0 := by
    intro i hi
    simpa only [x, ite_eq_left (sub hi)] using on i (hw i hi)

  have one {w : Token n.kind} (hw : w.Spends (S ∪ T)) (d : Disjoint t.legs w.legs) :
      w.SetAt p 1 := by
    intro i hi
    have h : i ∉ t.legs ∪ g.legs := fun a => Or.elim a
      (Set.disjoint_right.mp d hi)
      (Set.disjoint_left.mp (hw.disjoint sg dR) hi)
    simpa only [x, ite_eq_right h] using on i (mem_union_left _ (hw i hi))
  have a := spend s y hp (zero (ht.mono (subset_union_left.trans subset_union_left))
    Set.subset_union_left)
  have b1 := spend s y hp (one (sf.mono subset_union_right) (ht.disjoint sf dT))
  have a2 := spend s y hp (zero (sg.mono subset_union_right) Set.subset_union_right)
  have b2 := spend s y hp (one (hu.mono subset_union_left) d)
  have j := a.add b1
  have l := a2.add b2
  rw [debt_clear ef hf] at j
  rw [add_comm, debt_clear eg hg] at l
  exact ⟨p, hp, plane_choose j l lt lu⟩

lemma push_mass [Lace] (hy : ∀ i, Small b (y i))
    (loss : ¬ ∃ v, ∀ j, Bazaar.Row n y j {v}ᶜ) :
    ∃ p, Starter b p ∧ ∃ v, Can s p y 0 v ∧ Low (2 * b.i 14) (square v) := by
  have h : ¬∃ v, ∀ j : {j // n.Live j},
      dims.InRow (tagAt n.date j.val) (fun i => y i j.val) {v}ᶜ := by
    rintro ⟨v, h⟩
    apply loss; refine ⟨v, fun j => ?_⟩
    by_cases l : n.Live j
    · obtain ⟨z, hz⟩ := h ⟨j, l⟩
      exact ⟨z, fun i hi e => hz i hi ((sees ..).mp e).2⟩
    · exact ⟨0, fun _ _ e => (l e.1).elim⟩
  obtain ⟨S, hs, i, j, x, z, gx, gz, d, sub⟩ := dims.pairEarn _ _ h
  obtain ⟨t, rfl, lt⟩ := admits s y hy i.property gx
  obtain ⟨u, rfl, lu⟩ := admits s y hy j.property gz
  exact plane_launch s y hs (t := t) (u := u)
    (fun _ hi => sub (Or.inl hi)) (fun _ hi => sub (Or.inr hi)) d lt lu

/-! ## Movement -/

lemma dot_slip {m : Menu} (d : Date m) {x y : Chit m K}
    (h : ∀ j, tagAt d j = none → x j = y j) (v : Chit m K) :
    y ⬝ᵥ v = x ⬝ᵥ v + ∑ t, (y (d, .foil t) - x (d, .foil t)) * v (d, .foil t) := by
  rw [← sub_eq_iff_eq_add', ← sub_dotProduct, dotProduct]
  let f (t : Tag) : Index m := (d, .foil t)
  rw [← sum_subset (s₁ := univ.image f) (subset_univ _) (by
    intro j _ hj
    cases ht : tagAt d j
    · rw [Pi.sub_apply, h j ht, sub_self, zero_mul]
    · rw [tagAt_some.mp ht] at hj
      exact (hj (mem_image.mpr ⟨_, mem_univ _, rfl⟩)).elim)]
  rw [sum_image (by simp [Set.InjOn, f])]
  rfl

lemma merge_foil (p : Hand n.kind) f i t :
    merge s p f i (n.date, .foil t) = mon (b.i 14) * f (.foil t) i := by
  simp [merge, piece_foil]

omit [Forecast] in
lemma mat_any {k : Kind} (h : K) (x z : Leg k → K) (γ δ)
    {v : Leg k → K} (hv : Shows γ v) (hv' : Shows δ v) :
    mat h x z γ *ᵥ v = mat h x z δ *ᵥ v := by
  funext r
  rcases r with ⟨_, _⟩ | _
  · rw [mat_seat _ _ _ _ hv, mat_seat _ _ _ _ hv']
  · rw [mat_star _ _ _ _ hv, mat_star _ _ _ _ hv']

omit [Forecast] in
lemma open_shows {k : Kind} {γ} (h : ∀ a, dims.Holds a γ) (x : Leg k → K) :
    Shows γ x := fun _ e => (e (h _)).elim

lemma dry_price {k : Kind} {p : Hand k} (hp : Floats b p) : Price 0 (dry b p) :=
  hp.wtPrice .zero

lemma dry_add {k : Kind} (p : Hand k) (v : dims.Channel → Leg k → K)
    (vis : ∀ γ, Shows γ (v γ)) (pay : ∀ γ, p.M (thin b) γ *ᵥ v γ = 0) :
    dry b {p with f := p.f + v} = dry b p + v := by
  funext γ i
  change shutter γ (_ + p.key _ γ *ᵥ (_ - p.M _ γ *ᵥ (p.f γ + v γ))) i =
    dry b p γ i + v γ i
  rw [Matrix.mulVec_add, pay, add_zero]
  simp only [shutter, dry, Deck.wt, Pi.add_apply]
  split
  · exact add_right_comm ..
  · rw [vis γ i ‹_›, add_zero]

lemma rod_transfer (hp : Floats b p)
    (z : Word n) (h : Tag → K) (src : Dot) (fee : Price (-b.i 4) h)
    (opt : src = .head ∨ src = .knot)
    (eq : ∀ i j, z i j = y i j + (tagAt n.date j).elim 0 (fun t => h t * y i (n.date, src))) :
    ∃ p' : Hand n.kind, Price (2 * b.i 13) (p'.pack - p.pack) ∧ early b univ p' = early b univ p ∧
      ∀ o, rod s p' y o = rod s p z o := by
  have hb := s.pos
  obtain ⟨δ, hold, m, low, key⟩ : ∃ δ, (∀ a, dims.Holds a δ) ∧
      ∃ m, Low (2 * b.i 13) m ∧ piece s p.turn δ = here n src m := by
    rcases opt with rfl | rfl
    · exact ⟨.head, fun _ => trivial, 1, by ezprice [hb], rfl⟩
    · exact ⟨.knot, fun _ => trivial, mon _, by zprice [], rfl⟩
  let u := ∑ t, (h t * mon (b.i 14) / m) • dry b p (.foil t)
  have cheap : Price (2 * b.i 13) u := by
    apply Price.sum; intro t _
    ezprice [hb, fee t, low, dry_price hp (.foil t)]

  let v γ := if γ = δ then u else 0
  have vis γ : Shows γ (v γ) := by
    unfold v; split
    · subst γ; exact open_shows hold _
    · exact fun _ _ => rfl
  have pay γ : p.M (thin b) γ *ᵥ v γ = 0 := by
    unfold v; split
    swap; exact Matrix.mulVec_zero _
    subst γ; rw [Matrix.mulVec_sum]
    apply sum_eq_zero; intro t _
    rw [Matrix.mulVec_smul]
    have e : p.M (thin b) δ *ᵥ dry b p (.foil t) = 0 :=
      (mat_any _ _ _ _ _ (open_shows hold _) (p.shows (thin b) 0 (.foil t))).trans
        (p.momentum _ _ _ (hp.nz _))
    rw [e, smul_zero]
  refine ⟨{p with f := p.f + v}, ?_, rfl, ?_⟩
  · intro r; cases r <;> simp [Deck.pack]
    rename_i γ i; unfold v; split; exact cheap i; exact .zero
  intro o
  rw [rod, dry_add p v vis pay]
  change thrust s p y _ + _ = thrust s p z _ + _
  apply congrArg (· + o)
  apply sum_congr rfl; intro i _
  apply congrArg (· • raw b p i)
  rw [dot_slip n.date (x := y i) (y := z i) (by intro j e; simp [eq, e])]
  simp only [merge_foil, eq, tagAt_foil, Option.elim_some, add_sub_cancel_left,
    dot_merge, Pi.add_apply, mul_add, sum_add_distrib]
  congr 1
  simp only [v, ite_apply, Pi.zero_apply, mul_ite, mul_zero, sum_ite_eq',
    mem_univ, ↓reduceIte, key, dot_here, u, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
  apply sum_congr rfl; intro t _
  rw [← mul_assoc, mul_assoc _ m, mul_div_cancel₀ _ low.ne_zero]
  ring

variable {s y} {L : Lines n}

lemma Track.move (t : Track s p L) (hp : Floats b p) (hy : Price (-b.i 4) y)
    {y'} (move : Move b n y y') (o) :
    ∃ z, Price (-(2 * b.i 4)) z ∧ blade n L o y' = blade n L o z ∧
    ∃ p' : Hand n.kind, Price (2 * b.i 13) (p'.pack - p.pack) ∧ early b univ p' = early b univ p ∧
      rod s p' y o = rod s p z o := by
  obtain ⟨h, src, fee, opt, eq⟩ := move
  let z i j := y i j + (tagAt n.date j).elim 0 (fun t => h t * y i (n.date, src))
  obtain ⟨p', cheap, d, rod⟩ := rod_transfer s y hp z h src fee
    (opt.imp_right And.right) (fun _ _ => rfl)
  refine ⟨z, ?_, ?_, p', cheap, d, rod o⟩
  · intro i j; unfold z
    apply Price.add ((hy i j).mono (by eprice [s.pos]))
    cases tagAt n.date j
    · exact .zero
    · exact ((fee _).mul (hy i _)).mono (by linarith)
  · unfold blade; apply congrArg (· + o)
    apply sum_congr rfl; intro i _
    apply congrArg (· • (L i).momentum)
    rw [t.level]; apply sum_congr rfl; intro j _
    by_cases e : (n.ray i).Sees j
    · rw [eq i j e]
    · simp [level_hidden s _ _ _ e]

lemma thrust_price (s : Scene b n P H O) (hp : Floats b p)
    {r a} (hy : Price r y) {f} (hf : Price a f) :
    Price (r + a) (thrust s p y f) := by
  apply Price.sum; intro i _
  rw [← add_zero (r + a)]
  apply Price.smul _ (raw_price hp i)
  rw [dot_merge]
  apply Price.sum; intro γ _
  apply Price.mul _ (hf γ i)
  exact (dot_price (hy i) (piece_price s hp.turn γ)).mono (by simp)

def readout : Bool → KV 4 → K
  | false => fun v => v 0
  | true => square

omit [Request] [Design] [Forecast] in
lemma square_diff {x y : KV 4} {r a}
    (hy : Price r y) (hd : Price a (x - y)) (le : r ≤ a) :
    Price (r + a) (square x - square y) := by
  have hx : Price r x := by simpa using (hd.mono le).add hy
  have e : square x - square y =
      -2 * (x 0 * (x - y) 3 + y 3 * (x - y) 0) +
      (x 1 + y 1) * (x - y) 1 + (x 2 + y 2) * (x - y) 2 := by
    simp only [square, Pi.sub_apply]; ring
  rw [e]
  zprice [hx 0, hy 3, hd 3, hd 0, hx 1, hy 1, hd 1, hx 2, hy 2, hd 2]

variable {o : KV 4}

lemma Track.error (t : Track s p L) (hp : Floats b p) (hy : Price (-(2 * b.i 4)) y)
    (ho : Price (-b.i 4) o) (d : Bool) :
    Price (2 * b.i 15) (readout d (blade n L o y) - readout d (rod s p y o)) := by
  have hb := s.pos
  have fee : Price (-(2 * b.i 4)) (rod s p y o) :=
    ((thrust_price s hp hy (dry_price hp)).mono (by simp)).add (ho.mono (by eprice [hb]))
  have err : Price (0.3 * b.i 16) (blade n L o y - rod s p y o) := by
    have g : Price (0.4 * b.i 16) (weights s p - dry b p) := hp.wt_gap (due_small s)
    simp only [blade, t.level, t.mom, rod, add_sub_add_right_eq_sub]
    change Price _ (thrust s p y (weights s p) - _)
    have eq := thrust_add s p y (weights s p - dry b p) (dry b p)
    rw [sub_add_cancel] at eq
    rw [eq, add_sub_cancel_right]
    exact (thrust_price s hp hy g).mono (by eprice [hb])
  cases d
  · exact (err 0).mono (by eprice [hb])
  · exact (square_diff fee err (by eprice [hb])).mono (by eprice [hb])

omit [Request] [Design] [Forecast] in
lemma recoverRod (d : Bool) {r} {v : KV 4}
    (zero : Price r (readout d o)) (plus : Price r (readout d (v + o)))
    (minus : Price r (readout d (-v + o))) :
    Price r (readout d v) := by
  cases d
  · simpa [readout] using plus.sub zero
  · simp only [readout] at *
    rw [show square v = (square (v + o) + square (-v + o)) / 2 - square o by
      simp only [square, Pi.add_apply, Pi.neg_apply]; ring]
    zprice [zero, plus, minus]

abbrev Bonus (s : Scene b n P H O) (d : Bool) (y : Word n) (o : KV 4) :=
  Prize b (b.i 7) (b.i 8) (early b univ) (fun p => readout d (rod s p y o))

variable {d : Bool}

lemma Bonus.recovers (win : Bonus s d y o p)
    {p' : Hand n.kind} (st : Starter b p') {v} (h : Can s p' y 0 v)
    {r} (hr : Price r (readout d (rod s p y o))) :
    Price (r - b.i 8) (readout d v) ∧ Price (r - b.i 8) (readout d o) := by
  have earn {v} (h : Can s p' y 0 v) : Price (r - b.i 8) (readout d (v + o)) := by
    obtain ⟨t, fee, e, eq⟩ := redeem st h o
    rw [← eq]; exact win.earn _ hr t fee e
  have zero : Price (r - b.i 8) (readout d o) := by simpa using earn Can.zero
  exact ⟨recoverRod d zero (earn h) (earn h.neg), zero⟩

lemma sprint (t : Track s p L) (hp : Floats b p) (win : Bonus s d y o p)
    (hy : Price (-b.i 4) y) (ho : Price (-b.i 4) o)
    {p' : Hand n.kind} (st : Starter b p') {v} (h : Can s p' y 0 v)
    (low : Low (2 * b.i 14) (readout d v)) :
    Low (b.i 15) (readout d (blade n L o y)) ∧
    Price (-b.i 10) (readout d o / readout d (blade n L o y)) ∧
    ∀ y', Move b n y y' →
      Price (b.i 12) (readout d (blade n L o y') / readout d (blade n L o y) - 1) := by
  have hb := s.pos
  have low' : Low (b.i 15) (readout d (rod s p y o)) := by
    rintro ⟨r, gt, fee⟩
    exact low ((win.recovers st h fee).1.high
      (lt_sub_iff_add_lt.mpr (lt_trans (by eprice [hb]) gt)))
  obtain ⟨r, ex⟩ := exists_exact low'.ne_zero

  have le := ex.price.le low'
  have bound : r + b.i 13 ≤ 2 * b.i 15 := (add_le_add_left le _).trans (by eprice [hb])
  have err := (t.error hp (hy.mono (by eprice [hb])) ho d).mono bound
  have ex' : ExactPrice r (readout d (blade n L o y)) := by
    simpa using ex.add (err.high (lt_add_of_pos_right _ (by eprice [hb])))
  refine ⟨ex'.low.mono le, ((win.recovers st h ex.price).2.div ex'.low).mono ?_, ?_⟩
  · rw [sub_right_comm, sub_self]
    eprice [hb]
  intro y' move
  obtain ⟨z, fee, eq, p'', cost, den, c⟩ := t.move hp hy move o
  have gap : Price (r + b.i 13) (readout d (rod s p z o) - readout d (rod s p y o)) := by
    rw [← c]; exact win.shift _ ex.price p'' cost den
  have err' := (t.error hp fee ho d).mono bound
  have diff := (err'.add gap).sub err
  rw [sub_add_sub_cancel, sub_sub_sub_cancel_right] at diff
  rw [eq, div_sub_one ex'.ne_zero]
  apply (diff.div ex'.low).mono
  rw [add_sub_cancel_left]; eprice [hb]

lemma Track.speed [Lace] (t : Track s p L) (hp : Floats b p) (fee : Price (-b.i 4) o)
    (win : ∀ d y, (∀ i, Small b (y i)) → Bonus s d y o p) :
    Speed b n L o := by
  constructor
  · intro y hy loss
    obtain ⟨_, st, v, h, low⟩ := push_long s y hy loss
    have a := sprint t hp (win false y hy) (fun i j => (hy i j).2) fee st h
      (low.mono (by eprice [s.pos]))
    exact a
  · intro y hy loss
    obtain ⟨_, st, v, h, low⟩ := push_mass s y hy loss
    have a := sprint t hp (win true y hy) (fun i j => (hy i j).2) fee st h low
    exact ⟨a.1, a.2.2⟩

/-! ## Entering speed tests -/

lemma Reads.write_rod {α β : Type} [Reps α β] {s : α → Scene b n P H O}
    (h : Reads s) {y : α → Word n} {o : α → KV 4}
    (hy : ∀ i j, Lifts fun c => y c i j)
    (ho : ∀ i, Lifts fun c => o c i) (d : Bool) :
    writesAt (page (thin b) univ) (dSpeed n.kind)
      (fun c p => readout d (rod (s c) p (y c) (o c))) := by
  have comp j : Writes (page (thin b) univ) (dims.dW n.kind + 20)
      (fun w => rod (s w.1) (unpack w.2) (y w.1) (o w.1) j) := by
    simp only [rod, thrust, dot_merge, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply Writes.add _ (.backdrop (ho j))
    apply Writes.sum; intro i _
    refine Writes.mono (n := _) (?_ : Writes _ ((1 + dims.dW n.kind) + 2) _) (by omega)
    apply Writes.mul _ (write_raw ..)
    apply Writes.sum; intro γ _
    refine .mul ?_ (write_wt (thin b) univ (g := fun _ => 0) (given _) γ (mem_univ _) i)
    exact .sum (fun _ _ => .scale (.backdrop (hy i _)) (h.write_piece _ _))
  cases d <;> unfold writesAt
  · exact (comp 0).mono (by unfold dSpeed; omega)
  · simp only [readout, square, sq]
    exact .add (.add (.mul (.scale (.const _) (comp _)) (comp _))
      (.mul (comp _) (comp _))) (.mul (comp _) (comp _))

def behind (s : Scene b n P H O) (j : Option O) (x : Chit b.page K) :=
  j.elim 0 (s.toCask.offset · x)

lemma behind_price (s : Scene b n P H O) j {x} (hx : Small b x) :
    Price (-b.i 4) (behind s j x) := by
  cases j
  · exact .zero
  · rename_i j
    exact .sum fun i _ => ((hx i).2.smul (show Price 0 (s.older j i)
      from s.ok.older j i)).mono (by simp)

abbrev PoolN (b : Book) (n : Node b.page) := Pool b n.kind

def getX {k : Kind} (a : Pool b k) (i) := decode a (none, i)
def getY {k : Kind} (a : Pool b k) (i j) := decode a (some i, j)

lemma encode_words (hb : 0 < b.f) {x} (hx : Small b x) {y : Word n} (hy : ∀ i, Small b (y i)) :
    ∃ a : PoolN b n, getX a = x ∧ getY a = y := by
  let w (a : Address b.page n.kind) := a.1.elim x y a.2
  have h : ∀ i, IntK (w i) ∧ Price (-b.i 4) (w i)
    | (none, j) => hx j
    | (some i, j) => hy i j
  obtain ⟨a, e⟩ := encode hb w (fun i => (h i).1) (fun i => (h i).2)
  exact ⟨a, funext (fun i => congrFun e (none, i)),
    funext (fun i => funext (fun j => congrFun e (some i, j)))⟩

lemma small_zero (b : Book) : Small b 0 := fun _ => ⟨.zero, .zero⟩

def Pace (s : Scene b n P H O) (p : Hand n.kind) :=
  ∀ L, Track s p L → Speed b n L 0 ∧ ∀ o x, Small b x → Speed b n L (s.toCask.offset o x)

open scoped ZoomCalc.Tablet

lemma Play.pace [Lace] [Finite O] {C : Tablet} {l} (pl : Play b C n.kind l)
    {s : C → Scene b n P H O} (h : Reads s) :
    ∀ᶠ t in l, Pace (s t.1) (unpack t.2) := by
  have win : ∀ᶠ t in l, ∀ d j (a : PoolN b n),
      Bonus (s t.1) d (getY a) (behind (s t.1) j (getX a)) (unpack t.2) := by
    refine eventually_all.mpr fun d => eventually_all.mpr fun j => ?_
    have r : Reads (fun w : C × PoolN b n => s w.1) := h.pull (f := Prod.fst) LiftsOn.id.fst
    have ho i : Lifts (fun w : C × PoolN b n => behind (s w.1) j (getX w.2) i) := by
      cases j
      · exact .const _
      · simp only [behind, Option.elim_some, Cask.offset, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul]
        apply LiftsOn.sum; intro j _
        exact (LiftsOn.id.snd.post (decode_read _)).mul (r.older _ j i)
    exact pl.first univ (fun w p => readout d (rod (s w.1) p (getY w.2)
      (behind (s w.1) j (getX w.2)))) (r.write_rod
        (fun i j => LiftsOn.id.snd.post (decode_read _)) ho d) (by simp [budget])
  filter_upwards [pl.float, win] with t hp win L ht
  have all j x (hx : Small b x) : Speed b n L (behind (s t.1) j x) := by
    apply ht.speed hp (behind_price _ _ hx)
    intro d y hy
    obtain ⟨a, rfl, rfl⟩ := encode_words pl.pos hx hy
    exact win d j a
  exact ⟨all none 0 (small_zero b), fun o => all (some o)⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Fairground
