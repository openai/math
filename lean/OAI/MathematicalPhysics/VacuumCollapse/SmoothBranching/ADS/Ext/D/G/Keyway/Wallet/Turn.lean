module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway.Wallet.Dyad

/-!
# Physical requests on a long chord
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway.Wallet

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide Head Geo DSL Lyre Grade Grade.Therapy
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom] [Camera] [Flute] [E.Size]

variable {i : Issue} {o : Clinic i} {t : Order o}

variable (w : Wallet t)

variable [Pen.Press] {ζ : Slip}

def lead (p : Pool i.menu) (a) := - contract (w.wing.w 0 a) (i.roll.shift p)

abbrev prelude (p) (a) := KC.phase (w.lead p a)

omit [Pen.Press] [Camera] in
theorem prelude_cancel (p a) : w.chord p a * w.prelude p a = 1 := by
  rw [prelude, lead, KC.phase_neg]
  exact mul_inv_cancel₀ (KC.phase_ne_zero _)

abbrev damp (n : ℕ) (a : Coord K) : KC := ((w.amplitude a : KC)^n)⁻¹

abbrev offset (i : Issue) := i.y.f * (db i.menu * c 8)

def toll (k : Txn.Pol) (a : Coord K) : KC :=
  (2 / KC.I * w.damp 22 a / (i.roll.offset : KC)) * Txn.dual i t.h a k

namespace Cert

variable {w} (r : w.Cert ζ)

include r

theorem echo [Travel] : w.Fabric w.Pane (fun x => w.wing.w 0 (seat x)) where
  deck _ p hx _ := p.w0 hx
  calm k := by
    change Arc (w.wing.w 0 ∘ _)
    rw [← r.wing]
    exact (r.traction.route.view k.trail).w
  lift := by
    obtain ⟨_,_,_,q,_⟩ := r.lucid.clear
    exact q.w.lifts.comp (.pair (.const 0) (.pair (.const 0) (seat_lifts.restrict _)))
      (fun _ _ => trivial)

theorem lead [Travel] (p) : w.Fabric w.Pane (fun x => w.lead p (seat x)) :=
  (Fabric.sumK (s := Finset.univ) fun _ _ =>
    Fabric.sumK (s := Finset.univ) fun _ _ =>
      (r.echo.entry _ _).mulK (Fabric.const _)).negK

variable [Heads]

theorem offset_price : ExactPrice (offset i) i.roll.offset := by
  rw [r.credible.receipt.well.register.offset]
  exact .mon _

theorem shift_price (p) : Price (offset i) (i.roll.shift p) := by
  rw [r.credible.receipt.well.ink.printed.shift]
  cases p with
  | solo => exact Price.zero
  | pole => exact Price.zero
  | stress d =>
    intro j k
    change Price _ (Pen.Print.offset i.roll.offset d j k)
    simp only [Pen.Print.offset, Matrix.of_apply]
    split_ifs <;> first | exact Price.zero | exact r.offset_price.price

theorem lead_price (p) {a} (ha : w.Pane a) : Price 0 (w.lead p a) := by
  have pr := r.credible.ready.f_pos
  have u := mul_lt_mul_of_pos_left t.band.scale_bounds.2 pr
  have d : 0 ≤ -w.lucidFee + offset i := by eprice [pr,u]
  have v := r.lucid.field_price (r.lucid.lit ha.1)
  unfold Wallet.lead contract
  exact Price.neg (Price.sum fun _ _ => Price.sum fun _ _ =>
    ((v _ _).mul (r.shift_price p _ _)).mono d)

theorem prelude [Travel] [ElemTheory] (p) :
    w.Fabric w.Pane (fun x => w.prelude p (seat x)) where
  lift := (r.lead p).lift.phase
  calm h := ((r.lead p).calm h).phase (fun _ hv =>
    (r.lead_price p (h.all hv)).sub (r.lead_price p (h.all zero_mem_delta)))
  deck d k hx hy := congrArg KC.phase ((r.lead p).deck d k hx hy)

variable [CameraLaw] [ArcTheory] [ElemTheory]

theorem damp_price (n) {a} (ha : w.Pane a) : Price 0 (w.damp n a) :=
  ((r.amp_price ha).ofK.pow n).low.inv.mono (by simp)

theorem damp [Travel] (n) : w.Fabric w.Pane (fun x => w.damp n (seat x)) := by
  have b := r.amp.inverse (fun _ hx => r.amp_price hx)
  refine ((b.map (g := fun x => x^n) (.pow .id n) (.pow .id n)).ofK).congr ?_
  intro x _
  simp [Wallet.damp, inv_pow]

omit r [Request] [Design] [Forecast] [Camera] [Pen.Press] [Flute] [E.Size] [Heads]
    [CameraLaw] [ArcTheory] [ElemTheory] in
theorem north : Price 0 (![1,0] : Fin 2 → K) := by
  intro j
  fin_cases j
  · exact Price.one
  · exact Price.zero

theorem toll_price (k) {a} (ha : w.Pane a) : Price (-offset i) (w.toll k a) := by
  have d : Price 0 (Txn.dual i t.h a k) :=
    (r.lustre ha).physical north ExactPrice.one.low _ _ k
  exact (((((Price.ofNat 2).div ExactPrice.I.low).mul (r.damp_price 22 ha)).div
    r.offset_price.ofK.low).mul d.ofK).mono (by simp)

theorem toll [Travel] (k) : w.Fabric w.Pane (fun x => w.toll k (seat x)) := by
  unfold Wallet.toll
  simp only [div_eq_mul_inv]
  refine (((Fabric.const _).mul (r.damp _)).mul (Fabric.const _)).mul ?_
  exact (r.physical north ExactPrice.one.low _ _ k).ofK

end Cert

abbrev Priced {X : Type} [Prices X] (p : ℝ) (f : Site → X) :=
  ∀ x ∈ chairs w.Cabin, Price p (f x)

def strokeText (m : Site → Txn.Mat) (k : Txn.Order) (x : Site) : KC :=
  w.prelude (Txn.ticket i k).pool (seat x) *
    (w.toll k.2.1 (seat x) * Txn.slot k.1 (m x))

structure Deal (p : Invoice) : Prop where
  buy {c : KC} : Price t.price c → w.bought (c • p)
  zoned : w.Zoned p.1

omit [Pen.Press] in
theorem Zoned.sum {α : Type} {f : α → Invoice}
    (h : ∀ a, w.Zoned (f a).1) (d : α → KC) (s : Finset α) :
    w.Zoned (∑ a ∈ s, d a • f a).1 := by
  intro σ x ne
  simp only [Prod.fst_sum,Finset.sum_apply,Prod.smul_fst,Pi.smul_apply] at ne
  obtain ⟨a,_,n⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
  exact h a σ x fun e => n (by rw [e,smul_zero])

namespace Cert

variable {w} (r : w.Cert ζ)

include r

theorem bought_sum {α : Type} {f : α → Invoice} (h : ∀ a, w.bought (f a)) (s : Finset α) :
    w.bought (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact r.good.zero
  | @insert _ _ e d => rw [Finset.sum_insert e]; exact r.good.add (h _) d

theorem combine {α : Type} {f : α → Invoice} (h : ∀ a, w.Deal (f a))
    {d : α → KC} (hd : Price 0 d) (s : Finset α) :
    w.Deal (∑ a ∈ s, d a • f a) where
  zoned := Zoned.sum w (fun a => (h a).zoned) d s
  buy p := by
    rw [Finset.smul_sum]
    exact r.bought_sum (fun a => by
      rw [smul_smul]
      exact (h a).buy (by simpa using p.mul (hd a))) s

/-- Physical pixel through a high aisle. -/
structure Aisle (x : Site) (A : Set K4) (q : ℝ) : Prop where
  stage : Txn.Stage (r.shot x.1.1 x.1.2) A q
  axis : Solo.axis x.2 ∈ A
  height {s} : Solo.axis s ∈ A → w.Cabin (x.1.2,s) ∧ w.high (x.1.2,s)

abbrev pose (x : Site) := r.shot x.1.1 x.1.2

def Fee (x : Site) (p : Invoice) (T : MF) : Prop :=
  ∀ z ∈ (r.pose x).s.D,
    ((r.pose x).p.boost z).charge (p.1 x.1.1 ((r.pose x).p.hit z)) = w.resonance • T z

theorem fee_sum {x} {α : Type} {f : α → Invoice} {T : α → MF}
    (h : ∀ a, r.Fee x (f a) (T a)) (d : α → KC) (s : Finset α) :
    r.Fee x (∑ a ∈ s, d a • f a) (∑ a ∈ s, d a • T a) := by
  intro z hz
  simp only [Prod.fst_sum,Finset.sum_apply,Prod.smul_fst,Pi.smul_apply,
    map_sum,map_smul,Finset.smul_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [h a z hz,smul_comm]

theorem longer (b : t.band = 0) : w.Long :=
  ⟨r.toAwake,r.long b⟩

variable [CameraLaw] [Heads] [ArcTheory] [ElemTheory]

theorem fee {n} {g : Ticket i.menu n} {J p} (v : w.Voucher g J p) (x) :
    ∃ T, r.Fee x p T ∧ Txn.Run (r.pose x) g J T :=
  let ⟨_,a,b,_⟩ := r.poses v x.1.1 x.1.2
  ⟨_,b,_,a,rfl⟩

theorem deal [Solo.Theory] {n} {g : Ticket i.menu n} {J p} (v : w.Voucher g J p) :
    w.Deal p :=
  ⟨v.buy,r.zoned v⟩

theorem iso [IntegrationTheory] [Solo.Theory] [Txn.Theory]
    (b : t.band = 0) (d) {f : Accent} (h : w.Cloth f)
    (price : w.Priced 0 f)
    (still : ∀ x ∈ chairs w.Cabin, dot f x = 0) :
    ∃ p, w.Deal p ∧ ∀ x A q, r.Aisle x A q → ∃ T,
      r.Fee x p T ∧ Txn.Sings (r.pose x) A q (Pen.Print.iso d) (f x) T := by
  obtain ⟨p,v⟩ := r.voucher ((h.flag_note (r.longer b) price).request r.toAwake r.good (.pair d))
  refine ⟨p,r.deal v,?_⟩
  intro x A q a
  obtain ⟨T,Tfee,run⟩ := r.fee v x
  have hx : x ∈ chairs w.Cabin := (a.height a.axis).1
  refine ⟨T,Tfee,Txn.Theory.sings _ (price _ hx) a.stage run fun s => ?_⟩
  have m := h.flag_eq (r.longer b) ((r.long b).center (a.height a.axis).1.painted)
  change Txn.soloInk i t.h (w.flag f x.1.1 x.1.2) = _
  rw [m,h.toFabric.still (r.long b) still hx]
  rfl

variable {m : Site → Txn.Mat}

theorem price_text (p : w.Priced 0 m) (k) :
    w.Priced (-(Txn.fee i / 2)) (w.strokeText m k) := by
  intro x hx
  have cabin : w.Cabin _ := hx
  have u (j) : Price 0 (Txn.slot j (m x)) := by
    fin_cases j
    · exact p _ hx 0 0
    · exact p _ hx 1 1
    · exact p _ hx 0 1
  have a := (Price.phase (w.lead (Txn.ticket i k).pool (seat x))).mul
    ((r.toll_price k.2.1 cabin.pane).mul (u k.1))
  refine a.mono ?_
  change -(i.y.f * (db i.menu * c 9) / 2) ≤ _
  eprice [r.credible.ready.f_pos]

variable [Travel]

theorem cloth_text (h : w.Cloth m) (k) : w.Cloth (w.strokeText m k) := by
  have s (j) : w.Cloth (fun x => Txn.slot j (m x)) := by
    fin_cases j
    · exact h.entry 0 0
    · exact h.entry 1 1
    · exact h.entry 0 1
  exact ((s k.1).act ((r.toll k.2.1).restrict fun _ a => a.pane)).act
    ((r.prelude (Txn.ticket i k).pool).restrict fun _ a => a.pane)

theorem paid (b : t.band = 0) (h : w.Cloth m) {k J p}
    (v : r.Stroke (Txn.ticket i k) (w.trim (w.strokeText m k)) J p)
    {x A q} (a : r.Aisle x A q) {s} (hs : Solo.axis s ∈ A) :
    Price (r.pose x).s.h (Txn.billing (r.pose x) (Txn.ticket i k) J (Solo.axis s) -
      Txn.pay (r.pose x) k (m (x.1,s)) s) := by
  obtain ⟨c,u⟩ := a.height hs
  have y := v.paid x.1.1 _ _ c.pane ((r.long b).place c).through
  rw [(r.cloth_text h k).trim_high (r.longer b) c u,
    strokeText, ← mul_assoc, w.prelude_cancel, one_mul] at y
  have e : (r.pose x).s.amp (Solo.axis s) = (w.amplitude (x.1.2,s) : KC) := by
    change (w.amplitude ((r.shot x.1.1 x.1.2).a (Solo.axis s)) : KC) = _
    rw [r.a_axis]
  rw [Txn.pay,e]
  exact y

variable [Solo.Theory] [Txn.Theory] [TransferTheory] [FilterTheory]

theorem stress (b : t.band = 0) (h : w.Cloth m)
    (symm : ∀ x ∈ chairs w.Cabin, (m x).IsSymm) (price : w.Priced 0 m) :
    ∃ p, w.Deal p ∧ ∀ x A q, r.Aisle x A q → ∃ T,
      r.Fee x p T ∧ Txn.Says (r.pose x) A q (rul m x.1) T := by
  have e (k) : w.Tone (w.trim (w.strokeText m k)) := by
    have c := r.cloth_text h k
    have d := r.price_text price k
    exact ⟨c.trim_signal (r.longer b) d, c.trim_price (r.longer b) d⟩
  choose J u using fun k => r.stroke (e k)
  choose p hJ using fun k => u k (Txn.ticket i k)
  have sign : Price 0 Txn.sign := by
    intro k
    unfold Txn.sign
    split
    · exact .one
    · exact Price.one.neg
  refine ⟨_,r.combine (fun k => r.deal (hJ k).toVoucher) sign Finset.univ,?_⟩
  intro x A q a
  choose T f run using fun k => r.fee (hJ k).toVoucher x
  exact ⟨Txn.net T, r.fee_sum f Txn.sign Finset.univ, Txn.Theory.speaks _ a.stage {
    symm hs := symm _ (a.height hs).1
    price hs := price _ (a.height hs).1
    run k := ⟨J k,run k,fun _ hs => r.paid b h (hJ k) a hs⟩
  }⟩

end Cert

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway.Wallet
