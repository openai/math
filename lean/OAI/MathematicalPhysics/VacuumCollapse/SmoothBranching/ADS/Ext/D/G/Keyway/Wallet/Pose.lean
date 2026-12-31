module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway.Wallet.Curtain

/-!
# Shot through a pane

A pose is made in a pointwise frame which agrees through every shot
with the reframed boost. In particular, `Shot`s in these poses have
matching volume: the nominal cart volume goes to the specified
boosted volume.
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

structure Cert (ζ : Slip) : Prop extends w.Awake where
  good : w.Good ζ
  valid : t.Valid ζ
  long : t.band = 0 → w.RailsLong
  exhibition : w.y.skin.Exhibition i.ann
  cut : Lifts w.y.kit.cut
  sharp (l) :
    let c := w.y.skin.scene i.ann t.h i.h.lam l
    Price (1000*c.N) c.Λ ∧ ∀ z ∈ c.D, Price (1000*c.N) (c.bg z - c.m z)

namespace Cert

variable {w} (r : w.Cert ζ)
include r

theorem credible : i.Credible := r.good.valid.credible

omit r [Camera] [Pen.Press] in
theorem enjoys (w : Wallet t) : w.y.skin.enjoys t.h := Or.inl rfl

omit r [Camera] [Pen.Press] in
theorem patch {a} (ha : w.Pane a) : w.pos a ∈ w.y.patch t.h :=
  ⟨enjoys w,ha.2,a,ha.1,rfl⟩

def shot (σ : Sky) (l : Launch K) : Shot i where
  credible := r.credible
  set := w.y
  e := w.g.e
  h := t.h
  σ := σ
  l := l
  L := i.h.lam
  gallery := r.exhibition _ (enjoys w) _ r.good.lambda l
  enjoys := enjoys w
  cut := r.cut
  xi z := congrFun r.good.valid.usage.2.2.2 z

abbrev podium (σ : Sky) (l : Launch K) : Podium w.y t.h := (r.shot σ l).p

theorem a_axis (σ l s) :
    (r.shot σ l).a (Solo.axis s) = (l,s) := by
  refine Prod.ext (funext fun j => ?_) (Solo.put_here 0 s)
  rw [View.warp_fst, Solo.axis, Solo.put_there _ _ (by fin_cases j <;> decide : j.castSucc ≠ 3),Pi.zero_apply,mul_zero,
    add_zero]
  rfl

theorem hit_axis (σ l s) :
    (r.shot σ l).p.hit (Solo.axis s) = w.pos (l,s) :=
  congrArg w.pos (r.a_axis ..)

theorem mem_axis {a} (ha : w.Pane a) (σ) : Solo.axis a.2 ∈ (r.shot σ a.1).s.D := by
  refine ⟨?_,focus.axis _⟩
  change w.Pane ((r.shot σ a.1).a (Solo.axis a.2))
  rw [r.a_axis]
  exact ha

theorem nominal (σ) {a} (ha : w.Pane a) :
    w.b.nominal σ (w.pos a) = (i.ann.gCart (w.pos a)).map (algebraMap K KC) := by
  rw [r.good.nominal]
  exact Matrix.ext (r.good.legacy.venue_exact _ _ (r.halo (patch ha)))

omit r [Request] [Design] [Forecast] [Camera] [Flute] [Pen.Press] [E.Size] in
theorem volume (f : Boost.Frame) (g : Matrix (Fin 4) (Fin 4) K) (μ : KC) (nz : μ ≠ 0)
    (vol : μ = (|((f.α ^ 2)⁻¹)^2 * f.J.det * K.sqrt (-g.det)| : K)) :
    μ = f.volume (KC.sqrt (-(g.map (algebraMap K KC)).det)) := by
  have h : 0 < -g.det := by
    by_contra! h
    rw [K.sqrt_nonpos h, mul_zero, abs_zero, KC.ofK_zero] at vol
    exact nz vol
  have det : (g.map (algebraMap K KC)).det = (g.det : KC) :=
    ((algebraMap K KC).map_det _).symm
  rw [det, ← KC.ofK_neg, KC.sqrt_ofK h]
  rw [abs_mul,abs_mul, abs_of_nonneg (K.sqrt_nonneg _),
    abs_of_nonneg (sq_nonneg _), inv_pow, ← pow_mul,
    KC.ofK_mul, KC.ofK_mul, KC.ofK_inv, KC.ofK_pow] at vol
  exact vol

theorem pane {σ l z} (hz : z ∈ (r.shot σ l).s.D) :
    w.Pane ((r.shot σ l).a z) := hz.1

section
variable [CameraLaw] [Heads] [ArcTheory] [ElemTheory]

theorem seated (σ l) : w.b.Seated (r.podium σ l) where
  toRoom := (r.shot σ l).room
  toPass := (r.shot σ l).pass
  bg {z} hz := by
    let x := r.shot σ l
    have e : x.screen.s.bg z = _ := x.bright.bg z
    change x.screen.s.bg z = (x.p.boost z).metric (w.b.nominal σ (w.pos (x.a z)))
    rw [e, Matrix.map_mul,Matrix.map_mul,r.nominal _ (r.pane hz)]
    rfl
  vol {z} hz := by
    let x := r.shot σ l
    change x.s.μ z = (x.p.boost z).volume (Raw.vol (w.b.nominal σ) (w.pos (x.a z)))
    rw [Raw.vol,r.nominal _ (r.pane hz)]
    apply volume
    · have p := x.good.ready hz
      intro h
      have e := p.vol
      rw [h, sq,zero_mul] at e
      exact (neg_ne_zero.mpr p.det) e.symm
    · refine (x.gallery.vol_abs z hz.1).1.trans ?_
      rw [x.gallery.vol z hz.1]
      rfl
  cosmo z := by
    rw [r.good.legacy.lambda]
    change ((unit w.y ^ 2 : K) : KC) * _ = _
    rw [KC.ofK_pow]
    rfl

end

theorem dab {n} {g : Ticket i.menu n} {J} (sent : w.Sent g J)
    (σ l) : (r.shot σ l).p.Dab J (r.shot σ l).s where
  price _ := fun _ => sent.price _ _ _
  lifts := by
    have leg : Lifts w.wing.leg := by
      obtain ⟨_,_,_,q,_⟩ := r.lucid.clear
      exact (lucid_slice q.leg).lifts
    cases sent.send with
    | initial => exact .const 1
    | stamp _ _ h _ => exact h.lifts.comp (.pair (.const _) (.fst .id)) (fun _ _ => trivial)
    | wrap _ _ _ h _ =>
      exact .mul (.phase (.mul (.const _) leg))
        (h.lifts.comp (.pair (.const _) .id) (fun _ _ => trivial))

end Cert

abbrev resonance : KC := w.y.b.tau * (w.y.b.hard t.h : KC)^2

/-- Support assertion used for energy bills. -/
def Zoned (T : Sky → MF) : Prop :=
  ∀ σ x, T σ x ≠ 0 → ∃ a, w.Pane a ∧ w.Inked a.1 ∧ w.pos a = x

/-- A coupon and its buying resolution. -/
structure Voucher {n} (g : Ticket i.menu n) (J : SkyInk) (p : Invoice) : Prop where
  request : w.RequestInk g J
  receipt : w.b.Receipt t.h g J p
  buy {c : KC} : Price t.price c → w.bought (c • p)

namespace Cert

variable {w} (r : w.Cert ζ) {σ : Sky} {l : Launch K}
include r

theorem room_g : room i.y ≤ (r.shot σ l).s.g := by
  change room i.y ≤ i.y.f * (db i.y.page * c 8.5)
  eprice [r.credible.ready.f_pos]

theorem move {z z'} (h : z' ∈ box (r.shot σ l).width z) :
    (r.shot σ l).a z' ∈ disc (room i.y) ((r.shot σ l).a z) := by
  let x := r.shot σ l
  exact (x.move x.headroom h).mono (r.room_g.trans x.good.tariff.g_lt_w.le)

omit r [Request] [Design] [Forecast] [Camera] [Flute] [Pen.Press] [E.Size] in
theorem axis {d z} (hz : z ∈ parking d) : Solo.axis (z 3) ∈ box d z := by
  intro j
  unfold Solo.axis
  by_cases h : j = 3
  · subst j; rw [Solo.put_here]; exact mem_disc_self
  · rw [Solo.put_there _ _ h]
    rw [Pi.zero_apply, zero_sub]
    exact (hz j h).neg

theorem zone {z} (hz : z ∈ (r.shot σ l).s.D) :
    w.Inked ((r.shot σ l).a z).1 ↔ w.Inked l := by
  have a := axis hz.2
  have v := r.visible (r.pane hz) (r.pane ((r.shot σ l).r.stable hz a)) (r.move a)
  rw [r.a_axis] at v
  exact v

variable {n : ℕ} {g : Ticket i.menu n} {J : SkyInk} {p : Invoice}

theorem voucher (h : w.RequestInk g J) : ∃ p, w.Voucher g J p :=
  let ⟨p,e,b⟩ := r.good.coupon h.toSent
  ⟨p,h,e,b _⟩

omit r [Request] [Design] [Forecast] [Camera] [Flute] [Pen.Press] [E.Size] in
theorem silence [Solo.Theory] {L : Solo.Lane (Fin n)} {c b}
    (h : L.Good c b) (j) (mute : ∀ v z, z ∈ c.D → (L.line v).input j z = 0)
    {z} (hz : z ∈ c.D) : L.mean c z = 0 := by
  refine (integralZ_congr ?_).trans (integralZ_zero _)
  rw [h.box_set]
  intro v hv
  dsimp only
  rw [((Solo.Theory.bounds (h.good hv)).vanish j (mute v) (Finset.mem_univ _) hz).2, smul_zero]

variable [CameraLaw] [Heads] [ArcTheory] [ElemTheory]

theorem poses (v : w.Voucher g J p) (σ l) :
    let x := r.shot σ l
    ∃ Y, x.p.Projected i.post g J Y ∧
      (∀ z ∈ x.s.D, (x.p.boost z).charge (p.1 σ (x.p.hit z)) =
        w.resonance • Txn.energy x g J Y z) ∧
      w.b.Viewed (r.podium σ l) g J Y p :=
  v.receipt.poses _ (r.seated _ _) (r.dab v.request.toSent ..)

variable [Solo.Theory]

theorem silent (v : w.Voucher g J p) (m : ¬w.Inked l)
    {z} (hz : z ∈ (r.shot σ l).s.D) : p.1 σ ((r.shot σ l).p.hit z) = 0 := by
  let x := r.shot σ l
  obtain ⟨Y,h,e,_⟩ := r.poses v σ l
  have q : Txn.energy x g J Y z = 0 := by
    refine silence h.good g.mark ?_ hz
    intro u z' hz'
    have vanish (k) : J x.p.σ (x.p.a z').1 k = 0 :=
      not_ne_iff.mp fun a => m ((r.zone hz').mp (v.request.zone a))
    change x.p.input i.post g J u g.mark z' = 0
    rw [Mount.input,Mount.color,Ticket.ink,ite_eq_left rfl,vanish,mul_zero,zero_smul]
  have good : (x.p.boost z).Valid := ⟨x.unit_ne,(x.low hz).ne_zero⟩
  refine (good.refund_charge _).symm.trans ?_
  rw [e z hz,q,smul_zero,map_zero]

theorem zoned (v : w.Voucher g J p) : w.Zoned p.1 := by
  intro σ x ne
  have hx : x ∈ w.y.patch t.h := by
    by_contra out
    exact ne (v.receipt.away σ x (r.closed.compl.near out)).1
  obtain ⟨_,s,a,m,rfl⟩ := hx
  have ha : w.Pane a := ⟨m,s⟩
  refine ⟨a,ha,?_,rfl⟩
  by_contra n
  have e := r.silent v n (r.mem_axis ha σ)
  rw [r.hit_axis] at e
  exact ne e

end Cert

def chord (p : Pool i.menu) (a : Coord K) : KC :=
  KC.phase (contract (w.wing.w 0 a) (i.roll.shift p))

namespace Cert

variable {w} (r : w.Cert ζ)
include r

theorem still {g : Ticket i.menu 24} {J} (sent : w.RequestInk g J)
    (σ) {l} (m : ¬w.Inked l) (s) :
    Txn.billing (r.shot σ l) g J (Solo.axis s) = 0 := by
  refine (integralZ_congr ?_).trans (integralZ_zero _)
  intro u _
  refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ g.mark) ?_)
  rw [Mount.color,Ticket.ink,ite_eq_left rfl]
  have e : (r.shot σ l).p.a (Solo.axis s) = (l,s) := r.a_axis ..
  rw [e]
  exact mul_eq_zero_of_right _ (not_ne_iff.mp fun n => m (sent.zone n))

/-- Single stroke of the stencil: the paid value is
the signal times the shift character. Only read on the hall. -/
structure Stroke (g : Ticket i.menu 24) (f : Accent) (J : SkyInk)
    (p : Invoice) : Prop extends w.Voucher g J p where
  paid (σ l s) : w.Pane (l,s) → w.pos (l,s) ∈ hall i →
    Price (r.shot σ l).s.h (Txn.billing (r.shot σ l) g J (Solo.axis s) -
      w.chord g.pool (l,s) * f (sit σ (l,s)))

theorem stroke [Txn.Theory] [Travel] [ArcTheory] [ElemTheory]
    [TransferTheory] [FilterTheory]
    {f} (h : w.Tone f) : ∃ J, ∀ g, ∃ p, r.Stroke g f J p := by
  obtain ⟨e,ok⟩ := Txn.Theory.etch t.h r.credible
  refine ⟨w.ink e f,fun g => ?_⟩
  have sent := h.request r.toAwake r.good ok g
  obtain ⟨p,v⟩ := r.voucher sent
  refine ⟨_,v,?_⟩
  intro σ l s ha hs
  by_cases m : w.Inked l
  · have tint : Txn.Tint (r.shot σ l) (Solo.axis s) := by
      unfold Txn.Tint
      rw [r.a_axis]
      exact r.glaze ha m hs
    rw [← Signal.slope_feed (f := f) r.toAwake]
    exact ok.reads _ rfl (h.wave r.toAwake r.good σ l) rfl
      (r.mem_axis ha σ) tint g
  · rw [r.still sent _ m,
      h.off (x := sit σ (l,s)) (fun d => m d.inked),mul_zero,sub_zero]
    exact .zero

end Cert

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway.Wallet
