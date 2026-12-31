module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway.Wallet.Physical
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway.Viewer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Ark.CampaignJoinBridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway.Ruby.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Sheen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.ShellTheory

/-!
# Paying for the optical control

* Prepare the pole transactions.
* Assemble them by card (one per spot); establish a criterion on
  the energy and optics of their sum.
* Use Ruby at seats through regular meridian readings.
  Also rule on points off the patch via the support statements.
  Thus the same plan works globally on the hall.
* Conclude (`keyway`) from this and the physical control.

## Preparing poles

The scroll request has one coordinate per Ark spot. Lift each
component, normalized, onto seats by direct evaluation at the
hall point. It gives globally admissible signals for Ruby through
the pole words.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open ZoomCalc T.Glide Head Geo DSL Lyre Grade Grade.Therapy

section

open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom] [Camera] [Flute] [E.Size]

variable {i : Issue} {o : Clinic i} {t : Order o}

namespace Wallet

variable (w : Wallet t)

variable [Pen.Press] {ζ : Slip}

section Lyric

structure Letter (ζ : Slip) where
  cert : w.Cert ζ
  optical : t.optical = true
  target : Row i.y
  scroll : Scroll i ζ (exhibit i) t.d t.band target

namespace Letter

variable {w} (l : w.Letter ζ)

open Quest (coin)

def datum (j : Spots i.y) (σ : Sky) (x : K4) : KC :=
  (coin t.d.q)⁻¹ • half • (l.target σ x j : KC)

variable (j : Spots i.y)

theorem clean (σ x) : coin t.d.q * l.datum j σ x = half * l.target σ x j :=
  Quest.clean _

theorem price (σ x) : Price 0 (l.datum j σ x) :=
  Quest.clean_price (priceHalf (l.scroll.price σ x j).ofK)

theorem sleeve {σ x} (h : l.datum j σ x ≠ 0) : w.SleeveHere x :=
  l.scroll.support fun e : l.target σ x = 0 => h (by simp [datum,e])

def text (x : Site) : KC :=
  w.fade (seat x) * l.datum j (air x) (w.pos (seat x))

theorem active {x} (h : l.text j x ≠ 0) : w.Drop (seat x) := by
  obtain ⟨e,p⟩ := mul_ne_zero_iff.mp h
  have m := l.sleeve j p
  exact l.cert.drop (l.cert.fade (fun v => e (by simp [v])) m.site) m

theorem read {x} (h : w.Pane (seat x)) :
    l.text j x = l.datum j (air x) (w.pos (seat x)) := by
  by_cases p : l.datum j (air x) (w.pos (seat x)) = 0
  · rw [text,p,mul_zero]
  · rw [text,(l.cert.flare (l.cert.drop h (l.sleeve j p))).fade]; simp

theorem lifts : Lifts (l.text j) :=
  (seat_lifts.post l.cert.toAwake.fade_lifts).ofK.mul (.smul (.const _) (.smul (.const _)
    (((l.cert.cart.post l.scroll.width.lifts).apply j).ofK)))

theorem fabric : w.Fabric w.Drop (l.text j) where
  lift := (l.lifts j).restrict _
  deck {φ σ ρ a b s} d p x y := by
    rw [l.read j (x := ((σ,a),s)) x.pane, l.read j (x := ((ρ,b),s)) y.pane]
    unfold seat air datum
    rw [p.pos x.pane, l.scroll.deck d]
  calm {A a} h := by
    obtain ⟨_,b,e⟩ := (l.cert.stays h.trail ⟨_,zero_mem_delta,h.all zero_mem_delta⟩).trip
    have k : Arc (fun v => l.target (A v) (w.pos (a v))) :=
      (l.scroll.active ⟨t.band,rfl⟩ b).congr (fun _ hv => congrArg (l.target _) (e hv).symm)
    have p : Arc (fun v => l.datum j (A v) (w.pos (a v))) :=
      .mul (.const _) (.mul (.const _) (k.apply j).ofK)
    exact p.congr (fun v hv => (l.read j (x := sit (A v) (a v)) ((h.all hv).pane)).symm)

theorem tone {f : Accent} (u : w.Fabric w.Pane f) (p : ∀ x ∈ chairs w.Pane, Price 0 (f x)) :
    w.Tone (fun x => l.text j x * f x) where
  toFabric := (l.fabric j).mul (u.restrict (fun _ hx => hx.pane))
  lifts := plug (l.lifts j) (u.lift.mono (fun _ hx => (l.active j hx).pane))
    (fun _ hx => p _ (l.active j hx).pane)
  off h := by
    rw [not_imp_comm.mp (l.active j) h, zero_mul]
  price x := by
    by_cases e : l.text j x = 0
    · rw [e,zero_mul]; exact Price.zero
    · have hx := (l.active j e).pane
      rw [l.read j hx]
      refine ((l.price ..).mul (p _ hx)).mono ?_
      change -(i.y.f * (db i.menu * c 9) / 2) ≤ _
      eprice [l.cert.credible.ready.f_pos]

end Letter

abbrev family := Pen.Press.family true

abbrev wind {m : Menu} (L : Stripe m) : Fin 2 → K := ![1,L.val]

omit [Camera] [Flute] [E.Size] [Pen.Press] in
theorem wind_price {m : Menu} (L : Stripe m) : Price 0 (wind L) := by
  intro k
  fin_cases k
  · exact Price.one
  · exact Price.natCast _

abbrev Word := Fin 24 → Fin 2

def dual (a : Coord K) (L : Stripe i.menu) (k : Word) : K :=
  Dict.Synth.optical Pen.Press.left family.u family.wt 1
    (w.upper a) (w.frame a) (wind L) k

variable [CameraLaw] [Heads] [ArcTheory] [ElemTheory]

namespace Cert

variable {w} (r : w.Cert ζ)
include r

theorem dual_price {a} (ha : w.Pane a) (L k) : Price 0 (w.dual a L k) :=
  (r.lustre ha).optical (wind_price L) ExactPrice.one.low ..

theorem dual [Travel] (L k) : w.Fabric w.Pane (fun x => w.dual (seat x) L k) :=
  r.optical (wind_price L) ExactPrice.one.low ..

omit [CameraLaw] [ArcTheory] [ElemTheory] in
theorem chord_pole (L : Stripe i.menu) (n k a) :
    w.chord (Ticket.pole L n k).pool a = 1 := by
  have e : i.roll.shift (Ticket.pole L n k).pool = 0 := by
    rw [r.credible.receipt.well.ink.printed.shift]
    rfl
  simp [chord,e,contract]

end Cert

namespace Letter

variable {w} (l : w.Letter ζ)

def lyric (j : Spots i.y) (L : Stripe i.menu) (k : Word) : Accent :=
  fun x => l.text j x * (w.damp 24 (seat x) * w.dual (seat x) L k)

variable (j : Spots i.y)

theorem lyric_realizable [Travel] (L k) : w.Tone (l.lyric j L k) := by
  refine l.tone j ((l.cert.damp 24).mul (l.cert.dual L k).ofK) (fun x hx => ?_)
  exact ((l.cert.damp_price 24 hx).mul (l.cert.dual_price hx L k).ofK).mono (by simp)

/-- Receipts for all words, all nodes. The ink vector assigned to
each stripe-realization word is node-independent. -/
structure Bundle where
  J : Stripe i.menu → Word → SkyInk
  p : Stripe i.menu → Node i.menu → Word → Invoice
  stroke (L n k) : l.cert.Stroke (.pole L n k) (l.lyric j L k) (J L k) (p L n k)

theorem bundle [Travel] [Txn.Theory] [TransferTheory] [FilterTheory] :
    Nonempty (l.Bundle j) := by
  choose J h using fun L k => l.cert.stroke (l.lyric_realizable j L k)
  choose p t using fun L n k => h L k (.pole L n k)
  exact ⟨_,_,t⟩

namespace Bundle

variable {l j} (b : l.Bundle j)

omit [CameraLaw] [ArcTheory] [ElemTheory]

theorem pay {a} (ha : w.Pane a) (hh : w.pos a ∈ hall i) (σ L n k) :
    let x := l.cert.shot σ a.1
    let z := Solo.axis a.2
    Price x.s.h (Txn.billing x (.pole L n k) (b.J L k) z -
      (x.s.amp z ^ 24)⁻¹ * w.dual (x.a z) L k * l.datum j σ (w.pos a)) := by
  have d := (b.stroke L n k).paid σ a.1 a.2 ha hh
  rw [l.cert.chord_pole,one_mul,lyric,l.read _ ha,mul_comm] at d
  change Price _ (_ - w.damp 24 ((l.cert.shot σ a.1).a _) * _ * _)
  rw [l.cert.a_axis]
  exact d

end Bundle
end Letter

end Lyric

/-!
## Slant seats

On the therapy hall, cartesian witnesses for the lenses can be
taken right through a meridian pose. Pass through a pane there
to read any ticket's outlook.
-/

section Seat

open E.Ark (Plain Slant)

structure Focus (i : Issue) (u) : Prop where
  band : u ∈ i.ann.pocketBand
  hall : i.ann.pocketChart u ∈ hall i
  tall : Fuzzy |u 2| (10*i.y.nextDial.Hdiam)
  setting : E.Ark.Setting i.ann u

abbrev Slim (i : Issue) := ∀ x ∈ hall i, Price 0 (i.ann.gCart x)

namespace Cert

variable {w} (r : w.Cert ζ)
include r

theorem focus [StaffTheory] (price : Slim i)
    {u} (hu : u ∈ i.ann.pocketBand) (m : i.ann.pocketChart u ∈ hall i) : Focus i u where
  band := hu
  hall := m
  setting := ⟨(StaffTheory.line r.credible.regular).staff hu _,price _ m⟩
  tall := by
    rw [← Door.level_chart r.credible.regular hu,abs_of_pos ((ranges i.y).level m.1).pos]
    refine m.1.2.trans_right ?_
    change 2*i.y.nextDial.Hdiam ≤ _
    linarith only [show 0 < 2*i.y.nextDial.Hdiam from (ranges i.y).top_pos]

theorem chart [StaffTheory] (price : Slim i) {x} (hx : x ∈ hall i) :
    ∃ u, Focus i u ∧ i.ann.pocketChart u = x := by
  have reg := r.credible.regular
  obtain ⟨u,hu,rfl⟩ := Door.exists_pocket reg (hx.2.tube reg)
  exact ⟨_,r.focus price hu hx,rfl⟩

variable {σ : Sky} {l : Launch K} {z u pc : K4}

theorem opened (s : Focus i u) (hit : (r.shot σ l).p.hit z = i.ann.pocketChart u)
    (hp : Plain i.y pc) (sl : Slant i.y i.ann u pc) : w.b.OpenAt (r.podium σ l) z pc := by
  have k := r.good.slit s.band s.tall hp sl
  have pos : disc (r.podium σ l).s.h ((r.podium σ l).hit z,pc) = iris i u pc :=
    congrArg (fun x => disc (tariff i.menu i.y.f).h (x,pc)) hit
  constructor
  · rw [pos]; exact k.aperture
  · rw [pos]; exact k.χ _
  · intro _ m; rw [pos]; exact k.ether m _

variable [CameraLaw] [Heads] [ArcTheory] [ElemTheory]

theorem outlook {g : Ticket i.menu 24} {J Y q}
    (v : w.b.Viewed (r.podium σ l) g J Y q)
    (s : Focus i u) (hit : (r.shot σ l).p.hit z = i.ann.pocketChart u)
    (hz : z ∈ (r.shot σ l).s.D)
    {d : Pole.Slit} (eq : d.z = z)
    (n : d.N = (r.shot σ l).s.N) (a : d.A = dilation i.menu i.y.f)
    (h : d.Q ≤ dilation i.menu i.y.f) (hp : Plain i.y pc) (sl : Slant i.y i.ann u pc) :
    let x := r.shot σ l
    x.p.Outlook i.post g J Y d ((x.p.jac z)ᵀ *ᵥ pc) (q.2 σ (i.ann.pocketChart u,pc)) := by
  subst z
  rw [← hit]
  exact Booth.read (i := i) _ _ (r.shot σ l).bright n a hz h hp (r.opened s hit hp sl) v

end Cert

end Seat

/-!
## Posting optical invoices

Real targets need half-face in the complex pickup. Combining
invoices here doesn't require any compatibility of scenes or
modes; they're linearly valued for our purposes.
-/

section Post

open E.Ark (Plain)

section
open E.Ark
omit [Camera] [Flute] [E.Size] [Pen.Press]

/-- The straight readout is complex-linear but commutes with conjugation. -/
def trace (i : Issue) (u : K4) : Square →ₗ[KC] Spots i.y → KC where
  toFun := straight i.y i.ann u
  map_add' f g := by
    funext j
    simp [straight,Grid.jet,Grid.double,Grid.sample,smul_add,Finset.sum_add_distrib]
  map_smul' c f := by
    funext j
    simp only [straight,Grid.jet,Grid.double,Grid.sample,Pi.smul_apply,RingHom.id_apply]
    simp only [smul_comm _ c, Finset.smul_sum]

theorem trace_star (u : K4) (f : Square) :
    trace i u (star f) = star (trace i u f) := by
  funext j
  simp [trace,straight,Grid.jet,Grid.double,Grid.sample,star_sum,star_smul]

def ping (i : Issue) (σ : Sky) (u : K4) : (Sky → OH) →ₗ[KC] Spots i.y → KC :=
  (trace i u).comp (show (Sky → OH) →ₗ[KC] Square from {
    toFun := fun f pc => f σ (i.ann.pocketChart u,pc)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  })

theorem ping_plus (σ u) (f : Sky → OH) :
    ping i σ u (plus f) = plus (ping i σ u f) := by
  rw [plus,map_add,plus]
  congr 1
  exact trace_star (i := i) u (fun pc => f σ (i.ann.pocketChart u,pc))

end

namespace Letter

variable {w} (l : w.Letter ζ)

abbrev shine (σ : Sky) (y : K4) : Spots i.y → KC := fun j => half * l.target σ y j

abbrev aim (t : Order o) := t.d.q + E.Ark.step i.y
abbrev gloss (t : Order o) := t.d.q + 100*Grade.media i.y

/-- Progress per spot. -/
structure Card (j : Spots i.y) (p : Invoice) : Prop where
  buy : w.bought p
  energy {u} : Focus i u → ∀ σ, Price (gloss t) (p.1 σ (i.ann.pocketChart u))
  memo {u} : Focus i u → ∀ σ, Price (aim t)
    (ping i σ u p.2 - Pi.single j (l.shine σ (i.ann.pocketChart u) j))

/-- All spots at once. -/
structure Post (p : Invoice) : Prop where
  buy : w.bought p
  energy : Play.Paid (hall i) (gloss t) p.1
  memo {u} : Focus i u → ∀ σ, Price (aim t)
    (ping i σ u p.2 - l.shine σ (i.ann.pocketChart u))

include l in
theorem total {α : Type} (s : Finset α) {f : α → Invoice} (h : ∀ a, w.bought (f a)) :
    w.bought (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using l.cert.good.zero
  | insert a s ha ih => rw [Finset.sum_insert ha]; exact l.cert.good.add (h a) ih

variable [StaffTheory] (slim : Slim i)
include slim

theorem post {p : Spots i.y → Invoice} (h : ∀ j, l.Card j (p j)) : l.Post (∑ j, p j) where
  buy := l.total _ (fun j => (h j).buy)
  energy σ x hx := by
    obtain ⟨u,s,rfl⟩ := l.cert.chart slim hx
    rw [Prod.fst_sum,Finset.sum_apply,Finset.sum_apply]
    exact Price.sum fun j _ => (h j).energy s σ
  memo hu σ := by
    rw [Prod.snd_sum,map_sum, ← Finset.univ_sum_single (l.shine σ _), ← Finset.sum_sub_distrib]
    exact Price.sum fun j _ => (h j).memo hu σ

omit slim [StaffTheory] in
theorem full {p} (h : l.Post p) {u} (s : Focus i u) (σ j) :
    Price (aim t) (ping i σ u (plus p.2) j - l.target σ (i.ann.pocketChart u) j) := by
  rw [ping_plus]
  have e : plus (l.shine σ (i.ann.pocketChart u) j) =
      l.target σ (i.ann.pocketChart u) j := by
    simp [shine,plus,half]; ring
  rw [← e]
  change Price _ (plus (ping i σ u p.2 j) - plus _)
  have b := h.memo s σ j
  rw [plus,plus,add_sub_add_comm, ← star_sub]
  exact b.add b.conj

variable [E.Ark.RootTheorem]

theorem paid {p E H} (h : l.Post p) (c : w.Cash p E H) :
    Addresses i t.d l.target E H := by
  obtain ⟨energy,optic⟩ := c.optics l.optical
  refine ⟨?_,?_,l.cert.light c.light⟩
  · intro σ u hu m j
    have s := l.cert.focus slim hu m
    have a : Price (aim t) (ping i σ u (H - plus p.2)) := by
      refine (D.E.Ark.price_straight s.setting (fun pc hp =>
        optic σ _ (l.cert.plain hp (i.ann.pocketChart u)))).mono ?_
      eprice [i.y.pos]
    rw [map_sub] at a
    change Price _ (ping i σ u H j - _)
    rw [← sub_add_sub_cancel (ping i σ u H j) (ping i σ u (plus p.2) j)]
    refine ((a j).add (l.full h s σ j)).mono ?_
    eprice [i.y.pos]
  · intro σ x m
    rw [← sub_add_cancel (E σ x) (plus (p.1 σ x))]
    refine ((energy σ x).mono ?_).add (pricePlus (h.energy σ x m))
    eprice [i.y.pos]

theorem addresses (cards : ∀ j, ∃ p, l.Card j p) :
    ∃ u, o.Change (exhibit i) t.d.r t.d.a u ∧
      Addresses i t.d l.target
        ((o.out (t.v+u)).eff - (o.out t.v).eff)
        ((o.out (t.v+u)).J - (o.out t.v).J) := by
  choose p h using cards
  have m := l.post slim h
  obtain ⟨u,b,c⟩ := l.cert.good.collect m.buy
  exact ⟨u,b,l.paid slim m c⟩

end Letter

end Post

/-!
## Recital

For a single Ark spot use all pole packets according to a common
plan. We separate the economy (including cancellation requirements
at seats) from checking the plan by Ruby.
-/

section Recital

open Quest (coin)

abbrev Cost (i : Issue) := Stripe i.menu → Node i.menu → K

abbrev mark (i : Issue) := 2 * i.roll.q ^ 4 / i.roll.tau

namespace Cert

variable {w} (r : w.Cert ζ)
include r

theorem mark_price [Heads] : Price 0 (mark i) := by
  have g := r.credible.receipt.well.register
  have u : Price 0 i.roll.q := by
    rw [Head.Roll.q,g.alpha,g.pitch]
    refine ((Price.mon _).div (ExactPrice.mon _).low).mono ?_
    eprice [i.y.pos]
  unfold mark
  zprice [u,g.tau]

end Cert

namespace Letter.Bundle

variable {w} {l : w.Letter ζ} {j} (b : l.Bundle j)
variable (d : Cost i)

/-- A stuck version of the finite word alphabet. -/
def alphabet : Finset Word := Classical.choose
  (show ∃ s : Finset Word, s = Finset.univ from ⟨_,rfl⟩)

omit [Request] [Design] [Forecast] [Camera] [Zoom] [Flute] [E.Size] [Pen.Press] in
theorem letters : alphabet = Finset.univ :=
  Classical.choose_spec (show ∃ s : Finset Word, s = Finset.univ from ⟨_,rfl⟩)

def bill : Invoice :=
  ∑ L, ∑ n, ∑ k ∈ alphabet, (d L n : KC) • b.p L n k

def stamp : Invoice :=
  coin t.d.q • (mark i : KC) • b.bill d

open E.Ark (Plain)

theorem away {x} (hx : x ∉ w.y.patch t.h) (σ) :
    l.target σ x = 0 ∧ (b.bill d).1 σ x = 0 ∧
      ∀ pc, Plain i.y pc → (b.bill d).2 σ (x,pc) = 0 := by
  have m (L n k) := (b.stroke L n k).receipt.away σ x (l.cert.closed.compl.near hx)
  refine ⟨Classical.byContradiction (fun e => hx (l.cert.through (l.scroll.support e))),?_,?_⟩
  · have z (L n k) := (m L n k).1
    simp [bill,Prod.fst_sum,Finset.sum_apply,z]
  · intro pc hp
    have z (L n k) := (m L n k).2 pc (l.cert.plain hp _)
    simp [bill,Prod.snd_sum,Finset.sum_apply,z]

theorem stampaid [Heads] (h : Price 0 d) : w.bought (b.stamp d) := by
  simp only [stamp,bill,Finset.smul_sum,smul_smul]
  refine l.total _ (fun L => l.total _ (fun n => l.total _ (fun k => (b.stroke L n k).buy ?_)))
  refine ((Quest.denominations _).price.mul (l.cert.mark_price.ofK.mul (h L n).ofK)).mono ?_
  eprice [i.y.pos]

abbrev target (l : w.Letter ζ) (j : Spots i.y) (σ : Sky) (u : K4) : Spots i.y → KC :=
  Pi.single j (l.datum j σ (i.ann.pocketChart u))

structure Shines (u : K4) (σ : Sky) : Prop where
  energy : Price (200 * E.Ark.pay i.y) ((b.bill d).1 σ (i.ann.pocketChart u))
  memo : Price (E.Ark.step i.y) (ping i σ u ((mark i : KC) • (b.bill d).2) - target l j σ u)

variable [E.Ark.RootTheorem]

theorem shines {u} (s : Focus i u) (σ)
    (h : ∀ a, w.Pane a → w.pos a = i.ann.pocketChart u → b.Shines d u σ) :
    b.Shines d u σ := by
  by_cases x : i.ann.pocketChart u ∈ w.y.patch t.h
  · obtain ⟨_,z,a,ha,e⟩ := x
    change w.pos a = _ at e
    exact h a ⟨ha,e.symm ▸ z⟩ e
  obtain ⟨y,e,m⟩ := b.away d x σ
  have z : target l j σ u = 0 := by simp [target,Letter.datum,y]
  constructor
  · rw [e]; exact Price.zero
  · rw [z,sub_zero]
    let f := (mark i : KC) • (b.bill d).2
    have q (pc) (hp : Plain i.y pc) :
        Price (E.Ark.step i.y + E.Ark.cut i.y) (f σ (i.ann.pocketChart u,pc)) := by
      rw [show f σ _ = 0 from by simp [f,m pc hp]]
      exact Price.zero
    exact (E.Ark.price_straight s.setting q).mono (by simp)

theorem card [Heads] (p : Price 0 d)
    (h : ∀ u, Focus i u → ∀ σ a, w.Pane a → w.pos a = i.ann.pocketChart u → b.Shines d u σ) :
    l.Card j (b.stamp d) := by
  have q (u) (s : Focus i u) (σ) := b.shines d s σ (h u s σ)
  have c := (Quest.denominations t.d.q).price
  refine ⟨b.stampaid d p,fun {u} s σ => ?_,fun {u} s σ => ?_⟩
  · refine (c.smul (l.cert.mark_price.ofK.smul (q _ s σ).energy)).mono ?_
    eprice [i.y.pos]
  · have m := c.smul (q _ s σ).memo
    have e : coin t.d.q • target l j σ u =
        Pi.single j (l.shine σ (i.ann.pocketChart u) j) := by
      funext k
      by_cases eq : k = j
      · simp [eq,target,l.clean,shine]
      · simp [eq,target]
    rw [smul_sub, ← map_smul,e] at m
    exact m

end Letter.Bundle

end Recital

/-!
## Ruby playback

A common plan works simultaneously at every regular seat.
-/

section Ruby

namespace Letter.Bundle

variable {w} {l : w.Letter ζ} {j} (b : l.Bundle j)

def batch (u : K4) (σ : Sky) : Ruby.Batch i.menu :=
  fun L n k =>
    let p := b.p L n k
    ⟨p.1 σ (i.ann.pocketChart u),fun pc => p.2 σ (i.ann.pocketChart u,pc)⟩

section
variable [CameraLaw] [Heads] [ArcTheory] [ElemTheory]

theorem shows {u} (s : Focus i u) (σ) {a} (ha : w.Pane a)
    (e : w.pos a = i.ann.pocketChart u) :
    Ruby.Show (l.cert.shot σ a.1).screen (Solo.axis a.2) u
      (l.datum j σ (i.ann.pocketChart u)) (b.batch u σ) b.J := by
  let x := l.cert.shot σ a.1
  let z := Solo.axis a.2
  have hz : z ∈ x.s.D := l.cert.mem_axis ha σ
  have m : x.p.hit z = w.pos a := l.cert.hit_axis σ a.1 a.2
  have hit := m.trans e
  have hh : w.pos a ∈ hall i := e.symm ▸ s.hall
  refine ⟨⟨x.bright,hz,?_,s.band,hit,s.setting⟩,l.price ..,fun L n k => ?_,fun L n k => ?_⟩
  · change (w.y.kit.cut (x.p.hit z) : KC) = 1
    rw [m,l.cert.taper ha hh,KC.ofK_one]
  · obtain ⟨Y,proj,h,v⟩ := l.cert.poses (b.stroke L n k).toVoucher σ a.1
    refine ⟨Y,proj,?_,?_⟩
    · specialize h z hz
      rw [hit] at h
      exact h
    · intro d d_eq d_N d_A d_Q pc hp sl
      exact l.cert.outlook v s hit hz d_eq d_N d_A d_Q hp sl
  · rw [← e]
    exact (b.pay ha hh σ L n k).mono (by change x.s.h/32 ≤ x.s.h; eprice [x.good.tariff.h_pos])

end

theorem effect (d : Cost i) (u σ) :
    Ruby.effect d (b.batch u σ) = (b.bill d).1 σ (i.ann.pocketChart u) := by
  unfold Ruby.effect
  rw [← letters]
  simp only [batch,bill,Prod.fst_sum,Finset.sum_apply,Prod.smul_fst,Pi.smul_apply]
  have a (d : K) (A : KM) : d • A = (d : KC) • A := Matrix.ext fun _ _ => KC.smul_def ..
  simp_rw [a]

theorem tilt (d : Cost i) (u σ) :
    Ruby.tilt d (b.batch u σ) = fun pc => (b.bill d).2 σ (i.ann.pocketChart u,pc) := by
  unfold Ruby.tilt
  rw [← letters]
  funext pc
  simp [batch,bill,Prod.snd_sum,Finset.sum_apply,KC.smul_def]

end Letter.Bundle

variable [CameraLaw] [Heads] [ArcTheory] [ElemTheory]
variable [Travel] [Txn.Theory] [TransferTheory] [FilterTheory]
variable [Ruby.Theory] [E.Ark.RootTheorem]

variable {w}

theorem Letter.cards (l : w.Letter ζ) (j) : ∃ p, l.Card j p := by
  obtain ⟨b⟩ := l.bundle j
  obtain ⟨d,g⟩ := Ruby.Theory.works i t.h j
  refine ⟨_,b.card d g.price (fun u s σ a ha e => ?_)⟩
  obtain ⟨E,M⟩ := g.win (x := (l.cert.shot σ a.1).screen) rfl (b.shows s σ ha e)
  rw [b.effect] at E
  have n : Ruby.factor i.roll • Ruby.tilt d (b.batch u σ) =
      fun pc => (mark i : KC) * (b.bill d).2 σ (i.ann.pocketChart u,pc) := by
    rw [b.tilt]
    exact funext fun _ => KC.smul_def ..
  rw [n] at M
  exact ⟨E,M⟩

end Ruby

end Wallet

end

/-!
## Resolution of the keyway

Taken together with the open-wallet guarantee, the sleeve and
pole arguments suffice for the transaction criterion.
-/

variable [Request] [Design] [Forecast] [Camera] [Flute] [Pen.Press] [E.Size]
variable [CameraLaw] [Heads] [Sill] [Shell] [Sharp]

theorem opens [Zoom] {i : Issue} {o : Clinic i} {z}
    (h : Open o z) (t : Order o) (ht : t.Valid z) : ∃ w : Wallet t, w.Cert z := by
  obtain ⟨w,g⟩ := h t ht
  obtain ⟨r,long⟩ := Sill.survey ht g
  have hi := g.valid.credible
  have p := hi.suite.setting _ g.valid.usage
  exact ⟨w,{
    good := g
    valid := ht
    toRails := r
    long := long
    lucid := (issue_ripples hi t.h).lucid
    exhibition := (hi.suite.piece _ g.valid.usage).exhibition
    cut := p.lifts
    sharp := Sharp.furnish hi.ready rfl rfl p _ (Wallet.Cert.enjoys w) _ g.lambda
  }⟩

variable [Fares] [Travel] [ArcTheory] [ElemTheory]
variable [TransferTheory] [FilterTheory] [IntegrationTheory]
variable [EE.Theory] [Cal.ZoomTheory]
variable [GenericTheory] [Dict.ActorTheory] [Solo.Theory] [Txn.Theory]
variable [StaffTheory] [E.Ark.RootTheorem] [Ruby.Theory]

theorem keyway : Keyway.Theory where
  therapy {Z} {i} o z slim h := by
    constructor
    · intro d lo hi Q f m v k
      let t : Order o := ⟨0,d,v,false⟩
      obtain ⟨w,r⟩ := opens h t ⟨m.toSettings,k,fun _ => rfl⟩
      have q : w.Body z := ⟨r,rfl⟩
      exact q.shield m
    · intro d j f m v k
      let t : Order o := ⟨j,d,v,true⟩
      obtain ⟨w,r⟩ := opens h t ⟨m.toSettings,k,by simp [t]⟩
      let l : w.Letter z := ⟨r,rfl,_,m⟩
      exact l.addresses slim l.cards

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.G.Keyway.keyway

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway
