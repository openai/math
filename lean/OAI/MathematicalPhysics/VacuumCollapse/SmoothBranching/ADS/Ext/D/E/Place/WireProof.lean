module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Tapping
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.LaceProof
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.WireLift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI

/-!
# Wiring: sparse resonances, shears and lifting

Completes the wiring theory of `Wire`; cf. ADS `dann`, F.D3.
In the final sections here we check shear compatibility and lifting
(including lexical predicates on integral labels). `WireLift` has
additional joint lifting lemmas. First, we prove sparsity.

An invoice relation with cost in rays not much more than the arity is a
single invoice, by local graph sparsity at a latest active node and then
reapplying the argument to the difference.

In particular, consider a resonant basket with one ray per part, with a
nonzero head digit on each. A head digit contemporary to the paying node
is public and thus propagates to *every* part; so all rays are the actual
participants in a payment. This argument applies even with the wires
restricted to "hot" nodes (e.g., to detect fresh payments), and forces lane
coefficients in such a resonance to be equal.

The same technique also classifies incomplete transactions (in a single
node): a single-ray output from a proper part of a basket with multiple
participants forces a transaction on an edge missing one leg. Half-edge
outputs force one of the two optical camps.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
section
namespace Tapping

open ZoomCalc Finset

variable [Request] [Design] [Forecast] {m : Menu}

variable [Zoom]

/-! ## Local sparse relations -/

def supp (y : Slate m K) : Finset (Ray m) := {r | y r ≠ 0}

lemma mem_supp (y : Slate m K) (r : Ray m) : r ∈ supp y ↔ y r ≠ 0 := by simp [supp]

def legs (y : Slate m K) (n : Node m) : Finset (Leg n.kind) := {v | y (n.ray v) ≠ 0}

/-- A sparse relation at an upper node is a single invoice, there. -/
lemma local_sparse {y : Slate m K} {n : Node m} (size : #(legs y n) ≤ dims.order + 3)
    (z : Tally m K) (top : ∀ a, Later n a.node → z a = 0)
    (hy : ∀ v, y (n.ray v) = pay z (n.ray v)) :
    ∃ (e : Edge n.kind) (x : Chit m K),
      n.Dated x ∧ (∀ v, y (n.ray v) = (n.ask e).invoice x (n.ray v)) ∧
      ∀ F : Fund m, F.Backs y → F.Has x := by
  obtain ⟨e,h⟩ := dims.sparse_uniform (legs y n) size
  have one (i : Index m) : ∃ c, n.Live i → ∀ v,
      dims.load (fun b => z (n.ask b) i) v = if dims.On e v then c else 0 := by
    by_cases hi : n.Live i
    swap
    · exact ⟨0,fun h => (hi h).elim⟩
    simp only [hi, true_implies]
    apply h (tagAt n.date i)
    intro v hv zero
    simp only [legs, mem_filter, mem_univ, true_and, not_not] at zero
    have sees : (n.ray v).Sees i := ⟨hi, (held_vis ..).mpr hv⟩
    have hz : pay z (n.ray v) i = 0 := by rw [← hy, zero]; rfl
    rwa [pay_top top, ite_eq_left sees] at hz
  choose c hc using one
  let x := n.dateCap c
  have dx : n.Dated x := n.dated c
  have eq v : y (n.ray v) = (n.ask e).invoice x (n.ray v) := by
    funext i
    rw [hy, pay_top top, invoice_leg]
    by_cases seen : (n.ray v).Sees i
    · rw [ite_eq_left seen, hc i seen.1]
      change _ = (if dims.On e v then (n.ray v).cap x else 0) i
      split
      · rw [Ray.cap_at, ite_eq_left seen]; exact (ite_eq_left seen.1).symm
      · rfl
    · rw [ite_eq_right seen]
      split
      · rw [Ray.cap_at, ite_eq_right seen]
      · rfl
  refine ⟨e, x, dx, eq, fun F hf =>
    cap_fund (a := n.ask e) dx _ order_full (fun p _ => ?_)⟩
  rw [← invoice_hit, Ask.hit, ← eq]
  exact hf _

omit [Zoom] in
lemma old (n : Node m) : ∃ r : Ray m, ∀ s ∈ n.wing, s.node ≠ n → s = r := by
  refine ⟨n.prev?.elim (Classical.arbitrary _) Prod.fst, fun s hs ne => ?_⟩
  rw [(hs.resolve_left ne).choose_spec]; rfl

section
variable [Lace]

lemma wing_invoice {y : Slate m K} {n : Node m} (hy : y.In n.wing) (h0 : rect y = 0)
    (size : ({v | y (n.ray v) ≠ 0} : Finset (Leg n.kind)).card ≤ dims.order + 3) :
    ∃ (a : Ask m) (x : Chit m K),
      a.node = n ∧ n.Dated x ∧ y = a.invoice x ∧
      ∀ F : Fund m, F.Backs y → F.Has x := by
  obtain ⟨e,x,dx,eq,fund⟩ := local_sparse (y := y) size (tap y) (at_top (wing_zero hy h0))
    (fun v => by rw [pay_tap h0])
  refine ⟨n.ask e, x, rfl, dx, ?_, fund⟩
  obtain ⟨r,hr⟩ := old n
  apply sub_eq_zero.mp
  refine cross_zero (r := r) (s := r) ?_ (by rw [map_sub, h0, rect_invoice, sub_self])
  rintro ⟨n',v⟩ nz
  refine .inl (hr _ (in_sub hy (invoice_in (n.ask e) x) _ nz) ?_)
  intro h
  change n' = n at h
  subst n'
  exact nz (sub_eq_zero.mpr (eq v))

end

/-! ## Global and fresh-node statements -/

omit [Zoom] in
lemma hot_above {s : Set (Node m)} (hs : Hotline s) {n n'} (hn : n ∈ s) (h : Above n n') :
    n' ∈ s :=
  h.2.elim (fun e => e.symm ▸ hn) (hs hn h.1)

section

variable {s : Set (Node m)} {y : Slate m K} {r : Ray m}

lemma minted (h : r.node ∈ s) : Slate.mint s y r = y r := ite_eq_left h

lemma unminted (h : r.node ∉ s) : Slate.mint s y r = 0 := ite_eq_right h

lemma mint_has (h : Slate.mint s y r ≠ 0) : r.node ∈ s ∧ y r ≠ 0 := by
  by_cases hr : r.node ∈ s
  · rw [minted hr] at h
    exact ⟨hr,h⟩
  · exact (h (unminted hr)).elim

lemma mint_zero : Slate.mint s y = 0 ↔ ∀ r, r.node ∈ s → y r = 0 := by
  constructor
  · intro h r hr
    rw [← minted (y := y) hr, h]; rfl
  · intro h; funext r
    by_cases hr : r.node ∈ s
    · rw [minted hr, h r hr]; rfl
    · exact unminted hr

lemma regress_off {t : Slate m K →ₗ[K] Tally m K} (ht : GoodTap t)
    (hs : Hotline s) (h : Slate.mint s y = 0) :
    Slate.mint s (regress t y) = 0 := by
  refine mint_zero.mpr fun r hr => ?_
  funext i
  exact regress_band ht y r i ⊥ fun u hu => by rw [mint_zero.mp h _ (hot_above hs hr hu)]; rfl

end

lemma mint_off [Lace] {s : Set (Node m)} (hs : Hotline s) {y : Slate m K}
    (hy : Slate.mint s y = 0) :
    Slate.mint s (rect y) = 0 :=
  regress_off tap_good hs hy

section
variable [Lace] {s : Set (Node m)} {y : Slate m K}

/-- Looking at the latest active node already forces an almost full
complement of participants. -/
lemma chunk (hs : Hotline s)
    (h0 : Slate.mint s (rect y) = 0) (ne : Slate.mint s y ≠ 0)
    (size : #(supp (Slate.mint s y)) ≤ dims.order + 3) :
    ∃ (a : Ask m) (x : Chit m K),
      a.node ∈ s ∧ a.node.Dated x ∧
      (∀ r, r.node = a.node → Slate.mint s y r = a.invoice x r) ∧
      dims.order - dims.base ≤ #((supp (Slate.mint s y)).filter (·.node = a.node)) ∧
      ∀ F : Fund m, F.Backs (Slate.mint s y) → F.Has x := by
  let w := Slate.mint s y
  have nonempty : (supp w).Nonempty := by
    obtain ⟨r,hr⟩ := Function.ne_iff.mp ne
    exact ⟨r,(mem_supp ..).mpr hr⟩
  obtain ⟨⟨n,v⟩,hv,max⟩ := exists_max_image _ (fun r => r.node.date) nonempty
  rw [mem_supp] at hv
  have hn : n ∈ s := (mint_has hv).1
  have top : ∀ a, Later n a.node → tap y a = 0 := by
    refine tap_top tap_good (fun r h => ?_)
    by_contra nz
    apply h.2.not_ge
    refine max r ((mem_supp ..).mpr ?_)
    simpa [w, minted (hot_above hs hn h.above)] using nz
  have small : #(legs w n) ≤ dims.order + 3 := by
    refine le_trans (card_le_card_of_injOn n.ray ?_ (ray_inj n).injOn) size
    intro i hi
    exact (mem_supp ..).mpr (mem_filter.mp hi).2
  have on_node (i) : w (n.ray i) = pay (tap y) (n.ray i) := by
    have key := mint_zero.mp h0 (n.ray i) hn
    rw [rect_eq, Pi.sub_apply, sub_eq_zero] at key
    exact (minted hn).trans key
  obtain ⟨e,x,dx,eq,fund⟩ := local_sparse small _ top on_node
  let a := n.ask e
  have agrees (r) (h : Ray.node r = a.node) : w r = a.invoice x r := by
    obtain ⟨n',v⟩ := r
    change n' = a.node at h; subst n'
    exact eq v
  refine ⟨a,x,hn,dx,agrees,?_,fund⟩
  have nz : x ≠ 0 := by
    intro hz; apply hv
    rw [agrees _ rfl, hz, map_zero]; rfl
  have inj : Function.Injective a.hit := (ray_inj _).comp (dims.hit_inj _)
  refine le_trans (invoice_not_small (a := a) dx nz)
    (card_le_card_of_injOn a.hit ?_ inj.injOn)
  intro p hp
  refine mem_filter.mpr ⟨(mem_supp ..).mpr ?_,rfl⟩
  change w _ ≠ _
  rw [agrees _ rfl]
  exact (mem_filter.mp hp).2

lemma minimum (hs : Hotline s)
    (h0 : Slate.mint s (rect y) = 0) (ne : Slate.mint s y ≠ 0) :
    dims.order - dims.base ≤ #(supp (Slate.mint s y)) := by
  by_cases small : #(supp (Slate.mint s y)) ≤ dims.order + 3
  · obtain ⟨_,_,_,_,_,many,_⟩ := chunk hs h0 ne small
    exact many.trans (card_filter_le ..)
  · omega

end

section
variable [Lace]

lemma mint_invoice {s : Set (Node m)} (hs : Hotline s) {y : Slate m K}
    (h0 : Slate.mint s (rect y) = 0) (ne : Slate.mint s y ≠ 0)
    (size : ({r | Slate.mint s y r ≠ 0} : Finset (Ray m)).card ≤ dims.order + 3) :
    ∃ (a : Ask m) (x : Chit m K),
      a.node ∈ s ∧ a.node.Dated x ∧ Slate.mint s y = Slate.mint s (a.invoice x) ∧
      ∀ F : Fund m, F.Backs (Slate.mint s y) → F.Has x := by
  obtain ⟨a,x,ha,dx,eq,many,fund⟩ := chunk hs h0 ne size
  refine ⟨a,x,ha,dx,?_,fund⟩
  by_contra h
  let t := supp (Slate.mint s y)
  let residual := y - a.invoice x
  have nz : Slate.mint s residual ≠ 0 := by rwa [map_sub, sub_ne_zero]
  have zero : Slate.mint s (rect residual) = 0 := by rw [map_sub, rect_invoice, sub_zero, h0]
  obtain ⟨p,hp⟩ := old a.node
  have bound : dims.order - dims.base ≤ #(t.filter (¬ ·.node = a.node)) + 1 := by
    refine le_trans (minimum hs zero nz)
      ((card_le_card ?_).trans (card_insert_le p _))
    intro r hr
    rw [mem_supp, map_sub, Pi.sub_apply, sub_ne_zero] at hr
    have away : r.node ≠ a.node := by
      intro same
      exact hr (by rw [eq r same, minted (show r.node ∈ s from same ▸ ha)])
    by_cases off : Slate.mint s (a.invoice x) r = 0
    · exact mem_insert.mpr (.inr (mem_filter.mpr ⟨(mem_supp ..).mpr (by rwa [off] at hr), away⟩))
    · exact mem_insert.mpr (.inl (hp r (invoice_in _ _ _ (mint_has off).2) away))
  change #t ≤ _ at size
  change _ ≤ #(t.filter (·.node = a.node)) at many
  have := card_filter_add_card_filter_not (s := t) (·.node = a.node)
  have := dims.base_bound
  have := dims.big
  omega

lemma mint_ne {s : Set (Node m)} (hs : Hotline s) {r : Ray m} {x : Chit m K} (hr : r.node ∈ s)
    (hx : r.Visible x) (hn : x ≠ 0) :
    Slate.mint s (rect (r.put x)) ≠ 0 := by
  intro h
  obtain ⟨t,ht⟩ := quiet (m := m) {r.part} (by simp)
  have zero := regress_off ht.toGoodTap hs h
  rw [regress_rect ht.toGoodTap, ht.put (by simp)] at zero
  exact hn (by rw [← put_self hx, mint_zero.mp zero r hr])

lemma mint_single {s : Set (Node m)} (hs : Hotline s) {r r' : Ray m} {x x' : Chit m K} {k k' : K}
    (hr : r.node ∈ s) (hx : r.Visible x) (hn : x ≠ 0) (hx' : r'.Visible x')
    (eq : Code.mint s (wire k (r.put x)) = Code.mint s (wire k' (r'.put x'))) :
    r = r' ∧ x = x' ∧ k = k' := by
  change
    (Slate.mint s (rect (r.put x)), Slate.mint s (k • rect (r.put x))) =
    (Slate.mint s (rect (r'.put x')), Slate.mint s (k' • rect (r'.put x'))) at eq
  rw [map_smul, map_smul, Prod.mk.injEq] at eq
  have lane : k = k' := by
    apply sub_eq_zero.mp
    have h : (k-k') • Slate.mint s (rect (r.put x)) = 0 := by
      rw [sub_smul, eq.2, eq.1, sub_self]
    exact (smul_eq_zero.mp h).resolve_right (mint_ne hs hr hx hn)
  obtain ⟨t,ht⟩ := quiet (m := m) {r.part,r'.part} (card_le_two.trans (by decide))
  have zero := regress_off ht.toGoodTap hs (show Slate.mint s (rect (r.put x - r'.put x')) = 0 by
    rw [map_sub, map_sub, eq.1, sub_self])
  rw [regress_rect ht.toGoodTap, map_sub, ht.put (by simp), ht.put (by simp)] at zero
  have here := mint_zero.mp zero r hr
  rw [Pi.sub_apply, sub_eq_zero, put_self hx] at here
  obtain rfl := put_here (show r'.put x' r ≠ 0 by rwa [← here])
  exact ⟨rfl, here.trans (put_self hx'), lane⟩

end

/-! ## Full-part resonances -/

/-- Contemporary head. -/
def tip (n : Node m) : Index m := (n.date,.head)

lemma cap_tip (r : Ray m) (x : Chit m K) : r.cap x (tip r.node) = x (tip r.node) :=
  ite_eq_left (show r.Sees (tip r.node) from ⟨le_rfl,trivial⟩)

omit [Zoom] in
lemma hit_inj (a : Ask m) : Function.Injective a.hit :=
  (ray_inj _).comp (dims.hit_inj _)

/-- With support at most the arity and nonzero head digits on
all but one of the supporting parts (on actual nonzero rays), the
rays must precisely fill an edge. -/
lemma full [Lace] {s : Set (Node m)} (hs : Hotline s)
    {y : Slate m K} (hot : Slate.mint s y = y)
    (hz : Slate.mint s (rect y) = 0) (ne : y ≠ 0)
    (t : Finset (Ray m)) (support : y.In t) (size : #t ≤ dims.order)
    (q : Part) (head : ∀ r, y r ≠ 0 → r.part ≠ q → y r (tip r.node) ≠ 0) :
    ∃ (a : Ask m) (z : Chit m K), a.node ∈ s ∧ a.node.Dated z ∧
      Slate.mint s (a.carry z) = 0 ∧ univ.image a.hit = t ∧
      ∀ r ∈ t, y r ≠ 0 ∧ r = a.hit r.part ∧ y r = r.cap z := by
  have card : #(supp (Slate.mint s y)) ≤ dims.order + 3 := by
    rw [hot]
    exact le_trans (card_le_card (t := t) (fun r hr => support _ ((mem_supp ..).mp hr)))
      (size.trans (Nat.le_add_right ..))
  obtain ⟨a,z,ha,dz,eq,-⟩ := mint_invoice hs hz (by rwa [hot]) card
  rw [hot] at eq
  have nz : z ≠ 0 := fun h => ne (by rw [eq, h, map_zero, map_zero])
  have hit (p) : y (a.hit p) = (a.hit p).cap z := by
    rw [eq, minted (r := a.hit p) ha, invoice_hit]
  have leader : z (tip a.node) ≠ 0 := by
    by_contra bad
    have small : dims.order - dims.base ≤ #({q} : Finset Part) := by
      refine (invoice_not_small dz nz).trans (card_le_card ?_)
      intro p hp
      have h := (mem_filter.mp hp).2
      rw [invoice_hit, ← hit] at h
      apply mem_singleton.mpr
      rw [← hit_part a p]
      by_contra ne
      exact head _ h ne (by rw [hit, cap_tip]; exact bad)
    rw [card_singleton] at small
    have := order_big
    omega
  have all_hits (p) : y (a.hit p) ≠ 0 := by
    intro h
    apply leader
    exact (cap_tip (a.hit p) z).symm.trans (by rw [← hit, h]; rfl)
  have cnt : #(univ.image a.hit) = dims.order := by
    rw [card_image_of_injective _ (hit_inj a), card_univ, ZMod.card]
  obtain rfl : univ.image a.hit = t :=
    eq_of_subset_of_card_le (image_subset_iff.mpr fun p _ => support _ (all_hits p))
      (size.trans cnt.ge)
  refine ⟨a,z,ha,dz,?_,rfl,?_⟩
  swap
  · intro r hr
    obtain ⟨p,-,rfl⟩ := mem_image.mp hr
    exact ⟨all_hits p, by rw [hit_part], hit p⟩
  refine mint_zero.mpr fun r hr => ?_
  rw [carry_at]
  split
  · rename_i h
    have away : r.node ≠ a.node := fun e => (later_copy h).2.ne (congrArg _ e)
    have off : y r = 0 := by
      by_contra g
      obtain ⟨p,-,rfl⟩ := mem_image.mp (support r g)
      exact away rfl
    rwa [eq, minted hr, invoice_far _ _ _ away, ite_eq_left h, neg_eq_zero] at off
  · rfl

def basket (s : Finset Part) (r : Part → Ray m) (x : Part → Chit m K) : Slate m K :=
  ∑ p ∈ s, (r p).put (x p)

lemma basket_in (s : Finset Part) (r : Part → Ray m) (x : Part → Chit m K) :
    (basket s r x).In (s.image r) := by
  refine in_iff.mpr fun u hu => ?_
  rw [basket, Finset.sum_apply]
  refine sum_eq_zero fun p hp => ?_
  rw [Ray.put_apply, ite_eq_right (fun e => hu (mem_image.mpr ⟨p,hp,e.symm⟩))]

lemma basket_at {s : Finset Part} {r : Part → Ray m} {x : Part → Chit m K}
    (part : ∀ p ∈ s, (r p).part = p) (vis : ∀ p ∈ s, (r p).Visible (x p))
    (p) (hp : p ∈ s) : basket s r x (r p) = x p := by
  rw [basket, Finset.sum_apply, sum_eq_single_of_mem p hp]
  · exact put_self (vis p hp)
  · intro q hq ne
    rw [Ray.put_apply, ite_eq_right]
    exact fun e => ne (by rw [← part q hq, ← e, part p hp])

lemma full_basket [Lace] {s : Set (Node m)} (hs : Hotline s)
    (t : Finset Part) (r : Part → Ray m) (x : Part → Chit m K)
    (part : ∀ p ∈ t, (r p).part = p)
    (hot : ∀ p ∈ t, (r p).node ∈ s)
    (vx : ∀ p ∈ t, (r p).Visible (x p))
    (head : ∀ p ∈ t, x p ≠ 0 → x p (tip (r p).node) ≠ 0)
    (hz : Slate.mint s (rect (basket t r x)) = 0)
    (ne : ∃ p ∈ t, x p ≠ 0) :
    t = univ ∧ ∃ (a : Ask m) (z : Chit m K), a.node ∈ s ∧ a.node.Dated z ∧
      (∀ p, x p ≠ 0 ∧ r p = a.hit p ∧ x p = (r p).cap z) ∧
      Slate.mint s (a.carry z) = 0 := by
  have here : Slate.mint s (basket t r x) = basket t r x := by
    funext u; by_cases hu : u.node ∈ s
    · exact minted hu
    rw [unminted hu]; symm
    by_contra nz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp (basket_in t r x u nz)
    exact hu (hot p hp)
  have live (u) (h : basket t r x u ≠ 0) : basket t r x u (tip u.node) ≠ 0 := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp (basket_in t r x u h)
    rw [basket_at part vx p hp] at h ⊢
    exact head p hp h
  have nz : basket t r x ≠ 0 := by
    intro e
    obtain ⟨p,hp,h⟩ := ne
    apply h
    rw [← basket_at part vx p hp, e]; rfl
  have small : #t ≤ dims.order := t.card_le_univ.trans_eq (ZMod.card _)
  obtain ⟨a,z,ha,dz,carry,cnt,match_⟩ := full hs here hz nz _ (basket_in t r x)
    (card_image_le.trans small) 0 (fun u h _ => live u h)
  obtain rfl : t = univ := by
    refine eq_of_subset_of_card_le (subset_univ _) ?_
    calc
      _ = #(univ.image a.hit) := (card_image_of_injective _ (hit_inj a)).symm
      _ ≤ _ := by rw [cnt]; exact card_image_le
  refine ⟨rfl,a,z,ha,dz,?_,carry⟩
  intro p
  have h := match_ (r p) (mem_image_of_mem _ (mem_univ p))
  rwa [basket_at part vx p (mem_univ p), part p (mem_univ p)] at h

section
variable [Lace]

lemma mixed {s : Set (Node m)} (hs : Hotline s)
    (r : Part → Ray m) (x : Part → Chit m K) (k : Part → K)
    (part : ∀ p, (r p).part = p)
    (hot : ∀ p, (r p).node ∈ s)
    (vx : ∀ p, (r p).Visible (x p))
    (head : ∀ p, x p ((r p).node.date,.head) ≠ 0)
    (eq : Code.mint s (∑ p, wire (k p) ((r p).put (x p))) = 0) :
    (∀ p q, k p = k q) ∧
    ∃ (a : Ask m) (z : Chit m K), a.node ∈ s ∧ a.node.Dated z ∧
      (∀ p, r p = a.hit p ∧ x p = (r p).cap z) ∧
      Slate.mint s (a.carry z) = 0 := by
  have split := Prod.mk.inj (show
      (Slate.mint s (∑ p, rect ((r p).put (x p))),
      Slate.mint s (∑ p, k p • rect ((r p).put (x p)))) = (0,0) by
    change (Slate.mint s (∑ p, wire (k p) ((r p).put (x p))).1,
      Slate.mint s (∑ p, wire (k p) ((r p).put (x p))).2) = _ at eq
    rw [Prod.fst_sum, Prod.snd_sum] at eq
    exact eq)
  have nz p : x p ≠ 0 := fun e => head p (by rw [e]; rfl)
  constructor
  swap
  · obtain ⟨-,a,z,ha,dz,m,c⟩ := full_basket hs univ r x (fun p _ => part p)
      (fun p _ => hot p) (fun p _ => vx p) (fun p _ _ => head p)
      (by rw [basket, map_sum]; exact split.1) ⟨0,mem_univ _,nz _⟩
    exact ⟨a,z,ha,dz,fun p => (m p).2,c⟩
  -- A second relation with one participant deleted; it must vanish.
  intro p q
  by_contra ne
  let x' i := (k i - k q) • x i
  have vis i : (r i).Visible (x' i) := by
    intro j hj
    simp only [x', Pi.smul_apply, vx i j hj, smul_zero]
  have head' i (h : x' i ≠ 0) : x' i (tip (r i).node) ≠ 0 :=
    smul_ne_zero (smul_ne_zero_iff.mp h).1 (head i)
  have hz : Slate.mint s (rect (basket univ r x')) = 0 := by
    simp only [basket, x', Ray.put_smul]
    rw [map_sum]
    simp only [map_smul]
    simp only [sub_smul, sum_sub_distrib, ← smul_sum]
    rw [map_sub, map_smul, split.2, split.1, smul_zero, sub_self]
  obtain ⟨-,_,_,_,_,m,_⟩ := full_basket hs univ r x' (fun i _ => part i)
    (fun i _ => hot i) (fun i _ => vis i) (fun i _ => head' i) hz
    ⟨p,mem_univ _,smul_ne_zero (sub_ne_zero.mpr ne) (nz p)⟩
  exact (m q).1 (by simp [x'])

/-! ## Proper pieces -/

omit [Zoom] [Lace] in
lemma hot_all : Hotline (m := m) Set.univ := fun _ _ _ _ _ => trivial

omit [Lace] in
lemma mint_all (y : Slate m K) : Slate.mint Set.univ y = y :=
  funext fun _ => minted (by trivial)

section
variable {n : Node m} {s : Finset Part} {r : Part → Ray m} {x : Part → Chit m K}
    {e : Code m K}
    (ne : s.Nonempty) (proper : sᶜ.Nonempty)
    (node : ∀ p ∈ s, (r p).node = n)
    (part : ∀ p ∈ s, (r p).part = p)
    (vx : ∀ p ∈ s, (r p).Visible (x p))
    (head : ∀ p ∈ s, x p (tip n) ≠ 0)
    (he : e.1 = rect (basket s r x))

include ne proper node part vx head he

lemma piece_ne : e.1 ≠ 0 := by
  intro h
  obtain ⟨p,hp⟩ := ne
  have hfull := (full_basket hot_all s r x part (by simp) vx
    (fun i hi _ => by rw [node i hi]; exact head i hi) (by rw [mint_all, ← he, h])
    ⟨p,hp,fun eq => head p hp (by rw [eq]; rfl)⟩).1
  simp [hfull] at proper

lemma piece_single (h : e.Single) :
    s.card = 1 ∨
      ∃ (a : Ask m) (z : Chit m K) (q : Part),
        sᶜ = {q} ∧ a.node = n ∧ n.Dated z ∧ a.carry z = 0 ∧
        (∀ p ∈ s, r p = a.hit p ∧ x p = (r p).cap z) ∧
        e.point = a.hit q ∧ e.phrase = -(a.hit q).cap z := by
  let y := basket s r x - e.point.put e.phrase
  by_cases hy : y = 0
  · left
    have same (p) (hp : p ∈ s) : p = e.point.part := by
      have eq := basket_at part vx p hp
      rw [sub_eq_zero.mp hy] at eq
      rw [← part p hp, put_here (show e.point.put e.phrase (r p) ≠ 0 by
        rw [eq]; exact fun g => head p hp (by rw [g]; rfl))]
    obtain ⟨p,hp⟩ := ne
    exact card_eq_one.mpr ⟨p, Subset.antisymm
      (fun _ hq => mem_singleton.mpr ((same _ hq).trans (same p hp).symm)) (by simpa)⟩
  right
  let t := insert e.point (s.image r)
  have inside : y.In t := in_sub
    (fun u nz => mem_insert_of_mem (basket_in s r x u nz))
    (fun _ nz => mem_insert.mpr (.inl (put_here nz)))
  have small : #t ≤ dims.order := by
    refine le_trans (card_insert_le ..)
      (le_trans (Nat.add_le_add card_image_le (show 1 ≤ #sᶜ from card_pos.mpr proper)) ?_)
    rw [card_add_card_compl, ZMod.card]
  have away (u : Ray m) (hne : u.part ≠ e.point.part) : y u = basket s r x u := by
    simp [y, Ray.put_apply, show u ≠ e.point from fun h => hne (congrArg _ h)]
  have live (u : Ray m) (nz : y u ≠ 0) (hne : u.part ≠ e.point.part) :
      y u (tip u.node) ≠ 0 := by
    rw [away u hne] at nz ⊢
    obtain ⟨p,hp,rfl⟩ := mem_image.mp (basket_in _ _ _ u nz)
    rw [basket_at part vx p hp, node p hp]
    exact head p hp
  have hz : rect y = 0 := by rw [map_sub, ← he, (single h).2.2, sub_self]
  obtain ⟨a,z,-,dz,c,fill,m⟩ :=
    full hot_all (mint_all y) (by rw [hz, map_zero]) hy t inside small _ live
  rw [mint_all] at c
  have missing p (hp : p ∈ sᶜ) : p = e.point.part := by
    have hit : a.hit p ∈ t := fill ▸ mem_image_of_mem _ (mem_univ p)
    rcases mem_insert.mp hit with eq|many
    · rw [← eq, hit_part]
    · obtain ⟨i,hi,ei⟩ := mem_image.mp many
      have : p = i := by rw [← hit_part a p, ← ei, part i hi]
      exact False.elim (mem_compl.mp hp (this ▸ hi))
  have miss : e.point.part ∈ sᶜ := by
    obtain ⟨p,hp⟩ := proper
    exact missing p hp ▸ hp
  have compl : sᶜ = {e.point.part} :=
    Subset.antisymm (fun p hp => mem_singleton.mpr (missing _ hp)) (singleton_subset_iff.mpr miss)
  have align p (hp : p ∈ s) : r p = a.hit p ∧ x p = (r p).cap z := by
    have diff : (r p).part ≠ e.point.part := by
      rw [part p hp]; exact fun h => mem_compl.mp miss (h ▸ hp)
    have hr := (m (r p) (mem_insert_of_mem (mem_image_of_mem _ hp))).2
    rwa [part p hp, away _ diff, basket_at part vx p hp] at hr
  have n_eq : a.node = n := by
    obtain ⟨p,hp⟩ := ne
    exact show (a.hit p).node = n by rw [← (align p hp).1, node p hp]
  have leg := m e.point (mem_insert_self ..)
  refine ⟨a,z,_,compl,n_eq,n_eq ▸ dz,c,align,leg.2.1,?_⟩
  have off : basket s r x e.point = 0 := by
    by_contra nz
    obtain ⟨p,hp,eq⟩ := mem_image.mp (basket_in s r x _ nz)
    exact mem_compl.mp miss (by rw [← eq, part p hp]; exact hp)
  rw [← leg.2.1, ← leg.2.2]
  simp [y, off, put_self (single h).1]

lemma piece_pole (h : e.Pole) :
    n.kind = .star ∧ (s = dims.half ∨ s = dims.halfᶜ) := by
  let y := basket s r x
  have own u (hu : y u ≠ 0) : u.node = n := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp (basket_in _ _ _ _ hu)
    exact node p hp
  let a := e.flag
  have ha : a.node = n := wing_pole (fun u hu => .inl (own u hu)) he h
  have k : a.node.kind = .star := (pole h).1
  refine ⟨by rw [← ha]; exact k, ?_⟩
  have active p : p ∈ s ↔ y (a.hit p) (tip a.node) ≠ 0 := by
    constructor
    · intro hp
      have hr := star_incident a k (r p) ((node p hp).trans ha.symm)
      rw [part p hp] at hr
      unfold y
      rw [hr, basket_at part vx p hp, ha]
      exact head p hp
    · intro hp
      have nz : y (a.hit p) ≠ 0 := fun g => hp (by rw [g]; rfl)
      obtain ⟨q,hq,eq⟩ := mem_image.mp (basket_in _ _ _ _ nz)
      rwa [← hit_part a p, ← eq, part q hq]
  let w := y - a.half e.color
  have rz : rect w = 0 := by
    change e.1 = rect y at he
    rw [map_sub, ← he, (pole h).2.2.2]
    exact sub_self _
  have off u (_ : u.node.job = a.node.job) (hu : a.node.date < u.node.date) : w u = 0 := by
    have hn : u.node ≠ a.node := fun g => hu.ne (by rw [g])
    exact sub_eq_zero.mpr (Eq.trans
      (show y u = 0 from Classical.byContradiction fun nz => hn ((own u nz).trans ha.symm))
      (in_iff.mp (half_in a e.color) u hn).symm)
  have val p : y (a.hit p) (tip a.node) =
      tap w a (tip a.node) + if p ∈ dims.half then e.color (tip a.node) else 0 := by
    have eq := rect_root a (.inr k) off p
    rw [rz, Pi.zero_apply, eq_comm, sub_eq_zero] at eq
    have digit := congrFun eq (tip a.node)
    change y (a.hit p) (tip a.node) - a.half e.color (a.hit p) (tip a.node) = _ at digit
    have cp (z : Chit m K) : (a.hit p).cap z (tip a.node) = z (tip a.node) := cap_tip _ _
    rw [half_hit, cp, sub_eq_iff_eq_add] at digit
    rw [digit]
    split
    · rw [cp]
    · rfl
  obtain ⟨p,hp⟩ := ne
  obtain ⟨q,hq⟩ := proper
  rw [active, val] at hp
  rw [mem_compl, active, val, not_ne_iff] at hq
  split at hp
  · split at hq
    · exact (hp hq).elim
    left; ext v
    rw [active, val]
    split
    · exact iff_of_true hp ‹_›
    · exact iff_of_false (not_not.mpr hq) ‹_›
  · split at hq
    · right; ext v
      rw [active, val, mem_compl]
      split
      · exact iff_of_false (not_not.mpr hq) (not_not.mpr ‹_›)
      · exact iff_of_true hp ‹_›
    · exact (hp hq).elim

end

lemma piece (n : Node m) (s : Finset Part) (r : Part → Ray m) (x : Part → Chit m K)
    (ne : s.Nonempty) (proper : sᶜ.Nonempty)
    (node : ∀ p ∈ s, (r p).node = n)
    (part : ∀ p ∈ s, (r p).part = p)
    (vx : ∀ p ∈ s, (r p).Visible (x p))
    (head : ∀ p ∈ s, x p (n.date,.head) ≠ 0)
    {e : Code m K} (he : e.1 = rect (∑ p ∈ s, (r p).put (x p))) :
    e.1 ≠ 0 ∧
    (e.Single → s.card = 1 ∨
      ∃ (a : Ask m) (z : Chit m K) (q : Part),
        sᶜ = {q} ∧ a.node = n ∧ n.Dated z ∧ a.carry z = 0 ∧
        (∀ p ∈ s, r p = a.hit p ∧ x p = (r p).cap z) ∧
        e.point = a.hit q ∧ e.phrase = -(a.hit q).cap z) ∧
    (e.Pole → n.kind = .star ∧ (s = dims.half ∨ s = dims.halfᶜ)) :=
  ⟨piece_ne ne proper node part vx head he,
    piece_single ne proper node part vx head he,
    piece_pole ne proper node part vx head he⟩

omit [Lace] in
lemma put_cap (r : Ray m) (x : Chit m K) : r.put (r.cap x) = r.put x := by
  funext s
  rw [Ray.put_apply, Ray.put_apply, (r.visible x).eq]

lemma rect_compl (a : Ask m) (x : Chit m K) (s : Finset Part) (h : a.carry x = 0) :
    rect (∑ p ∈ s, (a.hit p).put x) = -rect (∑ p ∈ sᶜ, (a.hit p).put x) := by
  have eq := rect_invoice a x
  rw [Ask.invoice_eq, h, sub_zero] at eq
  rwa [eq_neg_iff_add_eq_zero, ← map_add, sum_add_sum_compl]

omit [Lace] [Zoom] in
lemma linear_edge {a b : Ask m} (hn : b.node = a.node)
    (s : Finset Part) (hs : 1 < #s)
    (eq : ∀ p ∈ s, a.hit p = b.hit p) : a = b := by
  obtain ⟨n,f⟩ := b
  change n = a.node at hn; subst n
  obtain ⟨p,hp,q,hq,ne⟩ := one_lt_card.mp hs
  obtain rfl : a.edge = f := dims.linear ne (ray_inj _ (eq p hp)) (ray_inj _ (eq q hq))
  rfl

lemma piece_edge (a : Ask m) (x : Chit m K)
    (vx : a.node.Dated x) (head : x (a.node.date,.head) ≠ 0)
    (s : Finset Part) (ne : s.Nonempty) (proper : sᶜ.Nonempty)
    {e : Code m K} (he : e.1 = rect (∑ p ∈ s, (a.hit p).put x)) :
    e.1 ≠ 0 ∧
    (e.Single ↔ s.card = 1 ∨ (sᶜ.card = 1 ∧ a.carry x = 0)) ∧
    (e.Pole ↔ a.node.kind = .star ∧ (s = dims.half ∨ s = dims.halfᶜ)) := by
  let x' p := (a.hit p).cap x
  have live p : x' p (tip a.node) ≠ 0 := by
    change (a.hit p).cap _ (tip (a.hit p).node) ≠ _
    rw [cap_tip]
    exact head
  obtain ⟨nz,hs,hp⟩ := piece (e := e) a.node s a.hit x' ne proper (fun _ _ => rfl)
    (fun p _ => hit_part _ p) (fun _ _ => Ray.visible _ _) (fun p _ => live p)
    (by simpa only [x', put_cap])
  have nzx : x ≠ 0 := fun h => head (by rw [h]; rfl)
  have nzx' p : x' p ≠ 0 := fun h => live p (by rw [h]; rfl)
  refine ⟨nz, ⟨?_,?_⟩, ⟨hp,?_⟩⟩
  · intro h
    rcases hs h with h1 | ⟨b,z,q,c,hn,dz,carry,m,-⟩
    · exact .inl h1
    have big : dims.base < #s ∧ 1 < #s := by
      have g := card_add_card_compl s
      rw [c, card_singleton, ZMod.card] at g
      have := order_big
      omega
    obtain rfl := linear_edge hn s big.2 (fun p hp => (m p hp).1)
    obtain rfl := cap_eq vx dz s big.1 (fun p hp => (m p hp).2)
    exact .inr ⟨by rw [c, card_singleton], carry⟩
  · rintro (h | ⟨h,c⟩)
    · obtain ⟨p,rfl⟩ := card_eq_one.mp h
      refine ⟨a.hit p,x' p,Ray.visible _ _, nzx' p,?_⟩
      simpa only [x', put_cap, sum_singleton] using he
    · obtain ⟨p,hp⟩ := card_eq_one.mp h
      rw [rect_compl a x s c, hp, sum_singleton] at he
      refine ⟨a.hit p,-x' p,?_,neg_ne_zero.mpr (nzx' p),?_⟩
      · intro i hi; exact neg_eq_zero.mpr ((a.hit p).visible x _ hi)
      · simpa only [x', map_neg, put_cap]
  · rintro ⟨k,rfl|rfl⟩
    · exact ⟨a,x,k,vx,nzx,he⟩
    · refine ⟨a,-x,k, (fun i hi => neg_eq_zero.mpr (vx i hi)), neg_ne_zero.mpr nzx, ?_⟩
      rw [rect_compl _ _ _ (Simple.carry (.inr k) x), compl_compl] at he
      rw [map_neg, map_neg]
      exact he

lemma sparse_law : Wiring.Sparse m where
  wing_invoice := wing_invoice
  mint_off := mint_off
  mint_invoice := mint_invoice
  mint_ne := mint_ne
  mint_single := mint_single
  mixed := mixed
  piece := piece
  piece_edge := piece_edge

end

/-! ## Tag shears

A source which is public on every node seeing the target digit allows
the shear through every invoice. Hence the increment on the quotient
can be computed on any representative. -/

namespace Shear

section

variable (d : Date m) (src : Dot)

/-- At a visible digit the full and ray shifts agree. -/
lemma at_seen (r : Ray m) (v) (x) (i) (h : r.Sees i) :
    r.shift d src v x i = Chit.shift d src v x i :=
  congrArg (x i + ·)
    (show r.cap (Chit.bump d src v x) i = Chit.bump d src v x i from ite_eq_left h)

lemma at_hidden (r : Ray m) (v) (x) (i) (h : ¬r.Sees i) :
    r.shift d src v x i = x i := by
  change x i + r.cap _ i = _
  rw [Ray.cap_at, ite_eq_right h, add_zero]

lemma at_public (r : Ray m) (v) (x) (i) (h : tagAt d i = none) :
    r.shift d src v x i = x i := by
  by_cases seen : r.Sees i
  · simp [at_seen _ _ _ _ _ _ seen, Chit.shift_apply, h]
  · exact at_hidden _ _ _ _ _ _ seen

lemma ray_visible (v) {r : Ray m} {x} :
    r.Visible x → r.Visible (r.shift d src v x) := by
  intro hx i hi; rw [at_hidden _ _ _ _ _ _ hi, hx i hi]

lemma chit_zero (x : Chit m K) : Chit.shift d src 0 x = x := by
  funext i
  rw [Chit.shift_apply]
  cases tagAt d i <;> simp

lemma ray_zero (r : Ray m) (x : Chit m K) : r.shift d src 0 x = x := by
  funext i; by_cases h : r.Sees i
  · rw [at_seen _ _ _ _ _ _ h, chit_zero]
  · exact at_hidden _ _ _ _ _ _ h

lemma dated (v) {n : Node m} {x} :
    n.Dated x → n.Dated (Chit.shift d src v x) := by
  intro hx i hi
  rw [Chit.shift_apply, hx i hi, zero_add]
  cases ht : tagAt d i with
  | none => rfl
  | some t =>
    obtain rfl := tagAt_some.mp ht
    simp [hx (d,src) hi]

lemma slate_zero (x : Slate m K) : Slate.shift d src 0 x = x :=
  funext fun r => ray_zero d src r _

lemma code_zero (x : Code m K) : Code.shift d src 0 x = x := by
  simp [Code.shift_apply, slate_zero]

lemma cash [Lace] (h) (y : Slate m K) :
    Slate.cash (Slate.shift d src h y) = Slate.cash y := by
  let z := Slate.shift d src h y - y
  suffices Slate.cash z = 0 by rwa [map_sub, sub_eq_zero] at this
  change ∑ a : Ask m, tap z a (a.node.date,.cash) = 0
  refine sum_eq_zero fun a _ => tap_good.band z a _ ⊥ fun r _ _ => ?_
  exact sub_eq_zero.mpr (at_public _ _ _ _ _ _ rfl)

end

variable {d : Date m} {src : Dot} (pub : tagAt d (d,src) = none)
include pub

omit [Zoom] in
lemma source_seen (r : Ray m) (live : d ≤ r.node.date) : r.Sees (d,src) := by
  refine ⟨live, ?_⟩
  by_cases eq : d = r.node.date
  · subst d; rw [pub]; trivial
  · rw [tagAt_ne (i := (d,src)) eq]; trivial

lemma chit_add (h h') (x : Chit m K) :
    Chit.shift d src (h + h') x = Chit.shift d src h (Chit.shift d src h' x) := by
  funext i
  simp only [Chit.shift_apply, pub]
  cases tagAt d i <;> simp [add_mul]
  abel

lemma ray_add (r : Ray m) (h h') (x : Chit m K) :
    r.shift d src (h + h') x = r.shift d src h (r.shift d src h' x) := by
  funext i
  by_cases seen : r.Sees i
  · rw [at_seen _ _ _ _ _ _ seen, at_seen _ _ _ _ _ _ seen,
      Chit.shift_apply, Chit.shift_apply, at_public _ _ _ _ _ _ pub,
      at_seen _ _ _ _ _ _ seen, Chit.shift_apply]
    cases tagAt d i <;> simp [add_mul]
    abel
  · simp only [at_hidden _ _ _ _ _ _ seen]

lemma slate_add (h h') (x : Slate m K) :
    Slate.shift d src (h + h') x = Slate.shift d src h (Slate.shift d src h' x) :=
  funext fun r => ray_add pub r (h r.node.job) (h' r.node.job) _

lemma cap (v : Tag → K) (r : Ray m) (x : Chit m K) :
    r.cap (Chit.shift d src v x) = r.shift d src v (r.cap x) := by
  funext i
  rw [Ray.cap_at]
  split
  · rename_i seen
    rw [at_seen _ _ _ _ _ _ seen, Chit.shift_apply, Chit.shift_apply,
      Ray.cap_at, ite_eq_left seen]
    cases hi : tagAt d i with
    | none => rfl
    | some t =>
      obtain rfl := tagAt_some.mp hi
      rw [Ray.cap_at, ite_eq_left (source_seen pub _ seen.1)]
  · rename_i unseen
    rw [at_hidden _ _ _ _ _ _ unseen, Ray.cap_at, ite_eq_right unseen]

lemma put_full (h) (r : Ray m) (x) :
    Slate.shift d src h (r.put x) = r.put (Chit.shift d src (h r.node.job) x) := by
  funext u
  rw [Slate.shift_apply, Ray.put_apply, Ray.put_apply]
  split
  · subst u; rw [cap pub]
  · exact map_zero _

lemma put (h) (r : Ray m) (x) :
    Slate.shift d src h (r.put x) =
      r.put (r.shift d src (h r.node.job) x) := by
  rw [put_full pub]
  funext u; rw [Ray.put_apply, Ray.put_apply]
  split
  · funext i; rw [Ray.cap_at, Ray.cap_at]; split
    · exact (at_seen _ _ _ _ _ _ ‹_›).symm
    · rfl
  · rfl

lemma invoice (h) (a : Ask m) (x) :
    Slate.shift d src h (a.invoice x) =
      a.invoice (Chit.shift d src (h a.node.job) x) := by
  rw [Ask.invoice_eq, map_sub, map_sum, Ask.invoice_eq]
  congr 1
  · exact sum_congr rfl (fun p _ => put_full pub h (a.hit p) x)
  · unfold Ask.carry
    cases e : a.copy? with
    | none => exact map_zero _
    | some r =>
      change Slate.shift d src h (r.put x) = r.put _
      rw [put_full pub, (later_copy e).1]

lemma half (h) (a : Ask m) (x) :
    Slate.shift d src h (a.half x) =
      a.half (Chit.shift d src (h a.node.job) x) := by
  change Slate.shift d src h (∑ p ∈ dims.half, (a.hit p).put x) = _
  rw [map_sum]
  exact sum_congr rfl (fun p _ => put_full pub h (a.hit p) x)

variable [Lace]

lemma shift_pay (h) (z : Tally m K) : rect (Slate.shift d src h (pay z)) = 0 := by
  rw [pay_eq, map_sum, map_sum]
  exact sum_eq_zero fun a _ => by rw [invoice pub, rect_invoice]

lemma shift_rect (h) (y : Slate m K) :
    rect (Slate.shift d src h (rect y)) = rect (Slate.shift d src h y) := by
  rw [rect_eq y, map_sub, map_sub, shift_pay pub, sub_zero]

lemma block (h) (y : Slate m K) :
    rect y + rect (Slate.shift d src h (rect y) - rect y) = rect (Slate.shift d src h y) := by
  rw [map_sub, shift_rect pub, rect_rect, add_sub_cancel]

lemma through (h k) (y : Slate m K) :
    Code.shift d src h (wire k y) = wire k (Slate.shift d src h y) := by
  simp only [wire_eq, Code.shift_apply, map_smul, block pub, ← smul_sub, ← smul_add]

lemma code_add (h h') (x : Code m K) :
    Code.shift d src (h + h') x = Code.shift d src h (Code.shift d src h' x) := by
  have eq (y : Slate m K) :
      y + rect (Slate.shift d src (h+h') y - y) =
        let z := y + rect (Slate.shift d src h' y - y)
        z + rect (Slate.shift d src h z - z) := by
    dsimp only
    rw [slate_add pub, map_add (Slate.shift d src h)]
    rw [map_sub, map_sub (rect (m := m)) (_ + _), map_add, shift_rect pub,
      map_add, rect_rect]
    simp only [map_sub]
    abel
  exact Prod.ext (eq x.1) (eq x.2)

lemma mv (h) (e : Code m K) :
    Move e (Code.shift d src h e)
      (fun r => r.shift d src (h r.node.job))
      (fun a => Chit.shift d src (h a.node.job)) where
  owner {j} own := by
    have own' : (Slate.shift d src h e.1 - e.1).Owned j := by
      refine owned_iff.mpr fun r ne => ?_
      rw [Pi.sub_apply, Slate.shift_apply, owned_iff.mp own r ne, map_zero, sub_self]
    refine owned_iff.mpr fun r ne => ?_
    change e.1 r + rect (Slate.shift d src h e.1 - e.1) r = 0
    rw [owned_iff.mp (owned_rect own') r ne, add_zero]
    exact owned_iff.mp own r ne
  ray {r x} hy := by
    let v := h r.node.job
    refine ⟨ray_visible d src v hy.1, ?_, ?_⟩
    · intro hz
      apply hy.2.1
      have hv := ray_add pub r (-v) v x
      rwa [hz, map_zero, neg_add_cancel, ray_zero] at hv
    · simp only [Code.shift_apply, hy.2.2, block pub, put pub]
  half {a x} hy := by
    let v := h a.node.job
    refine ⟨hy.1, dated d src v hy.2.1, ?_, ?_⟩
    · intro hz
      apply hy.2.2.1
      have hv := chit_add pub (-v) v x
      rwa [hz, map_zero, neg_add_cancel, chit_zero] at hv
    · simp only [Code.shift_apply, hy.2.2.2, block pub, half pub]
  zeror _ := map_zero _
  zeroa _ := map_zero _

lemma actions (h) (e : Code m K) :
    Moves e (Code.shift d src h e)
      (fun r => r.shift d src (h r.node.job))
      (fun a => Chit.shift d src (h a.node.job)) := by
  have g := mv pub (-h) (Code.shift d src h e)
  rw [← code_add pub, neg_add_cancel, code_zero] at g
  exact moves (mv pub h e) g

lemma tap_root (h) {y : Slate m K} (a : Ask m)
    (kind : a.node.kind = .cut ∨ a.node.kind = .star)
    (later : ∀ r : Ray m, r.node.job = a.node.job → a.node.date < r.node.date → y r = 0)
    (date : a.node.date = d) (t : Tag) :
    tap (Slate.shift d src h y) a (d,.foil t) =
      tap y a (d,.foil t) + h a.node.job t *
        (tap y a (d,src) + rect y (a.hit (dims.badge t)) (d,src)) := by
  have later' (r : Ray m) (hj : r.node.job = a.node.job) (hl : a.node.date < r.node.date) :
      Slate.shift d src h y r = 0 := by rw [Slate.shift_apply, later r hj hl, map_zero]
  have live : a.node.Live (d,.foil t) := date.ge
  let r := a.hit (dims.badge t)
  have reader : a.reader (d,.foil t) = r := by simp [Ask.reader, date, tagAt_foil, r]
  have seen : r.Sees (d,.foil t) := by
    rw [show d = r.node.date from date.symm, r.sees_foil, hit_part]
    exact dims.sees_badge t
  have src_seen := source_seen pub r date.ge
  rw [tap_ok.mark _ a kind later' _ live, tap_ok.mark _ a kind later _ live, reader,
    Slate.shift_apply, at_seen _ _ _ _ _ _ seen, Chit.shift_apply, tagAt_foil,
    rect_root a kind later, Pi.sub_apply, Ray.cap_at, ite_eq_left src_seen, add_sub_cancel]
  rfl

lemma law : Wiring.Shift d src where
  cap := cap pub
  dated := dated d src
  ray_visible := ray_visible d src
  slate_visible h {_} hy r := ray_visible d src (h r.node.job) (hy r)
  chit_zero := chit_zero d src
  chit_add := chit_add pub
  ray_zero := ray_zero d src
  ray_add := ray_add pub
  slate_zero := slate_zero d src
  slate_add := slate_add pub
  code_zero := code_zero d src
  code_add := code_add pub
  put := put pub
  invoice := invoice pub
  half := half pub
  cash := cash d src
  tap_root := tap_root pub
  through := through pub
  single h e := (actions pub h e).single
  pole h e := (actions pub h e).pole
  job h e := (actions pub h e).job
  point h e := (actions pub h e).point
  flag h e := (actions pub h e).flag
  phrase h e := (actions pub h e).phrase
  color h e := (actions pub h e).color

end Shear

/-! ## Discrete compatibility -/

lemma int_chit (x : Chit m K) :
    CartInt x ↔ ∀ i, IntK (x i) := by simp [Chit, cartInt_pi]

lemma int_slate (y : Slate m K) :
    CartInt y ↔ ∀ r i, IntK (y r i) := by simp [Slate, cartInt_pi]

lemma int_has (x : Chit m K) : CartInt x ↔ (Fund.integral m).Has x := int_chit x

lemma int_backs (y : Slate m K) : CartInt y ↔ (Fund.integral m).Backs y := int_slate y

lemma int_pack [E.Size] [Socket] (e : Code m K) :
    CartInt (Code.pack e) ↔ CartInt e := by
  rw [cartInt_pi, cartInt_prod, int_slate, int_slate]
  simp only [cartInt_k]
  change (∀ j, IntK (e.bit (Socket.addr m j))) ↔ _
  trans ∀ j, IntK (e.bit j)
  · rw [(Socket.addr m).surjective.forall]
  exact ⟨fun h => ⟨fun r i => h (false,r,i), fun r i => h (true,r,i)⟩, by
    rintro ⟨h,g⟩ ⟨_ | _,r,i⟩
    · exact h _ _
    · exact g _ _⟩

lemma int_ray_shift (r : Ray m) (d : Date m) (src : Dot) {v : Tag → K} {x : Chit m K} :
    (∀ t, IntK (v t)) → CartInt x → CartInt (r.shift d src v x) := by
  rw [int_chit x, int_chit]
  intro hv hx i
  by_cases hi : r.Sees i
  · rw [Shear.at_seen _ _ _ _ _ _ hi, Chit.shift_apply]
    apply (hx i).add
    cases tagAt d i with
    | none => exact IntK.zero
    | some t => exact (hv t).mul (hx _)
  · rw [Shear.at_hidden _ _ _ _ _ _ hi]; exact hx _

omit [Request] [Design] [Forecast] in
lemma int_sum {ι : Type} [Fintype ι] (f : ι → K) (h : ∀ i, IntK (f i)) : IntK (∑ i, f i) :=
  sum_induction _ _ (fun _ _ => IntK.add) IntK.zero (fun i _ => h i)

open G.Head in
lemma int_embed (t : Target m) {c : K} (hc : IntK c) : CartInt (t.embed c) := by
  classical
  refine cartInt_pi.mpr fun p => ?_
  change CartInt ((Pi.single t.pool (Label.single t.vertex c) : Knots m K) p)
  rw [Pi.single_apply]
  split
  · refine cartInt_pi.mpr fun i => cartInt_k.mpr ?_
    rw [Label.single, Label.ofCounts]
    apply IntK.sub <;> split <;> first | exact hc | exact IntK.zero
  · exact CartInt.zero

lemma int_target (t : Target m) {x : Chit m K} (hx : CartInt x) : CartInt (t.copy x) :=
  have h := (int_chit _).mp hx
  cartInt_prod.mpr ⟨cartInt_prod.mpr ⟨int_embed t (h _), int_embed t (h _)⟩,
    cartInt_k.mpr (int_sum (fun i => x (0,.foil i)) (fun _ => h _))⟩

section
variable [Lace]

lemma int_tap {y : Slate m K} : CartInt y → CartInt (tap y) :=
  fun hy => cartInt_pi.mpr (fun a =>
    (int_has _).mpr (funded_tap ((int_backs _).mp hy) a))

lemma int_rect {y : Slate m K} : CartInt y → CartInt (rect y) :=
  fun hy => (int_backs _).mpr (basic.funded_rect ((int_backs _).mp hy))

lemma int_wire {y : Slate m K} {k} : IntK k → CartInt y → CartInt (wire k y) := by
  intro hk hy
  have hr := int_rect hy
  refine cartInt_prod.mpr ⟨hr,(int_slate _).mpr ?_⟩
  exact fun r i => hk.mul ((int_slate _).mp hr r i)

lemma int_cut (t : Target m) {y : Slate m K} : CartInt y → CartInt (Slate.cut t y) :=
  fun hy => (int_has _).mpr (basic.funded_cut ((int_backs _).mp hy) t)

lemma int_cash {y : Slate m K} : CartInt y → IntK (Slate.cash y) :=
  fun hy => int_sum _ (fun a => (int_chit _).mp (cartInt_pi.mp (int_tap hy) a) _)

lemma int_copy {y : Slate m K} : CartInt y → CartInt (Slate.copy y) := by
  intro hy
  rw [Slate.copy, LinearMap.sum_apply]
  refine sum_induction _ _ (fun _ _ => CartInt.add) CartInt.zero ?_
  intro j _
  cases j with
  | cut t =>
    refine cartInt_pi.mpr (fun i => ?_)
    rw [Job.copy, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.single_apply,
      Pi.single_apply]
    split
    · exact int_target t (int_cut t hy)
    · exact CartInt.zero
  | _ => exact CartInt.zero

lemma int_shift (d : Date m) (src : Dot) {h : Job m → Tag → K} {e : Code m K} :
    (∀ j t, IntK (h j t)) → CartInt e → CartInt (Code.shift d src h e) := by
  intro hh he
  have block {y : Slate m K} (hy : CartInt y) :
      CartInt (y + rect (Slate.shift d src h y - y)) := by
    refine hy.add (int_rect (CartInt.sub (cartInt_pi.mpr fun r => ?_) hy))
    exact int_ray_shift r d src (hh _) (cartInt_pi.mp hy r)
  exact cartInt_prod.mpr ⟨block (cartInt_prod.mp he).1, block (cartInt_prod.mp he).2⟩

end

/-! ## Joint and lexical lifting -/

section
omit [Request] [Design] [Forecast]
variable {A R : Type} [Reps A R] {U : Set A}

omit [Zoom] in
lemma logic {B S ι : Type} [Reps B S] [Finite ι]
    (P : A → ι → Prop) (h : ∀ i, LiftsOn (fun a => P a i) U) (g : (ι → Prop) → B) :
    LiftsOn (fun a => g (P a)) U := by
  refine LiftsOn.glue (fun (q : ι → Prop) a => ∀ i, P a i = q i) ?_ (fun a _ => ⟨_,fun _ => rfl⟩) ?_
  · intro q
    exact DetectOn.forall_finite (fun i => ((h i).eq (.const (q i))).detect)
  · intro q
    exact (LiftsOn.const (g q)).congr fun _ ha => congrArg _ (funext ha.2).symm

omit [Zoom] in
lemma logic_all {ι : Type} [Finite ι]
    {P : A → ι → Prop} (h : ∀ i, LiftsOn (fun a => P a i) U) :
    LiftsOn (fun a => ∀ i, P a i) U :=
  logic P h fun q => ∀ i, q i

lemma lattice_zero {f : A → K} (hf : LiftsOn f U) (hz : ∀ a ∈ U, IntK (f a)) :
    LiftsOn (fun a => f a = 0) U := by
  refine liftsOn_iff_detect_both.mpr ⟨?_, DetectOn.neK hf (.const 0)⟩
  refine ((DetectOn.lt (.const (-1)) hf).and (DetectOn.lt hf (.const 1))).congr ?_
  intro a ha
  constructor
  · rintro ⟨lo,hi⟩
    exact le_antisymm
      (le_of_not_gt (fun h => hi.not_ge (by simpa using IntK.zero.add_one_le (hz a ha) h)))
      (le_of_not_gt (fun h => lo.not_ge (by simpa using
        (le_sub_iff_add_le.mpr ((hz a ha).add_one_le IntK.zero h)))))
  · intro e
    rw [e]
    exact ⟨neg_one_lt_zero, zero_lt_one⟩

end

abbrev domain (m : Menu) : Set (Code m K) := {e | CartInt e}

lemma chit_zero {g : Code m K → Chit m K} (hg : LiftsOn g (domain m))
    (hint : ∀ e ∈ domain m, CartInt (g e)) :
    LiftsOn (fun e => g e = 0) (domain m) := by
  simp only [funext_iff, Pi.zero_apply]
  exact logic_all (fun i => lattice_zero (hg.apply i)
    (fun e he => (int_chit _).mp (hint e he) i))

lemma block_check {g : Code m K → Slate m K} (hg : LiftsOn g (domain m))
    (hint : ∀ e ∈ domain m, CartInt (g e)) :
    LiftsOn (fun e => e.1 = g e) (domain m) := by
  have h : LiftsOn (fun e => ∀ r, (e.1 - g e) r = 0) (domain m) := by
    refine logic_all (fun r => chit_zero ((LiftsOn.id.fst.sub hg).apply r)
      (fun e he => cartInt_pi.mp (((cartInt_prod.mp he).1).sub (hint e he)) r))
  exact h.congr fun _ _ => propext ((funext_iff (g := (0 : Slate m K))).symm.trans sub_eq_zero)

lemma lifts_job : LiftsOn Code.job (domain m) := by
  refine logic (fun e : Code m K => Slate.Owned e.1) ?_ Classical.epsilon
  intro j
  simp only [owned_iff]
  refine logic_all fun r => ?_
  exact (LiftsOn.const (r.node.job ≠ j)).imp (chit_zero (LiftsOn.id.fst.apply r)
    (fun _ he => cartInt_pi.mp (cartInt_prod.mp he).1 r))

/-- A liftable recognition test, with liftable readout of the unique witness
when the test succeeds. -/
def Test (P : Code m K → Chit m K → Prop) :=
  LiftsOn (fun e => ∃ x, P e x) (domain m) ∧
  ∃ g, LiftsOn g (domain m) ∧ ∀ e x, P e x → g e = x

lemma test {P : Code m K → Chit m K → Prop} {g}
    (lg : LiftsOn g (domain m)) (inv : ∀ e x, P e x → g e = x)
    (check : LiftsOn (fun e => P e (g e)) (domain m)) : Test P :=
  ⟨check.congr (fun e _ => propext ⟨fun h => ⟨_,h⟩, by
    rintro ⟨x,hx⟩; rw [inv e x hx]; exact hx⟩), g, lg, inv⟩

variable [Lace]

lemma test_ray (r : Ray m) : Test (fun e => e.AtRay r) := by
  obtain ⟨t,ht⟩ := quiet (m := m) {r.part} (by simp)
  let g (e : Code m K) := r.cap (regress t e.1 r)
  have lg : LiftsOn g (domain m) :=
    WireLift.cap (.const r) ((LiftsOn.id.fst.linear (regress t)).apply r)
  have funded e (he : e ∈ domain m) : (Fund.integral m).Has (g e) :=
    (regress_fund ht.toGoodTap ((int_backs _).mp (cartInt_prod.mp he).1) r).cap r
  refine test lg ?_ ?_
  · intro e x h; unfold g
    rw [h.2.2, regress_rect ht.toGoodTap, ht.put (by simp), put_self h.1, h.1.eq]
  have vis : LiftsOn (fun e => r.Visible (g e)) (domain m) :=
    (LiftsOn.const True).congr (fun _ _ => (eq_true (r.visible _)).symm)
  refine vis.and (((chit_zero lg (fun e he => (int_has _).mpr (funded e he))).not).and ?_)
  exact block_check ((WireLift.put (.const r) lg).linear rect)
    (fun e he => int_rect ((int_backs _).mpr ((funded e he).put _)))

lemma test_half (a : Ask m) : Test (fun e => e.AtHalf a) := by
  obtain ⟨t,ht⟩ := quiet (m := m) ∅ (by simp)
  let contact (i) (hi : a.node.Live i) := (visible_part a _ order_half hi).choose
  let g (e : Code m K) (i) : K :=
    if h : a.node.Live i then regress t e.1 (a.hit (contact i h)) i else 0
  have lg : LiftsOn g (domain m) := by
    refine LiftsOn.pi (fun i => ?_)
    by_cases hi : a.node.Live i
    · simp only [g, dite_eq_left hi]
      exact ((LiftsOn.id.fst.linear (regress t)).apply _).apply _
    · simp only [g, dite_eq_right hi]; exact .const _
  have funded e (he : e ∈ domain m) : (Fund.integral m).Has (g e) := by
    intro i; unfold g
    split
    · exact regress_fund ht.toGoodTap ((int_backs _).mp (cartInt_prod.mp he).1) _ i
    · exact AddSubgroup.zero_mem _
  refine test lg ?_ ?_
  · intro e x h; funext i; unfold g
    split
    · rename_i hi
      obtain ⟨hp,seen⟩ := (visible_part a _ order_half hi).choose_spec
      rw [h.2.2.2, regress_rect ht.toGoodTap, ht.half h.1, half_hit,
        ite_eq_left hp, Ray.cap_at, ite_eq_left seen]
    · exact (h.2.1 i ‹_›).symm
  have d : LiftsOn (fun e => a.node.Dated (g e)) (domain m) :=
    (LiftsOn.const True).congr (fun _ _ => (eq_true (fun i hi => dite_eq_right hi)).symm)
  have nz := (chit_zero lg (fun e he => (int_has _).mpr (funded e he))).not
  refine (LiftsOn.const _).and (d.and (nz.and ?_))
  refine block_check ((lg.linear a.half).linear rect)
    (fun e he => int_rect ((int_backs _).mpr (fun r => ?_)))
  rw [half_at]
  split
  · exact (funded e he).cap _
  · exact Fund.zero _

lemma lifts_single : LiftsOn Code.Single (domain m) :=
  logic (fun (e : Code m K) r => ∃ x, e.AtRay r x) (fun r => (test_ray r).1) Exists

lemma lifts_point : LiftsOn Code.point (domain m) :=
  logic (fun (e : Code m K) r => ∃ x, e.AtRay r x) (fun r => (test_ray r).1) Classical.epsilon

lemma lifts_pole : LiftsOn Code.Pole (domain m) :=
  logic (fun (e : Code m K) a => ∃ x, e.AtHalf a x) (fun a => (test_half a).1) Exists

lemma lifts_flag : LiftsOn Code.flag (domain m) :=
  logic (fun (e : Code m K) a => ∃ x, e.AtHalf a x) (fun a => (test_half a).1) Classical.epsilon

lemma lifts_phrase : LiftsOn Code.phrase (domain m) := by
  refine lifts_single.split ?_ ?_
  · choose g lift eq using fun r : Ray m => (test_ray r).2
    exact ((WireLift.by_index lifts_point lift).mono (fun _ h => h.1)).congr
      (fun _ h => eq _ _ _ (single h.2))
  · exact (LiftsOn.const 0).congr fun _ h => by rw [Code.phrase, ite_eq_right h.2]

lemma lifts_color : LiftsOn Code.color (domain m) := by
  refine lifts_pole.split ?_ ?_
  · choose g lift eq using fun a : Ask m => (test_half a).2
    exact ((WireLift.by_index lifts_flag lift).mono (fun _ h => h.1)).congr
      (fun _ h => eq _ _ _ (pole h.2))
  · exact (LiftsOn.const 0).congr fun _ h => by rw [Code.color, ite_eq_right h.2]

open WireLift in
lemma discrete : Wiring.Discrete m where
  int_chit := int_chit
  int_slate := int_slate
  int_pack := int_pack
  int_tap := int_tap
  int_rect := int_rect
  int_wire := int_wire
  int_phrase he := (int_has _).mpr (funded_phrase ((int_backs _).mp (cartInt_prod.mp he).1))
  int_color he := (int_has _).mpr (funded_color ((int_backs _).mp (cartInt_prod.mp he).1))
  int_ray_shift := int_ray_shift
  int_shift := int_shift
  int_cash := int_cash
  int_cut := int_cut
  int_copy := int_copy
  lifts_single := lifts_single
  lifts_pole := lifts_pole
  lifts_point := lifts_point
  lifts_phrase := lifts_phrase
  lifts_flag := lifts_flag
  lifts_color := lifts_color
  lifts_job := lifts_job
  lifts_wire := LiftsOn.pi (fun y => (LiftsOn.id.pair (.const y)).post lifts_wire)
  -- Curried versions. See WireLift for joint statements.
  lifts_chit_shift := lifts_standard _
  lifts_ray_shift := lifts_standard _
  lifts_slate_shift := lifts_standard _
  lifts_shift := lifts_standard _

lemma law : Wiring m where
  toBasic := basic
  toBilling := billing
  toRecognition := recognition
  toLocality := locality
  toSparse := sparse_law
  toDiscrete := discrete
  shift _ _ h := Shear.law (by rcases h with rfl|rfl <;> rfl)

end Tapping
end

public theorem makeWire [Request] [Design] [Forecast] [Lace] : Wire where
  law := Tapping.law

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.E.Place.makeWire

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place
