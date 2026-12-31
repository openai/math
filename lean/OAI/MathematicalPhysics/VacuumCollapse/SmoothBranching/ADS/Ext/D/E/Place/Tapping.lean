module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Wire
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Lace

/-!
# Wiring: triangular projection

Build the accounting projection. Read digits locally (using integer incidence
keys), starting ideally at latest issues and correcting for the carry to older
rays; the proof uses a unitriangular system. We also have *alternate* projections
which can ignore some rays as well as all the optical half-edges; a convenient
way of getting precise packet-local and crossing-local recognition results.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Tapping

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

open ZoomCalc Finset

variable [Request] [Design] [Forecast] {m : Menu}

/-- In the strictly upper cone in a job. -/
@[expose] def Later (n n' : Node m) := n'.job = n.job ∧ n.date < n'.date

/-- In the upper cone. -/
@[expose] def Above (n n' : Node m) := n'.job = n.job ∧ (n' = n ∨ n.date < n'.date)

lemma Above.self (n : Node m) : Above n n := ⟨rfl, .inl rfl⟩

lemma Later.above {n n' : Node m} (h : Later n n') : Above n n' :=
  ⟨h.1, .inr h.2⟩

lemma Later.trans {n n' n'' : Node m} (h : Later n n') (g : Above n' n'') :
    Later n n'' := by
  rcases g.2 with rfl | gt
  · exact h
  · exact ⟨g.1.trans h.1, lt_trans h.2 gt⟩

lemma later_prev {n : Node m} {r : Ray m} {b : Bool}
    (h : n.prev? = some (r,b)) : Later r.node n := by
  cases n using Node.cases with
  | root j => cases h
  | kid _ _ _ lt => cases h; exact ⟨rfl, lt⟩

lemma prev_copy {a : Ask m} {r : Ray m} (h : a.copy? = some r) :
    ∃ b, a.node.prev? = some (r,b) := by
  unfold Ask.copy? at h
  split at h
  · generalize a.node.prev? = p at *
    cases p with
    | none => cases h
    | some p => cases h; exact ⟨p.2, rfl⟩
  · cases h

lemma later_copy {a : Ask m} {r : Ray m} (h : a.copy? = some r) :
    Later r.node a.node :=
  later_prev (prev_copy h).choose_spec

lemma above_wing {r : Ray m} {n : Node m} (h : r ∈ n.wing) :
    Above r.node n := by
  rcases h with h | ⟨_,h⟩
  · subst n; exact .self _
  · exact (later_prev h).above

lemma ray_inj (n : Node m) : Function.Injective n.ray := by
  intro i j e
  exact Ray.mk.inj e |>.2 |> eq_of_heq

lemma ask_inj (n : Node m) : Function.Injective n.ask := by
  intro i j e
  exact Ask.mk.inj e |>.2 |> eq_of_heq

lemma hit_part (a : Ask m) (p) : (a.hit p).part = p := dims.part_hit ..

section
omit [Forecast]

@[expose] def Simple (k : Kind) := k = .cut ∨ k = .star

lemma Simple.keep {k : Kind} (h : Simple k) (e : Edge k) : dims.Keep e := by
  intro f
  rcases h with rfl|rfl <;> cases f

lemma Simple.incidence {k : Kind} (h : Simple k) (e f : Edge k) (p) :
    dims.On f (dims.hit e p) ↔ f = e := by
  refine ⟨fun he => ?_, by rintro rfl; exact dims.on_hit ..⟩
  rw [Dim.On, Dim.part_hit] at he
  rcases h with rfl | rfl
  · exact congrArg Prod.fst he
  · cases f; cases e; rfl

lemma held_vis (p : Part) (t) : held p t ↔ dims.vis p t := by cases t <;> rfl

lemma star_unique {k : Kind} (h : k = .star) (e f : Edge k) : e = f := by
  subst k; cases e; cases f; rfl

lemma star_hit_all {k : Kind} (h : k = .star) (e : Edge k) (v) : dims.On e v := by
  subst k; rfl

end

lemma star_incident (a : Ask m) (ha : a.node.kind = .star)
    (r : Ray m) (hr : r.node = a.node) : a.hit r.part = r := by
  obtain ⟨n,v⟩ := r
  change n = _ at hr; subst n
  exact congrArg _ (star_hit_all ha a.edge v)

lemma Simple.prev {n : Node m} (h : Simple n.kind) : n.prev? = none := by
  cases n using Node.cases with
  | root j => rfl
  | kid => rcases h with h|h <;> cases h

variable [Zoom]

/-! ## Billing -/

lemma carry_at (a : Ask m) (x : Chit m K) (r : Ray m) :
    a.carry x r = if a.copy? = some r then r.cap x else 0 := by
  unfold Ask.carry
  cases a.copy? with
  | none => simp
  | some s =>
    change s.put x r = _
    by_cases h : s = r
    · subst s; simp [Ray.put_apply]
    · simp [Ray.put_apply, h, Ne.symm h]

lemma carry_leg (a : Ask m) (x : Chit m K) (v : Leg a.node.kind) :
    a.carry x (a.node.ray v) = 0 := by
  rw [carry_at, ite_eq_right]
  intro h; exact (later_copy h).2.false

lemma Simple.carry {a : Ask m} (h : Simple a.node.kind) (x : Chit m K) :
    a.carry x = 0 := by simp [Ask.carry, Ask.copy?, h.prev]

lemma stripe_at (a : Ask m) (x : Chit m K) (s : Finset Part) (r : Ray m) :
    (∑ p ∈ s, (a.hit p).put x) r =
      if r.part ∈ s ∧ a.hit r.part = r then r.cap x else 0 := by
  rw [Finset.sum_apply]
  trans ∑ p ∈ s, if p = r.part then (a.hit p).put x r else 0
  · refine sum_congr rfl fun p _ => ?_
    split
    · rfl
    · rw [Ray.put_apply, ite_eq_right]
      intro h
      exact ‹p ≠ _› ((hit_part a p).symm.trans (congrArg _ h.symm))
  · rw [sum_ite_eq', Ray.put_apply]
    by_cases h : a.hit r.part = r
    · simp [h]
    · simp [h, Ne.symm h]

lemma invoice_leg (a : Ask m) (x : Chit m K) (v : Leg a.node.kind) :
    a.invoice x (a.node.ray v) =
      if dims.On a.edge v then (a.node.ray v).cap x else 0 := by
  rw [Ask.invoice_eq, Pi.sub_apply, carry_leg, sub_zero, stripe_at]
  simp only [mem_univ, true_and, Ask.hit, (ray_inj a.node).eq_iff]
  rfl

lemma invoice_hit (a : Ask m) (x : Chit m K) (p) :
    a.invoice x (a.hit p) = (a.hit p).cap x := by
  rw [Ask.hit, invoice_leg, ite_eq_left (dims.on_hit ..)]

omit [Zoom] in
lemma spot_ne {a : Ask m} {r : Ray m} (ne : r.node ≠ a.node) (p) :
    a.hit p ≠ r :=
  fun h => ne (congrArg Ray.node h.symm)

lemma invoice_far (a : Ask m) (x : Chit m K) (r : Ray m) (ne : r.node ≠ a.node) :
    a.invoice x r = if a.copy? = some r then -r.cap x else 0 := by
  rw [Ask.invoice_eq, Pi.sub_apply, stripe_at, ite_eq_right (fun h => spot_ne ne _ h.2),
    zero_sub, carry_at, apply_ite Neg.neg, neg_zero]

lemma invoice_in (a : Ask m) (x : Chit m K) : (a.invoice x).In a.node.wing := by
  intro r hr
  by_cases h : r.node = a.node
  · exact .inl h
  rw [invoice_far _ _ _ h] at hr
  split at hr
  · exact .inr (prev_copy ‹_›)
  · exact (hr rfl).elim

lemma in_iff {y : Slate m K} {s} : y.In s ↔ ∀ r ∉ s, y r = 0 := by
  simp [Slate.In, not_imp_comm]

lemma pay_in {z : Tally m K} {n} (h : z.At n) : (pay z).In n.wing := by
  refine in_iff.mpr fun r hr => ?_
  rw [pay_eq, Finset.sum_apply]
  refine sum_eq_zero fun a _ => ?_
  by_cases hz : z a = 0
  · rw [hz, map_zero]; rfl
  · rw [← h a hz] at hr
    exact in_iff.mp (invoice_in _ _) r hr

lemma visible_half (a : Ask m) (x : Chit m K) : (a.half x).Visible :=
  Slate.Visible.sum _ _ fun _ _ => Ray.visible_put _ _

lemma half_at (a : Ask m) (x : Chit m K) (r : Ray m) :
    a.half x r = if r.part ∈ dims.half ∧ a.hit r.part = r then r.cap x else 0 :=
  stripe_at ..

lemma half_hit (a : Ask m) (x : Chit m K) (p) :
    a.half x (a.hit p) = if p ∈ dims.half then (a.hit p).cap x else 0 := by
  simp [half_at, hit_part]

lemma half_in (a : Ask m) (x : Chit m K) : (a.half x).In {r | r.node = a.node} := by
  refine in_iff.mpr fun r ne => ?_
  rw [half_at, ite_eq_right (fun h => spot_ne ne _ h.2)]

omit [Zoom] in
lemma hidden_hit (a : Ask m) {i} (hi : a.node.Live i) :
    #{p | ¬ (a.hit p).Sees i} ≤ dims.base := by
  refine le_trans (card_le_card ?_) (dims.hidden_vis (tagAt a.node.date i))
  intro p hp
  simp only [mem_filter, mem_univ, true_and] at *
  exact fun hv => hp ⟨hi, by rw [hit_part, held_vis]; exact hv⟩

omit [Zoom] in
lemma visible_part (a : Ask m) (s : Finset Part) (hs : dims.base < #s)
    {i} (hi : a.node.Live i) : ∃ p ∈ s, (a.hit p).Sees i := by
  by_contra! bad
  exact hs.not_ge ((card_le_card (fun p hp => mem_filter.mpr ⟨mem_univ _, bad p hp⟩)).trans
    (hidden_hit a hi))

lemma cap_eq {a : Ask m} {x y : Chit m K} (dx : a.node.Dated x) (dy : a.node.Dated y)
    (s : Finset Part) (hs : dims.base < #s)
    (h : ∀ p ∈ s, (a.hit p).cap x = (a.hit p).cap y) :
    x = y := by
  funext i
  by_cases hi : a.node.Live i
  · obtain ⟨p,hp,hv⟩ := visible_part a s hs hi
    simpa [Ray.cap_at, hv] using congrFun (h p hp) i
  · rw [dx i hi, dy i hi]

lemma cap_fund {F : Fund m} {a : Ask m} {x : Chit m K} (dx : a.node.Dated x)
    (s : Finset Part) (hs : dims.base < #s) (h : ∀ p ∈ s, F.Has ((a.hit p).cap x)) :
    F.Has x := by
  intro i
  by_cases hi : a.node.Live i
  · obtain ⟨p,hp,hv⟩ := visible_part a s hs hi
    simpa [Ray.cap_at, hv] using h p hp i
  · rw [dx i hi]; exact AddSubgroup.zero_mem _

section
omit [Forecast] [Zoom]

lemma order_big : dims.base + 100 < dims.order / 2 := by
  have := dims.big
  have := dims.base_bound
  omega

lemma order_full : dims.base < #(univ : Finset Part) := by
  rw [card_univ, ZMod.card]; have := order_big; omega

lemma order_half : dims.base < #dims.half := by
  rw [Dim.card_half]; have := order_big; omega

end

lemma thick {a : Ask m} {x : Chit m K} (dx : a.node.Dated x) (hx : x ≠ 0)
    (s : Finset Part) (y : Slate m K) (hy : ∀ p ∈ s, y (a.hit p) = (a.hit p).cap x) :
    #s - dims.base ≤ #{p | y (a.hit p) ≠ 0} := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  have live : a.node.Live i := Classical.byContradiction fun h => hi (dx i h)
  rw [tsub_le_iff_right]
  refine le_trans ?_ (Nat.add_le_add_left (hidden_hit a live) _)
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro p hp
  simp only [mem_union, mem_filter, mem_univ, true_and, hy p hp]
  by_cases hv : (a.hit p).Sees i
  · left
    intro he
    apply hi
    simpa [Ray.cap_at, hv] using congrFun he i
  · exact .inr hv

lemma invoice_not_small {a : Ask m} {x : Chit m K} (dated : a.node.Dated x) (nz : x ≠ 0) :
    dims.order - dims.base ≤ #{p | a.invoice x (a.hit p) ≠ 0} := by
  simpa only [card_univ, Part, Dim.Part, ZMod.card] using
    thick dated nz univ (a.invoice x) (fun p _ => invoice_hit ..)

omit [Zoom] in
lemma prev_inj {n : Node m} {r s : Ray m}
    (h : ∃ b, n.prev? = some (r,b)) (g : ∃ b, n.prev? = some (s,b)) : r = s :=
  (Prod.mk.inj (Option.some.inj (h.choose_spec.symm.trans g.choose_spec))).1

lemma many_wing {a : Ask m} {n : Node m} {y : Slate m K}
    (hy : y.In n.wing) (many : 1 < #{p | y (a.hit p) ≠ 0}) : a.node = n := by
  obtain ⟨p,hp,q,hq,ne⟩ := one_lt_card.mp many
  simp only [mem_filter, mem_univ, true_and] at hp hq
  rcases hy _ hp with e|e
  · exact e
  rcases hy _ hq with e'|e'
  · exact e'
  · exact False.elim (ne (by rw [← hit_part a p, prev_inj e e', hit_part]))

lemma invoice_unique {a b : Ask m} {x y : Chit m K} (dx : a.node.Dated x) (dy : b.node.Dated y)
    (nz : x ≠ 0) (eq : a.invoice x = b.invoice y) :
    a = b ∧ x = y := by
  have many := lt_of_lt_of_le (by have := order_big; omega : 1 < _)
    (invoice_not_small dx nz)
  obtain ⟨m',f⟩ := b
  obtain rfl : a.node = m' := many_wing (by rw [eq]; exact invoice_in _ _) many
  obtain ⟨p,hp,q,hq,ne⟩ := one_lt_card.mp many
  simp only [mem_filter, mem_univ, true_and] at hp hq
  have same t (ht : a.invoice x (a.hit t) ≠ 0) :
      dims.hit f t = dims.hit a.edge t := by
    rw [eq, Ask.hit, invoice_leg] at ht
    split at ht
    · rename_i h
      simpa only [Dim.On, Dim.part_hit] using h
    · exact (ht rfl).elim
  obtain rfl := dims.linear ne (same p hp) (same q hq)
  exact ⟨rfl, cap_eq dx dy _ order_full
    (fun p _ => by rw [← invoice_hit, ← invoice_hit, eq])⟩

lemma billing : Wiring.Billing m where
  invoice_leg := invoice_leg
  invoice_hit := invoice_hit
  invoice_far := invoice_far
  invoice_in := invoice_in
  pay_in := pay_in
  invoice_not_small := invoice_not_small
  invoice_unique := invoice_unique
  visible_half := visible_half
  half_hit := half_hit
  half_in := half_in

/-! ## Direct and carried payments -/

/-- Older part of each payment (with positive sign). -/
def carry : Tally m K →ₗ[K] Slate m K where
  toFun z := ∑ a : Ask m, a.carry (z a)
  map_add' := by intros; simp [sum_add_distrib]
  map_smul' := by intros; simp [Ask.carry_smul, smul_sum]

lemma carry_band (z : Tally m K) (r : Ray m) (i : Index m) (G : AddSubgroup K)
    (h : ∀ a, Later r.node a.node → z a i ∈ G) : carry z r i ∈ G := by
  change (∑ a : Ask m, a.carry (z a)) r i ∈ _
  rw [Finset.sum_apply, Finset.sum_apply]
  refine G.sum_mem fun a _ => ?_
  rw [carry_at]
  split
  · rw [Ray.cap_at]
    split
    · exact h a (later_copy ‹_›)
    · exact G.zero_mem
  · exact G.zero_mem

lemma carry_zero (z : Tally m K) (r : Ray m) (h : ∀ a, Later r.node a.node → z a = 0) :
    carry z r = 0 := by
  funext i
  exact carry_band z r i ⊥ (fun a ha => by rw [h a ha]; rfl)

/-- Digit of a payment on a node, up to carry. -/
lemma direct (z : Tally m K) (n : Node m) (v) (i : Index m) :
    pay z (n.ray v) i + carry z (n.ray v) i =
      if (n.ray v).Sees i then dims.load (fun e => z (n.ask e) i) v else 0 := by
  change _ + (∑ a : Ask m, a.carry (z a)) (n.ray v) i = _
  simp only [pay_eq, Finset.sum_apply]
  rw [← sum_add_distrib, Ask.sum_node, sum_eq_single n]
  · have at_leg (e) := invoice_leg (n.ask e) (z (n.ask e)) v
    simp only [Node.ask] at at_leg
    have at_carry (e) := carry_leg (n.ask e) (z (n.ask e)) v
    simp only [Node.ask] at at_carry
    simp only [at_leg, at_carry, Pi.zero_apply, add_zero]
    split
    · refine sum_congr rfl fun e _ => ?_
      split <;> simp [Ray.cap_at, *, Node.ask]
    · refine sum_eq_zero fun e _ => ?_
      split <;> simp [Ray.cap_at, *]
  · intro n' _ ne
    refine sum_eq_zero fun e _ => ?_
    rw [invoice_far _ _ _ (Ne.symm ne), carry_at]
    split <;> simp
  · simp

lemma pay_top {z : Tally m K} {n} (h : ∀ a, Later n a.node → z a = 0)
    (v) (i : Index m) :
    pay z (n.ray v) i =
      if (n.ray v).Sees i then dims.load (fun e => z (n.ask e) i) v else 0 := by
  rw [← direct, carry_zero _ _ h, Pi.zero_apply, add_zero]

lemma pay_band (z : Tally m K) (r : Ray m) (i : Index m) (G : AddSubgroup K)
    (h : ∀ a, Above r.node a.node → z a i ∈ G) : pay z r i ∈ G := by
  apply (G.add_mem_cancel_right
    (carry_band z r i G (fun a ha => h a ha.above))).mp
  obtain ⟨n,v⟩ := r
  rw [direct]
  split
  · refine G.sum_mem fun e _ => ?_
    split
    · exact h _ (.self _)
    · exact G.zero_mem
  · exact G.zero_mem

/-! ## Reduction to basis edges -/

/-- Invoices as a function of the paying edge are balanced. This means
linear identities on them can be tested on kept edges. -/
lemma invoice_balanced (n : Node m) (x : Chit m K) :
    dims.Balanced (fun e => (n.ask e).invoice x) := by
  have h : dims.Balanced (fun e => -(n.ask e).carry x) := by
    refine dims.balanced_of_feature _ (fun e he => ?_)
    simp [Ask.carry, Ask.copy?, Node.ask, he]
  simp only [Ask.invoice_eq, sub_eq_add_neg]
  exact (dims.balanced_bill (fun v => (n.ray v).put x)).add h

lemma invoice_date (a : Ask m) (x : Chit m K) :
    a.invoice (a.node.dateCap x) = a.invoice x := by
  rw [Ask.invoice_eq, Ask.invoice_eq]
  congr 1
  · refine sum_congr rfl (fun p _ => ?_)
    funext r
    rw [Ray.put_apply, Ray.put_apply]
    split
    · exact Ray.cap_dateCap (a.hit p) x
    · rfl
  · funext r i
    rw [carry_at, carry_at]
    split
    · rename_i h
      rw [Ray.cap_at, Ray.cap_at]
      split
      · rename_i seen
        exact ite_eq_left (show a.node.Live i from le_trans seen.1 (later_copy h).2.le)
      · rfl
    · rfl

private def Splits (t : Slate m K →ₗ[K] Tally m K) : Prop :=
  ∀ {z}, Tally.Reduced z → t (pay z) = z

private lemma Splits.kept {t : Slate m K →ₗ[K] Tally m K}
    (h : Splits t) (a : Ask m) (x : Chit m K) (ha : dims.Keep a.edge) :
    t (a.invoice x) = Pi.single a (a.node.dateCap x) := by
  rw [← invoice_date, ← pay_single]
  apply h
  intro b; rw [Pi.single_apply]; split
  · subst b; exact ⟨a.node.dated x, fun h => (h ha).elim⟩
  · exact ⟨fun _ _ => rfl, fun _ => rfl⟩

private lemma Splits.image {t : Slate m K →ₗ[K] Tally m K} (h : Splits t)
    (z : Tally m K) : pay (t (pay z)) = pay z := by
  rw [pay_eq z, map_sum, map_sum]
  refine sum_congr rfl fun a _ => ?_
  have B := invoice_balanced a.node (z a)
  refine congrFun (((B.map t).map pay).eq B ?_) a.edge
  intro e he
  dsimp only [Function.comp_apply]
  rw [h.kept _ _ he, pay_single, invoice_date]

private lemma Splits.cash {t : Slate m K →ₗ[K] Tally m K} (h : Splits t)
    (a : Ask m) (x : Chit m K) :
    Tally.cash (t (a.invoice x)) = x (a.node.date,.cash) := by
  have B := ((invoice_balanced a.node x).map t).map Tally.cash
  refine congrFun (B.eq (dims.balanced_const _) ?_) a.edge
  intro e he
  dsimp only [Function.comp_apply]
  rw [h.kept _ _ he]
  change ∑ b : Ask m, _ = _
  rw [sum_eq_single (a.node.ask e)]
  · rw [Pi.single_eq_same]
    exact ite_eq_left (show a.node.Live _ from le_rfl)
  · intro b _ ne; rw [Pi.single_eq_of_ne ne]; rfl
  · simp

private lemma Splits.at_node {t : Slate m K →ₗ[K] Tally m K} (h : Splits t)
    (a : Ask m) (x : Chit m K) : (t (a.invoice x)).At a.node := by
  intro b hb
  by_contra ne
  apply hb
  have B := ((invoice_balanced a.node x).map t).map (LinearMap.proj (R := K) b)
  refine congrFun (B.eq (dims.balanced_const _) ?_) a.edge
  intro e he
  change t ((a.node.ask e).invoice x) b = 0
  rw [h.kept _ _ he, Pi.single_eq_of_ne]
  exact fun eq => ne (by rw [eq])

private lemma Splits.cut {t : Slate m K →ₗ[K] Tally m K} (h : Splits t)
    (u : Target m) (a : Ask m) (x : Chit m K) :
    Tally.cut u (t (a.invoice x)) =
      if a.node = .root (.cut u) then a.node.dateCap x else 0 := by
  let n := Node.root (.cut u)
  change ∑ e, t (a.invoice x) (n.ask e) = _
  split
  · obtain ⟨n',e⟩ := a
    obtain rfl : n' = n := ‹_›
    change ∑ e', t ((n.ask e).invoice x) (n.ask e') = _
    have k : Simple n.kind := .inl rfl
    rw [h.kept _ _ (k.keep e)]
    simp [Pi.single_apply, (ask_inj n).eq_iff, Node.ask]
  · rename_i ne
    exact sum_eq_zero fun e _ => Classical.byContradiction fun nz =>
      ne (h.at_node a x (n.ask e) nz).symm

/-! ## Integer reading keys -/

section
omit [Zoom]

def Active (a : Ask m) (i : Index m) := dims.Keep a.edge ∧ a.node.Live i

/-- One coefficient per leg for reading a digit at an edge. -/
structure Key (a : Ask m) (i : Index m) where
  c : Leg a.node.kind → ℤ
  here : ∀ v, c v ≠ 0 → Active a i ∧ (a.node.ray v).Sees i
  key : Active a i → ∀ e, dims.Keep e →
    dims.bill c e = if e = a.edge then 1 else 0

private def blank {a : Ask m} {i} (h : ¬ Active a i) : Key a i where
  c := 0
  here _ h := (h rfl).elim
  key ha := (h ha).elim

private def pinpoint {a : Ask m} {i} (ha : Simple a.node.kind) (p : Part)
    (hp : (a.hit p).Sees i) : Key a i where
  c v := if v = dims.hit a.edge p then 1 else 0
  here := by
    intro v hv
    split at hv
    · subst v; exact ⟨⟨ha.keep _, hp.1⟩, hp⟩
    · exact (hv rfl).elim
  key _ e _ := by
    rw [Dim.bill_eq, sum_eq_single (dims.hit a.edge p)]
    · simp [ha.incidence]
    · intro v _ ne; simp [ne]
    · simp

/-- The key is silent both on rays in the specified parts and
on the hem on a star. -/
private def Silent {a : Ask m} {i} (s : Finset Part) (k : Key a i) : Prop :=
  ∀ v, k.c v ≠ 0 → dims.part v ∉ s ∧ ¬dims.hem v

private lemma silent [Lace] (s : Finset Part) (hs : #s ≤ 100) (a : Ask m) (i) :
    ∃ k : Key a i, Silent s k := by
  by_cases ha : Active a i
  swap
  · exact ⟨blank ha, fun v hv => (hv rfl).elim⟩
  obtain ⟨b, -, avoid⟩ := dims.packAvoid a.node.kind
    (fun _ : Unit => tagAt a.node.date i)
    (by rw [Fintype.card_unit]; have := dims.big; omega) s hs
  have seen v (hv : v ∈ (b ()).set) : (a.node.ray v).Sees i :=
    ⟨ha.2, (held_vis ..).mpr ((b ()).visible v hv)⟩
  by_cases star : a.node.kind = .star
  · obtain ⟨v,hv,right⟩ := (b ()).right
    have eq := star_hit_all star a.edge v
    unfold Dim.On at eq
    refine ⟨pinpoint (.inr star) (dims.part v) (by rw [Ask.hit, eq]; exact seen v hv), ?_⟩
    intro w hw
    simp [pinpoint, eq] at hw
    subst w
    exact ⟨avoid () v hv, fun h => right h.2⟩
  let e := (⟨a.edge, ha.1⟩ : dims.Seat _)
  refine ⟨⟨(b ()).key e, (fun v hv => ⟨ha, seen v ((b ()).key_support e hv)⟩),
    ?_⟩, ?_⟩
  · intro _ f hf
    simpa [e] using (b ()).key_bill e ⟨f,hf⟩
  · exact fun v hv => ⟨avoid () v ((b ()).key_support e hv), fun h => star h.1⟩

private def markPart (a : Ask m) (i : Index m) :=
  (tagAt a.node.date i).elim dims.mark (fun t => dims.badge t)

private lemma marked [Lace] (a : Ask m) (i : Index m) :
    ∃ k : Key a i, Simple a.node.kind → a.node.Live i →
      ∀ v, k.c v = if v = dims.hit a.edge (markPart a i) then 1 else 0 := by
  by_cases h : Simple a.node.kind ∧ a.node.Live i
  · have hp : (a.hit (markPart a i)).Sees i := by
      refine ⟨h.2, ?_⟩
      rw [hit_part]
      change held (markPart a i) (tagAt a.node.date i)
      unfold markPart
      cases tagAt a.node.date i
      · trivial
      · exact dims.sees_badge _
    exact ⟨pinpoint h.1 _ hp, fun _ _ _ => rfl⟩
  · exact ⟨(silent ∅ (by simp) a i).choose, fun h₁ h₂ => (h ⟨h₁,h₂⟩).elim⟩

end

section

variable (k : ∀ (a : Ask m) i, Key a i)

/-- Diagonal blocks of the triangular accounting projection. -/
private def scan : Slate m K →ₗ[K] Tally m K where
  toFun y a i := ∑ v, (k a i).c v • y (a.node.ray v) i
  map_add' := by intros; funext a i; simp [sum_add_distrib]
  map_smul' := by
    intro c y
    funext a i
    simp only [Pi.smul_apply, RingHom.id_apply, smul_sum]
    exact sum_congr rfl fun v _ => smul_comm _ _ _

private lemma scan_eq (y : Slate m K) (a) (i) :
    scan k y a i = ∑ v, (k a i).c v • y (a.node.ray v) i := rfl

private lemma scan_off (y : Slate m K) (a) (i)
    (h : ∀ v, (k a i).c v ≠ 0 → y (a.node.ray v) i = 0) :
    scan k y a i = 0 := by
  rw [scan_eq]
  refine sum_eq_zero fun v _ => ?_
  by_cases hv : (k a i).c v = 0
  · rw [hv, zero_smul]
  · rw [h v hv, smul_zero]

private lemma scan_inactive (y : Slate m K) (a) (i) (h : ¬ Active a i) :
    scan k y a i = 0 :=
  scan_off k y a i fun v hv => (h ((k a i).here v hv).1).elim

private lemma scan_reduced (y : Slate m K) : (scan k y).Reduced :=
  fun a => ⟨fun i h => scan_inactive k y a i (fun g => h g.2),
    fun h => funext (fun i => scan_inactive k y a i (fun g => h g.1))⟩

private lemma scan_cap (y : Slate m K) : scan k (fun r => r.cap (y r)) = scan k y := by
  funext a i; rw [scan_eq, scan_eq]
  refine sum_congr rfl fun v _ => ?_
  by_cases hv : (k a i).c v = 0
  · rw [hv, zero_smul, zero_smul]
  · rw [Ray.cap_at, ite_eq_left ((k a i).here v hv).2]

private lemma scan_band (y : Slate m K) (a) (i) (G : AddSubgroup K)
    (h : ∀ v, y (a.node.ray v) i ∈ G) : scan k y a i ∈ G := by
  rw [scan_eq]
  exact G.sum_mem fun v _ => G.zsmul_mem (h v) _

omit [Forecast] in
private lemma transpose {l : Kind} (c : Leg l → ℤ) (z : Edge l → K) :
    ∑ v, c v • dims.load z v = ∑ e, dims.bill c e • z e := by
  simp only [Dim.load, smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [Dim.bill_eq, sum_smul]
  refine sum_congr rfl fun v _ => ?_
  split
  · rfl
  · rw [smul_zero, zero_smul]

private lemma scan_direct (z : Tally m K) (hz : z.Reduced) :
    scan k (pay z + carry z) = z := by
  funext a i
  by_cases keep : dims.Keep a.edge
  swap
  · rw [scan_inactive _ _ _ _ (fun g => keep g.1), (hz a).2 keep]
    rfl
  by_cases hi : a.node.Live i
  swap
  · rw [scan_inactive _ _ _ _ (fun g => hi g.2), (hz a).1 i hi]
  rw [scan_eq]
  trans ∑ v, (k a i).c v • dims.load (fun e => z (a.node.ask e) i) v
  · refine sum_congr rfl fun v _ => ?_
    by_cases hv : (k a i).c v = 0
    · rw [hv, zero_smul, zero_smul]
    · rw [Pi.add_apply, Pi.add_apply, direct, ite_eq_left ((k a i).here v hv).2]
  · rw [transpose, sum_eq_single a.edge]
    · rw [(k a i).key ⟨keep,hi⟩ _ keep, ite_eq_left rfl, one_smul]
    · intro e _ ne
      by_cases he : dims.Keep e
      · rw [(k a i).key ⟨keep,hi⟩ _ he, ite_eq_right ne, zero_smul]
      · rw [(hz _).2 he, Pi.zero_apply, smul_zero]
    · simp

/-! ## The unitriangular system -/

private lemma band (y : Slate m K) (z : Tally m K)
    (hz : z = scan k (y + carry z)) (a : Ask m) (i) (G : AddSubgroup K)
    (h : ∀ r, Above a.node r.node → y r i ∈ G) :
    z a i ∈ G := by
  induction a using (InvImage.wf (fun a : Ask m => a.node.date) wellFounded_gt).induction with
  | h a ih =>
    rw [hz]
    refine scan_band k _ a i G fun v => ?_
    exact G.add_mem (h _ (.self _)) (carry_band z _ i G fun b hb =>
      ih b hb.2 fun r hr => h r (hb.trans hr).above)

/-- Unitriangular operator. -/
private def unit : Tally m K →ₗ[K] Tally m K :=
  .id - (scan k).comp carry

private lemma unit_eq (z) (y : Slate m K) :
    unit k z = scan k y ↔ z = scan k (y + carry z) := by
  rw [map_add, ← sub_eq_iff_eq_add]; rfl

private lemma unit_injective : Function.Injective (unit k) := by
  refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
  have h := (unit_eq k z 0).mp (by rw [hz, map_zero])
  funext a i
  exact band k _ z h a i ⊥ fun _ _ => rfl

private def tri : Tally m K ≃ₗ[K] Tally m K :=
  .ofInjectiveEndo (unit k) (unit_injective k)

private def solve : Slate m K →ₗ[K] Tally m K :=
  (tri k).symm.toLinearMap.comp (scan k)

private lemma solve_iff (y : Slate m K) (z) :
    solve k y = z ↔ z = scan k (y + carry z) := by
  rw [← unit_eq]
  change (tri k).symm _ = z ↔ (tri k) z = _
  rw [LinearEquiv.symm_apply_eq, eq_comm]

private lemma solves (y : Slate m K) :
    solve k y = scan k (y + carry (solve k y)) :=
  (solve_iff ..).mp rfl

private lemma solve_split : Splits (solve k) :=
  fun {z} hz => (solve_iff ..).mpr (scan_direct k z hz).symm

private lemma solve_good : GoodTap (solve k) where
  reduced y := by rw [solves]; exact scan_reduced k _
  split hz := solve_split k hz
  cap y := congrArg (tri k).symm (scan_cap k y)
  image := Splits.image (solve_split k)
  band y a i G h := band k _ _ (solves k y) a i G (fun r hr => h r hr.1 hr.2)

end

/-- If there are no later entries, there are no later payments. -/
lemma tap_top {t : Slate m K →ₗ[K] Tally m K} (ht : GoodTap t) {y : Slate m K} {n}
    (h : ∀ r, Later n r.node → y r = 0) :
    ∀ a, Later n a.node → t y a = 0 := by
  intro a ha
  funext i
  exact ht.band y a i ⊥ (fun r h₁ h₂ => by rw [h r (ha.trans ⟨h₁,h₂⟩)]; rfl)

lemma tap_ok [Lace] : MarkedTap (tap (m := m)) := by
  apply tap_spec
  choose k hk using marked (m := m)
  refine ⟨solve k, solve_good k, ?_⟩
  intro y a ha later i live
  have top := tap_top (solve_good k) (n := a.node) (fun r h => later r h.1 h.2)
  rw [solves, scan_eq, sum_eq_single (dims.hit a.edge (markPart a i))]
  · rw [hk a i ha live, ite_eq_left rfl, one_smul, Pi.add_apply, carry_zero _ _ top, add_zero]
    rfl
  · intro v _ ne
    rw [hk a i ha live, ite_eq_right ne, zero_smul]
  · simp

lemma tap_good [Lace] : GoodTap (tap (m := m)) := tap_ok.toGoodTap

/-! ## Alternate projections -/

/-- Ignoring a small set of parts and all optical hems.
This can be used to regress through a payment. -/
structure Quiet (s : Finset Part) (t : Slate m K →ₗ[K] Tally m K) : Prop
    extends GoodTap t where
  silent (y : Slate m K) : y.In {r | r.part ∈ s ∨ dims.hem r.leg} → t y = 0
  localize {n : Node m} {y : Slate m K} :
    (∀ r : Ray m, (∃ b, n.prev? = some (r,b)) → r.part ∈ s) →
    y.In n.wing → (t y).At n

private lemma carry_in {z : Tally m K} {n : Node m} (hz : z.At n) :
    (carry z).In {r | ∃ b, n.prev? = some (r,b)} := by
  refine in_iff.mpr fun r hr => ?_
  change (∑ a : Ask m, a.carry (z a)) r = _
  rw [Finset.sum_apply]
  refine sum_eq_zero fun a _ => ?_
  by_cases h : z a = 0
  · rw [h, map_zero]; rfl
  · rw [← hz a h] at hr
    rw [carry_at, ite_eq_right (fun e => hr (prev_copy e))]

lemma quiet [Lace] (s : Finset Part) (hs : #s ≤ 100) :
    ∃ t : Slate m K →ₗ[K] Tally m K, Quiet s t := by
  choose k hk using silent (m := m) s hs
  have off (y : Slate m K) (hy : y.In {r | r.part ∈ s ∨ dims.hem r.leg}) :
      scan k y = 0 := by
    funext a i
    refine scan_off k y a i fun v hv => ?_
    rw [in_iff.mp hy (a.node.ray v) (not_or.mpr (hk a i v hv))]
    rfl
  refine ⟨solve k, solve_good k, ?_, ?_⟩
  · intro y hy
    rw [solve_iff, map_zero, add_zero, off y hy]
  intro n y block hy
  have here : (scan k y).At n := by
    intro a ha; by_contra ne; apply ha
    funext i
    refine scan_off k y a i fun v hv => ?_
    have far : a.node.ray v ∉ n.wing :=
      fun h => (hk a i v hv).1 (block _ (h.resolve_left ne))
    rw [in_iff.mp hy _ far]
    rfl
  suffices solve k y = scan k y by rw [this]; exact here
  rw [solve_iff, map_add, off (carry _), add_zero]
  exact fun r hr => .inl (block r (carry_in here r hr))

/-! ## Consequences of the band property -/

lemma pay_tap {y : Slate m K} (h : rect y = 0) : pay (tap y) = y :=
  (sub_eq_zero.mp h).symm

omit [Zoom] in
lemma Above.trans {n n' n'' : Node m} (h : Above n n') (g : Above n' n'') : Above n n'' := by
  rcases h.2 with rfl | lt
  · exact g
  · exact (Later.trans ⟨h.1,lt⟩ g).above

section

variable {t : Slate m K →ₗ[K] Tally m K} (ht : GoodTap t)

/-- Rectifier based on any projection. -/
@[expose] def regress (t : Slate m K →ₗ[K] Tally m K) : Slate m K →ₗ[K] Slate m K where
  toFun y := y - pay (t y)
  map_add' := by intros; simp only [map_add]; abel
  map_smul' := by intros; rw [map_smul, pay_smul, RingHom.id_apply, smul_sub]

lemma regress_eq (y : Slate m K) : regress t y = y - pay (t y) := rfl

lemma regress_tap (y : Slate m K) : regress tap y = rect y := rfl

lemma regress_self {y : Slate m K} (hy : t y = 0) : regress t y = y := by
  rw [regress_eq, hy, map_zero, sub_zero]

include ht

lemma regress_band (y : Slate m K) (r : Ray m) (i) (G : AddSubgroup K)
    (h : ∀ s, Above r.node s.node → y s i ∈ G) : regress t y r i ∈ G :=
  G.sub_mem (h r (.self _)) (pay_band (t y) r i G fun a ha =>
    ht.band y a i G fun s h₁ h₂ => h s (ha.trans ⟨h₁,h₂⟩))

lemma regress_fund {F : Fund m} {y} (h : F.Backs y) : F.Backs (regress t y) :=
  fun r i => regress_band ht y r i (F i) fun s _ => h s i

lemma regress_pay (z : Tally m K) : regress t (pay z) = 0 := by
  rw [regress_eq, ht.image, sub_self]

lemma regress_rect (y : Slate m K) : regress t (rect y) = regress t y := by
  rw [rect_eq, map_sub, regress_pay ht, sub_zero]

lemma regress_congr {y z : Slate m K} (h : rect y = rect z) :
    regress t y = regress t z := by rw [← regress_rect ht, h, regress_rect ht]

lemma tap_agree [Lace] {y : Slate m K} (h : rect y = 0) : t y = tap y := by
  calc
    t y = t (pay (tap y)) := by rw [pay_tap h]
    _ = _ := ht.split (tap_good.reduced y)

end

lemma owned_iff {y : Slate m K} {j} :
    y.Owned j ↔ ∀ r, r.node.job ≠ j → y r = 0 := in_iff

lemma tally_owned_iff {z : Tally m K} {j} :
    z.Owned j ↔ ∀ a, a.node.job ≠ j → z a = 0 := by
  simp [Tally.Owned, not_imp_comm]

lemma at_iff {z : Tally m K} {n} :
    z.At n ↔ ∀ a, a.node ≠ n → z a = 0 := by
  simp [Tally.At, not_imp_comm]

lemma copy_off {y : Slate m K} (j : Job m)
    (h : ∀ a, a.node = .root j → a.node.kind = .cut → tap y a = 0) :
    j.copy y = 0 := by
  cases j with
  | cut u =>
    have hc : Slate.cut u y = 0 := by
      change ∑ e, tap y ((Node.root (.cut u)).ask e) = 0
      exact sum_eq_zero fun _ _ => h _ rfl rfl
    simp [Job.copy, hc]
  | _ => rfl

section
variable [Lace]

lemma rect_pay (z : Tally m K) : rect (pay z) = 0 := regress_pay tap_good z

lemma rect_invoice (a : Ask m) (x : Chit m K) : rect (a.invoice x) = 0 := by
  rw [← pay_single, rect_pay]

lemma rect_rect (y : Slate m K) : rect (rect y) = rect y := regress_rect tap_good y

lemma owned_tap {y : Slate m K} {j} (h : y.Owned j) : (tap y).Owned j := by
  refine tally_owned_iff.mpr fun a ne => ?_
  funext i
  exact tap_good.band y a i ⊥ (fun r he _ => by
    rw [owned_iff.mp h r (he ▸ ne)]
    rfl)

lemma owned_rect {y : Slate m K} {j} (h : y.Owned j) : (rect y).Owned j := by
  refine owned_iff.mpr fun r ne => ?_
  funext i
  exact regress_band tap_good y r i ⊥ (fun s hs => by
    rw [owned_iff.mp h s (hs.1 ▸ ne)]
    rfl)

lemma copy_owned {y : Slate m K} {j} (h : y.Owned j) : Slate.copy y = j.copy y := by
  rw [Slate.copy, LinearMap.sum_apply, sum_eq_single j]
  · exact fun j' _ ne => copy_off j' fun a eq _ =>
      tally_owned_iff.mp (owned_tap h) a (by rw [eq]; exact ne)
  · simp

lemma funded_tap {F : Fund m} {y} (h : F.Backs y) : ∀ a, F.Has (tap y a) :=
  fun a i => tap_good.band y a i _ fun r _ _ => h r i

lemma rect_root {y : Slate m K} (a : Ask m) (kind : Simple a.node.kind)
    (later : ∀ r : Ray m, r.node.job = a.node.job → a.node.date < r.node.date → y r = 0)
    (p : Part) :
    rect y (a.hit p) = y (a.hit p) - (a.hit p).cap (tap y a) := by
  rw [rect_eq, Pi.sub_apply]
  congr 1
  funext i
  rw [Ray.cap_at, Ask.hit, pay_top (tap_top tap_good (fun r h => later r h.1 h.2))]
  simp [Dim.load, kind.incidence, Node.ask]

lemma basic : Wiring.Basic m where
  tap_ok := tap_ok
  rect_pay := rect_pay
  rect_invoice := rect_invoice
  tap_rect y := by rw [rect_eq, map_sub, tap_good.split (tap_good.reduced y), sub_self]
  rect_rect := rect_rect
  pay_tap := pay_tap
  tap_invoice := Splits.at_node tap_good.split
  cash_invoice := Splits.cash tap_good.split
  cut_invoice := Splits.cut tap_good.split
  visible_rect hy := hy.sub (visible_pay _)
  owned_tap := owned_tap
  owned_rect := owned_rect
  copy_owned := copy_owned
  funded_tap := funded_tap
  funded_rect := regress_fund tap_good
  funded_cut {F y} h u i := by
    change (∑ e, tap y ((Node.root (.cut u)).ask e)) i ∈ F i
    rw [Finset.sum_apply]
    exact (F i).sum_mem fun _ _ => funded_tap h _ i
  rect_root := rect_root

end

/-! ## Recognition -/

lemma single {e : Code m K} (h : e.Single) : e.AtRay e.point e.phrase := by
  rw [Code.phrase, ite_eq_left h]
  exact Classical.epsilon_spec (Classical.epsilon_spec h)

lemma pole {e : Code m K} (h : e.Pole) : e.AtHalf e.flag e.color := by
  rw [Code.color, ite_eq_left h]
  exact Classical.epsilon_spec (Classical.epsilon_spec h)

lemma put_self {r : Ray m} {x : Chit m K} (h : r.Visible x) : r.put x r = x := by
  simp [Ray.put_apply, h.eq]

lemma put_here {r s : Ray m} {x : Chit m K} (h : r.put x s ≠ 0) : s = r :=
  Classical.byContradiction fun ne => h (by rw [Ray.put_apply, ite_eq_right ne])

lemma single_value {e : Code m K} (h : e.Single) : e.point.put e.phrase e.point ≠ 0 := by
  rw [put_self (single h).1]
  exact (single h).2.1

lemma pole_many {e : Code m K} (h : e.Pole) :
    2 < #{p | e.flag.half e.color (e.flag.hit p) ≠ 0} := by
  refine lt_of_lt_of_le ?_ (thick (pole h).2.1 (pole h).2.2.1 dims.half _
    (fun p hp => by rw [half_hit, ite_eq_left hp]))
  rw [Dim.card_half]
  have := order_big
  omega

namespace Quiet

variable {s : Finset Part} {t : Slate m K →ₗ[K] Tally m K} (ht : Quiet s t)
include ht

lemma put {r : Ray m} (hr : r.part ∈ s) (x : Chit m K) : regress t (r.put x) = r.put x := by
  apply regress_self
  refine ht.silent _ fun r' nz => ?_
  rw [put_here nz]; exact .inl hr

lemma half {a : Ask m} (ha : a.node.kind = .star) (x : Chit m K) :
    regress t (a.half x) = a.half x := by
  apply regress_self
  refine ht.silent _ fun r nz => .inr ?_
  rw [half_at] at nz
  split at nz
  · rename_i h
    have e : r.node = a.node := congrArg Ray.node h.2.symm
    exact ⟨by rw [e]; exact ha, h.1⟩
  · exact (nz rfl).elim

lemma point {e : Code m K} (h : e.Single) (hp : e.point.part ∈ s) :
    regress t e.1 = e.point.put e.phrase := by
  rw [(single h).2.2, regress_rect ht.toGoodTap, ht.put hp]

lemma flag {e : Code m K} (h : e.Pole) : regress t e.1 = e.flag.half e.color := by
  rw [(pole h).2.2.2, regress_rect ht.toGoodTap, ht.half (pole h).1]

lemma cross {y : Slate m K} {r r'} (hy : y.In {r,r'}) (hr : r.part ∈ s) (hr' : r'.part ∈ s) :
    regress t y = y := by
  apply regress_self
  refine ht.silent _ fun p nz => .inl ?_
  rcases hy p nz with e|e
  · rwa [e]
  · rwa [show p = r' from e]

end Quiet

lemma job_eq {e : Code m K} {j} (h : e.1.Owned j) (nz : e.1 ≠ 0) : e.job = j := by
  have h' : e.1.Owned e.job := Classical.epsilon_spec ⟨j,h⟩
  obtain ⟨r,hr⟩ := Function.ne_iff.mp nz
  exact (h' r hr).symm.trans (h r hr)

variable [Lace]

lemma single_ne {e : Code m K} (h : e.Single) : e.1 ≠ 0 := by
  obtain ⟨t,ht⟩ := quiet (m := m) {e.point.part} (by simp)
  intro hz
  apply single_value h
  rw [← ht.point h (by simp), hz, map_zero]; rfl

lemma pole_ne {e : Code m K} (h : e.Pole) : e.1 ≠ 0 := by
  obtain ⟨t,ht⟩ := quiet (m := m) ∅ (by simp)
  intro hz
  have zero : e.flag.half e.color = 0 := by rw [← ht.flag h, hz, map_zero]
  simpa [zero] using pole_many h

lemma unique_ray {e : Code m K} {r x} (hr : e.AtRay r x) :
    e.point = r ∧ e.phrase = x := by
  have h : e.Single := ⟨_,_,hr⟩
  obtain ⟨t,ht⟩ := quiet (m := m) {e.point.part, r.part}
    ((card_le_two).trans (by decide))
  have eq : e.point.put e.phrase = r.put x := by
    rw [← ht.point h (by simp), hr.2.2, regress_rect ht.toGoodTap, ht.put (by simp)]
  obtain rfl := put_here (show r.put x e.point ≠ 0 by rw [← eq]; exact single_value h)
  exact ⟨rfl, by rw [← put_self (single h).1, eq, put_self hr.1]⟩

lemma unique_half {e : Code m K} {a x} (ha : e.AtHalf a x) :
    e.flag = a ∧ e.color = x := by
  have h : e.Pole := ⟨_,_,ha⟩
  obtain ⟨t,ht⟩ := quiet (m := m) ∅ (by simp)
  have eq : e.flag.half e.color = a.half x := by
    rw [← ht.flag h, ha.2.2.2, regress_rect ht.toGoodTap, ht.half ha.1]
  obtain rfl : e.flag = a := by
    obtain ⟨p,hp⟩ := card_pos.mp (lt_trans (by decide : 0 < 2) (pole_many h))
    obtain ⟨n,v⟩ := a
    rw [eq] at hp
    obtain rfl : e.flag.node = n := half_in _ _ _ (mem_filter.mp hp).2
    obtain rfl := star_unique (pole h).1 e.flag.edge v
    rfl
  exact ⟨rfl, cap_eq (pole h).2.1 ha.2.1 _ order_half fun p hp => by
    simpa [half_hit, hp] using congrFun eq (e.flag.hit p)⟩

lemma funded_phrase {e : Code m K} {F : Fund m} (he : F.Backs e.1) : F.Has e.phrase := by
  by_cases h : e.Single
  · obtain ⟨t,ht⟩ := quiet (m := m) {e.point.part} (by simp)
    rw [← put_self (single h).1, ← ht.point h (by simp)]
    exact regress_fund ht.toGoodTap he e.point
  · rw [Code.phrase, ite_eq_right h]
    exact F.zero

lemma funded_color {e : Code m K} {F : Fund m} (he : F.Backs e.1) : F.Has e.color := by
  by_cases h : e.Pole
  · obtain ⟨t,ht⟩ := quiet (m := m) ∅ (by simp)
    refine cap_fund (pole h).2.1 _ order_half fun p hp => ?_
    simpa [ht.flag h, half_hit, hp] using regress_fund ht.toGoodTap he (e.flag.hit p)
  · rw [Code.color, ite_eq_right h]
    exact F.zero

lemma cross_zero {y : Slate m K} {r s} (hy : y.In {r,s}) (h : rect y = 0) :
    y = 0 := by
  obtain ⟨t,ht⟩ := quiet (m := m) {r.part,s.part} (card_le_two.trans (by decide))
  rw [← ht.cross hy (by simp) (by simp), ← regress_rect ht.toGoodTap, h, map_zero]

lemma cross_single {y : Slate m K} {r s} (hy : y.In {r,s})
    {e : Code m K} (he : e.1 = rect y) (h : e.Single) :
    e.point ∈ ({r,s} : Set (Ray m)) ∧ y = e.point.put e.phrase := by
  obtain ⟨t,ht⟩ := quiet (m := m) {r.part,s.part,e.point.part}
    (card_le_three.trans (by decide))
  have eq := ht.point h (by simp)
  rw [he, regress_rect ht.toGoodTap, ht.cross hy (by simp) (by simp)] at eq
  exact ⟨hy _ (by rw [eq]; exact single_value h), eq⟩

lemma cross_not_pole {y : Slate m K} {r s} (hy : y.In {r,s})
    {e : Code m K} (he : e.1 = rect y) : ¬ e.Pole := by
  intro h
  obtain ⟨t,ht⟩ := quiet (m := m) {r.part,s.part} (card_le_two.trans (by decide))
  have eq := ht.flag h
  rw [he, regress_rect ht.toGoodTap, ht.cross hy (by simp) (by simp)] at eq
  apply (pole_many h).not_ge
  rw [← eq]
  refine (card_le_card (t := {r.part,s.part}) ?_).trans card_le_two
  intro p hp
  rw [← hit_part e.flag p]
  have hr := hy _ (mem_filter.mp hp).2
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with hr|hr <;> rw [hr] <;> simp

lemma exclusive {e : Code m K} (h : e.Single) : ¬ e.Pole :=
  cross_not_pole (r := e.point) (s := e.point)
    (fun _ nz => .inl (put_here nz)) (single h).2.2

/-! ### Behavior under transformations -/

/-- Template for shifts and negation. -/
structure Move (e e' : Code m K)
    (r : Ray m → Chit m K → Chit m K)
    (a : Ask m → Chit m K → Chit m K) : Prop where
  owner {j} : e.1.Owned j → e'.1.Owned j
  ray {s x} : e.AtRay s x → e'.AtRay s (r s x)
  half {b x} : e.AtHalf b x → e'.AtHalf b (a b x)
  zeror (s) : r s 0 = 0
  zeroa (b) : a b 0 = 0

structure Moves (e e' : Code m K)
    (r : Ray m → Chit m K → Chit m K)
    (a : Ask m → Chit m K → Chit m K) : Prop where
  job : e'.job = e.job
  single : e'.Single ↔ e.Single
  pole : e'.Pole ↔ e.Pole
  point : e'.point = e.point
  flag : e'.flag = e.flag
  phrase : e'.phrase = r e.point e.phrase
  color : e'.color = a e.flag e.color

lemma moves {e e' : Code m K} {r a r' a'} (h : Move e e' r a) (g : Move e' e r' a') :
    Moves e e' r a := by
  have ray s : (∃ x, e'.AtRay s x) ↔ ∃ x, e.AtRay s x :=
    ⟨fun ⟨_,hx⟩ => ⟨_,g.ray hx⟩, fun ⟨_,hx⟩ => ⟨_,h.ray hx⟩⟩
  have half b : (∃ x, e'.AtHalf b x) ↔ ∃ x, e.AtHalf b x :=
    ⟨fun ⟨_,hx⟩ => ⟨_,g.half hx⟩, fun ⟨_,hx⟩ => ⟨_,h.half hx⟩⟩
  have s : e'.Single ↔ e.Single := exists_congr ray
  have p : e'.Pole ↔ e.Pole := exists_congr half
  refine ⟨?_, s, p, ?_, ?_, ?_, ?_⟩
  · unfold Code.job
    exact congrArg Classical.epsilon (funext fun _ => propext ⟨g.owner,h.owner⟩)
  · simp only [Code.point, ray]
  · simp only [Code.flag, half]
  · by_cases hs : e.Single
    · exact (unique_ray (h.ray (single hs))).2
    · simp [Code.phrase, s, hs, h.zeror]
  · by_cases hp : e.Pole
    · exact (unique_half (h.half (pole hp))).2
    · simp [Code.color, p, hp, h.zeroa]

omit [Lace] in
private lemma move_neg (e : Code m K) : Move e (-e) (fun _ => Neg.neg) (fun _ => Neg.neg) where
  owner h r nz := h r (by simpa using nz)
  ray h := by
    refine ⟨fun i hi => by rw [Pi.neg_apply, h.1 i hi, neg_zero],
      neg_ne_zero.mpr h.2.1, ?_⟩
    rw [map_neg, map_neg, ← h.2.2]; rfl
  half h := by
    refine ⟨h.1, fun i hi => by rw [Pi.neg_apply, h.2.1 i hi, neg_zero],
      neg_ne_zero.mpr h.2.2.1, ?_⟩
    rw [map_neg, map_neg, ← h.2.2.2]; rfl
  zeror _ := neg_zero
  zeroa _ := neg_zero

private lemma moves_neg (e : Code m K) :
    Moves e (-e) (fun _ => Neg.neg) (fun _ => Neg.neg) := by
  have g := move_neg (-e)
  rw [neg_neg] at g
  exact moves (move_neg e) g

lemma recognition : Wiring.Recognition m where
  single := single
  pole := pole
  unique_ray := unique_ray
  unique_half := unique_half
  exclusive := exclusive
  single_ne := single_ne
  pole_ne := pole_ne
  job_eq := job_eq
  single_job h := by
    apply job_eq _ (single_ne h)
    rw [(single h).2.2]
    exact owned_rect (fun r nz => by rw [put_here nz])
  pole_job h := by
    apply job_eq _ (pole_ne h)
    rw [(pole h).2.2.2]
    exact owned_rect (fun _ nz => congrArg Node.job (half_in _ _ _ nz))
  funded_phrase := funded_phrase
  funded_color := funded_color
  job_neg e := (moves_neg e).job
  single_neg e := (moves_neg e).single
  pole_neg e := (moves_neg e).pole
  point_neg e := (moves_neg e).point
  flag_neg e := (moves_neg e).flag
  phrase_neg e := (moves_neg e).phrase
  color_neg e := (moves_neg e).color

/-! ## Locality -/

omit [Lace] in
lemma in_sub {y z : Slate m K} {s} (hy : y.In s) (hz : z.In s) : (y-z).In s := by
  refine in_iff.mpr fun r hr => ?_
  rw [Pi.sub_apply, in_iff.mp hy r hr, in_iff.mp hz r hr, sub_self]

private def rear (n : Node m) : Part := n.prev?.elim 0 (fun p => p.1.part)

omit [Zoom] [Lace] in
private lemma rear_eq (n : Node m) (r) (h : ∃ b, n.prev? = some (r,b)) :
    r.part = rear n := by rw [rear, h.choose_spec]; rfl

lemma wing_zero {y : Slate m K} {n : Node m} (hy : y.In n.wing) (h0 : rect y = 0) :
    (tap y).At n := by
  obtain ⟨t,ht⟩ := quiet (m := m) {rear n} (by simp)
  rw [← tap_agree ht.toGoodTap h0]
  exact ht.localize (by simpa using rear_eq n) hy

omit [Lace] in
private lemma Quiet.regress_wing {s} {t : Slate m K →ₗ[K] Tally m K} (ht : Quiet s t)
    {n : Node m} (prev : rear n ∈ s) {y : Slate m K} (hy : y.In n.wing) :
    (regress t (rect y)).In n.wing := by
  rw [regress_rect ht.toGoodTap, regress_eq]
  exact in_sub hy (pay_in (ht.localize (fun r h => rear_eq n r h ▸ prev) hy))

lemma wing_single {y : Slate m K} {n : Node m} (hy : y.In n.wing)
    {e : Code m K} (he : e.1 = rect y) (h : e.Single) : e.point ∈ n.wing := by
  obtain ⟨t,ht⟩ := quiet (m := m) {rear n,e.point.part} (card_le_two.trans (by decide))
  have hw := ht.regress_wing (by simp) hy
  rw [← he, ht.point h (by simp)] at hw
  exact hw _ (single_value h)

lemma wing_pole {y : Slate m K} {n : Node m} (hy : y.In n.wing)
    {e : Code m K} (he : e.1 = rect y) (h : e.Pole) : e.flag.node = n := by
  obtain ⟨t,ht⟩ := quiet (m := m) {rear n} (by simp)
  have hw := ht.regress_wing (by simp) hy
  rw [← he, ht.flag h] at hw
  exact many_wing hw (one_lt_two.trans (pole_many h))

private lemma wing_copy {y z : Slate m K} {n : Node m} (hy : y.In n.wing) (hz : z.In n.wing)
    (eq : rect y = rect z) (hn : n.kind ≠ .cut) : Slate.copy y = Slate.copy z := by
  have h := wing_zero (in_sub hy hz) (by rw [map_sub, eq, sub_self])
  rw [← sub_eq_zero, ← map_sub, Slate.copy, LinearMap.sum_apply]
  exact sum_eq_zero fun j _ =>
    copy_off j (fun a _ ha => at_iff.mp h a (fun e => hn (e ▸ ha)))

omit [Lace] in
lemma at_top {z : Tally m K} {n} (h : z.At n) : ∀ a, Later n a.node → z a = 0 :=
  fun a ha => at_iff.mp h a (fun e => ha.2.ne (congrArg _ e.symm))

/-- Subtract row combinations from the visible legs in a node. -/
private lemma subtract {y : Slate m K} {n : Node m} (hy : y.In n.wing) (hv : y.Visible)
    (z : Index m → Edge n.kind → K) :
    ∃ y' : Slate m K, y'.In n.wing ∧ y'.Visible ∧ rect y' = rect y ∧
      ∀ v i, (n.ray v).Sees i → y' (n.ray v) i = y (n.ray v) i - dims.load (z i) v := by
  let p : Tally m K := Function.extend n.ask (fun e i => z i e) 0
  have hp : p.At n := by
    refine at_iff.mpr fun a ne => ?_
    exact Function.extend_apply' _ _ _ (by rintro ⟨_,rfl⟩; exact ne rfl)
  refine ⟨_, in_sub hy (pay_in hp), hv.sub (visible_pay p),
    by rw [map_sub, rect_pay, sub_zero], fun v i hi => ?_⟩
  rw [Pi.sub_apply, Pi.sub_apply, pay_top (at_top hp), ite_eq_left hi]
  simp only [p, (ask_inj n).extend_apply]

private lemma thin_wing {y : Slate m K} {n : Node m} {F : Fund m}
    (hy : y.In n.wing) (hv : y.Visible) (hf : F.Backs y) (v : Leg n.kind)
    (row : ∀ j, ∃ z : Edge n.kind → K,
      ∀ i ∈ ({v}ᶜ : Set (Leg n.kind)), (n.ray i).Sees j → y (n.ray i) j = dims.load z i) :
    ∃ y' : Slate m K, y'.In (n.tip v) ∧ y'.Visible ∧ F.Backs y' ∧ rect y' = rect y := by
  choose z hz using row
  obtain ⟨y', wing, vis, eq, h⟩ := subtract hy hv z
  have tip : y'.In (n.tip v) := by
    rintro ⟨n',w⟩ nz
    rcases wing _ nz with he|prev
    · obtain rfl : n' = n := he
      suffices w = v by subst w; exact .inl rfl
      by_contra ne
      apply nz; funext i
      by_cases seen : (n'.ray w).Sees i
      · rw [h w i seen, hz i w ne seen, sub_self]; rfl
      · exact vis _ i seen
    · exact .inr prev
  refine ⟨y', tip, vis, ?_, eq⟩
  obtain ⟨t,ht⟩ := quiet (m := m) {(n.ray v).part, rear n} (card_le_two.trans (by decide))
  have off : t y' = 0 := by
    refine ht.silent _ fun r nz => .inl ?_
    rcases tip _ nz with rfl|prev
    · simp
    · simp [rear_eq n r prev]
  rw [← regress_self off, regress_congr ht.toGoodTap eq]
  exact regress_fund ht.toGoodTap hf

private lemma hem_wing {y : Slate m K} {n : Node m} (hy : y.In n.wing) (hv : y.Visible)
    {e : Code m K} (he : e.1 = rect y) (hn : n.kind = .star)
    (hem : ∀ j, ∃ (z : Edge n.kind → K) (c : K),
      ∀ i, (n.ray i).Sees j →
        y (n.ray i) j = dims.load z i + if n.kind = .star ∧ dims.part i ∈ dims.half then c else 0) :
    e.Pole ∨ e.1 = 0 := by
  choose z c hz using hem
  obtain ⟨y', wing, vis, eq, h⟩ := subtract hy hv z
  let a := n.ask (Classical.arbitrary _)
  let x := n.dateCap c
  have dx : a.node.Dated x := n.dated c
  have half : y' = a.half x := by
    funext r
    by_cases hr : r.node = n
    swap
    · have far : r ∉ n.wing := by
        rintro (he | ⟨b,hb⟩)
        · exact hr he
        rw [Simple.prev (.inr hn)] at hb
        cases hb
      rw [in_iff.mp wing _ far, in_iff.mp (half_in _ _) _ hr]
    obtain ⟨n',v⟩ := r
    change n' = n at hr
    subst n'
    funext i
    by_cases seen : (n.ray v).Sees i
    · rw [h v i seen, hz i v seen, add_sub_cancel_left, half_at,
        star_incident a hn _ rfl]
      simp only [and_true, and_iff_right hn]
      change (if dims.part v ∈ dims.half then c i else 0) =
        (if dims.part v ∈ dims.half then (n.ray v).cap x else 0) i
      split
      · rw [Ray.cap_at, ite_eq_left seen]; exact (ite_eq_left seen.1).symm
      · rfl
    · rw [vis _ _ seen, visible_half _ _ _ _ seen]
  rw [← eq, half] at he
  by_cases hx : x = 0
  · right; rw [he, hx, map_zero, map_zero]
  · exact .inl ⟨a,x,hn,dx,hx,he⟩

lemma locality : Wiring.Locality m where
  wing_zero := wing_zero
  wing_single := wing_single
  wing_pole := wing_pole
  cross_zero := cross_zero
  cross_single := cross_single
  cross_not_pole := cross_not_pole
  wing_copy := wing_copy
  thin_wing := thin_wing
  hem_wing := hem_wing

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Tapping
