module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.Code.Gear

/-!
# Tanner blueprint

Here we assemble the wiring (given amplitudes). The lock, placement,
and replication fields have all been prepared on the gear.
We make the final choices of targets on the normalized equations;
these include the contributions induced by clipping cuts.

Then we prove clearance. These results give the hardware guarantees
conditional on prices. The final section on amplitudes achieves
these prices, thus yielding valid wiring (`Gear.ready`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.Code

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped DPrice
section
open Det ZoomCalc

/-! ### Additive conditions -/

theorem dot_closed {A B : Type} [AddCommGroup B] (w : Word A) (f : A → B)
    (P : B → Prop) (zero : P 0) (sub : ∀ a b, P a → P b → P (a - b))
    (h : ∀ i ∈ w.support, P (f i)) :
    P (-w.dot f) := by
  have neg x (hx : P x) : P (-x) := (zero_sub x) ▸ sub _ _ zero hx
  let g : AddSubgroup B := {
    carrier := {x | P x}
    zero_mem' := zero
    neg_mem' := fun {x} => neg x
    add_mem' := fun {x y} hx hy => (sub_neg_eq_add x y) ▸ sub _ _ hx (neg y hy)
  }
  change _ ∈ g
  rw [Word.dot_def]
  exact g.neg_mem (g.sum_mem (fun i hi => g.zsmul_mem (h i hi) _))

variable [Zoom] [Request] [Design] [Forecast]
variable {s : Stage} {h : Header s} {t : Ticket h}

def Haze (s : Stage) (p : K) (x : Coord) : Prop :=
  Shadows ((x.site p).b / s.n) 0 ∧ Shadows (x.q / s.n) 0

def Speck (s : Stage) (x : Coord) : Prop :=
  x.q = 0 ∧ Price (s.fy 0.2) x.b

variable {p p' : K} {x y : Coord}

theorem Haze.zero : Haze s p 0 := by
  change Shadows ((0 - p*0) / s.n) 0 ∧ Shadows (0 / s.n) 0
  rw [mul_zero, sub_zero, zero_div]
  exact ⟨.zero,.zero⟩

theorem Haze.sub (hx : Haze s p x) (hy : Haze s p y) : Haze s p (x-y) := by
  have e : ((x-y).site p).b = (x.site p).b - (y.site p).b := by
    change x.b - y.b - p * (x.q-y.q) = x.b - p*x.q - (y.b-p*y.q)
    rw [mul_sub, sub_sub_sub_comm]
  have eb := hx.1.sub hy.1
  have eq := hx.2.sub hy.2
  rw [sub_zero, ← sub_div] at eb eq
  rw [Haze, e]; exact ⟨eb,eq⟩

theorem Haze.move (hx : Haze s p x) (e : Shadows (p - p') 0) : Haze s p' x := by
  refine ⟨?_,hx.2⟩
  have he := hx.1.add (e.mul hx.2)
  rw [mul_zero, add_zero, ← mul_div_assoc, ← add_div] at he
  have eb : (x.site p').b = (x.site p).b + (p-p') * x.q := by
    rw [sub_mul, ← add_sub_assoc]; change x.b-p'*_ = x.b-p*_+_-_; rw [sub_add_cancel]
  rwa [eb]

theorem Speck.zero : Speck s 0 := ⟨rfl,Price.zero⟩

theorem Speck.sub (hx : Speck s x) (hy : Speck s y) : Speck s (x-y) := by
  refine ⟨?_,hx.2.sub hy.2⟩
  change x.q - y.q = 0
  rw [hx.1, hy.1, sub_self]

theorem mesh_zero : s.OnMesh 0 := by
  change IntK (0 / _) ∧ IntK (0 / _)
  rw [zero_div, zero_div]
  exact ⟨.zero,.zero⟩

theorem mesh_sub {x y} (hx : s.OnMesh x) (hy : s.OnMesh y) : s.OnMesh (x-y) := by
  change IntK ((x.1-y.1)/_) ∧ IntK ((x.2-y.2)/_)
  rw [sub_div, sub_div]
  exact ⟨hx.1.sub hy.1,hx.2.sub hy.2⟩

def toSiteCharge (s : Stage) : Freq →+ Coord where
  toFun x := (s.frame.lab x).1
  map_zero' := by simp [Frame.lab]
  map_add' x y := by
    simp only [Frame.lab, Prod.fst_add, Prod.snd_add, mul_add]
    exact Prod.ext (add_add_add_comm ..) rfl

/-! ## Targets -/

namespace Gear

variable {r : Rack t} (g : Gear r)

/-- Charge targets for normalized rows. -/
def target := g.order g.m.charge 0

def lab := g.order g.m.lab 0

theorem target_lifts : Lifts g.target := by
  refine .sum_cases g.hm.charge_lifts ?_
  have hf := (g.bill_lifts false).word_dot (f := fun _ => g.m.charge)
    (feed g.hm.charge_lifts (.snd .id))
  exact hf.neg.congr fun _ _ => (g.price_free ..).symm

theorem target_rep {i j} (e : g.Pairing i j) : g.target i = g.target j :=
  g.paired_free e (fun _ _ _ => g.hm.copy)

theorem mesh (i) : s.OnMesh (g.target i) := by
  rcases i with u|k
  · exact g.hm.mesh u
  rw [target, price_free]
  exact dot_closed _ _ _ mesh_zero (fun _ _ => mesh_sub) (fun _ _ => g.hm.mesh _)

theorem target_lab (i) : (s.frame.lab (g.target i)).1 = g.lab i := by
  rcases i with u|k
  · rfl
  change toSiteCharge s (g.target _) = _
  rw [target, lab, price_free, price_free, map_neg, Word.map_dot]
  rfl

theorem haze (i) : Haze s (g.center i) (g.lab i) := by
  rcases i with u|k
  · exact g.hm.weak u
  rw [lab, price_free, center_cut]
  exact dot_closed _ _ _ .zero (fun _ _ => Haze.sub)
    (fun u hu => Haze.move (g.hm.weak u) (g.adjacent (g.bill_uses hu)))

theorem speck (i) (hi : g.priority i = true) : Speck s (g.lab i) := by
  rcases i with u|⟨c,k⟩
  · obtain ⟨_,_,rfl⟩ := g.priority_port hi
    exact g.hm.tiny ..
  obtain ⟨_,_,rfl⟩ := g.priority_row hi
  rw [lab, price_free]
  refine dot_closed _ _ _ .zero (fun _ _ => Speck.sub) (fun u hu => ?_)
  obtain ⟨_,rfl⟩ := g.row_uses (g.bill_uses hu)
  exact g.hm.tiny ..

theorem compatible_charge : g.Compatible g.m.charge 0 := by
  intro c
  rw [g.hm.cancel, smul_zero]
  exact Finset.sum_const_zero.symm

theorem meets (F) (hf : g.rig.readout F = g.target) :
    (∀ u, (r.port u).dot F = g.m.charge u) ∧
    (∀ l, (g.lock l).dot F = 0) :=
  (g.readout_iff F g.compatible_charge).mp hf

theorem compatible_lab : g.Compatible g.m.lab 0 := by
  intro c
  have e : g.m.read g.m.lab c = toSiteCharge s (g.m.read g.m.charge c) := by
    rw [Manifest.read, Manifest.read, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases g.m.line c i
    · exact (map_zero _).symm
    · exact (map_zsmul (toSiteCharge s) _ _).symm
  rw [e, g.hm.cancel, map_zero, smul_zero]
  exact Finset.sum_const_zero.symm

/-! ## Wiring -/

variable (a : r.Wave → K)

/-- The wiring for given amplitudes. -/
abbrev plan : Wiring t where
  toRack := r
  edge := g.edge
  lug := g.lug
  pairPos := fun p => g.m.pos (.inl p)
  checkPos := fun c => g.m.pos (.inr c)
  amp := a
  rig := g.rig
  target := g.target
  bucket := g.bucket
  priority := g.priority
  color := r.color
  copyBay := g.Pairing

theorem plan_pos : (g.plan a).pos = g.pos := by
  funext i; cases i <;> rfl

theorem scene : (g.plan a).Scene where
  lifts_edge := g.edge_lifts
  lifts_lug := g.lug_lifts
  lifts_pair := feed g.hm.pos_lifts (.inl .id)
  lifts_check := feed g.hm.pos_lifts (.inr .id)
  cheap := g.hm.cheap
  location i := by rw [plan_pos]; exact g.pos_here i
  neighbor := g.edge_neighbor
  venue := g.hm.venue
  lit := g.hm.lit
  row := g.hm.row
  far := g.hm.far
  apart {x y i j} hc :=
    g.apart ((g.bucket_iff (r.arm (r.pod x) i) (r.arm (r.pod y) j)).mp hc)
  fixed := r.color_none
  lug := g.lug_edge
  head {x} := g.head (x := x)

theorem console : (g.plan a).Console where
  early u := ⟨.inl u,rfl,rfl,rfl⟩
  ports := by
    rintro (u|k) ⟨⟩
    exact ⟨u,rfl,rfl,fun _ => ⟨_,rfl⟩⟩
  lamps := by
    rintro (u|⟨c,k⟩) ⟨⟩
    obtain ⟨x,i,e,e'⟩ := g.hb.tuned k
    refine ⟨(c,x), i, congrArg (r.wire c) e, fun n => ?_⟩
    obtain ⟨j,hj⟩ := e' n
    exact ⟨j, congrArg (r.wire c) hj⟩
  null_iff := g.null_iff
  project_small := g.project_small

theorem loom_lab : Loom.targetLab (g.plan a).shop s = g.lab :=
  funext g.target_lab

theorem totals (f : r.Wave → Coord)
    (hf : ∀ j, g.rig.readout f j = Loom.targetLab (g.plan a).shop s j) :
    (g.plan a).Totals f := by
  rw [loom_lab] at hf
  obtain ⟨p,l⟩ := (g.readout_iff f g.compatible_lab).mp (funext hf)
  refine ⟨l,fun x => ?_,fun x => ?_,fun x => ?_,fun u => ?_⟩
  · exact (p (r.primary x none)).trans (congrArg (toSiteCharge s) (g.hm.probe x))
  · rw [p (r.primary x none)]
    exact g.hm.tiny ..
  · rw [p (r.pod x,true)]
    exact g.hm.buddy x
  · rw [p]
    exact g.hm.weak u

theorem weave : (g.plan a).weave.Valid s := by
  rw [Wiring.weave, plan_pos]
  exact {
    pos_lifts := g.pos_lifts
    priority_lifts := g.priority_lifts
    color_lifts := r.color_lifts
    pos_bound := g.pos_bound
    bond := g.pos_bond
    demand := fun _ _ => g.demand
    close := fun _ _ => (g.bucket_iff ..).mpr
    target_b := fun i => by rw [loom_lab]; exact (g.haze i).1
    target_q := fun i => by rw [loom_lab]; exact (g.haze i).2
    point := fun _ _ => g.point
    tiny := fun i hi => by rw [loom_lab]; exact g.speck i hi
    symm := r.copy_symm g.ht
    bond_copy := r.bond_copy
    weight := r.weight_rep
    first := r.first_rep
    color := r.color_rep
    tuner := g.copy_tuner
    early := fun _ _ => g.paired_early
    target := fun _ _ => g.target_rep
    priority := g.paired_priority
    knobs := g.paired_knobs
    readout := fun h _ _ e => g.paired_readout e h
    multiplicity := r.multiplicity
    sparse := fun hi hj h => g.sparse hi hj ((g.bucket_iff ..).mp h)
  }

end Gear

/-! ## Book fields -/

namespace Rack

variable (r : Rack t)

theorem bonded (i) : r.bond (r.bond i) = i := by
  rcases i with ⟨_,_,_|_⟩ | ⟨_,_,_|_⟩ <;> rfl

theorem first_bond (i) : r.first (r.bond i) = !(r.first i) := by cases i <;> rfl

theorem bond_ne (i) : r.bond i ≠ i := by
  rcases i with ⟨_,_,_|_⟩ | ⟨_,_,_|_⟩ <;> rintro ⟨⟩

theorem weight_bond (i) : r.weight (r.bond i) = r.weight i := by cases i <;> rfl

theorem weight_lifts : Lifts r.weight :=
  .sum_cases (.const Weight.tanPort) (.const Weight.tanNode)

theorem bond_lifts : Lifts r.bond :=
  .sum_cases
    (.inl (.pair (.fst .id) (.pair (.fst (.snd .id)) ((LiftsOn.snd (.snd .id)).standard Bool.not))))
    (.inr (.pair (.fst .id) (.pair (.fst (.snd .id)) ((LiftsOn.snd (.snd .id)).standard Bool.not))))

theorem first_lifts : Lifts r.first :=
  .sum_cases ((LiftsOn.snd (.snd .id)).standard Bool.not)
    ((LiftsOn.snd (.snd .id)).standard Bool.not)

theorem pod_lifts : Lifts r.pod := .inl (.pair .id (.const _))

theorem probe_lifts (ht : t.Valid) : Lifts r.probe :=
  feed (r.port_lifts ht) (.pair r.pod_lifts (.const false))

theorem dummy_lifts (ht : t.Valid) : Lifts r.dummy :=
  feed (r.port_lifts ht) (.pair r.pod_lifts (.const true))

theorem pod_injective : Function.Injective r.pod :=
  fun _ _ e => (Prod.mk.inj (Sum.inl.inj e)).1

theorem probe_unique {p q i}
    (hp : i ∈ (r.probe p).support) (hq : i ∈ (r.probe q).support) : p = q := by
  obtain ⟨_,rfl⟩ := (r.port_mem _).mp hp
  obtain ⟨_,e⟩ := (r.port_mem _).mp hq
  exact r.pod_injective (Prod.mk.inj (r.leg_unique e.symm)).1

theorem weight_port {u i} (hi : i ∈ (r.port u).support) : r.weight i = .tanPort := by
  obtain ⟨_,rfl⟩ := (r.port_mem _).mp hi; rfl

theorem probe_len (p) :
    (r.probe p).len = s.probeLen (t.layer p.1) :=
  (r.port_simple (r.pod p,false)).len.trans (Cab.probe_len _)

/-- Length at a weight, as in the book. -/
def count (w : Word r.Wave) (c : Weight) : ℕ :=
  w.ink.countP (fun i => r.weight i.2 = c)

end Rack

namespace Gear

variable {r : Rack t} (g : Gear r)

theorem only (a : r.Wave → K) : (g.plan a).shop.Only .tanner := by
  intro i; cases i <;> rfl

theorem lock_simple (l i) : |g.lock l i| ≤ 1 := by
  suffices (g.lock l i).natAbs ≤ 1 by rw [abs_le]; omega
  rcases i with ⟨p,a⟩ | ⟨c,a⟩
  · rw [g.lock_arm l p a]
    exact r.tail_bound ..
  · rw [lock, Rack.vertex, Finsupp.add_apply, r.tail_wire _ c a, add_zero]
    exact (r.core_simple _).bound _

include g in
theorem lock_card : Price (-s.volume) (tabCard r.Lock) := by
  rw [tabCard_prod, tabCard_fin]
  dprice s.weight_pos [g.hm.check_card]

include g in
theorem wave_card : Price (-s.volume) (tabCard r.Wave) := by
  rw [tabCard_sum, tabCard_prod, tabCard_prod (A := r.Check),
    tabCard_fintype (A := Panel s), tabCard_fintype (A := h.deck.Patch)]
  dprice s.weight_pos [g.hm.check_card, g.hm.pair_card]

include g in
theorem probe_card : Price (-s.volume) (tabCard t.Ex) := by
  rw [tabCard_prod, tabCard_fintype (A := Line × Fin 3)]
  dprice s.weight_pos [g.ht.size]

include g in
theorem port_card : Price (-s.volume) (tabCard r.Port) := by
  rw [tabCard_prod, tabCard_fintype (A := Bool)]
  dprice s.weight_pos [g.hm.pair_card]

theorem switch_card : Price (-s.volume) (tabCard g.Switch) := by
  rw [tabCard_prod, tabCard_fin]
  dprice s.weight_pos [g.hm.check_card]

end Gear
end

/-!
# Clearance

Passing from one graph to the whole fabric, for the word-length
arguments of ADS fabrication.

* A lock combination is analyzed on a finite set of checks, with
  integer potentials on their vertices. Each graph independently
  supplies an expansion bound.
* For a short generated word, the internal cost on each graph is
  small. Normalize each potential by a constant, absorbing the
  adjustment in port words.
* Now the normalized lock cost and its port contribution are
  controlled. The remaining, pure-port contribution has to be
  short. So only probes can occur there (not dummies).

-/

section
open Det ZoomCalc
variable [Zoom] [Request] [Design] [Forecast]
variable {s : Stage} {h : Header s} {t : Ticket h}

namespace Rack

variable (r : Rack t)

/-! ## Costs -/

omit [Zoom] [Request] [Design] [Forecast] in
private theorem cards {I : Type} (n : ℕ) (a : I) (p : I → Prop) [DecidablePred p] :
    ((Multiset.replicate n a).filter p).card = if p a then n else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Multiset.replicate_succ, Multiset.filter_cons]
    split
    next h => rw [Multiset.card_add, ih, ite_eq_left h, Multiset.card_singleton, add_comm]
    next h => rw [zero_add, ih, ite_eq_right h]

theorem count_support (w c) :
    r.count w c = ∑ i ∈ w.support, if r.weight i = c then (w i).natAbs else 0 := by
  simp only [count, Word.ink, Multiset.countP_eq_card_filter, Multiset.filter_bind,
    Multiset.card_bind, Function.comp_def, Multiset.filter_add, cards,
    Multiset.card_add]
  refine Finset.sum_congr (show w.support = w.support from rfl) fun i _ => ?_
  split <;> omega

theorem count_le (w c) : r.count w c ≤ w.len :=
  Multiset.countP_le_card ..

theorem le_count (w : Word r.Wave) (S : Finset r.Wave) {c}
    (h : ∀ i ∈ S, r.weight i = c) :
    ∑ i ∈ S, (w i).natAbs ≤ r.count w c := by
  rw [count_support, ← Finset.sum_filter]
  exact Finset.sum_le_sum_of_ne_zero fun i hi hn => Finset.mem_filter.mpr
    ⟨Finsupp.mem_support_iff.mpr (by omega), h i hi⟩

theorem inj_count (w : Word r.Wave) {I : Type} (S : Finset I) (f : I → r.Wave)
    (hf : Function.Injective f) {c} (h : ∀ i, r.weight (f i) = c) :
    ∑ i ∈ S, (w (f i)).natAbs ≤ r.count w c := by
  classical
  simpa only [Finset.sum_image hf.injOn] using r.le_count w (S.image f) (c := c) (by
    intro j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    exact h i)

theorem count_bound {w c n}
    (h : ∀ S : Finset r.Wave, (∀ i ∈ S, r.weight i = c) → ∑ i ∈ S, (w i).natAbs ≤ n) :
    r.count w c ≤ n := by
  rw [count_support, ← Finset.sum_filter]
  exact h _ (fun _ hi => (Finset.mem_filter.mp hi).2)

theorem count_mono {w v : Word r.Wave} {c} (h : ∀ i, r.weight i = c → w i = v i) :
    r.count w c ≤ r.count v c :=
  r.count_bound fun S hS => by
    refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) (r.le_count v S hS)
    exact fun i hi => congrArg _ (h i (hS i hi))

theorem count_congr {w v : Word r.Wave} {c} (h : ∀ i, r.weight i = c → w i = v i) :
    r.count w c = r.count v c :=
  le_antisymm (r.count_mono h) (r.count_mono (fun i hi => (h i hi).symm))

theorem count_neg (w c) : r.count (-w) c = r.count w c := by
  simp only [count_support, Finsupp.support_neg, Finsupp.neg_apply, Int.natAbs_neg]

theorem count_add (w v c) : r.count (w+v) c ≤ r.count w c + r.count v c :=
  r.count_bound fun S hS => by
    refine le_trans ?_ (add_le_add (r.le_count w S hS) (r.le_count v S hS))
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun _ _ => Int.natAbs_add_le ..)

theorem count_sum {I : Type} (S : Finset I) (f : I → Word r.Wave) (c) :
    r.count (∑ i ∈ S, f i) c ≤ ∑ i ∈ S, r.count (f i) c :=
  r.count_bound fun T hT => by
    refine le_trans ?_ (Finset.sum_le_sum (fun i _ => r.le_count (f i) T hT))
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [Finsupp.finsetSum_apply]
    exact Int.natAbs_sum_le ..

theorem count_smul (a : ℤ) (w c) : r.count (a • w) c ≤ a.natAbs * r.count w c :=
  r.count_bound fun S hS => by
    simp only [Finsupp.smul_apply, zsmul_eq_mul, Int.cast_id, Int.natAbs_mul,
      ← Finset.mul_sum]
    exact Nat.mul_le_mul_left _ (r.le_count w S hS)

theorem count_all (w : Word r.Wave) {c} (h : ∀ i ∈ w.support, r.weight i = c) :
    r.count w c = w.len := by
  rw [count_support, Word.len_eq]
  exact Finset.sum_congr rfl fun i hi => ite_eq_left (h i hi)

theorem count_zero (c) : r.count 0 c = 0 :=
  Nat.eq_zero_of_le_zero ((r.count_le 0 c).trans_eq Word.len_zero)

/-! ## Pure ports -/

variable (p : Word r.Port)

theorem count_ports : p.len ≤ r.count (p.dot r.port) .tanPort := by
  rw [Word.len_eq]
  refine le_trans ?_ (r.inj_count _ p.support (r.loc true) (r.loc_injective true) (fun _ => rfl))
  simp only [loc_leg, ports_leg, Int.natAbs_mul, Int.units_natAbs, mul_one, le_refl]

theorem count_port {u} (hu : u ∈ p.support) :
    (r.cab u.1).extra u.2 ≤ r.count (p.dot r.port) .tanPort := by
  rw [Finsupp.mem_support_iff] at hu
  refine le_trans ?_ (r.inj_count _ Finset.univ (r.leg u) (r.leg_injective _) (fun _ => rfl))
  simp only [ports_leg, Int.natAbs_mul, Int.units_natAbs, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Cab.n, smul_eq_mul]
  exact le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))

theorem probe_only {u} (hu : u ∈ p.support)
    (hc : r.count (p.dot r.port) .tanPort < padding s) :
    ∃ x, r.primary x none = u := by
  have hd : ¬ (u.2 = true ∨ r.cab u.1 = none) :=
    fun h => (hc.not_ge ((Cab.dummy _ _ h).trans (r.count_port p hu)))
  rcases u with ⟨q,_|_⟩
  · rcases q with ⟨x,_|_⟩|_
    · exact ⟨x,rfl⟩
    · exact (hd (.inr rfl)).elim
    · exact (hd (.inr rfl)).elim
  · exact (hd (.inl rfl)).elim

theorem probes (hc : r.count (p.dot r.port) .tanPort < padding s) :
    ∃ y : Word t.Ex, p.dot r.port = y.dot r.probe ∧ y.len ≤ r.count (p.dot r.port) .tanPort := by
  classical
  by_cases hp : p = 0
  · subst p
    exact ⟨0, by rw [Word.zero_dot, Word.zero_dot], by rw [Word.len_zero]; exact Nat.zero_le _⟩
  obtain ⟨u,hu⟩ := Finsupp.support_nonempty_iff.mpr hp
  have : Nonempty t.Ex := ⟨(r.probe_only p hu hc).choose⟩
  choose! f hf using (fun u hu => r.probe_only p (u := u) hu hc)
  refine ⟨p.push f, ?_, (p.len_push_le f).trans (r.count_ports p)⟩
  rw [Word.push_dot]
  exact p.dot_congr (fun u hu => congrArg r.port (hf u hu).symm)

end Rack

omit [Zoom] [Request] [Design] [Forecast] in
theorem len_sum {I A : Type} (S : Finset I) (f : I → Word A) :
    Word.len (∑ i ∈ S, f i) ≤ ∑ i ∈ S, (f i).len := by
  classical
  induction S using Finset.induction with
  | empty => simp only [Finset.sum_empty, Word.len_zero, le_refl]
  | @insert i S h ih =>
    rw [Finset.sum_insert h, Finset.sum_insert h]
    exact (Word.len_add_le ..).trans (Nat.add_le_add_left ih _)

namespace Gear

variable {r : Rack t} (g : Gear r)

def locks (z : Word r.Lock) := z.dot g.lock

/-! ## One lock -/

theorem node (l) : r.count (g.lock l) .tanNode = s.H := by
  have ec : r.count (g.lock l) .tanNode = r.count (r.core l).word .tanNode := by
    refine r.count_congr (fun i hi => ?_)
    rcases i with _|⟨c,a⟩
    · contradiction
    rw [lock, Rack.vertex, Finsupp.add_apply, r.tail_wire _ c a, add_zero]
  rw [ec, r.count_all, (r.core_simple _).len, Ha_size]
  intro i hi
  obtain ⟨_,rfl⟩ := (r.core_simple _).mem.mp hi
  rfl

theorem skin (l) :
    r.count (g.lock l) .tanPort = r.count (g.tail l) .tanPort := by
  refine r.count_congr (fun i hi => ?_)
  rcases i with ⟨p,a⟩|_
  · exact g.lock_arm ..
  · contradiction

theorem skin_bound (l) : r.count (g.lock l) .tanPort ≤ 1 := by
  rw [skin]
  exact (r.count_le ..).trans (r.tail_len _)

theorem skin_out (c) {x} (hx : x ∉ Set.range g.b.park) :
    r.count (g.lock (c,x)) .tanPort = 0 := by
  rw [skin, g.tail_out c hx, Rack.count_zero]

/-! ## One block -/

section
variable (c : r.Check) (u : g.V → ℤ)

def play := ∑ x, u x • g.lock (c,x)

theorem play_wire (a) : g.play c u (r.wire c a) = h.deck.flow u a := by
  simp only [play, Finsupp.finsetSum_apply, Finsupp.smul_apply, lock_wire, zsmul_eq_mul,
    Int.cast_id, Deck.flow]

theorem play_other {d} (e : c ≠ d) (a) : g.play c u (r.wire d a) = 0 := by
  simp only [play, Finsupp.finsetSum_apply, Finsupp.smul_apply, g.lock_other e, smul_zero,
    Finset.sum_const_zero]

theorem play_skin : r.count (g.play c u) .tanPort ≤ g.b.surface u := by
  refine (r.count_sum ..).trans ((Finset.sum_le_sum (fun x _ => r.count_smul (u x) _ _)).trans ?_)
  rw [g.sum_docks]
  · exact Finset.sum_le_sum (fun _ _ => (Nat.mul_le_mul_left _ (g.skin_bound _)).trans_eq (mul_one _))
  · exact fun x hx => by rw [g.skin_out c hx, mul_zero]

theorem play_locks :
    ∃ z, g.locks z = g.play c u ∧ z.len ≤ Brace.bulk u := by
  refine ⟨∑ x, Finsupp.single (c,x) (u x), ?_, (len_sum ..).trans ?_⟩
  · simp only [locks, ← Word.eval_apply, map_sum]
    simp only [Word.eval_apply, Word.single_dot, play]
  · simp only [Word.len_single, Brace.bulk, le_refl]

theorem play_trim (a : ℤ) :
    ∃ p : Word r.Port, g.play c u = g.play c (fun x => u x - a) + p.dot r.port := by
  have em : Word.eval r.port (g.m.read Word.one c) = g.m.read r.port c := by
    rw [Manifest.read, map_sum, Manifest.read]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rcases g.m.line c i with _|⟨σ,v⟩
    · exact map_zero _
    · rw [Tag.act, map_zsmul, Word.eval_apply, Word.one_dot]; rfl
  refine ⟨a • (4 • g.m.read Word.one c), ?_⟩
  rw [← Word.eval_apply, map_zsmul, map_nsmul, em, ← sum_lock,
    Finset.smul_sum, play, play, ← Finset.sum_add_distrib]
  simp only [← add_smul, sub_add_cancel]

end

/-! ## Finitely many blocks -/

section
variable (S : Finset r.Check) (u : r.Check → g.V → ℤ)

def score := ∑ c ∈ S, g.play c (u c)

theorem score_skin : r.count (g.score S u) .tanPort ≤ ∑ c ∈ S, g.b.surface (u c) :=
  (r.count_sum ..).trans (Finset.sum_le_sum fun _ _ => g.play_skin ..)

theorem score_wire {c} (hc : c ∈ S) (a) :
    g.score S u (r.wire c a) = h.deck.flow (u c) a := by
  rw [score, Finsupp.finsetSum_apply, Finset.sum_eq_single_of_mem c hc, play_wire]
  exact fun _ _ e => g.play_other _ _ e a

theorem score_cost :
    ∑ c ∈ S, h.deck.cost (u c) ≤ r.count (g.score S u) .tanNode := by
  refine le_trans ?_ (r.inj_count _ (S ×ˢ Finset.univ) Sum.inr Sum.inr_injective (fun _ => rfl))
  rw [Finset.sum_product]
  refine le_of_eq (Finset.sum_congr rfl (fun c hc => ?_))
  exact Finset.sum_congr rfl fun a _ => congrArg _ (g.score_wire S u hc a).symm

theorem score_cost_ports (p : Word r.Port) :
    ∑ c ∈ S, h.deck.cost (u c) ≤ Word.len (g.score S u + p.dot r.port) := by
  refine (g.score_cost S u).trans ((r.count_mono ?_).trans (r.count_le ..))
  intro i hi
  rcases i with _|⟨c,a⟩
  · contradiction
  rw [Finsupp.add_apply, r.ports_wire _ c a, add_zero]

theorem score_locks :
    ∃ z, g.locks z = g.score S u ∧ z.len ≤ ∑ c ∈ S, Brace.bulk (u c) := by
  choose z hz hl using fun c => g.play_locks c (u c)
  refine ⟨∑ c ∈ S, z c, ?_, (len_sum ..).trans (Finset.sum_le_sum (fun c _ => hl c))⟩
  rw [locks, ← Word.eval_apply, map_sum]
  exact Finset.sum_congr rfl fun c _ => hz c

theorem score_trim (a : r.Check → ℤ) (p : Word r.Port) :
    ∃ q : Word r.Port, g.score S u + p.dot r.port =
      g.score S (fun c x => u c x - a c) + q.dot r.port := by
  choose f hf using fun c => g.play_trim c (u c) (a c)
  refine ⟨(∑ c ∈ S, f c) + p, ?_⟩
  rw [Word.add_dot, ← add_assoc]
  congr 1
  rw [← Word.eval_apply, map_sum, score, score, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ => hf c

end

theorem locks_score (z : Word r.Lock) :
    ∃ S u, g.locks z = g.score S u ∧ z.len = ∑ c ∈ S, Brace.bulk (u c) := by
  classical
  let S := z.support.image Prod.fst
  have hs : z.support ⊆ S ×ˢ Finset.univ := fun i hi =>
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hi, Finset.mem_univ _⟩
  refine ⟨S, fun c x => z (c,x), ?_, ?_⟩
  · rw [locks, Word.dot, z.sum_of_support_subset hs, Finset.sum_product]
    · rfl
    · exact fun _ _ => zero_smul ..
  · rw [Word.len_eq]
    refine (z.sum_of_support_subset hs (fun _ => Int.natAbs) (fun _ _ => rfl)).trans ?_
    rw [Finset.sum_product]; rfl

/-! ## The short-lock expansion estimate -/

omit [Zoom] [Request] [Design] [Forecast] in
private theorem gap {I : Type} (f b : I → ℕ) (S : Finset I) (n : ℕ)
    (h : ∀ i ∈ S, (1 ≤ f i → n ≤ b i) ∧ (2 ≤ f i → 6*n ≤ 5*b i)) :
    (1 ≤ ∑ i ∈ S, f i → n ≤ ∑ i ∈ S, b i) ∧
      (2 ≤ ∑ i ∈ S, f i → 6*n ≤ 5 * ∑ i ∈ S, b i) := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert i S hi ih =>
    have := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    obtain ⟨_,_⟩ := h i (Finset.mem_insert_self ..)
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    omega

theorem expansion (z : Word r.Lock) (small : z.len ≤ 2 * Book.limit s.storeCap) :
    10 * r.count (g.locks z) .tanPort ≤ r.count (g.locks z) .tanNode ∧
    (2 ≤ z.len → 6 * s.H ≤ 5 * r.count (g.locks z) .tanNode) := by
  obtain ⟨S,u,e,l⟩ := g.locks_score z
  rw [e, l]
  rw [l] at small
  have h (c) (hc : c ∈ S) := g.hb.expansion (u c)
    ((Finset.single_le_sum (f := fun i => Brace.bulk (u i)) (fun _ _ => Nat.zero_le _) hc).trans small)
  refine ⟨le_trans ?_ (g.score_cost S u), ?_⟩
  · refine (Nat.mul_le_mul_left _ (g.score_skin S u)).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun c hc => (h c hc).1
  · intro hu
    refine le_trans ?_ (Nat.mul_le_mul_left _ (g.score_cost S u))
    exact (gap (fun c => Brace.bulk (u c)) _ S _ (fun c hc => (h c hc).2)).2 hu

/-! ## Normalization -/

theorem demand_locks (i : g.Bay) :
    ∃ z, ∃ p : Word r.Port, g.rig.demand i = g.locks z + p.dot r.port := by
  rcases i with u | ⟨c,k⟩
  · refine ⟨0,Word.one u, ?_⟩
    rw [locks, Word.zero_dot, zero_add, Word.one_dot]; rfl
  · obtain ⟨z,hz,-⟩ := g.play_locks c (g.b.cut k)
    refine ⟨z, -g.bill false (c,k), ?_⟩
    rw [hz, Word.neg_dot, ← sub_eq_add_neg]
    exact g.clip_eq ..

theorem generated_score {w} (hw : g.rig.Generated w) :
    ∃ S u, ∃ p : Word r.Port, w = g.score S u + p.dot r.port := by
  obtain ⟨f,rfl⟩ := hw
  choose z p h using g.demand_locks
  obtain ⟨S,u,e,_⟩ := g.locks_score (f.dot z)
  refine ⟨S,u,f.dot p,?_⟩
  erw [← e, locks, Word.dot_dot, Word.dot_dot, ← Word.dot_add]
  exact f.dot_congr fun _ _ => h _

theorem normalized {w} (hw : g.rig.Generated w) {n} (hn : w.len ≤ n) (hn' : n ≤ horizon s) :
    ∃ z, ∃ p : Word r.Port, w = g.locks z + p.dot r.port ∧
      z.len ≤ 10 * n^3 ∧ r.count (g.locks z) .tanPort ≤ n := by
  classical
  obtain ⟨S,u,p,e⟩ := g.generated_score hw
  have costs : ∑ c ∈ S, h.deck.cost (u c) ≤ n := by
    refine (g.score_cost_ports S u p).trans ?_
    rwa [← e]
  have cost (c) (hc : c ∈ S) : h.deck.cost (u c) ≤ n :=
    (Finset.single_le_sum (f := fun i => h.deck.cost (u i)) (fun _ _ => Nat.zero_le _) hc).trans costs
  choose! a ha hb using fun c hc => g.hb.trim (u c) ((cost c hc).trans hn')
  let v := fun c x => u c x - a c
  obtain ⟨q,eq⟩ := g.score_trim S u a p
  obtain ⟨z,hz,l⟩ := g.score_locks S v
  refine ⟨z,q,?_⟩
  rw [hz]
  refine ⟨e.trans eq, l.trans ?_, (g.score_skin S v).trans (le_trans ?_ costs)⟩
  · calc
      _ ≤ ∑ c ∈ S, (10 * n^2) * h.deck.cost (u c) :=
        Finset.sum_le_sum fun c hc => (ha c hc).trans (by
          rw [pow_succ _ 2, ← mul_assoc]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (cost c hc) _)))
      _ ≤ _ := by
        rw [← Finset.mul_sum, pow_succ _ 2, ← mul_assoc]
        exact Nat.mul_le_mul_left _ costs
  · exact Finset.sum_le_sum fun c hc => le_trans (Nat.le_mul_of_pos_left _ (by decide)) (hb c hc)

omit [Zoom] [Request] [Design] [Forecast] in
private theorem limit (n : ℕ) : 10 * n^3 + (n+n) ≤ Book.limit n := by
  cases n with
  | zero => decide
  | succ n =>
    rw [Book.limit, mul_pow]
    have h : n.succ ≤ n.succ^10 := Nat.le_self_pow (by decide) _
    have k : n.succ^3 ≤ n.succ^10 := Nat.pow_le_pow_right (Nat.succ_pos n) (by decide)
    norm_num at *
    omega

theorem clearance (a : Ink r.Wave)
    (hn : a.card ≤ horizon s) (hw : g.rig.Generated a.word) :
    ∃ z : Word (r.Lock ⊕ t.Ex), a.word = z.dot (Sum.elim g.lock r.probe) ∧
      z.len ≤ Book.limit a.card := by
  obtain ⟨z,p,e,hz,hc⟩ := g.normalized hw a.len_word_le hn
  have hp : r.count (p.dot r.port) .tanPort ≤ a.card + a.card := by
    rw [← neg_add_cancel_left (g.locks z) (p.dot r.port), ← e]
    refine (r.count_add ..).trans ?_
    rw [Rack.count_neg]
    exact add_le_add hc ((r.count_le ..).trans a.len_word_le)
  obtain ⟨y,ey,hy⟩ := r.probes p (hp.trans_lt (by rw [padding]; omega))
  refine ⟨z.push Sum.inl + y.push Sum.inr, ?_, (Word.len_add_le ..).trans ?_⟩
  · rw [Word.add_dot, Word.push_dot, Word.push_dot, e, ey]; rfl
  · exact (add_le_add ((z.len_push_le _).trans hz)
      ((y.len_push_le _).trans (hy.trans hp))).trans (limit _)

/-! ## Assembly modulo amplitudes -/

variable (a : r.Wave → K)

theorem wired : (g.plan a).shop.Wired s where
  rig := g.rig_valid
  first_lifts := r.first_lifts
  second := r.first_bond
  spares := three_le_knobs s
  tuner_first := g.tuner_first
  idle := g.idle
  only := g.only a
  knobs := Nat.le_succ (Code.knobs s)
  tuner_weight := fun _ _ h => (h rfl).elim
  target_lifts := g.target_lifts
  mesh := g.mesh
  locks := fun F h => (g.meets F h).2
  probes := fun F h p =>
    ((g.meets F h).1 (r.primary p none)).trans (g.hm.probe p)
  clear := g.clearance
  bucket_lifts := g.bucket_lifts
  stamped := g.stamped

theorem structural : (g.plan a).shop.Structural s where
  lifts_weight := r.weight_lifts
  lifts_bond := r.bond_lifts
  lifts_lock := g.lock_lifts
  lifts_lockTeam := .const Team.tanner
  lifts_probe := r.probe_lifts g.ht
  lifts_layer := (feed g.ht.layer (.fst .id)).standard Fin.val
  lifts_tone := feed g.ht.tone (.fst .id)
  wave_card := g.wave_card
  lock_card := g.lock_card
  probe_card := g.probe_card
  weight_bond := r.weight_bond
  bond_bond := r.bonded
  bond_ne := r.bond_ne
  need := fun p => g.ht.need p.1
  lock_team := fun _ => .inr rfl
  lock_support := fun _ i _ => g.only a i
  lock_simple := g.lock_simple
  probe_support := fun _ _ => r.weight_port
  probe_simple p i := by
    change |r.port (r.pod p,false) i| ≤ _
    have : (r.port (r.pod p,false) i).natAbs ≤ 1 := (r.port_simple _).bound _
    rw [abs_le]; omega
  res_uniq := by intros; contradiction
  res_bond := by intros; contradiction
  probe_uniq := fun _ _ _ => r.probe_unique
  res_count := by intros; contradiction
  res_pair := by intros; contradiction
  tan_count := fun _ _ => ⟨g.node _, g.skin_bound _⟩
  probe_len := r.probe_len
  expansion := fun z h _ => g.expansion z h

theorem valid (hp : (g.plan a).shop.Priced s) (hl : (g.plan a).Levels) :
    (g.plan a).Valid where
  wired := g.wired a
  structural := g.structural a
  priced := hp
  weave := g.weave a
  scene := g.scene a
  console := g.console a
  levels := hl
  totals := g.totals a

end Gear
end

/-!
# Volume controls

Give each probe a precise amplitude price to match the target digit
for the layer. In addition arrange the signed sum of inverse powers:
the standard and scaled probes are exactly balanced, and there is
a variant tilting just the mark, thus tipping this balance.
-/

open Det ZoomCalc

namespace Volume

variable [Zoom] [Request] [Design] [Forecast]
variable {s : Stage} {h : Header s} {t : Ticket h}

/-! ## Amplitude scale -/

variable (s)

def raw (j : ℕ) := s.scale * mon (s.leaf j)

theorem leaf_bounds (j : ℕ) :
    0 ≤ s.tCost - s.leaf j ∧ s.tCost - s.leaf j ≤ s.ny 0.1 := by
  have pc : 0 < s.tCost := by eprice [s.weight_pos]
  have h := long_probe s j
  have h' : (s.v 231.1 : ℝ) < s.probeLen j := Nat.cast_lt.mpr h
  have hp : 0 < (s.probeLen j : ℝ) := Nat.cast_pos.mpr (Nat.zero_le _ |>.trans_lt h)
  have hceil : s.digit j / s.tCost ≤ s.probeLen j := Nat.le_ceil _
  have hlo : (s.probeLen j : ℝ) < s.digit j / s.tCost + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (by eprice [s.weight_pos]) pc.le)
  constructor
  · rw [sub_nonneg, Stage.leaf, div_le_iff₀ hp, mul_comm]
    exact (div_le_iff₀ pc).mp hceil
  · rw [Stage.leaf, sub_div' hp.ne', div_le_iff₀ hp]
    calc
      _ ≤ s.tCost := by
        rw [← sub_lt_iff_lt_add, lt_div_iff₀ pc, sub_mul, one_mul] at hlo
        rw [mul_comm s.tCost, sub_le_comm]
        exact hlo.le
      _ ≤ s.ny 0.1 * s.v 231.1 := by eprice [s.weight_pos]
      _ ≤ _ := mul_le_mul_of_nonneg_left h'.le (by eprice [s.weight_pos])

variable {s} (hs : s.Valid)
include hs

theorem scale_pos : 0 < s.scale :=
  K.sqrt_pos.mpr (mul_pos (mon_pos _) hs.frame.drift.τ_pos)

theorem raw_pos (j : ℕ) : 0 < raw s j :=
  mul_pos (scale_pos hs) (mon_pos _)

theorem scale_price : Price (-s.ny 0.6) s.scale ∧ Low (-s.ny 0.4) s.scale := by
  have pt : Price (-s.fy s.geom) s.τ := hs.frame.drift.τ_price
  have it : Price (-s.fy s.geom) s.τ⁻¹ := hs.frame.drift.τ_inv_price
  have ne : s.τ ≠ 0 := hs.frame.drift.τ_pos.ne'
  have lt : Low (s.fy s.geom) s.τ := by dprice s.weight_pos [it,ne]
  have h : 0 ≤ s.n * s.τ := mul_nonneg (mon_pos _).le hs.frame.drift.τ_pos.le
  constructor
  · have h : Price (-s.ny 1.2) (s.n * s.τ) := by unfold Params.n; dprice s.weight_pos [pt]
    exact h.sqrt.mono (by eprice [])
  · have l : Low (-s.ny 0.8) (s.n * s.τ) := by unfold Params.n; dprice s.weight_pos [lt]
    exact (l.sqrt h).mono (by eprice [])

theorem raw_price (j : ℕ) :
    Price (s.tCost - s.ny 0.7) (raw s j) ∧ Low s.tCost (raw s j) := by
  obtain ⟨p,q⟩ := scale_price hs
  obtain ⟨l,u⟩ := leaf_bounds s j
  unfold raw
  have pa : Price (s.tCost - s.ny 0.1) (mon (s.leaf j)) :=
    (Price.mon _).mono ((sub_le_comm).mp u)
  have qa : Low s.tCost (mon (s.leaf j)) := ((ExactPrice.mon _).low).mono (sub_nonneg.mp l)
  exact ⟨(p.mul pa).mono (by eprice []), (q.mul qa).mono (by eprice [s.weight_pos])⟩

omit hs

/-- Sign-group size in a probe. -/
def weight (n : ℕ) (σ : ℤˣ) : ℕ :=
  if σ = 1 then n + 3 else 2

omit [Zoom] [Request] [Design] [Forecast] in
theorem weight_pos (n σ) : 0 < weight n σ := by unfold weight; split <;> omega

def gain (n : ℕ) (σ : ℤˣ) (v : Fin 3) (b : Bool) : K :=
  K.sqrt ((weight n σ : K) * Wiring.factor v b)

section
omit [Request] [Design] [Forecast]

theorem factor_pos (v b) : 0 < Wiring.factor v b := by
  unfold Wiring.factor; split <;> norm_num

theorem factor_price (v b) : ExactPrice 0 (Wiring.factor v b) := by
  have : Wiring.factor v b = K.real 4 ∨ Wiring.factor v b = K.real 1 := by
    rw [map_ofNat, map_one]; unfold Wiring.factor; split
    · exact .inl rfl
    · exact .inr rfl
  rcases this with h|h <;> rw [h] <;> exact .real (by norm_num)

theorem weight_price (n σ) : ExactPrice 0 ((weight n σ : ℕ) : K) := by
  have h := ExactPrice.real (show (weight n σ : ℝ) ≠ 0 from
    (Nat.cast_pos.mpr (weight_pos n σ)).ne')
  rwa [map_natCast] at h

theorem gain_arg (n σ v b) : 0 < (weight n σ : K) * Wiring.factor v b :=
  mul_pos (Nat.cast_pos.mpr (weight_pos ..)) (factor_pos ..)

theorem gain_pos (n σ v b) : 0 < gain n σ v b :=
  K.sqrt_pos.mpr (gain_arg ..)

theorem gain_price (n σ v b) : ExactPrice 0 (gain n σ v b) := by
  have h := ((weight_price n σ).mul (factor_price v b)).sqrt (gain_arg ..).le
  rwa [zero_add, zero_div] at h

theorem sum_signs (n : ℕ) (f : ℤˣ → K) :
    (∑ i : Quire n, (markSign i).val • f (markSign i)) =
      weight n 1 * f 1 - weight n (-1) * f (-1) := by
  rw [Fintype.sum_sum_type, Fin.sum_univ_five]
  simp only [markSign_extra, Units.val_one, one_smul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  change (1 : ℤ) • f 1 + (-1 : ℤ) • f (-1) + (1 : ℤ) • f 1 + (1 : ℤ) • f 1 +
    (-1 : ℤ) • f (-1) + n * f 1 = (↑(n + 3 : ℕ)) * _ - (↑(2 : ℕ)) * _
  simp only [neg_smul, one_smul, Nat.cast_add, Nat.cast_ofNat]
  ring

/-- Balance with inverse-power loading. -/
theorem balance (n : ℕ) (x y z : K) :
    (∑ i : Quire n,
      (markSign i).val • (x / (y * weight n (markSign i) * z))) = 0 := by
  rw [sum_signs n (fun σ => x / (y * weight n σ * z))]
  have rule (σ : ℤˣ) :
      (weight n σ : K) * (x / (y * weight n σ * z)) = x / (y*z) := by
    rw [mul_comm y, mul_assoc, ← mul_div_assoc, mul_div_mul_left]
    exact (Nat.cast_pos.mpr (weight_pos ..)).ne'
  rw [rule, rule, sub_self]

theorem tilt (n : ℕ) (j : Quire n) (hj : markSign j = 1) (v : Fin 3) (x y : K) :
    (∑ i : Quire n, (markSign i).val •
      (x / (y * weight n (markSign i) * Wiring.factor v (decide (i = j))))) =
      if v = 2 then (-3/4) * (x / (y * weight n 1)) else 0 := by
  rw [← sub_zero (∑ _ : Quire n, _), ← balance n x y (Wiring.factor v false),
    ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [hj, Units.val_one, one_smul, one_smul, decide_eq_true rfl]
    by_cases hv : v = 2
    · rw [ite_eq_left hv, hv]
      change x / (_ * 4) - x / (_ * 1) = _
      rw [mul_one, ← div_div]
      ring
    · have e : Wiring.factor v true = Wiring.factor v false := by
        unfold Wiring.factor
        simp [hv]
      rw [ite_eq_right hv, e, sub_self, balance]
  · intro i _ h
    rw [decide_eq_false h, sub_self]

end

/-! ## Setting volumes -/

def signal (c : Cab s) (a : Panel s) : ℤˣ := (c.paint false 1 a).getD 1

theorem signal_seat (c : Cab s) (i) :
    signal c (c.seat false i) = markSign i := by
  rw [signal, Cab.paint_seat, one_mul]
  rfl

theorem mark_seat (c : Cab s) (i) :
    (c.seat false i).1.isNone = decide (i = Quire.last) := by
  cases i using tailCases
  · rw [Cab.seat_old, decide_eq_false]
    · rfl
    · intro e
      have h := congrArg (c.seat false) e
      rw [Cab.seat_old, Cab.seat_last] at h
      cases h
  · rw [Cab.seat_last, decide_eq_true rfl]; rfl

def slot (c : Cab s) (v : Fin 3) (a : Panel s) : K :=
  raw s (c.getD 0).val * gain (c.n false) (signal c a) v a.1.isNone

def base (j : Layer s) (σ : ℤˣ) : K :=
  (raw s j.val)^2 * weight (Cab.n (some j) false) σ

theorem slot_power (j : Layer s) (v : Fin 3) (i) :
    slot (some j) v (Cab.seat (some j) false i)^2 =
      base j (markSign i) * Wiring.factor v (decide (i = Quire.last)) := by
  rw [slot, signal_seat, mark_seat, mul_pow, gain, K.sq_sqrt (gain_arg ..).le, ← mul_assoc]
  rfl

include hs

theorem slot_pos (c : Cab s) (v a) : 0 < slot c v a :=
  mul_pos (raw_pos hs _) (gain_pos ..)

theorem slot_price (c : Cab s) (v a) :
    Price (s.tCost - s.ny 10) (slot c v a) ∧ Low (s.tCost + s.ny 10) (slot c v a) := by
  obtain ⟨p,q⟩ := raw_price hs (c.getD 0)
  obtain ⟨pv,qv⟩ := gain_price (c.n false) (signal c a) v a.1.isNone
  exact ⟨(p.mul pv).mono (by eprice [s.weight_pos]), (q.mul qv).mono (by eprice [s.weight_pos])⟩

theorem slot_exact (j : Layer s) (v a) :
    ExactPrice (s.leaf j) (slot (some j) v a / s.scale) := by
  rw [slot, raw, mul_assoc, mul_div_cancel_left₀ _ (scale_pos hs).ne']
  rw [show (some j).getD 0 = j from rfl]
  simpa only [add_zero] using (ExactPrice.mon (s.leaf j)).mul
    (gain_price (Cab.n (some j) false) (signal (some j) a) v a.1.isNone)

def tipping (j : Layer s) : K := (-3/4) * (s.mouth / base j 1)

theorem tipping_low (j : Layer s) : Low (s.ny 5) (tipping j) := by
  obtain ⟨p,q⟩ := raw_price hs j
  unfold tipping base Params.mouth
  dprice s.weight_pos [p,q,weight_price (Cab.n (some j) false) 1]

end Volume

variable [Zoom] [Request] [Design] [Forecast]
variable {s : Stage} {h : Header s} {t : Ticket h}

open Volume

namespace Rack

variable (r : Rack t)

def variant : r.Pair → Fin 3
  | .inl (x,_) => x.2.2
  | .inr _ => 0

def amp : r.Wave → K
  | .inl (p,a) => slot (r.cab p) (r.variant p) a
  | .inr _ => mon (s.amplitude .tanNode)

theorem amp_lifts (ht : t.Valid) : Lifts r.amp := by
  have hv : Lifts r.variant :=
    .sum_cases (.snd (.snd (.fst .id))) (.const 0)
  refine .sum_cases ?_ (.const (mon (s.amplitude .tanNode)))
  change Lifts (fun p : r.Pair × Panel s => slot (r.cab p.1) (r.variant p.1) p.2)
  exact fetch₃ slot (feed (r.cab_lifts ht) (.fst .id)) (feed hv (.fst .id)) (.snd .id)

theorem power (x : t.Ex) (i : r.LegOf (r.pod x, false)) :
    r.amp (r.leg (r.pod x,false) i)^2 =
    base (t.layer x.1) (markSign i) * Wiring.factor x.2.2 (decide (i = Quire.last)) :=
  slot_power (t.layer x.1) x.2.2 i

theorem test (x : t.Ex) :
    (r.probe x).dot (fun i => s.mouth / r.amp i^2) =
      if x.2.2 = 2 then tipping (t.layer x.1) else 0 := by
  rw [probe, port, Stave.dot]
  change ∑ i : r.LegOf (r.pod x,false),
    (markSign i).val • (s.mouth / r.amp (r.leg (r.pod x,false) i)^2) = _
  simp only [power]
  exact tilt _ Quire.last rfl x.2.2 s.mouth ((raw s (t.layer x.1))^2)

end Rack

namespace Gear

variable {r : Rack t} (g : Gear r)

/-- Final wiring. -/
abbrev design := g.plan r.amp

variable (hs : s.Valid)
include hs

theorem priced : g.design.shop.Priced s where
  lifts_amp := r.amp_lifts g.ht
  amp_pos := by
    rintro (⟨p,a⟩|_)
    · exact slot_pos hs (r.cab p) (r.variant p) a
    · exact mon_pos _
  amp_price := by
    rintro (_|_) e
    · exact (e rfl).elim
    · exact .mon _
  port_price := by
    rintro (⟨p,a⟩|_) ⟨⟩
    exact (slot_price hs (r.cab p) (r.variant p) a).1
  port_low := by
    rintro (⟨p,a⟩|_) ⟨⟩
    exact (slot_price hs (r.cab p) (r.variant p) a).2
  probe_price p i hi := by
    obtain ⟨j,rfl⟩ := (r.port_mem (r.pod p,false)).mp hi
    exact slot_exact hs (t.layer p.1) p.2.2 ((r.cab (r.pod p)).seat false j)

theorem levels : g.design.Levels where
  pattern := ⟨base, r.power⟩
  balance x hx := (r.test x).trans (ite_eq_right hx)
  tilt x hx := by
    change Low _ ((r.probe x).dot (fun i => s.mouth / r.amp i^2))
    rw [r.test, ite_eq_left hx]
    exact tipping_low hs _

theorem ready : g.design.Valid :=
  g.valid _ (g.priced hs) (g.levels hs)

end Gear

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.Code
