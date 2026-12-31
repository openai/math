module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.KilnAppraiserLaw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Appraiser.Calculus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.KilnChef
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.KilnArcherAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.KilnClasp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.KilnMusterTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.KilnCollierAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.CollierFulcrum
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.ElasticZealTagging
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.KilnBylaw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Guide

/-!
# Appraisal

Final assembly for `Arcadia`, F D9. Take the analytic coefficient
laws for our tests through `Routing` (from the general Calorie bounds
to due-payments on packets and optical fees). Calculate the
regularity of the aggregates, exhibit the explanations for the star
fields, and verify that the transaction settlement on IOUs really
gives cancellation in packets. This supplies the hypotheses of
`Capital` and related lemmas in Calculus.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Appraiser

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

section
open ZoomCalc Place Aurora
open scoped Classical ZoomCalc.Tablet

variable [Request] [Design] [Forecast] [E.Size] [Place.Socket] [Zoom]
variable {b : Book} {o : Office b} {j : ℕ}

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

/-- Resources to calculate on this date. -/
structure Equipment (o : Office b) (j : ℕ) : Prop extends Cabinet o j where
  licence : Licence o
  kettle : Kettle o (stage o j)
  thermal : Thermal o (stage o j) .warm (.mac none)
  bridge : Bridge o j

/-! ## Through the coefficient calculus -/

open Finset

namespace Equipment

variable (e : Equipment o j)
include e

lemma metB {f} (hf : Dir o j f) : MetB (o.hearth (run j)) f :=
  ⟨hf.met, e.licence.bd e.tier.valid hf.cabin⟩

lemma bunch {X R : Type} [Reps X R] [Tabular X] {f : X → _} (hf : Reel o j f) :
    Bunch (o.hearth (run j)) f :=
  ⟨fun x => (hf.dir x).met, hf.lift,
    e.licence.bdTab e.tier.valid (fun x => (hf.dir x).cabin) hf.lift⟩

lemma floor_add {u v} (hu : Floorboard o j u) (hv : Floorboard o j v) :
    Floorboard o j (u + v) where
  cabin := e.latch.add hu.cabin hv.cabin
  met := hu.met.add e.thermal.stable hv.met
  price := hu.price.add hv.price

variable {u} {I : Type} [Finite I] {f : I → Packet b.page} {s : Finset I}

lemma jet_cabin (hu : Captain o (run j) u) (hf : ∀ i, Dir o j (f i)) (hs : s.Nonempty) :
    Cabin o (run j) (jet o.rig u f s) :=
  e.bridge.split hu.floor (fun i => (hf i).plank) hs

lemma twin (T : Test b) (hu : Captain o (run j) u) (real : companion u = u)
    (hs : s.Nonempty) (hf : ∀ i, Dir o j (f i)) :
    T.coeff o j u (fun i => companion (f i)) s = companion (T.coeff o j u f s) := by
  have h := e.thermal.companion hu.kindling hu.kindling
    (fun i => e.metB (hf i)) (fun i => e.metB (e.dir_flip (hf i))) real (fun _ => rfl) s
  cases T with
  | stress short =>
    exact (congrArg (due o (Test.sector short j)) h.F.symm).trans
      (e.due_flip _ (e.jet_cabin hu hf hs))
  | bill p hp w i =>
    exact congrArg (render _) (congrFun (h.fee w hp) i).symm

end Equipment

section Route

variable {Z : Type} [AddCommGroup Z] [Prices Z] [Arcs Z] [Module K Z] [Module KC Z]

/-- Take raw test output through a linear map. Use a submodule: only here do we
need the price loss bound and the strong tabular compatibility. -/
structure Routing (o : Office b) (j : ℕ) (T : Test b) (spec : TabSpec Z)
    (g : Packet b.page → Z) (J : Slots b Z)
    (L : Z →ₗ[K] Packet b.page) (safe : Submodule K Z) : Prop where
  raw : Calorie b (o.hearth (run j)) spec g J
  value (u v) : T.value o j u - T.value o j v = L (g u - g v)
  coeff {I : Type} [Finite I] (u) (f : I → _) (s) :
    T.coeff o j u f s = L (J I u f s)
  domain {u} : Floorboard o j u → g u - g 0 ∈ safe
  jets {I : Type} [Finite I] {u} {f : I → _} {s : Finset I} :
    Captain o (run j) u → (∀ i, Dir o j (f i)) → s.Nonempty → J I u f s ∈ safe
  price {z p} : z ∈ safe → Price p z → Price (p - 3*b.tiny) (L z)
  tab {X R : Type} [Reps X R] [Tabular X] {f : X → Z} :
    (∀ x, f x ∈ safe) → spec.lift f →
    LiftsPacket (fun x => L (f x)) ∧ L (spec.sum f) = packetSum fun x => L (f x)

namespace Routing

variable {T : Test b} {spec : TabSpec Z} {g : Packet b.page → Z} {J : Slots b Z}
variable {L : Z →ₗ[K] Packet b.page} {safe : Submodule K Z}

variable (r : Routing o j T spec g J L safe) (e : Equipment o j)
variable {u} (hu : Captain o (run j) u)
include r e hu

lemma joint {I : Type} [Finite I] {X R : Type} [Reps X R] [Tabular X]
    {f : X → I → _} {s : Finset I}
    (hf : ∀ i, Reel o j (fun x => f x i)) (hs : s.Nonempty) :
    LiftsPacket (fun x => T.coeff o j u (f x) s) ∧
    L (spec.sum fun x => J I u (f x) s) = packetSum fun x => T.coeff o j u (f x) s := by
  simp only [r.coeff]
  exact r.tab
    (fun x => r.jets hu (fun i => (hf i).dir x) hs)
    (r.raw.lifts (fun _ => hu.kindling) (Bunch.const r.raw.stable hu.kindling.metB).lift
      (fun i => e.bunch (hf i)) s)

lemma taylor {q d} (n : ℕ) (hd : Dir o j d) (pd : Price q d) (hq : b.f ≤ q) :
    Price (((n+1 : ℕ) : ℝ)*q - (((n+1 : ℕ) : ℝ)+1)*b.f - 3*b.tiny)
      (T.value o j (u+d) - T.value o j u - series o j T u d n) := by
  have fd : Floorboard o j d := ⟨hd.plank, pd.mono hq⟩
  simp only [r.value, series, r.coeff, ← map_smul, ← map_sum, ← map_sub]
  apply r.price
  · have dom := safe.sub_mem (r.domain (e.floor_add hu.floor fd)) (r.domain hu.floor)
    rw [sub_sub_sub_cancel_right] at dom
    refine safe.sub_mem dom (Submodule.sum_mem _ ?_)
    intro k hk
    let a : Fin k := ⟨0, (mem_Icc.mp hk).1⟩
    exact safe.smul_mem _ (r.jets hu (fun _ => hd) ⟨a, mem_univ _⟩)
  · have eq : range (n+1) = insert 0 (Icc 1 n) := by ext; simp; omega
    have h := r.raw.taylor hu.kindling fd.kindling pd hq (n+1)
    rw [eq, sum_insert (by simp), show (univ : Finset (Fin 0)) = ∅ from rfl,
      r.raw.empty, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, ← sub_sub] at h
    exact h

lemma rules : Rules o j T u where
  reindex eq hf _ same := by
    rw [r.coeff, r.coeff]
    exact congrArg L (r.raw.reindex hu.kindling (fun i => e.metB (hf i)) eq same)
  flip := e.twin T hu
  add hf hi hv hw := by
    simp only [r.coeff, ← map_add]
    exact congrArg L (r.raw.slot_add hu.kindling (fun i => e.metB (hf i)) hi
      (e.metB hv) (e.metB hw))
  lifts hs hf := (r.joint e hu hf hs).1
  ride {_ _ _ _ _ i _ _ _ _ _ _} hf hi hw eq := by
    rw [r.coeff, r.raw.rider hu.kindling (fun i => e.metB (hf i)) hi (e.bunch hw) eq]
    refine (r.joint e hu ?_ ⟨i, hi⟩).2
    intro k
    rcases eq_or_ne k i with rfl | h
    · simpa using hw
    · simp only [Function.update_of_ne h]
      exact Cabinet.reel_const (hf k)
  multi ne hf hw eq := by
    rw [r.coeff, r.raw.multi hu.kindling (fun i => e.metB (hf i))
      (fun i => e.bunch (hw i)) eq]
    refine (r.joint e hu ?_ univ_nonempty).2
    exact fun i => (hw i).pull (.apply .id i)
  price hs hf p := by
    rw [r.coeff]
    exact r.price (r.jets hu hf hs)
      (r.raw.price_j hu.kindling (fun i => (hf i).met) p _)
  delta hs hf p hu' q := by
    simp only [r.coeff, ← map_sub]
    exact r.price (safe.sub_mem (r.jets hu hf hs) (r.jets hu' hf hs))
      (r.raw.lip_j hu.kindling hu'.kindling (fun i => (hf i).met) p q _)
  taylor := r.taylor e hu

end Routing
end Route

namespace Equipment

variable (e : Equipment o j)
include e

def safe : Submodule K (Packet b.page) :=
  Submodule.restrictScalars K ({
    carrier := {f | Cabin o (run j) f}
    zero_mem' := e.latch.zero
    add_mem' := e.latch.add
    smul_mem' c _ hf := e.latch.smul hf c
  } : Submodule KC (Packet b.page))

lemma stress_route (short) :
    Routing o j (.stress short) packetSpec (fun u => (bake o.rig u).F) (fun _ _ => jet o.rig)
      (Cabinet.taking o (Test.sector short j)) e.safe where
  raw := e.thermal.F
  value u v := by
    let L := Cabinet.taking o (Test.sector short j)
    change L (stress o.rig u) - L (stress o.rig v) = L _
    rw [← map_sub]
    unfold stress
    rw [sub_sub_sub_cancel_right]
  coeff _ _ _ := rfl
  domain := e.bridge.raw.cabin
  jets := e.jet_cabin
  price hz := e.due_price _ hz
  tab := e.due_tab _

lemma bill_route {p} (hp : Walk b p) (w i) :
    Routing o j (.bill p hp w i) scalarSpec
      (fun u => feeZ b (ticket o u) w p i)
      (fun _ _ u f s => feeZ b (ticketJet o u f s) w p i)
      (rendering b.page) ⊤ where
  raw := e.thermal.fee w hp i
  value _ _ := rfl
  coeff _ _ _ := rfl
  domain _ := trivial
  jets _ _ _ := trivial
  price _ h :=
    (render_price _).mpr (h.mono (sub_le_self _ (mul_nonneg (by norm_num) e.tiny_pos.le)))
  tab _ lift := ⟨render_lifts _ lift, render_tab _ _⟩

lemma calculus : Calculus o j where
  zero := e.dir_zero
  dir_add := e.dir_add
  dir_flip := e.dir_flip
  const := Cabinet.reel_const
  rules hu
    | .stress _ => (e.stress_route _).rules e hu
    | .bill .. => (e.bill_route ..).rules e hu

lemma silence {u} (hu : Incumbent o j u) : Silence o j u where
  toCalculus := e.calculus
  captain := e.widen hu
  primary_zero := (e.kettle.foam (e.widen hu).kindling j).zero

end Equipment

/-! ## Fields, capital -/

open Appraiser.Round Cabinet

/-- Reserve decomposition and silence on stress tests, required below. -/
structure Repertory (r : Round o j) : Prop where
  split (d p) : Particles o (.play (.star d p)) (r.night d p)
  clean (short d) (k : Mask (Test.side (b := b) (.stress short))) :
    r.starTerm (.stress short) d k.val = 0

namespace Equipment

variable (e : Equipment o j)
include e

lemma explained_light {g : Letter b.page j} {v} (exp : Explained o g v) :
    Light o j v := by
  rcases eq_or_ne v 0 with rfl | ne
  · exact e.light_zero
  · obtain ⟨_, _, spent⟩ := exp ne
    exact ⟨spent.chalet, spent.off⟩

lemma particles_light {g : Letter b.page j} {v} (p : Particles o g v) :
    Light o j v := by
  obtain ⟨_, _, reel, rfl, exp⟩ := p
  exact e.light_tab reel.lift fun x => e.explained_light (exp x)

variable (r : Round o j)

lemma fire : FireLaw o (stage o j) (Kiln.foam o j r.base) :=
  e.kettle.foam (e.sounding r).incumbent.kindling j

lemma pair {F G} (hf : (stage o j).Contract F) (hg : (stage o j).Contract G) (fg : F.Pair G) :
    Kiln.foam o j r.base G = companion (Kiln.foam o j r.base F) :=
  e.kettle.foam_pair (e.sounding r).incumbent.kindling r.grant.inc.real hf hg fg j

section

variable (n : Act b.page j) (i : Leg n.val.kind)

lemma contract (x) : (stage o j).Contract (r.action n i x) :=
  r.action_contract n i (e.sounding r).authorized x

omit e in
lemma action_eq : r.actionField n i = Kiln.foam o j r.base ∘ r.action n i := by
  funext x
  change Kiln.foam o n.val.date.val r.base _ = _
  rw [day n]
  rfl

lemma action_off {x} (hx : ¬ OK n x) : r.actionField n i x = 0 := by
  rw [action_eq, Function.comp_apply, r.action_silent n i hx]
  exact (e.fire r).zero

lemma action_light (x) : Light o j (r.actionField n i x) := by
  by_cases hx : OK n x
  · have s := (e.sounding r).plays n i hx
    exact ⟨s.chalet, s.off⟩
  · rw [e.action_off r n i hx]
    exact e.light_zero

lemma action_reel : Reel o j (r.actionField n i) where
  dir x := (e.action_light r n i x).1
  lift := by
    rw [action_eq]
    exact ((e.fire r).bunch (r.lifts_action n i) (e.contract r n i)).lift

lemma wage_light : Light o j (r.wage n i) := by
  apply e.light_tab (lifts_visible _ (e.action_reel r n i).lift)
  intro x
  unfold visible
  split
  · exact e.action_light r n i x
  · exact e.light_zero

lemma trigger : Kiln.foam o j r.base (r.trigger n i) = r.wage n i := by
  refine ((e.fire r).tab (r.lifts_visible_action n i) ?_).trans ?_
  · intro x
    unfold visible
    split
    · exact e.contract r n i x
    · exact .zero
  · apply tab_congr
    intro x
    rw [action_eq, Function.comp_apply]
    unfold visible
    split
    · rfl
    · exact (e.fire r).zero

end

variable [GenericTheory]

lemma order (g) : (stage o j).Contract (r.order g) :=
  r.order_contract (e.sounding r).authorized g

lemma response (g) : Kiln.foam o j r.base (r.order g) = r.field g := by
  cases g with
  | star _ _ => rfl
  | wage n sign i =>
    cases sign
    · exact e.trigger r n i
    · change _ = companion (r.wage n i)
      rw [← e.trigger]
      exact e.pair r (e.order r (.wage n false i)) (e.order r _) (Kick.flip_pair.mp rfl)

lemma field_price (g) :
    Price (b.pay j ((Letter.play g).fund.cost Rung.order)) (r.field g) := by
  rw [← e.response]
  exact ((e.fire r).price (e.order r g) (r.order_cost g)).mono (g.heating e.toScale)

lemma response_sum (s : Finset (Play b.page j)) :
    Kiln.foam o j r.base (∑ g ∈ s, r.order g) = ∑ g ∈ s, r.field g := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty]; exact (e.fire r).zero
  | @insert g s gn ih =>
    rw [sum_insert gn, sum_insert gn, (e.fire r).add (e.order r g)
      (sum_contract (fun _ _ => e.order r _)), e.response, ih]

lemma first_sum : r.first = ∑ g, r.field g := by
  rw [← e.response_sum, ← r.spark_eq]
  rfl

lemma spark_contract : (stage o j).Contract (spark o j r.stars r.esc) :=
  r.spark_contract (e.sounding r).authorized

variable {r} (q : Repertory r)
include q

omit [GenericTheory] in
lemma field_light (g) : Light o j (r.field g) := by
  cases g with
  | star d p => exact e.particles_light (q.split d p)
  | wage n sign i =>
    cases sign
    · exact e.wage_light r n i
    · exact e.light_flip (e.wage_light r n i)

lemma first_light : Light o j r.first := by
  rw [e.first_sum]
  exact e.light_sum (fun g _ => e.field_light q g)

lemma launch : Launch o j r.base r.stars r.esc where
  contract := r.ignite_contract (e.sounding r).authorized
  pair := r.ignite_pair
  support := r.ignite_support
  price := r.ignite_price e.toScale
  spark_contract := e.spark_contract r
  spark_pair := r.spark_pair
  spark_fresh := r.spark_support
  spark_price := r.spark_price e.toScale
  hp := (e.first_light q).1
  hp_off := (e.first_light q).2
  hp_real := (e.pair r (e.spark_contract r) (e.spark_contract r) r.spark_pair).symm
  hp_price := ((e.fire r).price (e.spark_contract r) (r.spark_price e.toScale)).mono
    (e.foam (by norm_num))
  debt := (e.cash r).1
  debt_next := (e.cash r).2.2
  debt_off := (e.cash r).2.1
  debt_real := r.cash_real
  debt_choke h := e.cash_choke r h
  debt_price := e.cash_price r

lemma capital : Capital r where
  toCalculus := e.calculus
  toSounding := e.sounding r
  toScale := e.toScale
  launch := e.launch q
  first_sum := e.first_sum r
  field_dir g := (e.field_light q g).1
  field_price := e.field_price r
  action_reel := e.action_reel r
  action_off := e.action_off r
  payment_reel := e.payment_reel r
  stake_dir n i := (e.stake r n i).1
  stars_split := q.split
  stars_clean := q.clean
  widen := e.widen

end Equipment

/-! ## Packet settlement -/

/-- Cancellation in the code implies actual cancellation, since all terms
of this local balance belong to one pack. -/
lemma Cabinet.balance (c : Cabinet o j) {r : Round o j} (h : Capital r) : r.Balance := by
  intro n i s t ok loc
  let f := fun e v => if MeetTag (dims.part i) v t then r.missing n i e (s,v) else 0
  let total := r.one Test.fresh (r.payment n i (s,t)) + ∑ e ∈ around i, packetSum (f e)
  change total = 0
  have latch : Latch o ((s.pod (h := o.toJar) n.val).age) := by
    change Latch o (run n.val.date.val)
    rw [day n]
    exact c.latch
  have box (e) (he : e ∈ around i) (v) : HasBox n i (s,t) (f e v) := by
    dsimp [f]
    split
    · exact h.box_missing n i ok ‹_› he
    · exact Packs.zero latch
  have lift (e) : LiftsPacket (f e) :=
    lifts_select (lifts_meet _ .id (.const _)) (lifts_pullback
      (h.edge_lifts Test.fresh n e (Mask.skip (dims.part i))) (.pair (.const s) .id))
  have packed : HasBox n i (s,t) total :=
    Packs.add latch (h.box_one n i ok) (sum_induction _ _ (fun _ _ => Packs.add latch)
      (Packs.zero latch) (fun e he => Packs.tab latch (box e he) (lift e)))
  have silent : cashOut n i (s,t) total = 0 := by
    change (IsLinearMap.mk' (cashOut n i (s,t)) (linear_readTT _ _ _ _)) total = _
    unfold total
    rw [map_add, map_sum]
    refine (congrArg (_ + ·) (sum_congr rfl ?_)).trans (r.balance_read n i ok loc)
    intro e he
    funext z
    refine (latch.readTT_tab (fun v => (box e he v).cabin) (lift e) _ _ _ z).trans ?_
    apply congrArg
    funext v
    dsimp only [f]
    split
    · rfl
    · rw [readTT_zero]; rfl
  unfold cashOut at silent
  rw [← (c.file r n i ok).roll_read packed, silent, rollTT_zero]

/-- Appraisal if we have all our resources. -/
theorem equipped [GenericTheory]
    (tools : ∀ {j}, 0 < j → j ≤ Rung.steps b.page → Equipment o j)
    (rep : ∀ {j} (r : Round o j), Equipment o j → Repertory r) :
    Appraisal o where
  empty pos last hu := ((tools pos last).silence hu).empty
  launch g :=
    let e := tools g.pos g.last
    e.launch (rep ⟨_, _, _, g⟩ e)
  predict g :=
    let e := tools g.grant.pos g.grant.last
    let h := e.capital (rep ⟨_, _, _, g.grant⟩ e)
    h.estimate g (e.spare h.launch g) (e.quiet g.cap) (h.settle (e.balance h))

/-! ## Reserves -/

open Fuse

lemma Equipment.repertory
    (e : Equipment o j) (r : Round o j)
    (muster : Muster o Show.Valid) (coal : Coal o)
    (inn : Inn o) :
    Repertory r := by
  have hr := r.grant.stars
  have base := (e.sounding r).incumbent
  constructor
  · intro d p
    have date := d.property
    have quote := muster.wage r.grant.pos date base (hr.good date)
      (hr.night date) ⟨_, hr.price date⟩
    have muffin := inn.wage r.grant.pos date (hr.good date) (hr.night date) base
    obtain ⟨t, w, lift, -, total, why⟩ := quote.split p
    have exp (x) : Explained o (.play (.star d p)) (w x) := by
      intro ne
      obtain ⟨k, hk, hk'⟩ := why x ne
      rw [hk']
      exact ⟨_, .play (star_trace d p (hr.night date hk).1), muffin.spent hk⟩
    exact ⟨t, w, ⟨fun x => (e.explained_light (exp x)).1, lift⟩, total.symm, exp⟩
  · intro short d k
    have date := d.property
    have clean := coal.wage r.grant.pos date base (hr.good date)
      (hr.night date) ⟨_, hr.price date⟩ (hr.hollow date)
    cases short
    · rw [Mask.eq_full (by intro h; cases h) k]
      exact clean.2
    · obtain ⟨p, rfl⟩ := Mask.skip_bijective.surjective k
      exact clean.1 p

/-! ## Honesty supplies the resources -/

omit [Size] [Socket] in
lemma scale (b : Book) (j : ℕ) : Scale b j where
  positive := by eprice [b.yr.pos]

omit [Socket] in
lemma volume (scene : Fuse.Scene o) : Price (-b.tiny) (tabCard (Tx o)) := by
  have h := scale b 0
  unfold Tx
  rw [tabCard_prod]
  exact ((price_session h.positive scene.venue.toSheetOK).mul
    (price_tags h.positive)).mono h.tiny_cards

end

section

open ZoomCalc Place Aurora

variable [Request] [Design] [Forecast] [E.Size] [Place.Socket] [Charter]
open Elastic Elastic.Symbol G.Head

variable [Touch.Battery]
variable [FrameTheory] [Flute] [Boards] [Quill] [Wicket] [Ingot]
variable [Binder]
variable [KettleTheory] [Archery] [ClaspTheory]

section

variable [Zoom] {i : G.Issue} {z : Slip} {o : Office (.openSet i.y i.h)}
variable (h : Office.Honest i z o)
include h

lemma equipment
    {j} (pos : 0 < j) (last : j ≤ Rung.steps (Book.openSet i.y i.h).page) :
    Equipment o j := by
  have valid := Age.wage_valid pos last true
  have stage_ok : (stage o j).Valid := valid.showing (scale _ j).positive _
  exact {
    toScale := scale _ _
    clasp := h.clasp
    latch := h.clasp.latch valid rfl
    stock := KettleTheory.stock h
    tier := ⟨valid, pos, last⟩
    fee := by
      rw [handle, h.guide.width]
      change _ ≤ i.y.f * i.y.page.v 222.28
      eprice [i.y.pos]
    volume := volume (KettleTheory.scene h)
    licence := h.licence
    kettle := KettleTheory.kettle h stage_ok (by intro h; cases h)
    thermal := h.thermal stage_ok trivial (by intro h; cases h)
    bridge := KettleTheory.bridge h pos last
  }

end

theorem arcadia [GenericTheory] [Bylaw] [MusterTheory] [HourTheory] : Arcadia where
  appraisal h := equipped (equipment h) (fun r e =>
    e.repertory r (MusterTheory.muster h) (HourTheory.coal h) (Bylaw.inn h))

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Appraiser.arcadia

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Appraiser
