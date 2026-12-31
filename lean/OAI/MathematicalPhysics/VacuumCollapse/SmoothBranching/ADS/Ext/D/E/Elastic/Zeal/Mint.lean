module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Zeal.Bill
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.ClaspLatch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorJSysTabCount

/-!
# Splitting and collecting bills

We are going to attain bills by addition of real payments. Some more
functions give *complex* payments which we can add to their companions
and then collect off tables. All this has to preserve strict spectral
and choke support properties.

Here too: we may focus on bills even of single rays. The splitting
principle keeps fragile price estimates exactly in the channels where
we'll allow for them.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Zeal

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Place Engine Engine.Kiln
open scoped ZoomCalc.Tablet

-- For projections from IsLinearMap.

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

variable [Request] [Design] [Forecast] [E.Size] [Zoom]

/-! ## Collecting -/
section
variable {m : Menu} {σ R : Type} [Reps σ R] [Tabular σ] {p q : ℝ}

theorem price_companion {f : Packet m} (hp : Price q f) : Price q (companion f) :=
  fun a z i j => Price.conj (hp a z i j)

theorem collected_add (f g : σ → Packet m) :
    collected (f + g) = collected f + collected g := by
  rw [collected, linear_packetSum.map_add, linear_companion.map_add, add_add_add_comm]
  rfl

theorem real_collected (f : σ → Packet m) :
    companion (collected f) = collected f := by
  rw [collected, linear_companion.map_add, companion_companion, add_comm]

variable [GenericTheory] {f : σ → Packet m}

theorem price_packetSum (hc : Price p (tabCard σ)) (hf : LiftsPacket f) (hp : Price q f) :
    Price (p + q) (packetSum f) :=
  fun a z => price_tabInt hc
    ((LiftsOn.id.pair (.const (a,z))).post hf) (fun i => hp i a z)

theorem price_collected (hc : Price p (tabCard σ)) (hf : LiftsPacket f) (hp : Price q f) :
    Price (p + q) (collected f) :=
  let h := price_packetSum hc hf hp
  h.add (price_companion h)
end

variable [Place.Socket] {b : Book} {o : Office b} {j : ℕ}

/-! ## Complex closure -/

/-- Like `Bill`, without reality. -/
structure ComplexBill (o : Office b) (j : ℕ) (f : Packet b.page) : Prop where
  cabin : Cabin o (.wage j true) f
  supp {a z} : f a z ≠ 0 → Age.Choke o.a j z.2
  shape : tt o f = f
  host : keep (.host j) f = f
  offset : off o f = f

variable {f g : Packet b.page}

theorem Bill.complex (hf : Bill o j f) : ComplexBill o j f :=
  ⟨hf.cabin, hf.supp, hf.tt, hf.host, hf.off⟩

theorem ComplexBill.bill (hf : ComplexBill o j f) (hr : companion f = f) : Bill o j f :=
  ⟨hf.cabin, hf.supp, hf.shape, hf.host, hf.offset, hr⟩

variable (h : Latch o (.wage j true))
include h

namespace ComplexBill

theorem zero : ComplexBill o j 0 :=
  ⟨h.zero, fun he => (he rfl).elim, tt_zero _, keep_zero _, off_zero _⟩

theorem add (hf : ComplexBill o j f) (hg : ComplexBill o j g) :
    ComplexBill o j (f + g) where
  cabin := h.add hf.cabin hg.cabin
  supp {a z} he := by
    by_cases e : f a z = 0
    · simp only [Pi.add_apply, e, zero_add] at he
      exact hg.supp he
    · exact hf.supp e
  shape := by rw [(linear_tt _).map_add, hf.shape, hg.shape]
  host := by rw [(linear_keep _).map_add, hf.host, hg.host]
  offset := by rw [(linear_off _).map_add, hf.offset, hg.offset]

theorem smul (hf : ComplexBill o j f) (c : KC) : ComplexBill o j (c • f) where
  cabin := h.smul hf.cabin c
  supp {a z} he := hf.supp (a := a) (by
    intro e
    simp only [Pi.smul_apply, e, smul_zero, ne_eq, not_true_eq_false] at he)
  shape := by rw [(linear_tt _).map_smul, hf.shape]
  host := by rw [(linear_keep _).map_smul, hf.host]
  offset := by rw [(linear_off _).map_smul, hf.offset]

theorem neg (hf : ComplexBill o j f) : ComplexBill o j (-f) := by
  simpa only [neg_one_smul] using hf.smul h (-1)

omit h in
private theorem stop_supp {L} (hf : ComplexBill o j f) (hl : Stop o (.wage j true) L)
    {a z} (hne : L f a z ≠ 0) : Age.Choke o.a j z.2 :=
  let ⟨_, w, ne⟩ := hl.origin hf.cabin hne
  hf.supp (z := (w, z.2)) ne

theorem twin (hf : ComplexBill o j f) : ComplexBill o j (companion f) where
  cabin := h.companion_law.closed hf.cabin
  supp := hf.stop_supp h.companion_law
  shape := by rw [h.tt_companion hf.cabin, hf.shape]
  host := by rw [← h.companion_keep hf.cabin, hf.host]
  offset := by rw [h.off_companion hf.cabin, hf.offset]

variable {σ R : Type} [Reps σ R] [Tabular σ] {u : σ → Packet b.page}

omit h in
private theorem stop_tab {L} (hl : Stop o (.wage j true) L)
    (hu : ∀ i, ComplexBill o j (u i)) (lf : LiftsPacket u)
    (fix : ∀ i, L (u i) = u i) : L (packetSum u) = packetSum u :=
  (hl.tab (fun i => (hu i).cabin) lf).trans (congrArg _ <| funext fix)

theorem tab (hu : ∀ i, ComplexBill o j (u i)) (lf : LiftsPacket u) :
    ComplexBill o j (packetSum u) where
  cabin := h.tab (fun i => (hu i).cabin) lf
  supp {a z} he := by
    by_contra hn
    exact he (tabInt_zero fun i => by_contra fun ne => hn ((hu i).supp ne))
  shape := stop_tab h.tt_law hu lf fun i => (hu i).shape
  host := stop_tab (h.keep_law _) hu lf fun i => (hu i).host
  offset := stop_tab h.off_law hu lf fun i => (hu i).offset

theorem cash_in (hu : ∀ i, ComplexBill o j (u i)) (lf : LiftsPacket u) :
    Bill o j (collected u) :=
  let e := tab h hu lf
  (e.add h (e.twin h)).bill (real_collected u)

theorem keep_collection (hu : ∀ i, ComplexBill o j (u i)) (lf : LiftsPacket u)
    {k} (hk : ∀ i, keep k (u i) = u i) : keep k (collected u) = collected u := by
  rw [collected, (linear_keep _).map_add, ← h.companion_keep (tab h hu lf).cabin,
    stop_tab (h.keep_law _) hu lf hk]

theorem part (hf : ComplexBill o j f) (k) : ComplexBill o j (keep k f) where
  cabin := (h.keep_law _).closed hf.cabin
  supp := hf.stop_supp (h.keep_law _)
  shape := by rw [h.tt_keep hf.cabin, hf.shape]
  host := by rw [h.keep_comm hf.cabin, hf.host]
  offset := by rw [h.off_keep hf.cabin, hf.offset]

/-- The spectral fields need not be checked separately for a core bill. -/
theorem of_core (cab : Cabin o (.wage j true) f)
    (supp : ∀ {a z}, f a z ≠ 0 → Age.Choke o.a j z.2)
    (core : keep .core f = f) (offset : off o f = f) : ComplexBill o j f where
  cabin := cab
  supp := supp
  shape := by rw [← core, h.tt_keep cab, h.keep_core_tt cab]
  host := h.keep_of cab core fun _ h' => .inl h'
  offset := offset

end ComplexBill

namespace Bill

theorem zero : Bill o j 0 := (ComplexBill.zero h).bill companion_zero

theorem add (hf : Bill o j f) (hg : Bill o j g) : Bill o j (f + g) :=
  (hf.complex.add h hg.complex).bill (by rw [linear_companion.map_add, hf.real, hg.real])

theorem neg (hf : Bill o j f) : Bill o j (-f) :=
  (hf.complex.neg h).bill (by rw [linear_companion.map_neg, hf.real])

theorem sub (hf : Bill o j f) (hg : Bill o j g) : Bill o j (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add h (hg.neg h)

theorem part (hf : Bill o j f) (k) : Bill o j (keep k f) :=
  (hf.complex.part h k).bill (by rw [h.companion_keep hf.cabin, hf.real])

theorem middle (hf : Bill o j f) : Bill o j (center f) :=
  (ComplexBill.of_core h (h.center_law.closed hf.cabin)
    (hf.complex.stop_supp h.center_law) (h.keep_core_center hf.cabin)
    (by rw [← h.center_off hf.cabin, hf.off])).bill (by rw [← center_companion, hf.real])

end Bill

/-! ## Splitting

`Earns` is phrased using a projection covering all the veteran
rays. This actually lets us work one ray at a time.
-/

/-- Ask this price on one ray: less on a fragile one. -/
def share (b : Book) (j : ℕ) (q : ℝ) (r : Ray b.page) : ℝ :=
  if r.node.date.val + 1 = j then q - b.pay j 0.2 else q

section
variable {q : ℝ} (hf : Bill o j f)
include hf

private theorem high_part (pe : Earns b j q f) {k : Kin b.page} (hk : k ⊆ .veteran j) :
    Price (q - handle o) (keep k f) := by
  have px := (h.keep_law k).price ((h.keep_law _).closed hf.cabin) pe.strong
  rwa [h.keep_inter hf.cabin, Set.inter_eq_self_of_subset_left hk] at px

private theorem induction (L : AddSubmonoid (Packet b.page)) {k : Kin b.page} (hk : k.Finite)
    (sing : ∀ c ∈ k, keep {c} f ∈ L) : keep k f ∈ L := by
  induction k, hk using Set.Finite.induction_on with
  | empty =>
    rw [h.keep_empty hf.cabin]
    exact L.zero_mem
  | @insert c k hc _ ih =>
    rw [← Set.singleton_union, h.keep_union hf.cabin _ _ (Set.disjoint_singleton_left.mpr hc)]
    exact L.add_mem (sing c (Set.mem_insert _ _)) (ih (fun d hd => sing d (.inr hd)))

omit h hf [E.Size] [Place.Socket] in
private theorem host_finite : (Kin.host (m := b.page) j).Finite :=
  (Set.finite_singleton Channel.base).union
    ((Set.finite_range Channel.ray).subset fun _ ⟨r, e, _⟩ => ⟨r, e.symm⟩)

/-- To capture a bill in an additive payment set it suffices to
capture core and single-ray bills separately, allowing one handle
fee on each piece. -/
theorem by_parts {L : AddSubmonoid (Packet b.page)} (pe : Earns b j q f)
    (base : ∀ {g}, Bill o j g → keep .core g = g → Price (q - handle o) g → g ∈ L)
    (ray : ∀ (r : Ray b.page), r.node.date.val < j →
      ∀ {g}, Bill o j g → keep (.singleton r) g = g →
        Price (share b j q r - handle o) g → g ∈ L) :
    f ∈ L := by
  rw [← hf.host]
  refine induction h hf L host_finite ?_
  rintro c (hc | ⟨r, rfl, hj⟩)
  · obtain rfl : c = .base := hc
    exact base (hf.part h _) (h.keep_keep hf.cabin _) (high_part h hf pe (fun _ e => .inl e))
  · refine ray r hj (hf.part h _) (h.keep_keep hf.cabin _) ?_
    unfold share
    split
    · exact (h.keep_law _).price hf.cabin pe.weak
    · exact high_part h hf pe fun _ e => .inr ⟨r, e, by omega⟩
end

/-! ## From packed sessions

At the pure base label we have a simple source of complex bills:
packed transactions themselves. Check through seat prices;
the positivity here is positivity of the cash *digit*, so that
we really are off the axle.
-/

section
variable {p : Pod o.toJar}

omit h in
theorem packed_supp {l} (hf : Packs o p l f) (pin : Pin o p)
    (latch : Latch o p.age) {a z} (hne : f a z ≠ 0) :
    Age.Choke o.a p.n.date.val z.2 := by
  by_contra hn
  apply hne
  refine zero_of_price fun q => ?_
  rw [← add_sub_cancel_right q (handle o)]
  exact latch.here hf.cabin z.2 _ (fun a θ l' hl => by
    rw [show f.seats (a, θ, z.2) l' = 0 from
      by_contra fun ne => hn (pin.choke (d := (a, θ, z.2)) (hf.supp hl ne).2)]
    exact .zero) a z.1

omit h in
theorem packed_core (latch : Latch o p.age) (hf : Packs o p 0 f) : keep .core f = f := by
  refine (latch.keep_eq hf.cabin _).mpr fun d l hl hne => ?_
  rw [(hf.supp hl hne).1]
  change channel (0 : Place.Code b.page K) = .base
  exact ite_eq_left rfl

omit h in
theorem packed_bill (latch : Latch o p.age) (pin : Pin o p)
    (hp : p.ζ ≠ 0) (hf : Packs o p 0 f) : ComplexBill o p.n.date.val f := by
  have core := packed_core latch hf
  refine ComplexBill.of_core latch hf.cabin (packed_supp hf pin latch) core ?_
  rw [latch.off_pure hf.cabin pin.right.int hf.tone, ite_eq_right hp]
  exact latch.keep_of hf.cabin core fun _ he => .inl he

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Zeal
