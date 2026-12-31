module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.MusterAPI

/-!
# Collecting chips

Counting argument towards `Muster`. We provide a table of keys for the
single-placement FOIL expansion. Then if only coherent tuples can
produce nonzero responses, derive a total law by reindexing. We
include regularity versions that don't need the last coherence
step: here it is important that liftability still holds for the chip
function on the *whole lattice*.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Muster

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Place Aurora
open J (Zed)
open scoped Classical ZoomCalc.Tablet

variable [Request] [Design] [Forecast] [Zoom] {b : Book} {a : Atlas b}

/-! ## Digit and key tables -/

def radius (b : Book) : Zed := Zed.floor (mon (-b.i 3 - 1)) + 1

abbrev Deck (b : Book) := Chit b.page (radius b).set

def reveal (x : Deck b) : Chit b.page K := fun d => (x d).val.val

private theorem reveal_inj : Function.Injective (reveal (b := b)) :=
  fun _ _ h => funext fun d => Subtype.ext (Zed.val_injective (congrFun h d))

private theorem reveal_lift : Lifts (reveal (b := b)) :=
  .pi fun d => Zed.lifts_val_iff.mpr (LiftsOn.id.apply d).val

private theorem reveal_int (x : Deck b) : CartInt (reveal x) :=
  cartInt_pi.mpr fun d => cartInt_k.mpr (x d).val.int

private theorem reveal_range :
    Set.range (reveal (b := b)) =
      (gridBoxZ (fun _ => -(radius b).val) (fun _ => (radius b).val)).set := by
  ext x
  simp only [mem_gridBoxZ_set_pi, ← range_val_zed_set]
  constructor
  · rintro ⟨x, rfl⟩ d; exact ⟨x d, rfl⟩
  · intro hx
    choose y hy using hx
    exact ⟨y, funext hy⟩

private theorem reveal_of_price {x : Chit b.page K}
    (h : CartInt x ∧ Price (-b.i 3) x) : x ∈ Set.range (reveal (b := b)) := by
  rw [reveal_range]
  exact mem_gridBoxZ_set_pi.mpr fun d => mem_gridBoxZ_set_k.mpr
    ⟨cartInt_k.mp (cartInt_pi.mp h.1 d),
      abs_le.mp ((((h.2 d).high (sub_lt_self _ zero_lt_one)).abs_lt_mon).trans
        (K.lt_floor_add_one _)).le⟩

/-- Table large enough for every placement, even stripped-down.
Also supplies digit vectors large enough for recoverable chips. -/
abbrev Leaf (a : Atlas b) := a.Cell × Ray b.page × Deck b

def key (l : Leaf a) : Stem a := (l.1, l.2.1, reveal l.2.2)

theorem key_inj : Function.Injective (key (a := a)) := fun _ _ h =>
  let h1 := congrArg Prod.fst h
  let h2 := congrArg (·.2.1) h
  let h3 := congrArg (·.2.2) h
  Prod.ext h1 (Prod.ext h2 (reveal_inj h3))

theorem key_lift : Lifts (key (a := a)) :=
  LiftsOn.id.fst.pair (LiftsOn.id.snd.fst.pair (LiftsOn.id.snd.snd.post reveal_lift))

theorem key_int (l : Leaf a) : CartInt (key l).x := reveal_int _

section
variable {I : Finset Part} {F : Batch a}

structure Booked (F : Batch a) : Prop where
  fits {i k} : F i k ≠ 0 → k ∈ Set.range key
  guard {I : Finset Part} : Fintype.card Part ≤ I.card + 1 →
    ∀ {c} {h : Ask b.page} {x}, h.node.Dated x → (∀ i ∈ I, F.strike c h x i ≠ 0) →
    CartInt x ∧ Price (-b.i 3) x

theorem booked (hf : 0 < b.f) {j : Jar b} {s : Show j} (hs : s.Sound) {F : Batch j.a}
    (hF : ∀ i, s.Contract (F i)) : Booked F where
  fits {i k} ne := by
    obtain ⟨x, hx⟩ := reveal_of_price (placement_bound hf hs (hF i) ne)
    exact ⟨(k.1, k.2.1, x), Prod.ext rfl (Prod.ext rfl hx)⟩
  guard hI _ _ _ hx := chip_bound hf hs hF hI hx

/-! ## Tuple table and matching kernel -/

/-- Index of the independent expansion. Multiple parts, choosing
one placement each. -/
abbrev Slots (a : Atlas b) (I : Finset Part) := I → Leaf a

def Match (s : Slots a I) (c : a.Cell) (h : Ask b.page) (x : Chit b.page K) : Prop :=
  ∀ i : I, key (s i) = leg c h x i.1

private theorem Match.unique {s s' : Slots a I} {c h x} (m : Match s c h x)
    (m' : Match s' c h x) : s = s' :=
  funext fun i => key_inj ((m i).trans (m' i).symm)

section
variable {X R : Type} [Reps X R] {U : Set X}

theorem lifts_eqStem {k k' : X → Stem a} (h : LiftsOn k U) (h' : LiftsOn k' U)
    (i : ∀ v ∈ U, CartInt (k v).x) (i' : ∀ v ∈ U, CartInt (k' v).x) :
    LiftsOn (fun v => k v = k' v) U :=
  ((h.fst.eq h'.fst).and ((h.snd.fst.eq h'.snd.fst).and
    (h.snd.snd.eq_cartInt h'.snd.snd i i'))).congr fun _ _ => by
      simp only [Prod.ext_iff]

private theorem lifts_match {s : X → Slots a I} {c : X → a.Cell} {x : X → Chit b.page K}
    (hs : LiftsOn s U) (hc : LiftsOn c U) (h : Ask b.page) (hx : LiftsOn x U)
    (hi : ∀ v ∈ U, CartInt (x v)) :
    LiftsOn (fun v => Match (s v) (c v) h (x v)) U := by
  have : LiftsOn (fun v (i : I) => key (s v i) = leg (c v) h (x v) i.1) U := by
    refine .pi fun i => lifts_eqStem ((hs.apply i).post key_lift)
      (hc.pair ((LiftsOn.const _).pair ?_)) (fun _ _ => key_int _) ?_
    · apply LiftsOn.pi
      intro d
      simp only [Ray.cap_at]
      split
      · exact hx.apply d
      · exact .const _
    · intro v hv
      refine cartInt_pi.mpr fun d => ?_
      change CartInt ((h.hit i.1).cap _ _)
      rw [Ray.cap_at]
      split
      · exact cartInt_pi.mp (hi _ hv) d
      · exact .zero
  refine (this.eq (.const (fun _ => True))).congr fun _ _ => ?_
  exact propext (by simp only [funext_iff, eq_iff_iff, iff_true, Match])

omit [Request] [Design] [Forecast] [Zoom] in
private theorem dispatch {Y S ι : Type} [Reps Y S] [Fintype ι] [Reps ι ι] [StandardZ ι]
    {t : X → ι} (ht : LiftsOn t U) {g : ι → X → Y} (hg : ∀ i, LiftsOn (g i) U) :
    LiftsOn (fun v => g (t v) v) U :=
  let e := Fintype.equivFin ι
  have h : LiftsOn (fun v j => g (e.symm j) v) U := .pi fun _ => hg _
  (h.index (ht.standard e)).congr fun _ _ => by simp only [e.symm_apply_apply]

end

/-! ## Locality and regularity -/

variable {A R : Type}

/-- Locality at single placements. Only participants in I can matter,
and all must actually be used. -/
structure Cusp (F : Batch a) (I : Finset Part) [Zero A] (G : Batch a → A) : Prop where
  play {k} : G (F.chooseAt k) ≠ 0 → ∀ i ∈ I, F i (k i) ≠ 0
  congr {k k'} : (∀ i ∈ I, k i = k' i) → G (F.chooseAt k) = G (F.chooseAt k')

private theorem Cusp.matched [Zero A] {G : Batch a → A}
    (r : Cusp F I G) (hb : Booked F) {c h x} (ne : G (F.focus c h x) ≠ 0) :
    ∃ s : Slots a I, Match s c h x :=
  Classical.axiomOfChoice fun i => hb.fits (r.play (k := leg c h x) ne _ i.2)

def seatOf (I : Finset Part) [Nonempty I] (i : Part) : I :=
  if hi : i ∈ I then ⟨i, hi⟩ else Classical.ofNonempty

variable [Nonempty I]

omit [Forecast] [Zoom] in
theorem seatOf_self (i : I) : seatOf I i = i := dite_eq_left i.prop

/-- Extract the chosen keys from tuple table. Padded outside I,
arbitrarily but with good regularity. -/
def picks (s : Slots a I) (i : Part) : Stem a := key (s (seatOf I i))

def select (F : Batch a) (s : Slots a I) : Batch a := F.chooseAt (picks s)

private theorem Cusp.direct [Zero A] {G : Batch a → A} (r : Cusp F I G)
    {s : Slots a I} {c h x} (m : Match s c h x) :
    G (select F s) = G (F.focus c h x) :=
  r.congr (k := picks s) (k' := leg c h x) fun i hi => by
    simp only [picks, seatOf, hi, dite_true]
    exact m ⟨i, hi⟩

variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] [GenericTheory]

private theorem Cusp.recover {G : Batch a → A} (r : Cusp F I G) (hb : Booked F)
    (c : a.Cell) (h : Ask b.page) (x : Chit b.page K) :
    (∫ᶻ s : Slots a I, (if Match s c h x then G (select F s) else 0) ∂tabZ _) =
      G (F.focus c h x) := by
  by_cases hm : ∃ s : Slots a I, Match s c h x
  · obtain ⟨s, hs⟩ := hm
    rw [tabInt_single s (fun _ ne => ite_eq_right fun m => ne (m.unique hs)), ite_eq_left hs, r.direct hs]
  · exact (tabInt_zero fun _ => ite_eq_right fun m => hm ⟨_, m⟩).trans
      (not_ne_iff.mp fun ne => hm (r.matched hb ne)).symm

variable [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

/-- Recover liftability on the **whole** lattice. Also works with a jointly
liftable family of readouts. -/
theorem lifts_focus {X S : Type} [Reps X S] {U : Set X} (hb : Booked F) {c : X → a.Cell}
    (hc : LiftsOn c U) (h : Ask b.page) {x : X → Chit b.page K}
    (hx : LiftsOn x U) (hi : ∀ v ∈ U, CartInt (x v))
    {G : X → Batch a → A} (r : ∀ v ∈ U, Cusp F I (G v))
    (l : LiftsOn (fun z : X × Slots a I => G z.1 (select F z.2)) (U ×ˢ Set.univ)) :
    LiftsOn (fun v => G v (F.focus (c v) h (x v))) U := by
  have m : LiftsOn (fun z : X × Slots a I => Match z.2 (c z.1) h (x z.1)) (U ×ˢ Set.univ) :=
    lifts_match LiftsOn.id.snd (hc.comp LiftsOn.id.fst (fun _ hz => hz.1)) h
      (hx.comp LiftsOn.id.fst (fun _ hz => hz.1)) (fun _ hz => hi _ hz.1)
  exact (LiftsOn.tabIntOn
    (p := fun v s => if Match s (c v) h (x v) then G v (select F s) else 0)
    (m.if_then_else l (.const _))).congr fun v hv => (r v hv).recover hb _ _ _

variable [IntegrationTheory] {ι : Type} {G : Batch a → A}

private theorem grid_from_tab {g : Chit b.page K → A}
    (h : LiftsOn g gridZ.set)
    (cap : ∀ x, g x ≠ 0 → x ∈ Set.range (reveal (b := b))) :
    IntegrableZ g gridZ ∧ (∫ᶻ u : Deck b, g (reveal u) ∂tabZ _) = integralZ gridZ g := by
  constructor
  · refine ⟨h, Set.range (reveal (b := b)), ?_, ?_, fun x _ => cap x⟩
    · rw [← Set.image_univ]
      exact compactZ_tabular.image reveal_lift
    · rintro _ ⟨u, rfl⟩
      exact reveal_int u
  · refine (tabInt_gridBox reveal_lift reveal_inj reveal_range
      (h.mono fun _ hx => hx.1)).trans (gridZ_eq_gridBoxZ h ?_).symm
    simpa only [← reveal_range] using (fun x (_ : CartInt x) => cap x)

/-- Result of FOIL: locality and total law at tuple level. -/
structure Expansion (F : Batch a) (I : Finset Part) [Nonempty I] (G : Batch a → A)
    : Prop extends Cusp F I G where
  lifts : Lifts (fun s : Slots a I => G (select F s))
  total : G F = ∫ᶻ s : Slots a I, G (select F s) ∂tabZ _

private abbrev Thick (F : Batch a) (I : Finset Part) (G : Batch a → A) : Prop :=
  ∀ k, G (F.chooseAt k) ≠ 0 → Fintype.card Part ≤ I.card + 1

private abbrev DeckTotal (F : Batch a) (P : ι → Ask b.page) (G : Batch a → A) : Prop :=
  ∀ t c, (∫ᶻ u : Deck b, chipValue F P G t c (reveal u) ∂tabZ _) =
    integralZ gridZ (chipValue F P G t c)

private theorem Expansion.tally (h : Expansion F I G) (hb : Booked F) (P : ι → Ask b.page)
    (ht : Thick F I G) :
    Values F I P G ∧ DeckTotal F P G := by
  have cap {t c x} (hx : (P t).node.Dated x) (ne : G (F.focus c (P t) x) ≠ 0) :
      CartInt x ∧ Price (-b.i 3) x :=
    hb.guard (ht (leg c (P t) x) ne) hx (h.play (k := leg c (P t) x) ne)
  have lift d :
      LiftsOn (fun z : a.Cell × Chit b.page K => G (F.focus z.1 d z.2)) {z | CartInt z.2} :=
    lifts_focus hb LiftsOn.id.fst d LiftsOn.id.snd (fun _ hz => hz)
      (fun _ _ => h.toCusp) (LiftsOn.id.snd.post h.lifts)
  have masked t : LiftsOn (Function.uncurry (chipValue F P G t)) {z | CartInt z.2} :=
    (lifts_dated _ LiftsOn.id.snd (fun _ hz => hz)).if_then_else (lift _) (.const _)
  have inner t c : IntegrableZ (chipValue F P G t c) gridZ ∧
      (∫ᶻ u : Deck b, chipValue F P G t c (reveal u) ∂tabZ _) =
        integralZ gridZ (chipValue F P G t c) := by
    refine grid_from_tab ((masked t).comp ((LiftsOn.const c).pair .id) (fun _ hx => hx))
      fun x ne => ?_
    unfold chipValue at ne
    split at ne
    · exact reveal_of_price (cap ‹_› ne)
    · exact (ne rfl).elim
  refine ⟨⟨h.play, cap, lift, masked, fun t c => (inner t c).1, ?_⟩, fun t c => (inner t c).2⟩
  intro t
  exact (LiftsOn.tabInt (p := fun c u => chipValue F P G t c (reveal u))
    ((masked t).comp (LiftsOn.id.fst.pair (LiftsOn.id.snd.post reveal_lift))
      (fun _ _ => reveal_int _))).congr fun c _ => (inner t c).2

theorem Expansion.values (h : Expansion F I G) (hb : Booked F) (P : ι → Ask b.page)
    (hI : Fintype.card Part ≤ I.card + 1) :
    Values F I P G :=
  (h.tally hb P (fun _ _ => hI)).1

/-! ## Collect responses by dated chips -/

private abbrev CardTable (a : Atlas b) (ι : Type) := ι × a.Cell × Deck b

private abbrev CardValue (F : Batch a) (P : ι → Ask b.page) (G : Batch a → A)
    (j : CardTable a ι) :=
  chipValue F P G j.1 j.2.1 (reveal j.2.2)

-- Include the size test /even in the relation/, keeping it
-- a partial bijection even when the response must vanish.

private abbrev Rel' (s : Slots a I) (h : Ask b.page) (c : a.Cell) (x : Chit b.page K) : Prop :=
  Fintype.card Part ≤ I.card + 1 ∧ h.node.Dated x ∧ Match s c h x

private abbrev Rel (P : ι → Ask b.page) (s : Slots a I) (j : CardTable a ι) : Prop :=
  Rel' s (P j.1) j.2.1 (reveal j.2.2)

variable {P : ι → Ask b.page} [Fintype ι] [Reps ι ι] [StandardZ ι] [Tabular ι]

omit [Nonempty ↥I] [IntegrationTheory] in
private theorem deck_sum (h : Values F I P G) (hd : DeckTotal F P G) :
    integralZ (tabZ _) (CardValue F P G) =
      ∑ t, ∫ᶻ c, (∫ᶻ x, chipValue F P G t c x ∂gridZ) ∂tabZ _ := by
  have l t : Lifts (fun v : a.Cell × Deck b => CardValue F P G (t, v)) :=
    (h.masked t).comp (LiftsOn.id.fst.pair (LiftsOn.id.snd.post reveal_lift))
      (fun _ _ => reveal_int _)
  have r : Lifts (CardValue F P G) :=
    dispatch LiftsOn.id.fst (g := fun t j => CardValue F P G (t, j.2))
      fun t => LiftsOn.id.snd.post (l t)
  rw [tabInt_prod r, tabInt_fintype]
  exact Finset.sum_congr rfl fun t _ =>
    (tabInt_prod (l t)).trans (tabInt_congr (hd t))

omit [Nonempty ↥I] [IntegrationTheory] [GenericTheory] [Tabular ι] in
private theorem rel_lift :
    Lifts (Function.uncurry (Rel P) : Slots a I × CardTable a ι → Prop) := by
  refine dispatch LiftsOn.id.snd.fst
    (g := fun t (v : Slots a I × CardTable a ι) => Rel' v.1 (P t) v.2.2.1 (reveal v.2.2.2))
    fun t => ?_
  have hx : Lifts (fun v : Slots a I × CardTable a ι => reveal v.2.2.2) :=
    LiftsOn.id.snd.snd.snd.post reveal_lift
  exact (LiftsOn.const _).and
    ((lifts_dated _ hx (fun _ _ => reveal_int _)).and
      (lifts_match LiftsOn.id.fst LiftsOn.id.snd.snd.fst _ hx (fun _ _ => reveal_int _)))

/-- Reindex by chips, given that every nonzero term is coherent. -/
theorem Expansion.cash (h : Expansion F I G) (hb : Booked F) (hinj : Function.Injective P)
    (coherence : ∀ k, (∀ i ∈ I, F i (k i) ≠ 0) → G (F.chooseAt k) ≠ 0 →
      InTune I P k ∧ Fintype.card Part ≤ I.card + 1) :
    Cashed F I P G := by
  have ht : Thick F I G := fun k ne => (coherence k (h.play ne) ne).2
  obtain ⟨hv, hd⟩ := h.tally hb P ht
  refine ⟨hv, fun hI => h.total.trans (tabInt_zero fun s =>
    not_ne_iff.mp fun ne => hI.not_ge (ht (picks s) ne)), ?_⟩
  rw [h.total, ← deck_sum hv hd]
  refine tabInt_rel (p := Rel P) rel_lift h.lifts ?_ ?_ ?_ ?_ ?_
  · exact fun _ _ _ m n => m.2.2.unique n.2.2
  · intro s j j' m n
    obtain ⟨ec, eh, ex⟩ := legs_exact m.1 m.2.1 n.2.1
      (fun i hi => (m.2.2 ⟨i, hi⟩).symm.trans (n.2.2 ⟨i, hi⟩))
    exact Prod.ext (hinj eh) (Prod.ext ec (reveal_inj ex))
  · intro s j m
    exact (h.direct m.2.2).trans (ite_eq_left m.2.1).symm
  · -- Every nonzero tuple term comes from some chip.
    intro s hn
    apply not_ne_iff.mp
    intro ne
    have ne' : G (F.chooseAt (picks s)) ≠ 0 := ne
    obtain ⟨⟨t, c, x, hx, hm⟩, hI⟩ := coherence (picks s) (h.play ne') ne'
    have m : Match s c (P t) x := fun i => by
      simpa only [picks, seatOf_self] using hm i.1 i.2
    have v : G (F.focus c (P t) x) ≠ 0 := by rw [← h.direct m]; exact ne
    obtain ⟨u, rfl⟩ := reveal_of_price (hv.cap hx v)
    exact hn ⟨(t, c, u), hI, hx, m⟩
  · -- Conversely each nonzero chip term is a tuple term.
    rintro ⟨t, c, u⟩ hn
    change chipValue F P G t c (reveal u) = 0
    unfold chipValue
    split
    · rename_i hx
      apply not_ne_iff.mp
      intro ne
      obtain ⟨s, m⟩ := h.matched hb ne
      exact hn ⟨s, ht (leg c (P t) (reveal u)) ne, hx, m⟩
    · rfl

end

/-! ## Single placements and leaf decomposition -/

private theorem lifts_pin {j : Jar b} {s : Show j} {f : Kick j.a} (h : s.Call f)
    {X R : Type} [Reps X R] {U : Set X} {p q : X → Stem j.a} {z : X → KV 4}
    (hp : LiftsOn p U) (hq : LiftsOn q U) (hz : LiftsOn z U)
    (ip : ∀ x ∈ U, CartInt (p x).x) (iq : ∀ x ∈ U, ∀ i, IntK ((q x).x i)) :
    LiftsOn (fun x => (Pi.single (p x) (f (p x)) : Kick j.a) (q x) (z x)) U := by
  have l := lifts_eqStem hq hp
    (fun x hx => cartInt_pi.mpr fun i => cartInt_k.mpr (iq x hx i)) ip
  refine (l.if_then_else (h.setUp.lift.comp (hq.pair hz) (fun _ hx => iq _ hx))
    (.const 0)).congr fun x _ => ?_
  simp only [Pi.single_apply]
  split
  · rename_i e; rw [e]
  · rfl

theorem pin_call {j : Jar b} {s : Show j} {f : Kick j.a} (h : s.Call f) (k) :
    s.Call (Pi.single k (f k)) := by
  have ne {l} (hn : (Pi.single k (f k) : Kick j.a) l ≠ 0) : f l ≠ 0 := by
    rw [Pi.single_apply] at hn
    split at hn
    · subst l; exact hn
    · exact (hn rfl).elim
  refine ⟨⟨fun hn => h.setUp.fit (ne hn), ?_, ?_⟩, fun hn => h.fare (ne hn)⟩
  · intro c r x
    rw [Pi.single_apply]
    split
    · subst k; exact h.setUp.shape ..
    · exact .zero
  · by_cases e : f k = 0
    · rw [e, Pi.single_zero]
      exact .const _
    · exact lifts_pin h (.const _) LiftsOn.id.fst LiftsOn.id.snd
        (fun _ _ => cartInt_pi.mpr fun i => cartInt_k.mpr ((h.setUp.fit e).budget.int i))
        (fun _ hz => hz)

theorem pin_contract {j : Jar b} {s : Show j} {f : Kick j.a} (h : s.Contract f)
    (cellar : s.cellar ≠ none) (k) : s.Contract (Pi.single k (f k)) :=
  ⟨pin_call h.call k, fun e => (cellar e).elim⟩

def piece (f : Kick a) (l : Leaf a) : Kick a :=
  Pi.single (key l) (f (key l))

theorem lifts_piece {j : Jar b} {s : Show j} {f : Kick j.a} (h : s.Call f) :
    LiftsOn (fun p : Leaf j.a × Stem j.a × KV 4 => piece f p.1 p.2.1 p.2.2)
      {p | ∀ i, IntK (p.2.1.x i)} :=
  lifts_pin h (LiftsOn.id.fst.post key_lift) LiftsOn.id.snd.fst LiftsOn.id.snd.snd
    (fun _ _ => key_int _) (fun _ hz => hz)

theorem Booked.sum_piece [GenericTheory] {F : Batch a} (hb : Booked F) (i) :
    (fun k z => ∫ᶻ l, piece (F i) l k z ∂tabZ _) = F i := by
  funext k z
  unfold piece
  by_cases m : k ∈ Set.range key
  · obtain ⟨l, rfl⟩ := m
    rw [tabInt_single l, Pi.single_eq_same]
    intro l' ne
    rw [Pi.single_eq_of_ne (key_inj.ne ne.symm)]
    rfl
  · have e : F i k = 0 := not_ne_iff.mp fun ne => m (hb.fits ne)
    rw [e]
    exact tabInt_zero fun l => by
      rw [Pi.single_eq_of_ne (fun e => m ⟨l, e.symm⟩)]
      rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Muster
