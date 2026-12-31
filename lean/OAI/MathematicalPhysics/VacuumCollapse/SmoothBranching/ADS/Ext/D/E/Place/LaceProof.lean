module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Lace

/-!
# Packet combinatorics proofs

The signed sum of all incidence rows in a cloth (rows minus columns) is zero, so
there is a gauge freedom (per cloth) when writing anything as a linear combination.
We'll give a certificate of uniqueness up to gauge, even on restricted sets of
legs (and with equations removed), based on connectivity within each cloth.

* Use on thin slices (two adjacent diagonals suffice for each cloth), over a
  certain quotient group, to get full rank with integer solution operator.
* Use on the complement of a small set, after discarding the worst-hit edge,
  to get sparse rigidity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

namespace Dim

open Finset

variable (d : Dim) {k : Kind} {A : Type} [AddCommGroup A]

/-! ## Cloth gauge -/

abbrev row (f : d.Fiber k) (i : d.Part) := d.stitch f (false, i)
abbrev col (f : d.Fiber k) (j : d.Part) := d.stitch f (true, j)

/-- Assign a coefficient to all rows and its negative to all columns. -/
def gauge (μ : d.Fiber k → A) (e : d.Edge k) : A :=
  ∑ f, ∑ i, ((if e = d.row f i then μ f else 0) - if e = d.col f i then μ f else 0)

lemma gauge_row (μ : d.Fiber k → A) (f : d.Fiber k) (i : d.Part) :
    d.gauge μ (d.row f i) = μ f := by
  simp [gauge, row, col, stitch_inj, ite_and]

lemma gauge_col (μ : d.Fiber k → A) (f : d.Fiber k) (j : d.Part) :
    d.gauge μ (d.col f j) = -μ f := by
  simp [gauge, row, col, stitch_inj, ite_and]

lemma map_gauge {B : Type} [AddCommGroup B] (g : A →+ B) (μ : d.Fiber k → A) (e : d.Edge k) :
    g (d.gauge μ e) = d.gauge (g ∘ μ) e := by
  simp only [gauge, map_sum, map_sub, apply_ite g, map_zero, Function.comp_apply]

lemma gauge_sum {B : Type} [AddCommGroup B] (μ : d.Fiber k → A)
    (g : d.Edge k → A →+ B) (h : ∀ x, d.Balanced (fun e => g e x)) :
    ∑ e, g e (d.gauge μ e) = 0 := by
  simp only [gauge, map_sum]
  rw [sum_comm]
  refine sum_eq_zero fun f _ => ?_
  rw [sum_comm]
  simp only [map_sub, apply_ite (g _), map_zero, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]
  exact sub_eq_zero.mpr (h _ f)

lemma load_gauge (μ : d.Fiber k → A) (v : d.Leg k) :
    d.load (d.gauge μ) v = 0 := by
  let g (e : d.Edge k) : A →+ A := if d.On e v then .id A else 0
  have hg e x : g e x = if d.On e v then x else 0 := by unfold g; split <;> rfl
  simpa only [load, hg] using d.gauge_sum μ g (fun x => by simp only [hg]; exact d.balanced_bit v x)

lemma load_sub_gauge (μ : d.Fiber k → A) (z : d.Edge k → A) (v : d.Leg k) :
    d.load (z - d.gauge μ) v = d.load z v := by
  calc
    _ = d.load z v - d.load (d.gauge μ) v := by
      rw [load, load, load, ← sum_sub_distrib]
      refine sum_congr rfl (fun e _ => ?_)
      split
      · rfl
      · simp
    _ = _ := by rw [load_gauge, sub_zero]

/-! ## Local structure at legs -/

/-- Non-cloth equation. -/
def Special (e : d.Edge k) : Prop := k = .cut ∨ k = .star ∨ d.Feature e

lemma special_or_stitch (e : d.Edge k) :
    d.Special e ∨ ∃ f : d.Fiber k, ∃ s, d.stitch f s = e := by
  refine or_iff_not_imp_left.mpr ?_
  simp only [Special, not_or]
  exact fun ⟨h, h', h''⟩ => d.edge_fill e h h' h''

lemma special_unique {e e' : d.Edge k} {p : d.Part}
    (he : d.Special e) (he' : d.Special e') (h : d.hit e p = d.hit e' p) :
    e = e' := by
  rcases he with rfl | rfl | he
  · exact congrArg Prod.fst h
  · cases e; cases e'; rfl
  obtain rfl := d.feature_kind he
  rcases he' with _ | _ | he'
  · contradiction
  · contradiction
  obtain ⟨b, rfl⟩ := d.feature_pair.mp he
  obtain ⟨b', rfl⟩ := d.feature_pair.mp he'
  have : b = b' := congrArg (fun x => x.1.1) h
  rw [this]

/-- Except possibly here, cloth legs aren't shared with special edges. -/
def spot : {k : Kind} → d.Fiber k → d.Part
  | .pair => Prod.snd
  | _ => fun _ => 0

lemma spot_of_special {e : d.Edge k} {p : d.Part} {f : d.Fiber k} {x : d.Point}
    (he : d.Special e) (h : d.hit e p = d.patch f x) :
    p = d.spot f := by
  rcases he with rfl | rfl | he
  · cases f
  · cases f
  obtain rfl := d.feature_kind he
  obtain ⟨b, rfl⟩ := d.feature_pair.mp he
  exact congrArg (fun x => x.1.2) h

lemma patch_eq_row (f : d.Fiber k) (i j : d.Part) :
    d.patch f (i, j) = d.hit (d.row f i) (i + j) := by
  rw [row, hit_stitch]
  simp [atStripe]

lemma patch_eq_col (f : d.Fiber k) (i j : d.Part) :
    d.patch f (i, j) = d.hit (d.col f j) (i + j) := by
  rw [col, hit_stitch]
  simp [atStripe]

lemma on_pure {f : d.Fiber k} {i j : d.Part} (hp : i + j ≠ d.spot f) (e : d.Edge k) :
    d.On e (d.patch f (i, j)) ↔ e = d.row f i ∨ e = d.col f j := by
  constructor
  · rw [On, part_patch]
    intro h
    rcases d.special_or_stitch e with he | ⟨f', ⟨b, i'⟩, rfl⟩
    · exact (hp (d.spot_of_special he h)).elim
    rw [hit_stitch, patch_inj] at h
    obtain ⟨rfl, hx⟩ := h
    cases b
    · obtain rfl : i' = i := congrArg Prod.fst hx
      exact .inl rfl
    · obtain rfl : i' = j := congrArg Prod.snd hx
      exact .inr rfl
  · rintro (rfl | rfl)
    · rw [patch_eq_row]; apply on_hit
    · rw [patch_eq_col]; apply on_hit

lemma contact (m : d.Mask k) {e : d.Edge k} (he : d.Special e) (ha : e ∉ m.dead)
    {p q : d.Part} (hne : p ≠ q) :
    d.hit e p ∈ m.safe ∨ d.hit e q ∈ m.safe := by
  have h (p : d.Part) (hb : d.hit e p ∉ m.safe) : ∃ e' ∈ m.dead, d.hit e p = d.hit e' p := by
    unfold Mask.safe at hb
    simp only [Set.mem_ofPred_eq, On, part_hit, not_forall, not_not] at hb
    obtain ⟨e', he', h⟩ := hb
    exact ⟨e', he', h.symm⟩
  by_contra! hn
  obtain ⟨e₁, h₁, hp⟩ := h p hn.1
  obtain ⟨e₂, h₂, hq⟩ := h q hn.2
  cases m with
  | clear => exact h₁
  | features =>
    obtain rfl := d.special_unique he (Or.inr (Or.inr h₁)) hp
    exact ha h₁
  | fiber f =>
    obtain ⟨s, rfl⟩ := h₁
    obtain ⟨t, rfl⟩ := h₂
    rw [hit_stitch] at hp hq
    exact hne ((d.spot_of_special he hp).trans (d.spot_of_special he hq).symm)
  | edge e' =>
    obtain rfl : e₁ = e' := h₁
    obtain rfl : e₂ = e₁ := h₂
    exact ha (d.linear hne hp hq)

/-! ## Connectivity certificate -/

/-- On legs in S: each cloth should connect its live stripes, even omitting
the possibly shared diagonal (`spot`). And each live special edge should have
at least two legs in S. -/
structure Weave (m : d.Mask k) (S : Set (d.Leg k)) : Prop where
  link (f : d.Fiber k) {B : Type} [Nonempty B] (x y : d.Part → B)
      (h : ∀ i j, d.row f i ∉ m.dead → d.col f j ∉ m.dead →
        i + j ≠ d.spot f → d.patch f (i, j) ∈ S → x i = y j) :
    ∃ b, (∀ i, d.row f i ∉ m.dead → x i = b) ∧ (∀ j, d.col f j ∉ m.dead → y j = b)
  meets (e : d.Edge k) (he : d.Special e) (ha : e ∉ m.dead) :
    ∃ p q, p ≠ q ∧ d.hit e p ∈ S ∧ d.hit e q ∈ S

variable {d} {m : d.Mask k} {S : Set (d.Leg k)}

/-- The coefficients are gauge, except on dead edges. -/
lemma Weave.rigid (w : d.Weave m S) (z : d.Edge k → A)
    (h : ∀ v ∈ S ∩ m.safe, d.load z v = 0) :
    ∃ μ, ∀ e, e ∉ m.dead → z e = d.gauge μ e := by
  have eq (f : d.Fiber k) (i j : d.Part) (hi : d.row f i ∉ m.dead) (hj : d.col f j ∉ m.dead)
      (hp : i + j ≠ d.spot f) (hs : d.patch f (i, j) ∈ S) :
      z (d.row f i) = -z (d.col f j) := by
    -- Use the selected leg.
    have hl := h _ ⟨hs, fun e he hon => by
      rcases (d.on_pure hp e).mp hon with rfl | rfl <;> contradiction⟩
    have legs : ({e | d.On e (d.patch f (i, j))} : Finset _) = {d.row f i, d.col f j} := by
      ext e; simp [d.on_pure hp]
    rw [load, ← sum_filter, legs, sum_pair (by simp [row, col, stitch_inj])] at hl
    exact eq_neg_of_add_eq_zero_left hl
  choose μ hr hc using fun f => w.link f (fun i => z (d.row f i)) (fun j => -z (d.col f j)) (eq f)
  have hs (f : d.Fiber k) (s : d.Stripe) (ha : d.stitch f s ∉ m.dead) :
      z (d.stitch f s) = d.gauge μ (d.stitch f s) := by
    rcases s with ⟨_ | _, i⟩
    · exact (hr f i ha).trans (d.gauge_row μ f i).symm
    · exact (neg_eq_iff_eq_neg.mp (hc f i ha)).trans (d.gauge_col μ f i).symm
  refine ⟨μ, fun e ha => ?_⟩
  rcases d.special_or_stitch e with he | ⟨f, s, rfl⟩
  swap; · exact hs f s ha
  -- A safe leg on this special edge sees only cloth edges besides it.
  obtain ⟨p, hp⟩ : ∃ p, d.hit e p ∈ S ∩ m.safe := by
    obtain ⟨p, q, hne, hp, hq⟩ := w.meets e he ha
    exact (d.contact m he ha hne).elim (fun h => ⟨p, hp, h⟩) (fun h => ⟨q, hq, h⟩)
  have hl := h _ hp
  rw [← d.load_sub_gauge μ, load, sum_eq_single_of_mem e (mem_univ e), ite_eq_left (d.on_hit e p)] at hl
  · exact sub_eq_zero.mp hl
  intro b _ hne
  split
  swap; · rfl
  rename_i hon
  rcases d.special_or_stitch b with hb | ⟨f, s, rfl⟩
  · rw [On, part_hit] at hon
    exact (hne (d.special_unique hb he hon)).elim
  · exact sub_eq_zero.mpr (hs f s (fun h => hp.2 _ h hon))

/-! ## Integer rank via the certificate -/

def columns (S : Set (d.Leg k)) : AddSubgroup (d.Edge k → ℤ) where
  carrier := {z | ∃ x, Function.support x ⊆ S ∧ d.bill x = z}
  zero_mem' := ⟨0, by simp, by funext; simp [bill]⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, (Function.support_add x y).trans (Set.union_subset hx hy), by
      funext; simp [bill, sum_add_distrib]⟩
  neg_mem' := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨-x, by rwa [Function.support_neg], by funext; simp [bill]⟩

def basis {I : Type} [DecidableEq I] (i j : I) : ℤ := if j = i then 1 else 0

lemma support_basis {I : Type} [DecidableEq I] (i : I) :
    Function.support (basis i) = {i} := by
  ext; simp [basis]

lemma bill_basis (v : d.Leg k) (e : d.Edge k) :
    d.bill (basis v) e = if d.On e v then 1 else 0 := by
  rw [bill_eq, sum_eq_single_of_mem v (mem_univ v)]
  · simp [basis]
  · intro b _ h; simp [basis, h]

lemma columns_rel (q : (d.Edge k → ℤ) →+ A) (hq : ∀ z ∈ columns S, q z = 0)
    (v : d.Leg k) (hv : v ∈ S) :
    d.load (q ∘ basis) v = 0 := by
  have h : d.bill (basis v) = ∑ e, if d.On e v then basis e else 0 := by
    funext e
    rw [bill_basis, Finset.sum_apply, sum_eq_single_of_mem e (mem_univ e)]
    · split <;> simp [basis]
    · intro b _ h; split <;> simp [basis, Ne.symm h]
  have hs : Function.support (basis v) ⊆ S := by simpa [support_basis] using hv
  simpa only [load, Function.comp_apply, map_sum, apply_ite q, map_zero] using hq _ ⟨basis v, hs, h⟩

/-- In the quotient by available columns, the edge basis vectors give a row
combination vanishing on available legs. Lift its gauge. -/
lemma Weave.gauge_lift (w : d.Weave m S) :
    ∃ μ, ∀ e, e ∉ m.dead → basis e - d.gauge μ e ∈ columns (S ∩ m.safe) := by
  let q := QuotientAddGroup.mk' (columns (S ∩ m.safe))
  obtain ⟨ν, hν⟩ := w.rigid _ (columns_rel q fun z => (QuotientAddGroup.eq_zero_iff z).mpr)
  choose μ hμ using fun f => QuotientAddGroup.mk'_surjective _ (ν f)
  refine ⟨μ, fun e ha => (QuotientAddGroup.eq_zero_iff _).mp ?_⟩
  have eq : q ∘ μ = ν := funext hμ
  change q _ = 0
  rw [map_sub, map_gauge, eq, sub_eq_zero]
  exact hν e ha

lemma Weave.strips (w : d.Weave m S) :
    ∃ r : d.Edge k → d.Leg k → ℤ,
      (∀ e, Function.support (r e) ⊆ S ∩ m.safe) ∧
      ∀ {B : Type} [AddCommGroup B] (y : d.Edge k → B), d.Balanced y →
        (∀ e ∈ m.dead, y e = 0) → d.bill (fun v => ∑ e, r e v • y e) = y := by
  obtain ⟨μ, hμ⟩ := w.gauge_lift
  have h (e) : ∃ x, Function.support x ⊆ S ∩ m.safe ∧
      (e ∉ m.dead → d.bill x = basis e - d.gauge μ e) := by
    by_cases he : e ∈ m.dead
    · exact ⟨0, by simp, fun hn => (hn he).elim⟩
    obtain ⟨x, hx, h⟩ := hμ e he
    exact ⟨x, hx, fun _ => h⟩
  choose r hs hr using h
  refine ⟨r, hs, ?_⟩
  intro B _ y hy h0
  funext b
  have hz : ∑ e, d.gauge μ e b • y e = 0 := by
    let g (e) : (d.Edge k → ℤ) →+ B :=
      { toFun := fun x => x b • y e
        map_zero' := zero_smul _ _
        map_add' := fun _ _ => add_smul .. }
    refine d.gauge_sum μ g (fun x f => ?_)
    dsimp only [g, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [← smul_sum, ← smul_sum, hy f]
  calc
    _ = ∑ e, d.bill (r e) b • y e := by rw [bill, sum_comm]; simp_rw [bill, sum_smul]
    _ = ∑ e, (basis e b - d.gauge μ e b) • y e := by
      refine sum_congr rfl fun e _ => ?_
      by_cases he : e ∈ m.dead
      · rw [h0 e he, smul_zero, smul_zero]
      rw [hr e he]; rfl
    _ = y b := by simp [sub_smul, sum_sub_distrib, hz, basis, ite_smul]

/-! ## Weaving on thin slices -/

variable {B : Type}

/-- A cycle is connected after losing any one link. -/
lemma cycle (x : d.Part → B) (a : d.Part) (h : ∀ i, i ≠ a → x i = x (i + 1)) :
    ∃ b, ∀ i, x i = b := by
  have walk (n : ℕ) (hn : n < d.order) : x (a + 1 + n) = x (a + 1) := by
    induction n with
    | zero => rw [Nat.cast_zero, add_zero]
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc, ← h, ih (Nat.lt_of_succ_lt hn)]
      intro he
      rw [add_assoc, add_comm 1, ← Nat.cast_succ, add_eq_left] at he
      have := ZMod.val_natCast_of_lt hn
      rw [he, ZMod.val_zero] at this
      contradiction
  exact ⟨_, fun i => by simpa using walk _ (i - (a + 1)).val_lt⟩

/-- The diagonals connect rows and live columns, even missing a column. -/
lemma double (x y : d.Part → B) (C : d.Part → Prop) (p c : d.Part)
    (hc : ∀ j, j ≠ c → C j)
    (h : ∀ i j, C j → (i + j = p ∨ i + j = p + 1) → x i = y j) :
    ∃ b, (∀ i, x i = b) ∧ ∀ j, C j → y j = b := by
  have step (i) (hi : i ≠ p - c) : x i = x (i + 1) := by
    have hj : C (p - i) := hc _ fun he => hi (by rw [← he, sub_sub_cancel])
    exact (h i _ hj (.inl (by simp))).trans (h _ _ hj (.inr (by abel))).symm
  obtain ⟨b, hb⟩ := cycle x _ step
  exact ⟨b, hb, fun j hj => (h (p - j) j hj (.inl (by simp))).symm.trans (hb _)⟩

lemma stripe_exception (f : d.Fiber k) (e : d.Edge k) :
    ∃ t, ∀ s, s ≠ t → d.stitch f s ≠ e := by
  by_cases he : ∃ s, d.stitch f s = e
  · obtain ⟨s, rfl⟩ := he
    exact ⟨s, fun t h he => h (d.stitch_inj.mp he).2⟩
  exact ⟨(true, 0), fun t _ ht => he ⟨t, ht⟩⟩

lemma stripe_status (m : d.Mask k) (f : d.Fiber k) :
    (∀ s, d.stitch f s ∈ m.dead) ∨ ∃ t, ∀ s, s ≠ t → d.stitch f s ∉ m.dead := by
  cases m with
  | clear => exact .inr ⟨(true, 0), fun _ _ h => h⟩
  | features => exact .inr ⟨(true, 0), fun _ _ => d.not_feature_stitch _ _⟩
  | fiber f' =>
    by_cases h : f' = f
    · subst f'; exact .inl (fun s => ⟨s, rfl⟩)
    right
    refine ⟨(true, 0), ?_⟩
    rintro s _ ⟨t, ht⟩
    exact h (d.stitch_inj.mp ht).1
  | edge e => exact .inr (stripe_exception f e)

/-- Parts contain adjacent diagonals even after forbidding any one part. -/
def Doubles (s : Finset d.Part) : Prop :=
  ∀ p, ∃ q, q ∈ s ∧ q + 1 ∈ s ∧ q ≠ p ∧ q + 1 ≠ p

lemma Doubles.weave {s : Finset d.Part} (hs : Doubles s) (m : d.Mask k) :
    d.Weave m {v | d.part v ∈ s} where
  link := by
    intro f B _ x y h
    obtain ⟨p, hp, hq, hpn, hqn⟩ := hs (d.spot f)
    have eq i j hi hj (hpq : i + j = p ∨ i + j = p + 1) : x i = y j :=
      h i j hi hj
        (hpq.elim (· ▸ hpn) (fun he => by rwa [he]))
        (by
          rw [Set.mem_ofPred_eq, part_patch, pointPart]
          change i + j ∈ s
          rcases hpq with he | he <;> rwa [he])
    rcases stripe_status m f with hd | ⟨⟨_ | _, c⟩, hd⟩
    · exact ⟨Classical.arbitrary B, fun _ hi => (hi (hd _)).elim, fun _ hj => (hj (hd _)).elim⟩
    · -- Maybe missing row; walk along columns instead.
      obtain ⟨b, hb, hb'⟩ := double y x (fun i => d.row f i ∉ m.dead) p c
        (fun _ hi => hd _ (by simpa))
        (fun j i hi he => (eq i j hi (hd _ (by simp)) (by rwa [add_comm])).symm)
      exact ⟨b, hb', fun j _ => hb j⟩
    · obtain ⟨b, hb, hb'⟩ := double x y (fun j => d.col f j ∉ m.dead) p c
        (fun _ hj => hd _ (by simpa)) (fun i j => eq i j (hd _ (by simp)))
      exact ⟨b, fun i _ => hb i, hb'⟩
  meets := by
    intro e _ _
    obtain ⟨p, hp, hq, -⟩ := hs 0
    exact ⟨p, p + 1, by simp, by simpa [part_hit], by simpa [part_hit]⟩

/-! ## Packing -/

structure Slice (t : Option d.Tag) (s : Finset d.Part) : Prop where
  doubles : Doubles s
  left : ∃ p ∈ s, p ∈ d.half
  right : ∃ p ∈ s, p ∉ d.half
  visible : ∀ p ∈ s, d.vis p t
  size : s.card ≤ 4

variable {t : Option d.Tag}

def Slice.bag {s : Finset d.Part} (hs : Slice t s) (k : Kind) : d.Bag k t where
  set := {v | d.part v ∈ s}
  visible v hv := hs.visible _ hv
  left := by
    obtain ⟨p, hp, h⟩ := hs.left
    exact ⟨d.hit (Classical.arbitrary _) p, by simpa [part_hit], by rwa [part_hit]⟩
  right := by
    obtain ⟨p, hp, h⟩ := hs.right
    exact ⟨d.hit (Classical.arbitrary _) p, by simpa [part_hit], by rwa [part_hit]⟩
  strips m := (hs.doubles.weave m).strips

lemma adjacent (s b : Finset d.Part) (h : b.card * 2 < s.card) :
    ∃ p ∈ s, Disjoint ({p, p + 1} : Finset _) b := by
  have hc := (card_union_le b (b.image (· - 1))).trans (Nat.add_le_add_left card_image_le _)
  obtain ⟨p, hp, hb⟩ := exists_mem_notMem_of_card_lt_card (hc.trans_lt (by omega : _ < s.card))
  refine ⟨p, hp, ?_⟩
  rw [disjoint_insert_left, disjoint_singleton_left]
  exact ⟨fun h => hb (mem_union_left _ h), fun h =>
    hb (mem_union_right _ (mem_image.mpr ⟨_, h, add_sub_cancel_right ..⟩))⟩

lemma slice (t : Option d.Tag) (s : Finset d.Part) (hs : s.card ≤ d.order / 6) :
    ∃ a, Slice t a ∧ Disjoint a s := by
  let b := s ∪ ({p | ¬ d.vis p t} : Finset _)
  have hb : b.card ≤ s.card + d.base :=
    (card_union_le ..).trans (Nat.add_le_add_left (d.hidden_vis t) _)
  have := d.big
  have := d.base_bound
  have two (p : d.Part) : #{p, p + 1} = 2 := card_pair (by simp)
  obtain ⟨p, hp, dp⟩ := adjacent d.half b (by rw [card_half]; omega)
  obtain ⟨q, hq, dq⟩ := adjacent d.halfᶜ (b ∪ {p, p + 1}) (by
    have h := card_union_le b {p, p + 1}
    rw [two] at h
    rw [card_compl, card_half, ZMod.card]
    omega)
  obtain ⟨dq, dpq⟩ := disjoint_union_right.mp dq
  have h := disjoint_union_left.mpr ⟨dp, dq⟩
  obtain ⟨h, hv⟩ := disjoint_union_right.mp h
  have here (r : d.Part) : r ∈ ({r, r + 1} : Finset _) := mem_insert_self ..
  have there (r : d.Part) : r + 1 ∈ ({r, r + 1} : Finset _) :=
    mem_insert_of_mem (mem_singleton.mpr rfl)
  refine ⟨_, ⟨?_, ⟨p, mem_union_left _ (here p), hp⟩,
    ⟨q, mem_union_right _ (here q), mem_compl.mp hq⟩, ?_, ?_⟩, h⟩
  · intro r
    by_cases hr : r ∈ ({p, p + 1} : Finset _)
    · have hn := disjoint_right.mp dpq hr
      exact ⟨q, mem_union_right _ (here q), mem_union_right _ (there q),
        ne_of_mem_of_not_mem (here q) hn, ne_of_mem_of_not_mem (there q) hn⟩
    exact ⟨p, mem_union_left _ (here p), mem_union_left _ (there p),
      ne_of_mem_of_not_mem (here p) hr, ne_of_mem_of_not_mem (there p) hr⟩
  · exact fun x hx => by simpa using disjoint_left.mp hv hx
  · exact (card_union_le ..).trans (by rw [two, two])

lemma slices {I : Type} (tag : I → Option d.Tag) (u : Finset I) (s : Finset d.Part)
    (size : 4 * u.card + s.card ≤ d.order / 6) :
    ∃ a : I → Finset d.Part, (∀ i ∈ u, Slice (tag i) (a i) ∧ Disjoint (a i) s) ∧
      ∀ i ∈ u, ∀ j ∈ u, i ≠ j → Disjoint (a i) (a j) := by
  classical
  induction u using Finset.induction_on generalizing s with
  | empty => exact ⟨fun _ => ∅, by simp⟩
  | @insert k u hk ih =>
    obtain ⟨b, hb, h⟩ := slice (tag k) s (by omega)
    obtain ⟨a, ha, hd⟩ := ih (s ∪ b) (by
      rw [card_insert_of_notMem hk] at size
      have := hb.size
      have := card_union_le s b
      omega)
    simp only [disjoint_union_right] at ha
    refine ⟨fun i => if i = k then b else a i, ?_, ?_⟩
    · intro i hi
      dsimp only
      split
      · subst i; exact ⟨hb, h⟩
      · rename_i hn
        obtain ⟨h₁, h₂, -⟩ := ha i ((mem_insert.mp hi).resolve_left hn)
        exact ⟨h₁, h₂⟩
    · intro i hi j hj hne
      rw [mem_insert] at hi hj
      dsimp only
      split <;> split
      · subst i j; contradiction
      · exact (ha j (hj.resolve_left ‹_›)).2.2.symm
      · exact (ha i (hi.resolve_left ‹_›)).2.2
      · exact hd i (hi.resolve_left ‹_›) j (hj.resolve_left ‹_›) hne

variable (d)

theorem packing (k : Kind) {I : Type} [Fintype I] (tag : I → Option d.Tag)
    (size : 32 * Fintype.card I ≤ d.order) (s : Finset d.Part) (hs : s.card ≤ 100) :
    ∃ b : ∀ i, d.Bag k (tag i),
      Pairwise (fun i j => Disjoint (b i).set (b j).set) ∧
      ∀ i, ∀ v ∈ (b i).set, d.part v ∉ s := by
  obtain ⟨a, ha, hd⟩ := slices tag univ s (by rw [card_univ]; have := d.big; omega)
  simp only [mem_univ, forall_true_left] at ha hd
  exact ⟨fun i => (ha i).1.bag k,
    fun i j h => Set.disjoint_left.mpr (fun _ hv => disjoint_left.mp (hd i j h) hv),
    fun i _ hv => disjoint_left.mp (ha i).2 hv⟩

/-! ## Sparse rigidity

For an exceptional set of legs of size ≤ order + 3, discard an edge with
the most flaws (legs in that set). Total flaws on any two remaining edges
are now at most about 2/3 the order: compare counts on those two and on the
discarded one, using tiny intersections. That's few enough for the visible
legs outside the exceptional set to have connectivity as in `Weave`.
-/

def flaws (s : Finset (d.Leg k)) (e : d.Edge k) := s.filter (d.On e)

lemma flaws_subset (s : Finset (d.Leg k)) (e : d.Edge k) : d.flaws s e ⊆ s :=
  filter_subset _ _

lemma flaw_inter (s : Finset (d.Leg k)) {e e' : d.Edge k} (hne : e ≠ e') :
    #(d.flaws s e ∩ d.flaws s e') ≤ 1 := by
  simp only [card_le_one, flaws, mem_inter, mem_filter, On]
  rintro v ⟨⟨-, hv⟩, -, hv'⟩ w ⟨⟨-, hw⟩, -, hw'⟩
  by_cases h : d.part v = d.part w
  · rw [h, hw] at hv
    exact hv.symm
  · exact (hne (d.linear h (hv.trans hv'.symm) (hw.trans hw'.symm))).elim

def clean (s : Finset (d.Leg k)) (t : Option d.Tag) : Set (d.Leg k) :=
  {v | d.vis (d.part v) t ∧ v ∉ s}

structure Worst (s : Finset (d.Leg k)) (b : d.Edge k) : Prop where
  size : s.card ≤ d.order + 3
  most : ∀ e, (d.flaws s e).card ≤ (d.flaws s b).card

variable {d} {s : Finset (d.Leg k)} {b : d.Edge k}

lemma Worst.one (w : d.Worst s b) {e} (he : e ≠ b) :
    2 * (d.flaws s e).card ≤ d.order + 4 := by
  have := card_union_add_card_inter (d.flaws s e) (d.flaws s b)
  have := d.flaw_inter s he
  have := card_le_card (union_subset (d.flaws_subset s e) (d.flaws_subset s b))
  have := w.size
  have := w.most e
  omega

lemma Worst.two (w : d.Worst s b) {e e'} (he : e ≠ b) (he' : e' ≠ b) (hne : e ≠ e') :
    3 * ((d.flaws s e).card + (d.flaws s e').card) ≤ 2 * d.order + 12 := by
  let f := d.flaws s
  have := card_union_add_card_inter (f e) (f e')
  have := d.flaw_inter s hne
  have := card_union_add_card_inter (f e ∪ f e') (f b)
  have hi : #((f e ∪ f e') ∩ f b) ≤ 1 + 1 := by
    rw [union_inter_distrib_right]
    exact (card_union_le ..).trans (Nat.add_le_add (d.flaw_inter s he) (d.flaw_inter s he'))
  have := card_le_card (union_subset
    (union_subset (d.flaws_subset s e) (d.flaws_subset s e')) (d.flaws_subset s b))
  have := w.size
  have := w.most e
  have := w.most e'
  subst f
  omega

lemma Worst.pick (w : d.Worst s b) (t : Option d.Tag)
    {e e'} (he : e ≠ b) (he' : e' ≠ b) (i i' : d.Part) (h : e = e' → i = i') (p c : d.Part) :
    ∃ j ≠ c, (i + j ≠ p ∧ d.hit e (i + j) ∈ d.clean s t) ∧
      (i' + j ≠ p ∧ d.hit e' (i' + j) ∈ d.clean s t) := by
  let a (e : d.Edge k) := insert p
    (({q | ¬ d.vis q t} : Finset _) ∪ (d.flaws s e).image d.part)
  let bad e i := (a e).image (· - i)
  have count e i : (bad e i).card ≤ d.base + (d.flaws s e).card + 1 := by
    refine card_image_le.trans ((card_insert_le ..).trans (Nat.add_le_add_right ?_ _))
    exact (card_union_le ..).trans (Nat.add_le_add (d.hidden_vis t) card_image_le)
  have hlt : #(insert c (bad e i ∪ bad e' i')) < #(univ (α := d.Part)) := by
    rw [card_univ, ZMod.card]
    refine (card_insert_le ..).trans_lt ?_
    have := d.base_bound
    have := d.big
    have := count e i
    by_cases heq : e = e'
    · subst e'
      obtain rfl := h rfl
      rw [union_idempotent]
      have := w.one he
      omega
    have := count e' i'
    have := w.two he he' heq
    have := card_union_le (bad e i) (bad e' i')
    omega
  obtain ⟨j, -, hj⟩ := exists_mem_notMem_of_card_lt_card hlt
  have good e i (hb : j ∉ bad e i) : i + j ≠ p ∧ d.hit e (i + j) ∈ d.clean s t := by
    have ha : i + j ∉ a e := fun h => hb (mem_image.mpr ⟨_, h, by simp⟩)
    simp only [a, mem_insert, mem_union, mem_filter, mem_univ, true_and, not_or, not_not] at ha
    rw [clean, Set.mem_ofPred_eq, part_hit]
    exact ⟨ha.1, ha.2.1, fun hv => ha.2.2 (mem_image.mpr
      ⟨_, mem_filter.mpr ⟨hv, d.on_hit ..⟩, d.part_hit ..⟩)⟩
  simp only [mem_insert, mem_union, not_or] at hj
  exact ⟨j, hj.1, good _ _ hj.2.1, good _ _ hj.2.2⟩

lemma Worst.weave (w : d.Worst s b) (t : Option d.Tag) :
    d.Weave (.edge b) (d.clean s t) where
  link := by
    intro f B _ x y h
    change ∃ _, (∀ i, d.row f i ≠ b → _) ∧ (∀ j, d.col f j ≠ b → _)
    obtain ⟨⟨_, c⟩, hc⟩ := stripe_exception f b
    have row_ok i (hi : i ≠ c) : d.row f i ≠ b := hc _ (by simp [hi])
    have col_ok j (hj : j ≠ c) : d.col f j ≠ b := hc _ (by simp [hj])
    obtain ⟨r, hr⟩ := exists_ne c
    have hx i (hi : d.row f i ≠ b) : x i = x r := by
      -- There's still a column connecting them.
      obtain ⟨j, hj, ⟨hp, hv⟩, hp', hv'⟩ := w.pick t hi (row_ok r hr) i r
        (by simp [row, stitch_inj]) (d.spot f) c
      rw [← patch_eq_row] at hv hv'
      rw [h _ _ hi (col_ok j hj) hp hv, h _ _ (row_ok r hr) (col_ok j hj) hp' hv']
    refine ⟨x r, hx, fun j hj => ?_⟩
    obtain ⟨i, hi, ⟨hp, hv⟩, -⟩ := w.pick t hj hj j j (fun _ => rfl) (d.spot f) c
    rw [add_comm] at hp hv
    rw [← patch_eq_col] at hv
    exact (h i j (row_ok i hi) hj hp hv).symm.trans (hx i (row_ok i hi))
  meets := by
    intro e _ he
    change e ≠ b at he
    have pick c : ∃ p ≠ c, d.hit e p ∈ d.clean s t := by
      obtain ⟨p, hp, ⟨-, hv⟩, -⟩ := w.pick t he he 0 0 (fun _ => rfl) 0 c
      exact ⟨p, hp, by simpa using hv⟩
    obtain ⟨q, -, hq⟩ := pick 0
    obtain ⟨p, hne, hp⟩ := pick q
    exact ⟨p, q, hne, hp, hq⟩

variable (d)

/-- Strengthening: edge depends only on exceptional set (so can be shared
across several tags). -/
public theorem sparse_uniform (s : Finset (d.Leg k)) (hs : s.card ≤ d.order + 3) :
    ∃ e : d.Edge k, ∀ {A : Type} [AddCommGroup A] (t : Option d.Tag) (z : d.Edge k → A),
      (∀ v, d.vis (d.part v) t → v ∉ s → d.load z v = 0) →
      ∃ c, ∀ v, d.load z v = if d.On e v then c else 0 := by
  obtain ⟨e, -, he⟩ := exists_max_image univ (fun e => (d.flaws s e).card) univ_nonempty
  have w : d.Worst s e := ⟨hs, fun e' => he e' (mem_univ _)⟩
  refine ⟨e, ?_⟩
  intro A _ t z h
  obtain ⟨μ, hμ⟩ := (w.weave t).rigid z (fun v hv => h v hv.1.1 hv.1.2)
  refine ⟨(z - d.gauge μ) e, fun v => ?_⟩
  rw [← d.load_sub_gauge μ, load]
  refine sum_eq_single_of_mem e (mem_univ _) (fun b _ hb => ?_)
  simp [hμ b hb]

/-! ## Earnings -/

variable {d}

lemma mismatch {y : d.Leg k → A} {U : Set (d.Leg k)} (h : ¬ d.InRow t y U)
    (z : d.Edge k → A) : ∃ v ∈ U, d.vis (d.part v) t ∧ y v ≠ d.load z v := by
  by_contra! hn
  exact h ⟨z, hn⟩

/-- Detect with one point plus a rank slice: the solution operator gives a row
combination fitting the data if nothing is detected. -/
lemma detect {y : d.Leg k → A} {U : Set (d.Leg k)} (h : ¬ d.InRow t y U)
    (a : Finset d.Part) (ha : a.card ≤ 10) :
    ∃ v ∈ U, ∃ x, ∃ s : Finset d.Part, s.card ≤ 5 ∧ d.Profit t y x ∧
      Function.support x ⊆ {w | d.part w ∈ s} ∧
      ∀ w ∈ Function.support x, d.part w ∈ a → w = v := by
  obtain ⟨b, hb, hd⟩ := slice t a (by have := d.big; omega)
  obtain ⟨r, hs, hr⟩ := (hb.bag k).strips .clear
  let z e := ∑ w, r e w • y w
  obtain ⟨v, hv, hvis, hne⟩ := mismatch h z
  -- Correct its unit vector into an incidence-free test.
  let g (w) := ∑ e, r e w • d.bill (basis v) e
  let x := basis v - g
  have hx w (hw : w ∈ Function.support x) : w = v ∨ d.part w ∈ b := by
    by_contra! hn
    have h0 e : r e w = 0 := Classical.byContradiction (fun h => hn.2 (hs e h).1)
    exact hw (by simp [x, basis, g, hn.1, h0])
  have hp : d.Profit t y x := by
    refine ⟨?_, ?_, ?_⟩
    · intro w hw
      rcases hx w hw with rfl | hb'
      · exact hvis
      exact hb.visible _ hb'
    · have hg : d.bill g = d.bill (basis v) :=
        hr _ (d.balanced_bill _) (fun _ h => False.elim h)
      funext e
      simpa only [x, bill, Pi.sub_apply, sum_sub_distrib, Pi.zero_apply, sub_eq_zero]
        using congrFun hg.symm e
    · have hg : ∑ w, g w • y w = d.load z v := by
        simp only [g, sum_smul, bill_basis]
        rw [sum_comm]
        refine sum_congr rfl (fun e _ => ?_)
        split <;> simp [z]
      have h1 : ∑ w, basis v w • y w = y v := by simp [basis, ite_smul]
      simp only [x, Pi.sub_apply, sub_smul, sum_sub_distrib, h1, hg]
      exact sub_ne_zero.mpr hne
  refine ⟨v, hv, x, insert (d.part v) b,
    (card_insert_le ..).trans (Nat.add_le_add_right hb.size 1), hp, ?_, ?_⟩
  · intro w hw
    exact (hx w hw).elim (fun he => he ▸ mem_insert_self ..) (mem_insert_of_mem)
  · exact fun w hw hwa => (hx w hw).resolve_right (disjoint_right.mp hd hwa)

variable (d)

theorem pair_detect {I : Type} (tag : I → Option d.Tag) (y : I → d.Leg k → A)
    (h : ¬ ∃ v, ∀ i, d.InRow (tag i) (y i) {v}ᶜ) :
    ∃ s : Finset d.Part, s.card ≤ 10 ∧ ∃ i j x x',
      d.Profit (tag i) (y i) x ∧ d.Profit (tag j) (y j) x' ∧
      Disjoint (Function.support x) (Function.support x') ∧
      Function.support x ∪ Function.support x' ⊆ {v | d.part v ∈ s} := by
  -- Two successes, possibly colliding on one leg v.
  obtain ⟨i, hi⟩ := not_forall.mp (not_exists.mp h (Classical.arbitrary _))
  obtain ⟨_, -, x, s, hs, hx, hsx, -⟩ := detect hi ∅ (by simp)
  obtain ⟨v, -, x', s', hs', hx', hsx', hv⟩ := detect hi s (hs.trans (by decide))
  -- Third try; arrange its only possible collision point to differ from v.
  obtain ⟨j, hj⟩ := not_forall.mp (not_exists.mp h v)
  obtain ⟨w, hne, p, b, hb, hp, hbp, hw⟩ := detect hj (s ∪ s')
    ((card_union_le ..).trans (Nat.add_le_add hs hs'))
  obtain ⟨z, a, ha, hz, haz, hd⟩ : ∃ z, ∃ a : Finset d.Part, a.card ≤ 5 ∧ d.Profit (tag i) (y i) z ∧
      Function.support z ⊆ {r | d.part r ∈ a} ∧
      Disjoint (Function.support z) (Function.support p) := by
    by_cases hws : d.part w ∈ s
    · refine ⟨x', s', hs', hx', hsx', Set.disjoint_left.mpr (fun r hr hr' => ?_)⟩
      obtain rfl := hw r hr' (mem_union_right _ (hsx' hr))
      exact hne (hv r hr hws)
    · refine ⟨x, s, hs, hx, hsx, Set.disjoint_left.mpr (fun r hr hr' => ?_)⟩
      obtain rfl := hw r hr' (mem_union_left _ (hsx hr))
      exact hws (hsx hr)
  exact ⟨a ∪ b, (card_union_le ..).trans (Nat.add_le_add ha hb), i, j, z, p, hz, hp, hd,
    Set.union_subset (fun _ h => mem_union_left _ (haz h)) (fun _ h => mem_union_right _ (hbp h))⟩

lemma on_star (e : d.Edge .star) (v : d.Leg .star) : d.On e v := rfl

lemma hem_mismatch {y : d.Leg .star → A} (h : ¬ d.InHem t y) :
    ∃ v w, d.vis (d.part v) t ∧ d.vis (d.part w) t ∧ (d.hem v ↔ d.hem w) ∧ y v ≠ y w := by
  by_contra! hn
  obtain ⟨_, hs, -⟩ := slice t ∅ (by simp)
  let b := hs.bag .star
  obtain ⟨l, hl, hL⟩ := b.left
  obtain ⟨r, hr, hR⟩ := b.right
  refine h ⟨y l - y r, fun _ => y r, fun v _ hv => ?_⟩
  have eq : d.load (fun _ => y r) v = y r := by
    rw [load, sum_eq_single_of_mem () (mem_univ _), ite_eq_left (d.on_star ..)]
    rintro ⟨⟩ _ h
    exact (h rfl).elim
  rw [eq]
  by_cases he : d.hem v
  · simp [he, hn v l hv (b.visible _ hl) (iff_of_true he ⟨rfl, hL⟩)]
  · simp [he, hn v r hv (b.visible _ hr) (iff_of_false he (fun h => hR h.2))]

theorem hem_detect {y : d.Leg k → A} (h : ¬ d.InHem t y) :
    ∃ s : Finset d.Part, s.card ≤ 5 ∧ ∃ x : d.Leg k → ℤ,
      Function.support x ⊆ {v | d.part v ∈ s} ∧
      d.Profit t y x ∧ ∑ v, (if d.hem v then x v else 0) = 0 := by
  by_cases! hk : k ≠ .star
  · have hn : ¬ d.InRow t y Set.univ := fun hn => h ⟨0, by simpa⟩
    obtain ⟨_, -, x, s, hs, hp, hx, -⟩ := detect hn ∅ (by simp)
    exact ⟨s, hs, x, hx, hp, by simp [hem, hk]⟩
  subst k
  obtain ⟨v, w, hv, hw, he, hne⟩ := d.hem_mismatch h
  let x := basis v - basis w
  have hx i (hi : i ∈ Function.support x) : i = v ∨ i = w := by
    by_contra! hn
    exact hi (by simp [x, basis, hn])
  refine ⟨{d.part v, d.part w}, (card_insert_le ..).trans (by simp), x, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i hi
    rcases hx i hi with rfl | rfl <;> simp
  · intro i hi
    rcases hx i hi with rfl | rfl <;> assumption
  · funext e
    simp [bill_eq, on_star, x, sum_sub_distrib, basis]
  · simp [x, sub_smul, sum_sub_distrib, basis, ite_smul, sub_eq_zero, hne]
  · rw [← sum_filter]
    simp [x, sum_sub_distrib, basis, he]

/-! ## Visibility and peeling -/

theorem triple_visible (s : Finset d.Tag) (h : s.card ≤ 3) :
    ∃ p, ∀ t ∈ s, d.sees p t := by
  let hidden (t) := ({p | ¬ d.sees p t} : Finset _)
  have hc : #(s.biUnion hidden) < #(univ (α := d.Part)) := by
    rw [card_univ, ZMod.card]
    have h₁ := card_biUnion_le_card_mul s hidden d.base (fun t _ => d.hidden_bound t)
    have := Nat.mul_le_mul_right d.base h
    have := d.base_bound
    have := d.big
    omega
  obtain ⟨p, -, hp⟩ := exists_mem_notMem_of_card_lt_card hc
  exact ⟨p, by simpa [hidden] using hp⟩

theorem three_zones :
    ∃ zone : d.Part → Fin 3, ∀ i t, ∃ p, zone p = i ∧ d.sees p t := by
  obtain ⟨f⟩ : Nonempty ((Fin 3 × Fin (d.base + 1)) ↪ d.Part) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ZMod.card]
      have := d.base_bound
      have := d.big
      omega)
  refine ⟨fun p => (Function.invFun f p).1, fun i t => ?_⟩
  have hc : #{p | ¬ d.sees p t} < #(univ.image (fun j => f (i, j))) := by
    rw [card_image_of_injective _ (fun _ _ h => congrArg Prod.snd (f.injective h)),
        card_univ, Fintype.card_fin]
    exact Nat.lt_succ_iff.mpr (d.hidden_bound t)
  obtain ⟨p, hp, h⟩ := exists_mem_notMem_of_card_lt_card hc
  obtain ⟨j, -, rfl⟩ := mem_image.mp hp
  exact ⟨f (i, j), congrArg Prod.fst (Function.leftInverse_invFun f.injective _), by simpa using h⟩

/-- Combine incidence bits into a single balanced address. -/
lemma encode (s : Finset (d.Leg k)) :
    ∃ χ : d.Edge k → ℤ, d.Balanced χ ∧ ∀ e e', χ e = χ e' →
      ∀ v ∈ s, (d.On e v ↔ d.On e' v) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, d.balanced_const _, by simp⟩
  | @insert v s _ ih =>
    obtain ⟨χ, hχ, h⟩ := ih
    refine ⟨_, (hχ.add hχ).add (d.balanced_bit v 1), ?_⟩
    intro e e' he u hu
    obtain ⟨h₁, h₂⟩ : χ e = χ e' ∧ (d.On e v ↔ d.On e' v) := by
      split_ifs at he
      · exact ⟨by omega, iff_of_true ‹_› ‹_›⟩
      · omega
      · omega
      · exact ⟨by omega, iff_of_false ‹_› ‹_›⟩
    rcases mem_insert.mp hu with rfl | hu
    · exact h₂
    exact h e e' h₁ u hu

theorem addressing (k : Kind) :
    ∃ (χ : d.Edge k → ℤ) (mark : d.Tag → d.Leg k → ℤ),
      Function.Injective χ ∧ (∀ t v, ¬ d.sees (d.part v) t → mark t v = 0) ∧
        (∀ t, d.bill (mark t) = χ) := by
  obtain ⟨χ, hχ, h⟩ := d.encode (k := k) univ
  have aux t : ∃ x, (∀ v, ¬ d.sees (d.part v) t → x v = 0) ∧ d.bill x = χ := by
    obtain ⟨_, hs, -⟩ := slice (d := d) (some t) ∅ (by simp)
    let b := hs.bag k
    obtain ⟨x, hx, h⟩ := b.solve .clear χ hχ (fun _ h => False.elim h)
    exact ⟨x, fun v hv => Classical.byContradiction fun hn => hv (b.visible v (hx hn).1), h⟩
  choose mark hvis hb using aux
  refine ⟨χ, mark, ?_, hvis, hb⟩
  exact fun e e' he => d.separated (funext fun v => propext (h e e' he v (mem_univ v)))

theorem peeling (s : Finset d.Point) (hne : s.Nonempty) (hs : s.card ≤ 3) :
    ∃ e : d.Stripe, ∃! v, v ∈ s ∧ d.On (k := .square) e v := by
  by_contra! h
  have repeat_hit e (v : d.Point) (hv : v ∈ s) (hon : d.On (k := .square) e v) :
      ∃ w ∈ s, w ≠ v ∧ d.On (k := .square) e w := by
    by_contra! hn
    exact h e ⟨v, ⟨hv, hon⟩, fun w hw => Classical.byContradiction fun h => hn w hw.1 h hw.2⟩
  obtain ⟨v, hv⟩ := hne
  obtain ⟨w, hw, hne, hr⟩ := repeat_hit (false, v.1) v hv (d.atStripe_row v)
  have hd : v.2 ≠ w.2 := fun he => hne (Prod.ext (congrArg Prod.fst hr).symm he.symm)
  -- Now there should be at least two in each of these two columns.
  let c j := s.filter (fun x => x.2 = j)
  have two x (hx : x ∈ s) : 1 < (c x.2).card := by
    obtain ⟨y, hy, hne, hc⟩ := repeat_hit (true, x.2) x hx (d.atStripe_col x)
    exact one_lt_card.mpr ⟨y, mem_filter.mpr ⟨hy, (congrArg Prod.snd hc).symm⟩,
      x, mem_filter.mpr ⟨hx, rfl⟩, hne⟩
  have dis : Disjoint (c v.2) (c w.2) := disjoint_left.mpr fun _ h h' =>
    hd ((mem_filter.mp h).2.symm.trans (mem_filter.mp h').2)
  have hu : c v.2 ∪ c w.2 ⊆ s := union_subset (filter_subset ..) (filter_subset ..)
  have := card_le_card hu
  have := card_union_of_disjoint dis
  have := two v hv
  have := two w hw
  omega

end Dim

public theorem makeLace : Lace where
  packAvoid d := d.packing
  sparse d _ _ _ t z s hs h := by
    obtain ⟨e, he⟩ := d.sparse_uniform s hs
    exact ⟨e, he t z h⟩
  earn d := d.hem_detect
  pairEarn d := d.pair_detect
  triple d := d.triple_visible
  address d := d.addressing
  zoning d := d.three_zones
  peel d := d.peeling

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.E.Place.makeLace

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place
