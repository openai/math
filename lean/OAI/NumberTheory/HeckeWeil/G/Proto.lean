module
public import OAI.NumberTheory.HeckeWeil.G.Bound
public import OAI.NumberTheory.HeckeWeil.G.Separation
public import OAI.NumberTheory.HeckeWeil.G.Packet

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

/-! # First step of reset: witnesses and additivity -/

open OAI.NumberTheory.HeckeWeil.AR

variable {P : Type} {ν : P → ℝ} {S : Bare ν}

/-- Proto-height: witness formula, tensor additivity, basic quotes. -/
structure Proto (T : Tests S) (h : HeightFn S) : Prop extends Witnessed T h where
  ten {A B} (x : S.X A) (y : S.X B) : h (x ⊗ᵍ y) = h x + h y
  act {A B} (g : A ⟶ᵍ B) (x : S.X A) : h (g ▷ᵍ x) = h x
  zero_le (A) : h (S.X.o A) ≤ 0
  ticks_le (A) (I : Slots) (f : I → ℝ) :
    h (stack I (fun i => (anchor (f i) : S.X A))) ≤ 0

namespace Separation
variable (T : Tests S) {A : S.F}

/-- Packets and prices violating a fee bound. -/
def bad : Set (Packet S.X × ℝ) :=
  {p | ∃ (A : S.F) (x : S.X A), p.1 = packet x ∧
    ∃ s, T.must ⊆ s ∧ ∃ m z, T.test m z ∧ p.2 < S.fee s x m z}

lemma bad_add (p) (hp : p ∈ bad T) (q) (hq : q ∈ bad T) : p + q ∈ bad T := by
  classical
  obtain ⟨_, x, e, s, hs, _, _, hm, hp⟩ := hp
  obtain ⟨_, y, f, t, ht, _, _, hn, hq⟩ := hq
  refine ⟨_, x ⊗ᵍ y, by simp [e, f], s ∪ t, hs.trans Finset.subset_union_left,
    _, _, T.ten hm hn, ?_⟩
  rw [S.fee_ten _ _ _ (T.length hm) (T.length hn)]
  exact add_lt_add (hp.trans_le (T.fee_mono hm _ hs Finset.subset_union_left))
    (hq.trans_le (T.fee_mono hn _ ht Finset.subset_union_right))

lemma bad_iff (x : S.X A) (a : ℝ) : (packet x, a) ∈ bad T ↔
    ∃ s, T.must ⊆ s ∧ ∃ m z, T.test m z ∧ a < S.fee s x m z := by
  constructor
  · rintro ⟨_, y, e, s, hs, _, _, hm, h⟩
    obtain ⟨g, e⟩ := packet_eq.mp e.symm
    refine ⟨s, hs, _, _, T.act g hm, ?_⟩
    rw [← e, S.fee_act]; exact h
  · exact fun h => ⟨_, x, rfl, h⟩

variable {T} {q : Quotes S}

def seed (hq : Feasible T q) : AddSubmonoid (Packet S.X × ℝ) where
  carrier := {p | ∃ (A : S.F) (x : S.X A), p.1 = packet x ∧ q x p.2}
  zero_mem' := ⟨_, _, packet_zero.symm, hq.zero _⟩
  add_mem' := by
    rintro _ _ ⟨_, _, e, h⟩ ⟨_, _, f, k⟩
    exact ⟨_, _, by simp [e, f], hq.ten h k⟩

lemma avoids_seed (hq : Feasible T q) : Avoids (bad T) (seed hq) := by
  rintro ⟨p, a⟩ ⟨A, x, e, hx⟩ hb
  change p = packet x at e
  subst p
  obtain ⟨s, hs, _, _, hm, hb⟩ := (bad_iff ..).mp hb
  exact hb.not_ge (hq.fee_le hx hs hm)

variable {r : AddSubmonoid (Packet S.X × ℝ)} (hr : Maximal (Avoids (bad T)) r)
include hr

lemma bad_cut : Cut r where
  complement := complement hr (bad_add T)
  nonneg := by
    intro p a ha
    cases p with
    | packet A x =>
      by_contra! h
      exact hr.1 _ ha ⟨_, x, rfl, _, subset_rfl, _, _, T.zero _, by rw [S.fee_ref_zero]; exact h⟩

lemma bad_witnessed : Witnessed T (fun x => price r (packet x)) where
  lower x _ hs _ _ hm := le_price (fun _ ha => WithTop.coe_le_coe.mpr (le_of_not_gt fun hb =>
    hr.1 _ ha ⟨_, x, rfl, _, hs, _, _, hm, hb⟩))
  witness x a ha := by
    obtain ⟨n, hn, ⟨p, b⟩, hp, hb⟩ := witness hr ((bad_cut hr).not_mem ha)
    cases p with
    | packet B y =>
      have : (packet (powPt x n ⊗ᵍ y), n * a + b) ∈ bad T := by
        simpa only [packet_ten, packet_powPt, Prod.smul_mk, Prod.mk_add_mk, nsmul_eq_mul] using hb
      obtain ⟨s, hs, _, _, hm, hb⟩ := (bad_iff ..).mp this
      exact ⟨n, hn, B, y, s, hs, _, _, hm,
        (add_le_add le_rfl ((bad_cut hr).price_le hp)).trans_lt (WithTop.coe_lt_coe.mpr hb)⟩

end Separation

open Separation in
theorem Feasible.proto {T : Tests S} {q : Quotes S} (hq : Feasible T q) :
    ∃ h : HeightFn S, Proto T h ∧
      ∀ {A} {x : S.X A} {a : ℝ}, q x a → h x ≤ ↑a := by
  obtain ⟨r, hrq, hr⟩ := extend (avoids_seed hq)
  have bounds {A} {x : S.X A} {a : ℝ} (ha : q x a) : price r (packet x) ≤ ↑a :=
    (bad_cut hr).price_le (hrq ⟨_, x, rfl, ha⟩)
  exact ⟨_, {
    toWitnessed := bad_witnessed hr
    ten := fun x y => (bad_cut hr).price_add (packet x) (packet y)
    act := fun g x => congrArg _ (packet_act g x)
    zero_le := fun _ => bounds (hq.zero _)
    ticks_le := fun _ _ _ => bounds (hq.ticks ..)
  }, bounds⟩

namespace Proto
variable {T : Tests S} {h : HeightFn S} (H : Proto T h) {A : S.F}
include H

lemma nonneg (x : S.X A) : 0 ≤ h x := by
  have p := H.lower x subset_rfl (T.zero A)
  rwa [S.fee_ref_zero] at p

lemma zero (A) : h (S.X.o A) = 0 := le_antisymm (H.zero_le _) (H.nonneg _)

lemma ticks (A) (I : Slots) (f : I → ℝ) :
    h (stack I (fun i => (anchor (f i) : S.X A))) = 0 :=
  le_antisymm (H.ticks_le ..) (H.nonneg _)

/-- Height descends to packets. -/
def price (H : Proto T h) : Packet S.X →+ WithTop ℝ where
  toFun := Packet.lift h H.act
  map_zero' := H.zero _
  map_add' p q := by
    cases p; cases q
    rename_i x _ y
    exact H.ten x y

lemma price_packet (x : S.X A) : H.price (packet x) = h x := rfl

lemma pow (x : S.X A) (n : ℕ) :
    h (powPt x n) = ↑(n : ℝ) * h x := by
  rw [← H.price_packet, packet_powPt, map_nsmul, H.price_packet, WT.cast_nat_mul]

lemma charge {x : S.X A} {a : ℝ} (ha : h x ≤ ↑a)
    {s} (hs : T.must ⊆ s) :
    ChargeBound T s x a := by
  intro I _ _ hm
  apply WithTop.coe_le_coe.mp
  refine (H.lower _ hs hm).trans ?_
  rwa [H.ten, H.zero, zero_add]

lemma witness' (x : S.X A) (a : ℝ) (ha : (a : WithTop ℝ) < h x) :
    ∃ (n : ℕ) (_ : 0 < n) (B : S.F) (y : S.X B) (b : ℝ) (_ : h y = ↑b)
      (s : Finset P) (_ : T.must ⊆ s), ∃ m z,
      T.test m z ∧ n * a + b < S.fee s (powPt x n ⊗ᵍ y) m z := by
  obtain ⟨n, hn, B, y, s, hs, m, z, hm, hb⟩ := H.witness x a ha
  cases e : h y with
  | top => simp [e] at hb
  | coe b =>
    rw [e] at hb
    exact ⟨n, hn, B, y, b, e, s, hs, m, z, hm, WithTop.coe_lt_coe.mp hb⟩

lemma upper_of_fee {x : S.X A} {a : ℝ}
    (hf : ∀ (n : ℕ), 0 < n → ∀ {B} (y : S.X B) (b : ℝ), h y ≤ ↑b →
      ∀ {s}, T.must ⊆ s →
        FeeBound T s (powPt x n ⊗ᵍ y) (n * a + b)) :
    h x ≤ ↑a := by
  by_contra! ha
  obtain ⟨n, hn, B, y, b, hy, s, hs, _, _, hm, hb⟩ := H.witness' x a ha
  exact hb.not_ge (hf n hn y b hy.le hs hm)

end OAI.NumberTheory.HeckeWeil.G.Proto
