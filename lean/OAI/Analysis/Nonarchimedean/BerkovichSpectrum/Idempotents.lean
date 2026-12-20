module

public import OAI.Analysis.Nonarchimedean.BerkovichSpectrum.SpectralRadius
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.RingTheory.Valuation.ExtendToLocalization

/-!
# Idempotents and clopen subsets of the Berkovich spectrum

We prove in characteristic `p` that absence of nontrivial idempotents implies
preconnectedness of the Berkovich spectrum, for a nonarchimedean Banach ring.
The spectrum `BerkovichSpectrum R` consists of multiplicative seminorms bounded above
by the given norm, with its usual topology. The main result is
`BerkovichSpectrum.preconnected`.

The proof is elementary, using Laurent covers and reduction.

1. Work algebraically. On a ring with prescribed upper bounds (closed under
   multiplication), if a function has absolute value strictly less than `1`
   for every seminorm respecting these bounds, then it has some `p`-power which
   is a sum of terms of prescribed bound strictly less than `1`. This follows
   by constructing the largest allowed submultiplicative seminorm, then computing
   the spectral radius.
2. A Laurent cover (inner/outer depending on the size of one function) amounts
   to adjoining a bound and/or an inverse. If two functions differ by something
   strictly small on the intersection, raise them to the same high `p`-power;
   then the difference can be split between the two pieces with strict bounds
   (by the previous step, splitting the Laurent powers by sign). Thus a binary
   partition which can be represented on each piece modulo strict errors can be
   represented globally modulo strict errors.
3. Using compactness and the definition of the topology, a binary clopen
   partition can be refined by a finite sequence of Laurent covers.
   Thus every such partition is cut out by one function modulo strict errors.
   By taking Frobenius powers and passing to the limit we obtain an idempotent.
-/

noncomputable section

open Filter
open scoped Topology NNReal

namespace OAI.Analysis.Nonarchimedean

universe u

namespace BerkovichSpectrum

/-- A presentation by inequalities stable under product. -/
structure Bounds (R : Type u) [CommRing R] where
  cost : R → ℝ≥0 → Prop
  exists_cost (x : R) : ∃ r, cost x r
  one : cost 1 1
  mul {x y : R} {r s : ℝ≥0} : cost x r → cost y s → cost (x * y) (r * s)

variable {R : Type u} [CommRing R]

namespace Bounds

variable (G : Bounds R)

def Admits (v : Valuation R ℝ≥0) : Prop := ∀ x r, G.cost x r → v x ≤ r

/-! If every admissible seminorm takes value less than one on an element,
all sufficiently high powers are sums of terms whose prescribed bounds are less than one. -/

inductive Span (r : ℝ≥0) : R → Prop where
| zero : Span r 0
| term {x c} : G.cost x c → c ≤ r → Span r x
| sub {x y} : Span r x → Span r y → Span r (x - y)

variable {G} {r s : ℝ≥0} {x y : R}

lemma Span.mono (hx : G.Span r x) (h : r ≤ s) : G.Span s x := by
  induction hx with
  | zero => exact .zero
  | term a b => exact .term a (b.trans h)
  | sub _ _ a b => exact .sub a b

lemma Span.mul (hx : G.Span r x) (hy : G.Span s y) : G.Span (r * s) (x * y) := by
  induction hx with
  | zero => rw [zero_mul]; exact .zero
  | term a b =>
    induction hy with
    | zero => rw [mul_zero]; exact .zero
    | term c d => exact .term (G.mul a c) (mul_le_mul' b d)
    | sub _ _ c d => rw [mul_sub]; exact .sub c d
  | sub _ _ a b => rw [sub_mul]; exact .sub a b

theorem eventually_pow_mem_span {z : R} (hz : ∀ v, G.Admits v → v z < 1) :
    ∀ᶠ n : ℕ in atTop, ∃ c < 1, G.Span c (z ^ n) := by
  let s (x : R) : Set ℝ≥0 := {r | G.Span r x}
  let f x := sInf (s x)
  have f_le {x r} (hx : G.Span r x) : f x ≤ r :=
    csInf_le (OrderBot.bddBelow (s x)) hx
  have lt {x r} (h : f x < r) : ∃ c < r, G.Span c x := by
    obtain ⟨c, hc⟩ := G.exists_cost x
    obtain ⟨a, ha, ha'⟩ := (csInf_lt_iff (OrderBot.bddBelow (s x))
      ⟨c, Span.term hc le_rfl⟩).mp h
    exact ⟨a, ha', ha⟩
  have gt {x r} (h : f x < r) : G.Span r x := by
    obtain ⟨_, hc, h⟩ := lt h
    exact h.mono hc.le
  have zero : f 0 = 0 := le_antisymm (f_le .zero) zero_le
  have sub x y : f (x - y) ≤ max (f x) (f y) :=
    le_of_forall_gt_imp_ge_of_dense fun _ hr ↦
      f_le (.sub (gt (max_lt_iff.mp hr).1) (gt (max_lt_iff.mp hr).2))
  have neg_le x : f (-x) ≤ f x := by simpa [zero] using sub 0 x
  have neg x : f (-x) = f x :=
    le_antisymm (neg_le x) (by simpa using neg_le (-x))
  have add x y : f (x + y) ≤ max (f x) (f y) := by simpa [neg] using sub x (-y)
  have mul x y : f (x * y) ≤ f x * f y := by
    have t x : Tendsto id (𝓝[>] (f x)) (𝓝 (f x)) := tendsto_id'.mpr nhdsWithin_le_nhds
    refine ge_of_tendsto ((t x).mul tendsto_const_nhds)
      (mem_of_superset self_mem_nhdsWithin fun a ha ↦ ?_)
    change f (x * y) ≤ a * f y
    exact ge_of_tendsto (tendsto_const_nhds.mul (t y))
      (mem_of_superset self_mem_nhdsWithin fun b hb ↦ f_le ((gt ha).mul (gt hb)))
  let g : AddGroupSeminorm R := {
    toFun x := f x
    map_zero' := by simp [zero]
    neg' x := by rw [neg]
    add_le' x y := by
      rw [← NNReal.coe_add]
      exact NNReal.coe_le_coe.mpr ((add x y).trans (max_le (by simp) (by simp))) }
  let : SeminormedCommRing R := {
    __ : CommRing R := inferInstance
    __ := g.toSeminormedAddCommGroup
    norm_mul_le x y := NNReal.coe_le_coe.mpr (mul x y) }
  let := IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_nnnorm (S' := R) add
  have one : ‖(1 : R)‖ ≤ 1 := NNReal.coe_le_coe.mpr (f_le (.term G.one le_rfl))
  have h : Tendsto (fun n : ℕ ↦ z ^ n) atTop (𝓝 0) :=
    tendsto_pow_of_eval_lt_one one fun v ↦ hz v.val fun x c hc ↦
      (v.apply_le_nnnorm x).trans (f_le (.term hc le_rfl))
  exact (tendsto_zero_iff_norm_tendsto_zero.mp h).eventually
    (gt_mem_nhds zero_lt_one) |>.mono fun n hn ↦ lt (NNReal.coe_lt_coe.mp hn)

section
variable (G)
variable {S : Type u} [CommRing S] (φ : R →+* S) (z : S) (t : ℝ≥0)
variable (surj : ∀ b : S, ∃ (a : R) (n : ℕ), φ a * z ^ n = b)

/-- Impose a bound on one more generator, also allowing localization at that generator's
inverse. -/
def adjoining (surj : ∀ b : S, ∃ (a : R) (n : ℕ), φ a * z ^ n = b) : Bounds S where
  cost b d := ∃ a c, ∃ (n : ℕ), G.cost a c ∧ φ a * z ^ n = b ∧ c * t ^ n = d
  exists_cost b := by
    obtain ⟨a, n, ha⟩ := surj b
    obtain ⟨c, hc⟩ := G.exists_cost a
    exact ⟨_, a, c, n, hc, ha, rfl⟩
  one := ⟨1, 1, 0, G.one, by simp, by simp⟩
  mul := by
    rintro _ _ _ _ ⟨a, c, n, h, rfl, rfl⟩ ⟨a', c', n', h', rfl, rfl⟩
    exact ⟨a * a', c * c', n + n', G.mul h h', by rw [map_mul, pow_add, mul_mul_mul_comm],
      by rw [pow_add, mul_mul_mul_comm]⟩

theorem adjoining_iff (w : Valuation S ℝ≥0) :
    (G.adjoining φ z t surj).Admits w ↔ G.Admits (w.comap φ) ∧ w z ≤ t := by
  constructor
  · intro h
    constructor
    · intro a c ha
      exact h (φ a) c ⟨a, c, 0, ha, by simp, by simp⟩
    · exact h z t ⟨1, 1, 1, G.one, by simp, by simp⟩
  · rintro ⟨h, hz⟩ _ _ ⟨a, c, n, ha, rfl, rfl⟩
    rw [map_mul, map_pow]
    exact mul_le_mul' (h a c ha) (pow_le_pow_left' hz n)

end

variable (G)
variable (z : R) (t : ℝ≥0)

def inner : Bounds R :=
  G.adjoining (RingHom.id R) z t (fun b ↦ ⟨b, 0, by simp⟩)

lemma inner_iff (w : Valuation R ℝ≥0) :
    (G.inner z t).Admits w ↔ G.Admits w ∧ w z ≤ t :=
  G.adjoining_iff _ _ _ _ _

section Localized
variable (S : Type u) [CommRing S] [Algebra R S] [IsLocalization.Away z S]

open IsLocalization.Away (invSelf mul_invSelf)

def outer : Bounds S :=
  G.adjoining (algebraMap R S) (invSelf z) t⁻¹ (by
    intro b
    obtain ⟨n, a, h⟩ := IsLocalization.Away.surj z b
    exact ⟨a, n, by rw [←h, mul_assoc, ←mul_pow, mul_invSelf, one_pow, mul_one]⟩)

lemma outer_iff (w : Valuation S ℝ≥0) (ht : 0 < t) :
    (G.outer z t S).Admits w ↔
      G.Admits (w.comap (algebraMap R S)) ∧ t ≤ w (algebraMap R S z) := by
  rw [outer, adjoining_iff]
  have h : w (algebraMap R S z) * w (invSelf z) = 1 := by
    rw [← map_mul, mul_invSelf, map_one]
  rw [← inv_eq_of_mul_eq_one_right h,
    inv_le_inv₀ (pos_iff_ne_zero.mpr (mul_ne_zero_iff.mp (h.symm ▸ one_ne_zero)).1) ht]

lemma lifts (ht : 0 < t) {v : Valuation R ℝ≥0} (hv : G.Admits v) (hz : t ≤ v z) :
    ∃ w, (G.outer z t S).Admits w ∧ w.comap (algebraMap R S) = v := by
  have h : Submonoid.powers z ≤ v.supp.primeCompl := by
    rintro _ ⟨n, rfl⟩
    change v (z ^ n) ≠ 0
    rw [map_pow]
    exact pow_ne_zero _ (ht.trans_le hz).ne'
  let w := v.extendToLocalization h S
  have e : w.comap (algebraMap R S) = v :=
    DFunLike.ext _ _ (Valuation.extendToLocalization_apply_map_apply v h S)
  refine ⟨w, (G.outer_iff z t S w ht).mpr ?_, e⟩
  change _ ∧ t ≤ w.comap (algebraMap R S) z
  rw [e]
  exact ⟨hv, hz⟩

lemma pow_prod {T : Type*} [CommMonoid T] (a b : T) (h : a * b = 1) {m n : ℕ} (e : m ≤ n) :
    a ^ n * b ^ m = a ^ (n - m) := by
  nth_rw 1 [← Nat.sub_add_cancel e]
  rw [pow_add, mul_assoc, ← mul_pow, h, one_pow, mul_one]

lemma laurent_split (ht : 0 < t) {g : S} {c : ℝ≥0}
    (hg : ((G.inner z t).outer z t S).Span c g) :
    ∃ a b, (G.inner z t).Span c a ∧ (G.outer z t S).Span c b ∧
      algebraMap R S a + b = g := by
  induction hg with
  | zero => exact ⟨0, 0, .zero, .zero, by simp⟩
  | sub _ _ hu hv =>
    obtain ⟨a, b, ha, hb, rfl⟩ := hu
    obtain ⟨d, e, hd, he, rfl⟩ := hv
    exact ⟨_, _, .sub ha hd, .sub hb he, by rw [map_sub]; abel⟩
  | term hg hc =>
    obtain ⟨x, r, m, hx, rfl, rfl⟩ := hg
    obtain ⟨u, s, n, hu, rfl, rfl⟩ := hx
    rw [RingHom.id_apply, map_mul, map_pow, mul_assoc]
    rw [mul_assoc] at hc
    rcases le_total m n with h | h
    · rw [pow_prod _ _ (mul_inv_cancel₀ ht.ne') h] at hc
      rw [pow_prod _ _ (mul_invSelf z) h]
      exact ⟨u * z ^ (n - m), 0, .term ⟨u, s, n - m, hu, rfl, rfl⟩ hc,
        .zero, by simp⟩
    · rw [mul_comm (t ^ n), pow_prod _ _ (inv_mul_cancel₀ ht.ne') h] at hc
      have h' : invSelf z * (algebraMap R S) z = 1 := by rw [mul_comm, mul_invSelf]
      rw [mul_comm ((algebraMap R S z)^n), pow_prod _ _ h' h]
      exact ⟨0, _, .zero, .term ⟨u, s, m - n, hu, rfl, rfl⟩ hc, by simp⟩

lemma span_bound {v : Valuation R ℝ≥0} (hv : G.Admits v) {x : R} {c : ℝ≥0}
    (hx : G.Span c x) : v x ≤ c := by
  induction hx with
  | zero => rw [map_zero]; exact zero_le
  | sub _ _ ha hb => exact v.map_sub_le ha hb
  | term hx hc => exact (hv _ _ hx).trans hc

private theorem char {T : Type*} [CommRing T] {p : ℕ} [Fact p.Prime] (h : (p : T) = 0)
    (x y : T) (n : ℕ) : (x - y) ^ (p ^ n) = x ^ (p ^ n) - y ^ (p ^ n) := by
  nontriviality T
  have := (CharP.charP_iff_prime_eq_zero Fact.out).mpr h
  exact sub_pow_char_pow _ _ _

private def label {T : Type*} [CommRing T] (b : Bool) : T := if b then 1 else 0

lemma map_label {T T' : Type*} [CommRing T] [CommRing T'] (f : T →+* T') (b : Bool) :
    f (label b) = label b := by cases b <;> simp [label]

lemma pow_label {p : ℕ} [hp : Fact p.Prime] (h : (p : R) = 0) {x : R}
    {v : Valuation R ℝ≥0} {b : Bool} (h' : v (x - label b) < 1) (n : ℕ) :
    v (x ^ (p ^ n) - label b) < 1 := by
  have hn := pow_ne_zero n hp.out.ne_zero
  have hl : (label b : R) ^ (p ^ n) = label b := by cases b <;> simp [label, zero_pow hn]
  rw [← hl, ← char h x _ n, map_pow]
  exact pow_lt_one₀ zero_le h' hn

def Approximable (col : Valuation R ℝ≥0 → Bool) : Prop :=
  ∃ x : R, ∀ v, G.Admits v → v (x - label (col v)) < 1

lemma glue {p : ℕ} [hp : Fact p.Prime] (h : (p : R) = 0) (ht : 0 < t)
    {col : Valuation R ℝ≥0 → Bool}
    (ha : (G.inner z t).Approximable col)
    (hb : (G.outer z t S).Approximable (fun w ↦ col (w.comap (algebraMap R S)))) :
    G.Approximable col := by
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy⟩ := hb
  let f := algebraMap R S
  have hsmall (w : Valuation S ℝ≥0)
      (hw : ((G.inner z t).outer z t S).Admits w) :
      w (f x - y) < 1 := by
    obtain ⟨hv, hz⟩ := ((G.inner z t).outer_iff z t S w ht).mp hw
    have hw' := (G.outer_iff z t S w ht).mpr ⟨((G.inner_iff z t _).mp hv).1, hz⟩
    have h1 : w (f x - label (col (w.comap f))) < 1 := by
      rw [← map_label f, ← map_sub]
      exact hx (w.comap f) hv
    simpa only [f, sub_sub_sub_cancel_right] using w.map_sub_lt h1 (hy w hw')
  obtain ⟨n, c, hc, hxyn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hp.out.one_lt).eventually
    (eventually_pow_mem_span hsmall)).exists
  have hS : (p : S) = 0 := by simpa using congrArg f h
  rw [char hS _ _ n, ← map_pow] at hxyn
  obtain ⟨a, b, ha, hb, e⟩ := G.laurent_split z t S ht hxyn
  refine ⟨x ^ (p ^ n) - a, ?_⟩
  intro v hv
  rcases le_total (v z) t with hz | hz
  · have hv' := (G.inner_iff z t v).mpr ⟨hv, hz⟩
    rw [sub_right_comm]
    exact v.map_sub_lt (pow_label h (hx v hv') n) (((G.inner z t).span_bound hv' ha).trans_lt hc)
  · obtain ⟨w, hw, rfl⟩ := G.lifts z t S ht hv hz
    change w (f (_ - label _)) < 1
    have e' : f (x ^ (p ^ n)) = f a + b + y ^ (p ^ n) :=
      (sub_eq_iff_eq_add).mp e.symm
    rw [map_sub f, map_sub f, map_label, e', add_assoc, add_sub_cancel_left, add_sub_assoc]
    exact w.map_add_lt (((G.outer z t S).span_bound hw hb).trans_lt hc)
      (pow_label hS (hy w hw) n)

end Localized

def separates (z : R × ℝ≥0) (v w : Valuation R ℝ≥0) : Prop :=
  (v z.1 < z.2 ∧ z.2 < w z.1) ∨ (w z.1 < z.2 ∧ z.2 < v z.1)

lemma split_induction {p : ℕ} [hp : Fact p.Prime] (h : (p : R) = 0)
    (L : List (R × ℝ≥0)) (hL : ∀ z ∈ L, 0 < z.2)
    (col : Valuation R ℝ≥0 → Bool)
    (hc : ∀ v w, G.Admits v → G.Admits w → col v ≠ col w → ∃ z ∈ L, separates z v w) :
    G.Approximable col := by
  induction n : L.length generalizing R with
  | zero =>
    have : L = [] := List.length_eq_zero_iff.mp n
    subst L
    by_cases h' : ∃ v, G.Admits v
    · obtain ⟨v, hv⟩ := h'
      refine ⟨label (col v), fun w hw ↦ ?_⟩
      by_cases e : col v = col w
      · rw [e, sub_self, map_zero]; exact zero_lt_one
      simpa using hc v w hv hw e
    · exact ⟨0, fun v hv ↦ (h' ⟨_, hv⟩).elim⟩
  | succ k ih =>
    rcases L with _ | ⟨⟨z, t⟩, L⟩
    · simp at n
    let S := Localization.Away z
    let f := algebraMap R S
    have ht : 0 < t := hL (z, t) List.mem_cons_self
    apply G.glue z t S h ht
    · apply ih (G.inner z t) h L (fun a ha ↦ hL a (List.mem_cons_of_mem _ ha)) col _ (by simpa using n)
      intro v w hv hw hne
      rw [inner_iff] at hv hw
      obtain ⟨x, hx, hs⟩ := hc v w hv.1 hw.1 hne
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hs.elim (fun h ↦ (hw.2.not_gt h.2).elim) (fun h ↦ (hv.2.not_gt h.2).elim)
      exact ⟨x, hx, hs⟩
    · have hS : (p : S) = 0 := by simpa using congrArg f h
      apply ih (G.outer z t S) hS (L.map fun x ↦ (f x.1, x.2)) _ _ _ (by simpa using n)
      · rintro _ hx
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
        exact hL a (List.mem_cons_of_mem _ ha)
      · intro v w hv hw hne
        rw [outer_iff _ _ _ _ _ ht] at hv hw
        obtain ⟨x, hx, hs⟩ := hc _ _ hv.1 hw.1 hne
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hs.elim (fun h ↦ (hv.2.not_gt h.1).elim) (fun h ↦ (hw.2.not_gt h.1).elim)
        exact ⟨_, List.mem_map.mpr ⟨x, hx, rfl⟩, hs⟩

end Bounds

end BerkovichSpectrum

namespace BerkovichSpectrum

open Bounds

variable {R : Type u} [SeminormedCommRing R] {p : ℕ} [Fact p.Prime]

lemma clopen_approx (hn : ‖(1 : R)‖ ≤ 1) (h : (p : R) = 0)
    {U : Set (BerkovichSpectrum R)} (hU : IsClopen U)
    [DecidablePred (· ∈ U)] :
    ∃ x : R, ∀ v : BerkovichSpectrum R, v.val (x - if v ∈ U then 1 else 0) < 1 := by
  classical
  let I := {z : R × ℝ≥0 // 0 < z.2}
  let O (z : I) : Set (BerkovichSpectrum R × BerkovichSpectrum R) :=
    {s | separates z s.1.val s.2.val}
  have hopen z : IsOpen (O z) := by
    have cf := (continuous_eval (R := R) z.val.1).comp (continuous_fst (Y := BerkovichSpectrum R))
    have cs := (continuous_eval (R := R) z.val.1).comp (continuous_snd (X := BerkovichSpectrum R))
    have cc : Continuous (fun _ : BerkovichSpectrum R × BerkovichSpectrum R ↦ z.val.2) := continuous_const
    have h := ((isOpen_lt cf cc).inter (isOpen_lt cc cs)).union
      ((isOpen_lt cs cc).inter (isOpen_lt cc cf))
    exact h
  have cover : U ×ˢ Uᶜ ⊆ ⋃ z, O z := by
    rintro ⟨v, w⟩ ⟨hv, hw⟩
    have : ∃ x : R, v.val x ≠ w.val x := by
      by_contra! he
      have e := isEmbedding_eval.injective (funext he)
      subst w
      exact hw hv
    obtain ⟨x, hx⟩ := this
    rcases hx.lt_or_gt with hl|hl
    · obtain ⟨r, hr, hr'⟩ := exists_between hl
      exact Set.mem_iUnion.mpr ⟨⟨(x, r), lt_of_le_of_lt zero_le hr⟩, Or.inl ⟨hr, hr'⟩⟩
    · obtain ⟨r, hr, hr'⟩ := exists_between hl
      exact Set.mem_iUnion.mpr ⟨⟨(x, r), lt_of_le_of_lt zero_le hr⟩, Or.inr ⟨hr, hr'⟩⟩
  obtain ⟨s, hs⟩ := (hU.isClosed.isCompact.prod hU.compl.isClosed.isCompact).elim_finite_subcover
    O hopen cover
  let L := s.toList.map Subtype.val
  have find (v w : BerkovichSpectrum R) (hv : v ∈ U) (hw : w ∉ U) :
      ∃ z ∈ L, separates z v.val w.val := by
    obtain ⟨z, hz⟩ := Set.mem_iUnion.mp (hs (a := (v, w)) ⟨hv, hw⟩)
    obtain ⟨hz, hz'⟩ := Set.mem_iUnion.mp hz
    exact ⟨_, List.mem_map.mpr ⟨z, Finset.mem_toList.mpr hz, rfl⟩, hz'⟩
  have Lpos : ∀ z ∈ L, 0 < z.2 := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz
    exact i.property

  let G : Bounds R := {
    cost x r := ‖x‖₊ ≤ r
    exists_cost _ := ⟨_, le_rfl⟩
    one := NNReal.coe_le_coe.mp hn
    mul hx hy := (nnnorm_mul_le _ _).trans (mul_le_mul' hx hy) }
  let pt (v : Valuation R ℝ≥0) (hv : G.Admits v) : BerkovichSpectrum R :=
    ⟨v, fun x ↦ hv _ _ le_rfl⟩
  let col (v : Valuation R ℝ≥0) :=
    if h : G.Admits v then decide (pt v h ∈ U) else false
  have approx : G.Approximable col := by
    apply G.split_induction h L Lpos
    intro v w hv hw hne
    simp only [col, dite_eq_left hv, dite_eq_left hw] at hne
    by_cases h1 : pt v hv ∈ U
    · exact find _ (pt w hw) h1 (fun h2 ↦ hne (by simp [h1, h2]))
    · have h2 : pt w hw ∈ U := by
        by_contra hz
        exact hne (by simp [h1, hz])
      obtain ⟨z, hz, he⟩ := find _ _ h2 h1
      exact ⟨z, hz, he.symm⟩
  obtain ⟨x, hx⟩ := approx
  refine ⟨x, fun v ↦ ?_⟩
  have hv : G.Admits v.val := fun x _ hx ↦ (v.apply_le_nnnorm x).trans hx
  simpa [col, label, hv, pt] using hx _ hv

/-- Every binary clopen partition is cut out modulo values `< 1` by an idempotent. -/
public theorem exists_idempotent [IsUltrametricDist R] [CompleteSpace R] [T2Space R]
    (hn : ‖(1 : R)‖ ≤ 1) (h : (p : R) = 0)
    {U : Set (BerkovichSpectrum R)} (hU : IsClopen U) [DecidablePred (· ∈ U)] :
    ∃ e : R, e * e = e ∧ ∀ v : BerkovichSpectrum R,
      v.val (e - if v ∈ U then 1 else 0) < 1 := by
  obtain ⟨x, hx⟩ := clopen_approx hn h hU
  let b (v : BerkovichSpectrum R) := decide (v ∈ U)
  have hx' (v : BerkovichSpectrum R) : v.val (x - label (b v)) < 1 := by
    simpa [label, b] using hx v
  have hxq (v : BerkovichSpectrum R) (n : ℕ) :
      v.val (x ^ (p ^ n) - label (b v)) < 1 :=
    pow_label h (hx' v) n
  have hpx (v : BerkovichSpectrum R) : v.val (x ^ p - x) < 1 := by
    simpa using v.val.map_sub_lt (hxq v 1) (hx' v)
  have hxx (v : BerkovichSpectrum R) : v.val (x * x - x) < 1 := by
    have h0 := hx v
    rw [show x * x - x = x * (x - 1) by ring, map_mul]
    split at h0
    · have h1 : v.val x ≤ 1 := by
        simpa using v.val.map_add_le h0.le (map_one v.val).le
      exact (mul_le_mul_of_nonneg_right h1 zero_le).trans_lt (by simpa using h0)
    · rw [sub_zero] at h0
      have h1 := v.val.map_sub_le h0.le (map_one v.val).le
      exact (mul_le_mul_of_nonneg_left h1 zero_le).trans_lt (by simpa using h0)

  have ht : Tendsto (fun n : ℕ ↦ p ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (Fact.out (p := p.Prime)).one_lt
  have hc : CauchySeq (fun n : ℕ ↦ x ^ (p ^ n)) := by
    apply NonarchimedeanAddGroup.cauchySeq_of_tendsto_sub_nhds_zero
    simpa only [Function.comp_def, char h, pow_succ', pow_mul] using
      (tendsto_pow_of_eval_lt_one hn hpx).comp ht
  obtain ⟨e, he⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨e, sub_eq_zero.mp ?_, fun v ↦ ?_⟩
  · exact tendsto_nhds_unique ((he.mul he).sub he) (by
      simpa only [Function.comp_def, char h, mul_pow] using (tendsto_pow_of_eval_lt_one hn hxx).comp ht)
  · obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp he 1 zero_lt_one).exists
    rw [dist_comm, dist_eq_norm] at hn
    have hv : v.val (e - x ^ (p ^ n)) < 1 :=
      (v.apply_le_nnnorm _).trans_lt (NNReal.coe_lt_coe.mp hn)
    simpa [label, b] using v.val.map_add_lt hv (hxq v n)

/-- The spectrum is (pre)connected if there are no nontrivial idempotents. -/
public theorem preconnected [IsUltrametricDist R] [CompleteSpace R] [T2Space R]
    (hn : ‖(1 : R)‖ ≤ 1) (h : (p : R) = 0)
    (he : ∀ e : R, e * e = e → e = 0 ∨ e = 1) :
    PreconnectedSpace (BerkovichSpectrum R) := by
  classical
  rw [preconnectedSpace_iff_clopen]
  intro U hU
  obtain ⟨e, he', hv⟩ := exists_idempotent hn h hU
  rcases he e he' with rfl|rfl
  · left; ext v
    simp only [Set.notMem_empty, iff_false]
    intro hz
    simpa [hz, Valuation.map_neg] using hv v
  · right; ext v
    simp only [Set.mem_univ, iff_true]
    by_contra hz
    simpa [hz] using hv v

end BerkovichSpectrum

end OAI.Analysis.Nonarchimedean
