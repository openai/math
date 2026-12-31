module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Clears

/-!
# Daylight

Loads on regions at readable gates; approximate division test.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms

open Gauge Filter Topology

variable {A B : Type} [CommRing A] [CommRing B] {r : Gauge A} {u : A}

namespace Dawn

def window (H : Dawn r u) : ℕ → Gauge A := H.choose

variable (H : Dawn r u)

lemma window_le (n x) : H.window n x ≤ r x := H.choose_spec.1 _ _

lemma tendsto (x) : Tendsto (fun d => H.window d x) atTop (𝓝 (r x)) := H.choose_spec.2.1 x

lemma cuts (d) : ∃ N : ℕ, H.window d (u ^ (N+1)) = 0 := by
  obtain ⟨N, h⟩ := H.choose_spec.2.2 d
  refine ⟨N, le_antisymm ?_ ((H.window d).nonneg _)⟩
  rw [pow_succ']
  exact ((H.window d).mul ..).trans h.le

variable (g : A)

lemma range_le (x d) :
    (H.window d).region (Submonoid.powers g) x ≤
      ⨆ d, (H.window d).region (Submonoid.powers g) x :=
  le_ciSup (f := fun d => (H.window d).region _ x)
    ⟨r x, by rintro _ ⟨i, rfl⟩; exact ((H.window i).region_le ..).trans (H.window_le ..)⟩ d

def load : Gauge A where
  toFun x := ⨆ d, (H.window d).region (Submonoid.powers g) x
  zero := by simp [Gauge.zero]
  add x y := ciSup_le fun d => (Gauge.add ..).trans (add_le_add
    (H.range_le g x d) (H.range_le g y d))
  mul x y := ciSup_le fun d => (Gauge.mul ..).trans (H.range_le g y d)

lemma load_le {x z} (h : ∀ d, (H.window d).region (Submonoid.powers g) x ≤ z) :
    H.load g x ≤ z := ciSup_le h

lemma persists (S : Submonoid A) (x : A) :
    (H.load g).region S x ≤ r.region (S ⊔ Submonoid.powers g) x := by
  apply r.le_region
  intro t ht
  obtain ⟨s, hs, z, hz, rfl⟩ := Submonoid.mem_sup.mp ht
  rw [mul_comm s, mul_assoc]
  refine ((H.load g).region_le_mul hs x).trans (H.load_le g fun d => ?_)
  exact ((H.window d).region_le_mul hz _).trans (H.window_le ..)

lemma cover {ι : Type*} [Fintype ι] {f : ι → A} (hf : Ideal.span (Set.range f) = ⊤)
    (S : Submonoid A) (x) :
    r.region S x ≤ ∑ i, (H.load (f i)).region S x := by
  refine le_of_tendsto_of_tendsto' (r.tendsto_region S x)
    (tendsto_finsetSum _ fun i _ => (H.load (f i)).tendsto_region S x) fun t => ?_
  exact le_of_tendsto' (H.tendsto _) fun d =>
    ((H.window d).cover hf _).trans (Finset.sum_le_sum fun i _ => H.range_le ..)

def Awake (S : Submonoid A) : Prop :=
  ∀ T : Submonoid A, S ≤ T → 0 < r.region T 1 → 0 < (H.load g).region T 1

lemma Awake.mono {H : Dawn r u} {g : A} {S T : Submonoid A} (h : H.Awake g S)
    (hle : S ≤ T) : H.Awake g T := fun U hu => h U (hle.trans hu)

lemma two {ι κ : Type*} [Fintype ι] [Fintype κ] {f : ι → A} {v : κ → A}
    (hf : Ideal.span (Set.range f) = ⊤)
    (hcard : Fintype.card ι < Fintype.card κ)
    (R : ∀ j, Dawn r (v j)) {S : Submonoid A} (hS : 0 < r.region S 1) :
    ∃ T : Submonoid A, S ≤ T ∧ 0 < r.region T 1 ∧
      ∃ i, f i ∈ T ∧ ∃ j k, j ≠ k ∧ (R j).Awake (f i) T ∧ (R k).Awake (f i) T := by
  let s := {U : Submonoid A | S ≤ U ∧ 0 < r.region U 1}
  let supp (U : Submonoid A) : Set (ι × κ) :=
    {p | 0 < ((R p.2).load (f p.1)).region U 1}
  have hn : s.Nonempty := ⟨_, le_rfl, hS⟩
  obtain ⟨_, ⟨U, ⟨hU, hu⟩, rfl⟩, hmin⟩ :=
    Set.Finite.exists_minimalFor id (supp '' s) (Set.toFinite _) (hn.image _)
  have awake (j : κ) : ∃ i, (R j).Awake (f i) U := by
    obtain ⟨i, hi⟩ : ∃ i, 0 < ((R j).load (f i)).region U 1 := by
      by_contra! bad
      exact (hu.trans_le ((R j).cover hf U _)).not_ge
        (Finset.sum_nonpos fun i _ => bad i)
    refine ⟨i, fun T ht hp => ?_⟩
    have : supp U ⊆ supp T :=
      hmin ⟨T, ⟨hU.trans ht, hp⟩, rfl⟩ (fun p h => lt_of_lt_of_le h
        (((R p.2).load (f p.1)).region_anti ht 1))
    exact @this (i,j) hi
  choose loc haw using awake
  obtain ⟨j, k, hjk, he⟩ := Fintype.exists_ne_map_eq_of_card_lt loc hcard
  have hp := (haw j U le_rfl hu).trans_le ((R j).persists _ _ _)
  exact ⟨_, hU.trans le_sup_left, hp, loc j,
    le_sup_right (α := Submonoid A) (Submonoid.mem_powers _),
    j, k, hjk, (haw j).mono le_sup_left,
    Awake.mono (by rw [he]; exact haw k) le_sup_left⟩

end Dawn

variable [Algebra A B]

/-- Elements with denominators from D(g). -/
def pieces (B : Type) [CommRing B] [Algebra A B] (g : A) : Subring B where
  carrier := {x | ∃ (a : A) (n : ℕ), algebraMap A B (g^n) * x = algebraMap A B a}
  zero_mem' := ⟨0, 0, by simp⟩
  one_mem' := ⟨1, 0, by simp⟩
  neg_mem' := by
    rintro x ⟨a, n, h⟩
    exact ⟨-a, n, by rw [mul_neg, h, map_neg]⟩
  add_mem' := by
    rintro x y ⟨a, n, h⟩ ⟨b, m, k⟩
    exact ⟨g^m*a + g^n*b, n+m, by
      rw [map_add, map_mul, map_mul, ← h, ← k, pow_add, map_mul]; ring⟩
  mul_mem' := by
    rintro x y ⟨a, n, h⟩ ⟨b, m, k⟩
    exact ⟨a*b, n+m, by rw [pow_add, map_mul, mul_mul_mul_comm, h, k, map_mul]⟩

lemma pieces_mem (g a : A) : algebraMap A B a ∈ pieces B g :=
  ⟨a, 0, by simp⟩

namespace Gauge

variable (B) {w : A} [IsLocalization.Away w B] {S : Submonoid A}

abbrev here (r : Gauge A) (hw : w ∈ S) : Gauge B :=
  r.localize B (Submonoid.powers w) S (Submonoid.powers_le.mpr hw)

lemma here_one (r : Gauge A) (hw : w ∈ S) : r.here B hw 1 = r.region S 1 := by
  rw [← map_one (algebraMap A B)]
  exact r.localize_algebraMap ..

lemma piece_clears (g : A) (x : B) :
    ∃ k : ℕ, (algebraMap A B w)^k * x ∈ pieces B g := by
  obtain ⟨⟨a, _, n, rfl⟩, hx⟩ := IsLocalization.surj (Submonoid.powers w) x
  change x * algebraMap A B (w^n) = algebraMap A B a at hx
  exact ⟨n, by rw [mul_comm, ← map_pow, hx]; exact pieces_mem ..⟩

end Gauge

namespace Dawn

variable {w g : A} [IsLocalization.Away w B] {S : Submonoid A}

lemma vanishing (H : Dawn r u) (hr : r.Strong) (hw : w ∈ S)
    {y : B} {b : ℕ → B} {η : ℝ}
    (hb : Clears ((r.here B hw).close (pieces B g)) (algebraMap A B w) b)
    (hy : ∀ n, r.here B hw (y - (algebraMap A B u)^(n+1)*b n) ≤ η) :
    (H.load g).here B hw y ≤ η := by
  obtain ⟨k, hk⟩ := hb
  obtain ⟨⟨c, _, l, rfl⟩, hc⟩ := IsLocalization.surj (Submonoid.powers w) y
  let a := w^k*c
  have ha : y * algebraMap A B (w^l*w^k) = algebraMap A B a := by
    rw [map_mul, ← mul_assoc]
    change y * algebraMap A B (w^l) = algebraMap A B c at hc
    rw [hc, mul_comm, ← map_mul]
  rw [here, (H.load g).localize_spec _ _ _ _ (S.mul_mem (S.pow_mem hw l)
    (S.pow_mem hw k)) ha]
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨t, ht⟩ := ((r.tendsto_mass S).eventually
    (gt_mem_nhds (show r.region S 1 < _ from lt_add_of_pos_right _ (half_pos hε)))).exists
  change r t < r.region S 1 + ε/2 at ht
  refine ((H.load g).region_le_mul t.prop a).trans (H.load_le g fun d => ?_)
  obtain ⟨n, hn⟩ := H.cuts d
  obtain ⟨z, ⟨v, m, hv⟩, hz⟩ := hk n _ (half_pos hε)
  let p := g^m*a - u^(n+1)*(w^l*v)
  let f := algebraMap A B
  have hp : r.region S p ≤ η + ε/2 := by
    have he : f p =
        f (g^m * (w^l*w^k)) * (y - f u ^ (n+1)*b n) +
        f (u^(n+1)*w^l*g^m) * (f w ^ k*b n - z) := by
      unfold f p
      rw [map_sub, map_mul, ← ha, map_mul _ (u^_) _, map_mul _ _ v, ← hv]
      simp only [map_mul, map_pow]; ring
    change algebraMap A B p = _ at he
    rw [← show r.here B hw (algebraMap A B p) = _ from r.localize_algebraMap .., he]
    exact (Gauge.add ..).trans (add_le_add ((Gauge.mul ..).trans (hy n))
      ((Gauge.mul ..).trans hz))
  refine ((H.window d).region_le_mul (show g^m ∈ Submonoid.powers g from ⟨_, rfl⟩) _).trans ?_
  rw [show g^m*(t.val*a) = t.val*p + t.val*(w^l*v)*(u^(n+1)) by unfold p; ring]
  refine ((H.window d).add ..).trans ((add_le_add
    ((H.window_le ..).trans (hr.uniform t.prop p)) (((H.window d).mul ..).trans hn.le)).trans ?_)
  linarith

lemma Awake.tiny {H : Dawn r u} (h : H.Awake g S) (hw : w ∈ S)
    {y : B} (hy : (H.load g).here B hw y ≤ 0) {η : ℝ} (hη : 0 < η) :
    ∃ k : ℕ, r.here B hw (y^k) ≤ η := by
  obtain ⟨⟨c, d⟩, hc⟩ := IsLocalization.surj (Submonoid.powers w) y
  change y * algebraMap A B d = algebraMap A B c at hc
  have hd : (d : A) ∈ S := Submonoid.powers_le.mpr hw d.prop
  rw [here, (H.load g).localize_spec _ _ _ _ hd hc] at hy
  have hlim : r.region (S ⊔ Submonoid.powers c) 1 ≤ 0 := by
    by_contra! hp
    have := h _ le_sup_left hp
    rw [region_sup] at this
    apply this.not_ge
    refine (Gauge.region_le_mul _ (Submonoid.mem_powers c) 1).trans ?_
    rwa [mul_one]
  rw [region_sup] at hlim
  obtain ⟨k, hk⟩ := (((r.region S).tendsto_powers c 1).eventually
    (gt_mem_nhds (lt_of_le_of_lt hlim hη))).exists
  change r.region S (c^k*1) < η at hk
  rw [mul_one] at hk
  refine ⟨k, Eq.trans_le (r.localize_spec _ _ _ _ (S.pow_mem hd k) ?_) hk.le⟩
  rw [map_pow, ← mul_pow, hc, map_pow]
