module

public import OAI.NumberTheory.BSD.AG.Jet.Unary

/-!
# Root multiset of a unary section

Here we need a variant of the seed's `cost_factor`
(`OAI.NumberTheory.RankCircuits.EC.Weight`) with more information: a multiset,
with multiplicities giving orders of vanishing, working simultaneously
at all places. Compare `OAI.NumberTheory.ShaFiniteness.Jets.SectionDivisor` in
the seed, which also keeps multiplicities, in its divisor formalism.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.AG
open RankCircuits RankCircuits.EC ShaFiniteness
open scoped Classical

variable {E : Geo} {n : ℕ}

/-- Root multiset and its factorization properties. -/
public structure UnaryRoots (f : Sects E 1 n) (s : Multiset Pt) : Prop where
  card : s.card = n
  sum : s.sum = 0
  order (P : Pt) : unaryOrder E n P f = s.count P
  factor (w : World) : ∃ c : ℝ, 0 < c ∧ ∀ P : Pt,
    feeS E 1 n w f P = c * (s.map fun R => E.delta w (P - R)).prod

public lemma analyticOrderAt_trace_psi (T : Theta) (z x : Z) :
    analyticOrderAt (T.trace 1 z (T.psi z) x) 0 =
      if pr x = -pr z then 1 else 0 := by
  have h := ((T.sec_psi z).hol x).ana
  rw [← add_eq_zero_iff_eq_neg]
  split
  next hz =>
    apply h.analyticOrderAt_eq_one_of_zero_deriv_ne_zero
    · rw [T.trace_zero, T.psi_eq_zero]; exact hz
    · rw [(T.deriv_trace_psi_period (by rw [map_add, hz])).deriv]
      simp
  next hn =>
    rwa [h.analyticOrderAt_eq_zero, T.trace_zero, ne_eq, T.psi_eq_zero]

private def rootLabel : Z →+ Pt := -pr

private def product (E : Geo) (c : ℂ) (l : Multiset Z) (x : Z) :=
  c * (l.map fun z => E.T.psi z x).prod

private structure HasRoots (E : Geo) (d : ℤ) (u : Z) (F : Z → ℂ) (s : Multiset Pt) :
    Prop where
  sec : E.T.Sec d u F
  order (x : Z) : analyticOrderAt (E.T.trace d u F x) 0 = s.count (pr x)
  factor (w : World) : ∃ c : ℝ, 0 < c ∧ ∀ x : Z,
    w.v (F x) / E.weight w d u x =
      c * (s.map fun R => E.delta w (pr x - R)).prod

private lemma roots_product (E : Geo) {c : ℂ} (hc : c ≠ 0) (l : Multiset Z) :
    HasRoots E l.card l.sum (product E c l) (l.map rootLabel) := by
  induction l using Multiset.induction with
  | empty =>
    rw [show product E c 0 = fun _ => c by ext; simp [product]]
    rw [Multiset.card_zero, Nat.cast_zero, Multiset.sum_zero, Multiset.map_zero]
    refine ⟨E.T.sec_const _, ?_, fun w => ⟨w.v c, w.v.pos hc, by simp⟩⟩
    intro x
    rw [E.T.trace_const]
    rw [Multiset.count_zero, Nat.cast_zero]
    exact analyticAt_const.analyticOrderAt_eq_zero.mpr hc
  | @cons z l h =>
    rw [show product E c (z ::ₘ l) = (fun x => E.T.psi z x * product E c l x) by
      funext x; simp [product, mul_left_comm]]
    rw [Multiset.card_cons, Nat.cast_add, Nat.cast_one, add_comm _ (1 : ℤ),
      Multiset.sum_cons, Multiset.map_cons]
    refine ⟨(E.T.sec_psi z).mul h.sec, ?_, ?_⟩
    · intro x
      rw [E.T.trace_mul]
      refine (analyticOrderAt_mul ((E.T.sec_psi z).hol x).ana (h.sec.hol x).ana).trans ?_
      rw [h.order, analyticOrderAt_trace_psi]
      simp [rootLabel, Multiset.count_cons, add_comm]
    · intro w
      obtain ⟨b, hb, he⟩ := h.factor w
      refine ⟨Real.exp (E.logN w (pr z)) * b, mul_pos (Real.exp_pos _) hb, fun x => ?_⟩
      rw [map_mul, E.weight_add, ← div_mul_div_comm, E.cost_psi, he]
      rw [Multiset.map_cons, Multiset.prod_cons, show rootLabel z = -pr z from rfl,
        sub_neg_eq_add]
      ring

private lemma HasRoots.lower {f : Sects E 1 n} {s : Multiset Pt}
    (h : HasRoots E n 0 (raiseS E 1 n f) s) (hc : s.card = n) (hs : s.sum = 0) :
    UnaryRoots f s where
  card := hc
  sum := hs
  order P := by simpa only [unaryOrder, pr_up] using h.order P.up
  factor w := by
    obtain ⟨c, hc, he⟩ := h.factor w
    refine ⟨c, hc, fun P => ?_⟩
    rw [← pr_up P, feeS_pr, one_pow, one_mul]
    exact he _

private lemma product_of_sec {F : Z → ℂ} (h : E.T.Sec n 0 F) :
    ∃ (c : ℂ) (l : Multiset Z), l.card = n ∧ l.sum = 0 ∧ F = product E c l := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · rw [Nat.cast_zero] at h
    exact ⟨F 0, 0, rfl, rfl, funext fun x => by simpa [product] using h.constant x 0⟩
  obtain ⟨a, c, hs, he⟩ := h.factor_pos hn
  refine ⟨c, Finset.univ.val.map a, by simp, hs, ?_⟩
  funext x
  rw [he, product, Multiset.map_map]
  rfl

public theorem exists_unaryRoots {f : Sects E 1 n} (hf : f ≠ 0) :
    ∃ s, UnaryRoots f s := by
  have h : E.T.Sec n 0 (raiseS E 1 n f) := by simpa using mem_Sects.mp f.property
  obtain ⟨c, l, hc, hs, e⟩ := product_of_sec h
  have hn : c ≠ 0 := by
    rintro rfl
    apply hf
    apply Subtype.ext
    apply raiseS_injective E 1 n
    rw [e]
    funext
    simp [product]
  have r := roots_product E hn l
  rw [hc, hs, ←e] at r
  exact ⟨_, r.lower (by simpa) (by rw [← map_multiset_sum, hs, map_zero])⟩

set_option backward.isDefEq.respectTransparency false in
private lemma lift_labels (s : Multiset Pt) (hs : s.sum = 0) :
    ∃ l : Multiset Z, l.map rootLabel = s ∧ l.sum = 0 := by
  induction s using Multiset.induction with
  | empty => exact ⟨0, rfl, rfl⟩
  | @cons P s _ =>
    let l := s.map fun Q => -Q.up
    have hl : l.map rootLabel = s := by
      simp [l, Multiset.map_map, rootLabel]
    rw [Multiset.sum_cons] at hs
    refine ⟨(-l.sum) ::ₘ l, ?_, by simp⟩
    rw [Multiset.map_cons, hl, map_neg, map_multiset_sum, hl, ← eq_neg_of_add_eq_zero_left hs]

public theorem exists_with_unaryRoots (E : Geo) {s : Multiset Pt}
    (hc : s.card = n) (hs : s.sum = 0) :
    ∃ f : Sects E 1 n, UnaryRoots f s := by
  obtain ⟨l, rfl, hl⟩ := lift_labels s hs
  have h := roots_product E (c := 1) one_ne_zero l
  rw [show l.card = n by simpa using hc, hl] at h
  have h' : E.T.Sec (1^2 * n : ℕ) 0 (product E 1 l) := by simpa using h.sec
  refine ⟨⟨_, Sects_lowerS h'⟩, HasRoots.lower ?_ hc hs⟩
  simpa only [raiseS_lowerS h']

namespace UnaryRoots

variable {f : Sects E 1 n} {s s' : Multiset Pt}

public lemma unique (hs : UnaryRoots f s) (hs' : UnaryRoots f s') : s = s' := by
  ext P
  exact_mod_cast (hs.order P).symm.trans (hs'.order P)

public lemma ne (hs : UnaryRoots f s) : f ≠ 0 := by
  rintro rfl
  obtain ⟨P, hP⟩ := Infinite.exists_notMem_finset s.toFinset
  have h : unaryOrder E n P (0 : Pt → ℂ) = 0 := by
    simpa [Multiset.count_eq_zero.mpr (show P ∉ s by simpa using hP)] using hs.order P
  have := (unaryOrder_eq_zero (Sects E 1 n).zero_mem).mp h
  exact this rfl

end UnaryRoots


/-- Prescribe roots, padding to degree `n` with points satisfying `r`,
provided two free remain and such pairs can realize any sum. -/
public theorem pad_unaryRoots (E : Geo) {s : Multiset Pt} (hc : s.card + 2 ≤ n)
    {r : Pt → Prop} (hr : ∀ y, ∃ x, r x ∧ r (y - x)) :
    ∃ (f : Sects E 1 n) (t : Multiset Pt), UnaryRoots f (s + t) ∧ ∀ x ∈ t, r x := by
  obtain ⟨a, ha, -⟩ := hr 0
  let u := Multiset.replicate (n - s.card - 2) a
  obtain ⟨x, hx, hx'⟩ := hr (-(s.sum + u.sum))
  let t := x ::ₘ (-(s.sum + u.sum) - x) ::ₘ u
  have hc : (s + t).card = n := by
    simp only [t, u, Multiset.card_add, Multiset.card_cons, Multiset.card_replicate]
    omega
  obtain ⟨f, hf⟩ := exists_with_unaryRoots E hc (by
    simp only [Multiset.sum_add, t, Multiset.sum_cons]
    abel)
  refine ⟨f, t, hf, ?_⟩
  intro y hy
  simp only [t, u, Multiset.mem_cons, Multiset.mem_replicate] at hy
  rcases hy with rfl | rfl | ⟨-,rfl⟩ <;> assumption

public theorem exists_unaryOrder (E : Geo) (P : Pt) {m : ℕ} (hn : m + 2 ≤ n) :
    ∃ f : Sects E 1 n, unaryOrder E n P f = m := by
  let s := Multiset.replicate m P
  have hr : ∀ y, ∃ x : Pt, P ≠ x ∧ P ≠ y - x := by
    intro y
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset ({P, y - P} : Finset Pt)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    exact ⟨x, Ne.symm hx.1, fun e => hx.2 (by rw [e]; abel)⟩
  obtain ⟨f, t, hf, ht⟩ := pad_unaryRoots E (show s.card + 2 ≤ n by simpa [s]) hr
  have : t.count P = 0 := Multiset.count_eq_zero.mpr fun h => ht _ h rfl
  exact ⟨f, by simp [hf.order, this, s]⟩

end OAI.NumberTheory.BSD.AG
