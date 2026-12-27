module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Gauge.Patch

/-!
# A cascade of patches

Lift positions in the finite path group to loops in stages, at geometric scales.
At stage q the lifts have at most exponential length, and advance by prefixing a loop
that is constant among any samples that are even moderately close, outside a set of small
mass. This is uniform in the finite modulus.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath

open Filter Topology Finset
open scoped Classical

variable {X : Type} [TopologicalSpace X] {a : X} (L : Gauge (Loop a)) (d : ℕ)

abbrev Gauge.tag (n : ℕ+) : Gauge (Image (ZMod n) d a a) :=
  L.map Image.loop_surj

namespace Cascade

variable [Group.FG (Loop a)] [Module.Free ℤ (P ℤ d a a)]

/-! ## Ball volumes -/

omit [Module.Free ℤ (P ℤ d a a)] in
private lemma smallVol (n : ℕ+) [Fintype (Image (ZMod n) d a a)] (m : ℕ) [NeZero m]
    {r : ℝ} (h : Separates L d m r) :
    (L.tag d n).vol r ≤ Nat.card (Image (ZMod m) d a a) := by
  unfold Gauge.vol
  rw [sum_boole, Nat.cast_le]
  let S := univ.filter (fun x => (L.tag d n).size x ≤ r)
  let l (x : S) : Loop a := L.rep Image.loop_surj x.val
  have k (x : S) : L.size (l x) ≤ r := by
    unfold l Gauge.size
    rw [L.len_rep]
    exact (mem_filter.mp x.property).2
  change #S ≤ _
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  refine Nat.card_le_card_of_injective (fun x : S => Image.loop (l x)) ?_
  intro x y e
  have h' := h _ (k x) _ (k y) e
  refine Subtype.ext ((L.apply_rep Image.loop_surj x.val).symm.trans
    (Eq.trans ?_ (L.apply_rep Image.loop_surj y.val)))
  refine Image.ext ?_
  simpa only [extend_cls] using! congrArg (extend (ZMod n)) h'

private lemma spatial {t : ℝ} (h : 4 ≤ t) :
    2 * t^3 * t * (t+1) ≤ t^6 := by
  have : 0 ≤ t := by linarith
  rw [show 2*t^3*t*(t+1) = t^4 * (2*(t+1)) by ring, show t^6 = t^4 * t^2 by ring]
  gcongr
  nlinarith

private lemma eventual :
    ∀ᶠ t : ℕ in atTop, 4 ≤ t ∧ ∀ n : ℕ+, ∀ [Fintype (Image (ZMod n) d a a)],
      (L.tag d n).vol (2*(t:ℝ)^3*t*(t+1)) ≤ 2 ^ t := by
  obtain ⟨k,hk⟩ := separates_poly L d
  obtain ⟨e,he⟩ := Image.card_le d a a
  let h := tendsto_pow_const_div_const_pow_of_one_lt ((1+6*k)*e) (show 1 < 2 by norm_num)
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one), eventually_ge_atTop 4] with t ht ht4
  refine ⟨ht4, fun n _ => ?_⟩
  have h4 : (4:ℝ) ≤ t := by exact_mod_cast ht4
  have : 0 < t := by omega
  let m := t^(1+6*k)
  have : NeZero m := ⟨by unfold m; positivity⟩
  refine (smallVol L d n m (hk _ _ ?_)).trans ?_
  · have b : max 2 (2*(t:ℝ)^3*t*(t+1)) ≤ (t:ℝ)^6 :=
      max_le ((by norm_num : (2:ℝ) ≤ 4^6).trans (by gcongr)) (spatial h4)
    unfold m
    rw [Nat.cast_pow, pow_add, pow_one, pow_mul]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) b k) (by norm_num)).trans_lt
      (by gcongr; linarith)
  · refine (Nat.cast_le.mpr (he (ZMod m))).trans ?_
    rw [Nat.card_eq_fintype_card, ZMod.card, Nat.cast_pow]
    unfold m
    rw [Nat.cast_pow, ← pow_mul]
    exact ((div_lt_one (by positivity)).mp ht).le

/-! ## One scale -/

variable {G I : Type} [Group G] [Fintype I]

def Light (w : I → ℝ) (s : Set I) (p : ℝ) :=
  ∑ i with i ∈ s, w i ≤ p * ∑ i, w i

lemma Light.mono {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    {s : Set I} {p r : ℝ} (h : Light w s p) (e : p ≤ r) : Light w s r :=
  h.trans (mul_le_mul_of_nonneg_right e (sum_nonneg fun i _ => hw i))

lemma Light.union {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    {s t : Set I} {p r : ℝ} (h : Light w s p) (k : Light w t r) :
    Light w (s ∪ t) (p+r) := by
  unfold Light
  rw [add_mul]
  refine le_trans ?_ (add_le_add h k)
  simp only [sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [hs, ht, hw]

def guard (K : ℝ) (q : ℕ) : ℝ := K * (4^q)^2

lemma guard_succ {K : ℝ} (h : 1 ≤ K) (q : ℕ) : guard K q ≤ guard K (q+1) := by
  unfold guard
  gcongr <;> linarith

structure Scale (M : Gauge G) (u : I → G) (w : I → ℝ) (K b : ℝ) (q : ℕ) where
  f : G → G
  s : Set I
  radius (x) : M.dist x (f x) ≤ b^(q+1)
  stop : (Nat.card G : ℝ) ≤ b^(q+1) → ∀ x, f x = 1
  safe (i) : i ∉ s → M.Safe (guard K q) f (u i)
  light : Light w s (4^q)⁻¹

private lemma scale [Fintype G] (M : Gauge G)
    (u : I → G) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (K : ℝ) (q t : ℕ) (b : ℝ)
    (ht : max (max 4 K) (4^q) ≤ t) (r : (t:ℝ)^6 ≤ b^(q+1))
    (h : M.vol (2*(t:ℝ)^3*t*(t+1)) ≤ 2 ^ t) :
    Nonempty (Scale M u w K b q) := by
  by_cases e : (Nat.card G : ℝ) ≤ b^(q+1)
  · refine ⟨⟨fun _ => 1, ∅, fun x => le_trans ?_ e, fun _ _ => rfl,
      fun _ _ _ _ => rfl, ?_⟩⟩
    · exact Nat.cast_le.mpr (M.len_card _).le
    · unfold Light
      simpa using mul_nonneg (show (0:ℝ) ≤ (4^q)⁻¹ by positivity)
        (sum_nonneg (s:=univ) (fun i _ => hw i))
  simp only [max_le_iff] at ht
  have : 0 < t := by exact_mod_cast (show (0:ℝ) < t by linarith)
  obtain ⟨f,hf,c⟩ := M.patch (by positivity) this h u w hw
  let s := {i | ¬ M.Safe ((t:ℝ)^3) f (u i)}
  have hk : guard K q ≤ (t:ℝ)^3 := by
    rw [guard, pow_succ' _ 2]
    gcongr
    · exact ht.1.2
    · exact ht.2
  refine ⟨⟨f, s, fun x => (hf x).trans ((spatial ht.1.1).trans r), fun h => (e h).elim,
    fun i hi y hy => not_not.mp (show ¬ ¬ M.Safe _ _ _ from hi) y (hy.trans hk), ?_⟩⟩
  exact Light.mono hw (show Light w s (t:ℝ)⁻¹ by simpa [Light,s] using c)
    (by gcongr; exact ht.2)

/-! ## Lifting -/

variable {H : Type} [Group H]
variable (M : Gauge H) {π : H →* G} (h : Function.Surjective π)
    {u : I → G} {w : I → ℝ} {K b : ℝ}
    (p : ∀ q, Scale (M.map h) u w K b q)

private def pref (q : ℕ) (x : G) : H :=
  M.rep h (((p (q+1)).f x)⁻¹ * (p q).f x)

private def z : ℕ → G → H
  | 0 => fun x => M.rep h (((p 0).f x)⁻¹ * x)
  | q+1 => fun x => pref M h p q x * z q x

private lemma lift_z (q : ℕ) (x : G) :
    π (z M h p q x) = ((p q).f x)⁻¹ * x := by
  induction q with
  | zero => exact M.apply_rep h _
  | succ q ih =>
    rw [z, map_mul, pref, M.apply_rep, ih, mul_assoc, mul_inv_cancel_left]

private lemma pref_len (q : ℕ) (x : G) :
    M.size (pref M h p q x) ≤ b^(q+1+1) + b^(q+1) := by
  rw [pref, Gauge.size, M.len_rep]
  refine ((M.map h).dist_triangle _ x _).trans (add_le_add ?_ ((p q).radius _))
  rw [Gauge.dist_comm]
  exact (p _).radius _

private lemma z_len (hb : 4 ≤ b) (q : ℕ) (x : G) :
    M.size (z M h p q x) ≤ 2*b^(q+1) := by
  induction q with
  | zero =>
    rw [z, Gauge.size, M.len_rep]
    change (M.map h).dist ((p 0).f x) x ≤ _
    rw [Gauge.dist_comm]
    exact ((p 0).radius x).trans (by simp; linarith)
  | succ q ih =>
    rw [z]
    have k (u v) : M.size (u*v) ≤ M.size u + M.size v := by exact_mod_cast M.mul u v
    refine ((k _ _).trans (add_le_add (pref_len ..) ih)).trans ?_
    rw [pow_succ _ (q+1)]
    have : 0 ≤ b := by linarith
    nlinarith [pow_nonneg this (q+1)]

private lemma rep_one : M.rep h 1 = 1 := by
  by_contra e
  obtain ⟨_,_,_,_,k⟩ := M.prev e
  rw [M.len_rep, (M.map h).one] at k
  omega

private lemma tail (hb : 4 ≤ b) :
    ∃ lift : G → H, (∀ x, π (lift x) = x) ∧ z M h p =ᶠ[atTop] fun _ => lift := by
  obtain ⟨q₀,hq⟩ := eventually_atTop.1
    (((tendsto_pow_atTop_atTop_of_one_lt (show 1 < b by linarith)).comp
      (tendsto_add_atTop_nat 1)).eventually (eventually_ge_atTop (Nat.card G : ℝ)))
  refine ⟨z M h p q₀, fun x => ?_, eventually_atTop.2 ⟨q₀, fun q h' => ?_⟩⟩
  · rw [lift_z, (p _).stop (hq _ le_rfl), inv_one, one_mul]
  · induction q, h' using Nat.le_induction with
    | base => rfl
    | succ q eq ih =>
      funext x
      rw [z]
      dsimp only
      rw [pref, (p q).stop (hq _ eq), (p (q+1)).stop (hq _ (by omega)),
        inv_one, one_mul, rep_one, one_mul, ih]

/-! ## Packaging -/

/-- Lifts at geometric scales with coherent increments.
Each step changes by a prefix that is constant in a ball around each non-exceptional sample.
Lengths of the approximants and the steps are at most exponential. -/
structure Lifts (u : I → G) (w : I → ℝ) (K c : ℝ) where
  approx : ℕ → G → H
  step : ℕ → G → H
  next (q : ℕ) (x) : approx (q+1) x = step q x * approx q x
  lift : G → H
  exact_lift (x) : π (lift x) = x
  stable : approx =ᶠ[atTop] fun _ => lift
  size (q) (x) : M.size (approx q x) ≤ c^(q+1)
  fee (q) (x) : M.size (step q x) ≤ c^(q+1)
  bad : ℕ → Set I
  guard_step (q i) : i ∉ bad q → ∀ y, (M.map h).dist (u i) y ≤ guard K q →
    step q (u i) = step q y
  bound_bad (q) : Light w (bad q) (2 / 4^q)

private lemma package (hb : 4 ≤ b) (hK : 1 ≤ K) (hw : ∀ i, 0 ≤ w i)
    (p : ∀ q, Scale (M.map h) u w K b q) :
    Nonempty (Lifts M h u w K ((b+1)*b)) := by
  have : 0 ≤ b := by linarith
  have r (q : ℕ) : b+1 ≤ (b+1)^(q+1) :=
    le_self_pow₀ (by linarith) (by omega)
  obtain ⟨lift,e,s⟩ := tail M h p hb
  refine ⟨{
    approx := z M h p
    step := pref M h p
    next := fun _ _ => rfl
    lift := lift
    exact_lift := e
    stable := s
    size := fun q x => (z_len M h p hb q x).trans ?_
    fee := fun q x => (pref_len M h p q x).trans ?_
    bad := fun q => (p q).s ∪ (p (q+1)).s
    guard_step := ?_
    bound_bad := ?_
  }⟩
  · rw [mul_pow]; gcongr; linarith [r q]
  · rw [pow_succ' _ (q+1), mul_pow, ← add_one_mul]
    gcongr
    exact r q
  · intro q i hi y hy
    have h₁ := (p q).safe i (fun h => hi (Or.inl h)) y hy
    have h₂ := (p (q+1)).safe i (fun h => hi (Or.inr h)) y (hy.trans (guard_succ hK q))
    unfold pref
    rw [h₁,h₂]
  · intro q
    refine Light.mono hw (Light.union hw (p q).light (p (q+1)).light) ?_
    rw [pow_succ, div_eq_mul_inv, mul_inv]
    linarith [show (0:ℝ) ≤ (4^q)⁻¹ by positivity]

/-- Uniform cascade of patches for the path label quotients. -/
theorem path (K : ℝ) (hK : 1 ≤ K) :
    ∃ c : ℝ, 2 ≤ c ∧ ∀ (n : ℕ+) {I : Type} [Fintype I]
        (u : I → Image (ZMod n) d a a) (w : I → ℝ), (∀ i, 0 ≤ w i) →
      Nonempty (Lifts L Image.loop_surj u w K c) := by
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp (eventual L d)
  obtain ⟨s,hs⟩ := exists_nat_ge (max (max 4 K) n₀)
  simp only [max_le_iff] at hs
  let b := (s:ℝ)^6
  have hb : 4 ≤ b := hs.1.1.trans (le_self_pow₀ (by linarith [hs.1.1]) (by decide))
  refine ⟨(b+1)*b, by nlinarith, fun n I _ u w hw => package L _ hb hK hw ?_⟩
  intro q
  letI := Fintype.ofFinite (Image (ZMod n) d a a)
  let t := s^(q+1)
  have ht : (t:ℝ) = (s:ℝ)^(q+1) := Nat.cast_pow _ _
  have hs' : (s:ℝ) ≤ t := by rw [ht]; exact le_self_pow₀ (by linarith [hs.1.1]) (by omega)
  have ht' : n₀ ≤ t := by exact_mod_cast hs.2.trans hs'
  refine (scale (L.tag d n) u w hw K q t b ?_ ?_ ((hn₀ t ht').2 n)).some
  · refine max_le ((max_le hs.1.1 hs.1.2).trans hs') ?_
    rw [ht]
    exact (show (4:ℝ)^q ≤ 4^(q+1) by gcongr <;> linarith).trans
      (by gcongr; exact hs.1.1)
  · unfold b
    rw [ht, ← pow_mul, ← pow_mul, mul_comm]

end Cascade
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath
