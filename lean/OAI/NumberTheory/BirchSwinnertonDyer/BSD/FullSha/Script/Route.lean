module
public import Mathlib.Analysis.Complex.ExponentialBounds
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Script.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Contact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.FieldClose

/-!
# Arithmetic payments for inertia

We need the ordinary terms `delta` to move cheaply within inertia
orbits of branches.

Over ℓ use the fact that on vertical success (`Win`), the center
approximation forces deep congruence even when twisting.
Over other good primes there is no twisting and inertia has order
at most two; here we obtain precision ≥ half-log-prime.
Importantly the latter payment is only needed where inertia
actually moves at least one ordinary point vertically.

Here is the toll construction and comparison witnesses.
The witnesses include absolute lifts and local parameters `π`
for use with Blackboard.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

namespace Script

open Obs Common P2 Filter

variable {X : Surface} {k : Knob} {s : Stage k} {K K' : Level} {p : Nat.Primes}

section

/-! ## Match depths -/

lemma radius_lt (p : Nat.Primes) : (p : ℝ)⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ (by exact_mod_cast p.property.one_lt)

lemma radius_le (hl : s.P ≤ Real.log p) : (p : ℝ)⁻¹ ≤ Real.exp (-s.P) := by
  rw [Real.exp_neg]
  have := p.property.pos
  exact inv_anti₀ (Real.exp_pos _) ((Real.le_log_iff_exp_le (by positivity)).mp hl)

def highRadius (s : Stage k) (p : Nat.Primes) : ℝ :=
  ((p : ℝ) ^ s.pow 1000)⁻¹

lemma highRadius_pos (s : Stage k) (p : Nat.Primes) : 0 < highRadius s p := by
  have := p.property.pos
  unfold highRadius; positivity

lemma highRadius_lt (s : Stage k) (p : Nat.Primes) : highRadius s p < 1 :=
  inv_lt_one_of_one_lt₀
    (one_lt_pow₀ (by exact_mod_cast p.property.one_lt) (NeZero.ne _))

lemma highRadius_le (s : Stage k) (hp : 2 < p.val) :
    highRadius s p ≤ Real.exp (-(s.P ^ (900 : ℝ))) := by
  rw [highRadius, Real.exp_neg]
  refine inv_anti₀ (Real.exp_pos _) ((Real.le_log_iff_exp_le (by positivity)).mp ?_)
  have hlog : 1 ≤ Real.log p := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    exact Real.exp_one_lt_three.le.trans (by exact_mod_cast hp)
  rw [Real.log_pow, s.cast_pow]
  exact (Real.rpow_le_rpow_of_exponent_le s.one_lt_P.le
    (by norm_num : (900:ℝ) ≤ (1000:ℕ))).trans (le_mul_of_one_le_right (by positivity) hlog)

lemma abs_nat (u : Pins K p) : u.finite.abs p.val = (p : ℝ)⁻¹ := by
  simpa using u.finite.abs_p

lemma abs_high (u : Pins K p) (s : Stage k) :
    u.finite.abs ((p : ℕ) ^ s.pow 1000 : K) = highRadius s p := by
  rw [map_pow, abs_nat, inv_pow]
  rfl

lemma eventually_half (p : Nat.Primes) :
    ∀ᶠ K : Level in atTop, ∀ u : Pins K p,
      ∃ π : K, u.finite.abs π = Real.exp (-(Real.log p / 2)) := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (p.val : Qbar) (by decide : 0 < 2)
  obtain ⟨F, hF⟩ := Level.exists_mem x
  filter_upwards [eventually_ge_atTop F] with K hK u
  let y : K := ⟨x, Level.le_iff.mp hK hF⟩
  have hy : y ^ 2 = p.val := Subtype.ext hx
  refine ⟨y, (sq_eq_sq₀ (u.finite.abs.nonneg _) (Real.exp_pos _).le).mp ?_⟩
  rw [← map_pow, hy, abs_nat, ← Real.exp_nat_mul, Nat.cast_ofNat, mul_neg,
    mul_div_cancel₀ _ (by norm_num), Real.exp_neg, Real.exp_log]
  exact_mod_cast p.property.pos

/-! ## Grouping by prime -/

def bill (f : Place K → ℝ) (b : Place ℚ) : ℝ :=
  ∑ u : Fiber K b, f u.val

lemma bill_cover {f : Place K → ℝ} (hf : ∀ u, 0 ≤ f u) (t : Finset (Place K))
    (S : Finset Nat.Primes) :
    ∃ T : Finset Nat.Primes, S ⊆ T ∧
      ∑ u ∈ t, f u ≤ bill f (.infinite ratInf) + ∑ p ∈ T, bill f (.finite (ratPlace p)) := by
  classical
  let e : Nat.Primes ↪ Place ℚ := ⟨fun p => .finite (ratPlace p), fun _ _ => Place.finite.inj⟩
  let g := Function.invFun e
  let T := S ∪ t.image (fun u => g (u.below ℚ))
  refine ⟨T, Finset.subset_union_left, ?_⟩
  have h (u) (hu : u ∈ t) : u.below ℚ ∈ insert (.infinite ratInf) (T.map e) := by
    have hb : g (u.below ℚ) ∈ T :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, hu, rfl⟩)
    revert hb
    cases u.below ℚ with
    | infinite v => intro; exact Finset.mem_insert_self _ _
    | finite p =>
      change g (e p) ∈ T → _
      rw [show g (e p) = p from Function.leftInverse_invFun e.injective p]
      exact fun hp => Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨p, hp, rfl⟩)
  rw [← Finset.sum_fiberwise_of_maps_to h]
  refine le_trans (Finset.sum_le_sum (g := bill f) (fun b _ => ?_)) ?_
  · unfold bill
    let e' : Fiber K b ↪ Place K := Function.Embedding.subtype _
    rw [show ∑ u : Fiber K b, f u.val = ∑ u ∈ Finset.univ.map e', f u
      from (Finset.sum_map _ e' f).symm]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun u hu => Finset.mem_map.mpr
        ⟨⟨u, (Finset.mem_filter.mp hu).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ _ => hf _)
  · rw [Finset.sum_insert (by simp [e]), Finset.sum_map]
    exact le_rfl

lemma bill_const {b : Place ℚ} {f : Place K → ℝ} {c : ℝ}
    (hc : ∀ u : Fiber K b, f u.val ≤ u.mass * c) : bill f b ≤ c :=
  (Finset.sum_le_sum (fun u _ => hc u)).trans_eq
    (by rw [← Finset.sum_mul, Fiber.sum_mass, one_mul])

lemma bill_toll {f : Place K → ℝ} (hf : ∀ u, 0 ≤ f u)
    {g deg C E : ℕ} {S : Finset Nat.Primes}
    (M : Margins s g deg S.card C E) {ℓ : Nat.Primes} (hl : ℓ ∉ S)
    (inf : bill f (.infinite ratInf) ≤ 1)
    (bad : ∀ p ∈ S, bill f (.finite (ratPlace p)) ≤ s.P)
    (special : bill f (.finite (ratPlace ℓ)) ≤
      s.P ^ (120 : ℝ) * (s.P ^ (-200 : ℝ) + loss s))
    (good : ∀ T : Finset Nat.Primes, (∀ p ∈ T, p ∉ S ∧ p ≠ ℓ) →
      ∑ p ∈ T, bill f (.finite (ratPlace p)) ≤
        s.P ^ (-4 * (k.u : ℝ)) * (s.m * s.P ^ E))
    (t : Finset (Place K)) : ∑ u ∈ t, f u ≤ s.P ^ (1.05 : ℝ) := by
  obtain ⟨T, hT, h⟩ := bill_cover hf t (insert ℓ S)
  refine h.trans (le_trans ?_ M.toll)
  rw [← Finset.sum_sdiff hT, Finset.sum_insert hl]
  rw [add_comm (∑ _ ∈ T \ _, _), add_comm (bill f (.finite (ratPlace ℓ))), ← add_assoc,
    ← add_assoc]
  refine add_le_add (add_le_add (add_le_add inf ?_) special) (good _ ?_)
  · exact (Finset.sum_le_sum bad).trans_eq (by simp)
  · intro p hp
    simp at hp
    exact ⟨hp.2.2, hp.2.1⟩

variable {K₀ : Level} {h : K₀ ≤ K}

/-- Bill using coverage of all but a rare set of vertical places. -/
lemma bill_events (σ : Branch h) (h' : K ≤ K') (event : Pins K p → Prop)
    [DecidablePred event] {f : Place K' → ℝ} {c d : ℝ}
    (hf : ∀ u : Pins K' p, f u.val ≤ u.mass *
      (c + if event (σ.target (u.down h')) then d else 0)) :
    bill f (.finite (ratPlace p)) ≤
      c + d * (PlaceOver.μ _).real {x | event (Fiber.res K x)} := by
  refine (Finset.sum_le_sum (fun u _ => hf u)).trans_eq ?_
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Fiber.sum_mass, one_mul,
    σ.sum_target h' (fun v => if event v then d else 0),
    Fiber.prob_res, mul_comm d, Finset.sum_mul]
  simp [apply_ite]

open MeasureTheory in
lemma any_le {event : Fin s.m → Above p → Prop} :
    (PlaceOver.μ _).real {x | ∃ i, event i x} ≤
    ∑ i, (PlaceOver.μ _).real {x | event i x} := by
  rw [_root_.Set.ofPred_exists]
  exact measureReal_iUnion_fintype_le _

lemma bill_good (σ : Branch h) (h' : K ≤ K')
    (event : ∀ p, Fin s.m → Pins K p → Prop) {E : ℕ}
    (T : Finset Nat.Primes) {f : Place K' → ℝ}
    (hf : ∀ p ∈ T, ∀ u : Pins K' p,
      f u.val ≤ u.mass * (s.P ^ (-4 * (k.u : ℝ)) * Real.log p) ∧
      (0 < f u.val → ∃ i, event p i (σ.target (u.down h'))))
    (he : ∀ i, ∑ p ∈ T, Real.log p *
      (PlaceOver.μ _).real {x | event p i (Fiber.res K x)} ≤ s.P ^ E) :
    ∑ p ∈ T, bill f (.finite (ratPlace p)) ≤
      s.P ^ (-4 * (k.u : ℝ)) * (s.m * s.P ^ E) := by
  classical
  calc
    _ ≤ ∑ p ∈ T, s.P ^ (-4 * (k.u : ℝ)) * ∑ i, Real.log p *
        (PlaceOver.μ _).real {x | event p i (Fiber.res K x)} := by
      refine Finset.sum_le_sum (fun p hp => ?_)
      refine (bill_events σ h' (fun v => ∃ i, event p i v)
        (c := 0) (d := s.P ^ (-4 * (k.u : ℝ)) * Real.log p) ?_).trans ?_
      · intro u
        rw [zero_add]
        split
        · exact (hf p hp u).1
        · rename_i hn
          rw [mul_zero]
          exact le_of_not_gt (fun h => hn ((hf p hp u).2 h))
      · rw [zero_add, mul_assoc, ← Finset.mul_sum]
        have : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast p.property.one_lt.le)
        gcongr
        exact any_le
    _ ≤ _ := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (Finset.sum_le_sum (fun i _ => he i)).trans_eq (by simp)

lemma bill_special (σ : Branch h) (h' : K ≤ K')
    (event : Pins K p → Prop) {f : Place K' → ℝ}
    (hf : ∀ u : Pins K' p, f u.val ≤ u.mass * s.P ^ (120 : ℝ) ∧
      (¬ event (σ.target (u.down h')) →
       f u.val ≤ u.mass * (s.P ^ (120 : ℝ) * s.P ^ (-200 : ℝ))))
    (he : (PlaceOver.μ _).real {x | event (Fiber.res K x)} ≤ loss s) :
    bill f (.finite (ratPlace p)) ≤
      s.P ^ (120 : ℝ) * (s.P ^ (-200 : ℝ) + loss s) := by
  classical
  rw [mul_add]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left he (by positivity)))
  refine bill_events σ h' _ (fun u => ?_)
  split
  · exact (hf u).1.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (by positivity)) u.mass_pos.le)
  · rename_i hn
    rw [add_zero]
    exact (hf u).2 hn

end

/-! ## Setup -/

/-- Test primes: include p and all outside S with nonzero resource. -/
def tests (K : Level) (p : Nat.Primes) (S : Finset Nat.Primes) : Finset Nat.Primes :=
  insert p ((logDiff_finite K).toFinset \ S)

lemma self_tests (K : Level) (p : Nat.Primes) (S : Finset Nat.Primes) :
    p ∈ tests K p S := Finset.mem_insert_self ..

lemma disjoint_tests (K : Level) {S : Finset Nat.Primes} (hp : p ∉ S) :
    Disjoint S (tests K p S) := by simp [tests, hp, disjoint_sdiff_self_right]

/-- Comparison inputs for a positive-depth walk at the test prime q. -/
def Together (D : Core X s K) {q : Nat.Primes} (u : Pins K' q)
    (σ τ : Branch D.le) (κ : ℝ) : Prop :=
  ∃ π : K', π ≠ 0 ∧ u.finite.abs π ≤ Real.exp (-κ) ∧
    ∃ x : Above q, Fiber.res K' x = u ∧
      ∀ a, X.Close x (u.finite.abs π) (D.delta σ a) (D.delta τ a)

def Paid (D : Core X s K) (p : Nat.Primes) (S : Finset Nat.Primes) (h : K ≤ K') : Prop :=
  ∃ toll : Toll s K' (resource K) (Branch D.le),
    (∀ u σ τ, Linked h u σ τ → toll.credit u σ = toll.credit u τ) ∧
    ∀ v σ, toll.Active v σ →
      ∃ q ∈ tests K p S, ∃ u : Pins K' q, u.val = v ∧
        ∀ τ, Linked h v σ τ →
          D.delta σ = D.delta τ ∨
          ∃ κ, toll.License v σ κ (OrbitSmall D.le h v) ∧ Together D u σ τ κ

/-- Inputs: ordinary approximations at ℓ plus ramification controls. -/
structure Road (D : Core X s K) (ℓ : Nat.Primes) (S : Finset Nat.Primes) where
  C : ℕ
  E : ℕ
  M : Margins s X.g X.K.degree S.card C E
  charts : Charts D ℓ (highRadius s ℓ)
  out : ℓ ∉ S
  odd {q} : q ∉ S → 2 < q.val
  good {q} : q ∉ S → X.Good q
  base {q} : q ∉ S → ∀ x : Above q, x.inertia ≤ Gal X.K
  untwisted {q} : q ∉ S → q ≠ ℓ →
    ∀ (x : Above q) {σ}, σ.val ∈ x.inertia → D.c σ = 0
  two (v : FPlace K) : v.p ∉ S → v.p ≠ ℓ → v.ramificationIdx ℚ ≤ 2
  bad {q} : q ∈ S → logDiff K q ≤ s.P
  special : logDiff K ℓ ≤ s.P ^ (120 : ℝ)
  cost (i) (T : Finset Nat.Primes) : (∀ q ∈ T, q ∉ S ∧ q ≠ ℓ) →
    ∑ q ∈ T, Real.log q * (Above.μ q).real
      {x | ∃ σ : Gal X.K, σ.val ∈ x.inertia ∧ X.act σ (D.x i) ≠ D.x i} ≤ s.P ^ E

namespace Road

variable {D : Core X s K} {S : Finset Nat.Primes} {ℓ q : Nat.Primes}
  (R : Road D ℓ S)

/-- Inertia moves x_i. -/
def Move (D : Core X s K) (q) (i : Fin s.m) (v : Pins K q) : Prop :=
  ∃ σ : Gal X.K, K.res σ.val ∈ v.finite.inertiaOver ℚ ∧ X.act σ (D.x i) ≠ D.x i

include R in
lemma move_res (hq : q ∉ S) (x : Above q) (i) :
    Move D q i (Fiber.res K x) ↔
      ∃ σ : Gal X.K, σ.val ∈ x.inertia ∧ X.act σ (D.x i) ≠ D.x i := by
  simp_rw [Move, ← x.map_inertia]
  constructor
  · rintro ⟨σ, ⟨j, hj, he⟩, hn⟩
    let τ : Gal X.K := ⟨j, R.base hq _ hj⟩
    have h : D.res τ = D.res σ := Subtype.ext he
    exact ⟨τ, hj, (D.twist_ident h (D.x_over i)).1.trans_ne hn⟩
  · rintro ⟨σ, h, hn⟩
    exact ⟨σ, ⟨_, h, rfl⟩, hn⟩

include R in
lemma lift_link (hq : q ∉ S) (x : Above q) {h : K ≤ K'}
    {σ τ} (hl : Linked h (Fiber.res K' x).val (D.res σ) τ) :
    ∃ i : Gal X.K, τ = D.res (σ * i) ∧ i.val ∈ (σ.val⁻¹ • x).inertia := by
  have h' := (linked_iff _).mp hl.symm
  rw [Fiber.down_res, ← x.map_inertia] at h'
  obtain ⟨j, hj, he⟩ := h'
  let g : Gal X.K := ⟨j, R.base hq _ hj⟩
  have he' : D.res g = τ * (D.res σ)⁻¹ := Subtype.ext he
  refine ⟨σ⁻¹ * g * σ, ?_, ?_⟩
  · rw [← mul_assoc, mul_inv_cancel_left, map_mul, he', inv_mul_cancel_right]
  · simpa [Above.mem_inertia_smul, mul_assoc]

include R in
lemma pad (hq : q ∉ S) {x : Above q} {i : Gal X.K} (hi : i.val ∈ x.inertia)
    (z : Pad X s) : X.act i z.val = z.val :=
  (R.good hq).inertia_fix hi (Pad.not_dvd s (R.odd hq)) (by rw [ntors.smul_val, map_zero])

include R

lemma two' (hq : q ∉ S) (hne : q ≠ ℓ) (u : Pins K q) :
    u.finite.ramificationIdx ℚ ≤ 2 :=
  R.two u.finite (by simpa) (by simpa)

lemma half (hq : q ∉ S) (hne : q ≠ ℓ) :
    logDiff K q ≤ Real.log q / 2 := by
  let u : Pins K q := Classical.arbitrary _
  simpa using logDiff_le_two u.finite (R.two' hq hne u) (by simpa using R.odd hq)

lemma special_together (u : Pins K' ℓ) {h : K ≤ K'} {σ τ : Branch D.le}
    (hl : Linked h u.val σ τ) (hw : R.charts.Win (σ.target (u.down h))) :
    Together D u σ τ (s.P ^ (900 : ℝ)) := by
  refine ⟨(ℓ.val : K') ^ s.pow 1000, ?_, ?_, ?_⟩
  · have := ℓ.property.pos
    exact pow_ne_zero _ (by exact_mod_cast this.ne')
  · rw [abs_high]
    exact highRadius_le s (R.odd R.out)
  · rw [abs_high]
    have ht := hl.target u
    obtain ⟨x, rfl⟩ := Fiber.res_surjective K' u
    rw [Fiber.down_res] at ht hw
    obtain ⟨g, rfl⟩ := D.res_surjective σ
    obtain ⟨i, rfl, hi⟩ := R.lift_link R.out _ hl
    refine ⟨x, rfl, R.charts.compare ?_ ht hw⟩
    intro z
    rw [Surface.act_mul, R.pad R.out hi]

lemma good_radius (hq : q ∉ S) (hne : q ≠ ℓ) (v : Pins K q) :
    (q : ℝ)^(- (v.finite.ramificationIdx ℚ : ℝ)⁻¹) ≤ Real.exp (-(Real.log q / 2)) := by
  have hq1 : (1 : ℝ) < q.val := by exact_mod_cast q.property.one_lt
  rw [Real.rpow_def_of_pos (by linarith), Real.exp_le_exp, mul_neg, neg_le_neg_iff,
    div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left
    (inv_anti₀ (by exact_mod_cast v.finite.ramificationIdx_pos ℚ)
      (by exact_mod_cast R.two' hq hne v)) (Real.log_nonneg hq1.le)

lemma good_together (hq : q ∉ S) (hne : q ≠ ℓ) (u : Pins K' q) {h : K ≤ K'}
    {σ τ : Branch D.le} (hl : Linked h u.val σ τ)
    (hπ : ∃ π, u.finite.abs π = Real.exp (-(Real.log q / 2))) :
    Together D u σ τ (Real.log q / 2) := by
  obtain ⟨π, hπ⟩ := hπ
  refine ⟨π, ?_, hπ.le, ?_⟩
  · rintro rfl
    rw [map_zero] at hπ
    exact (Real.exp_pos _).ne hπ
  rw [hπ]
  obtain ⟨x, rfl⟩ := Fiber.res_surjective K' u
  obtain ⟨g, rfl⟩ := D.res_surjective σ
  obtain ⟨i, rfl, hi⟩ := R.lift_link hq _ hl
  exact ⟨x, rfl, fun a => D.delta_close _ _ (R.pad hq hi) (R.untwisted hq hne _ hi) (R.good hq) _
    ((Above.close_act X _ hi D.le (D.word_over _)).mono (R.good_radius hq hne _))⟩

lemma good_identical (hq : q ∉ S) (hne : q ≠ ℓ) (u : Pins K' q) {h : K ≤ K'}
    {σ τ : Branch D.le} (hl : Linked h u.val σ τ)
    (hn : ¬ ∃ j, Move D q j (σ.target (u.down h))) :
    D.delta σ = D.delta τ := by
  obtain ⟨x, rfl⟩ := Fiber.res_surjective K' u
  obtain ⟨g, rfl⟩ := D.res_surjective σ
  obtain ⟨i, rfl, hi⟩ := R.lift_link hq _ hl
  refine funext (D.delta_eq _ _ (R.pad hq hi) (R.untwisted hq hne _ hi) ?_)
  intro j
  by_contra hm
  apply hn
  rw [Fiber.down_res, D.target_res]
  exact ⟨j, (R.move_res hq _ _).mpr ⟨i, hi, hm⟩⟩

/-! ## Credit -/

open Classical

/-- Credit rate depends only on the vertical pin at K. -/
def rate {q} (v : Pins K q) : ℝ :=
  if he : q = ℓ then
    if R.charts.Win (he ▸ v) then s.P ^ (-200 : ℝ) else 1
  else if q ∈ S then 1
  else if ∃ i, Move D q i v then s.P ^ (-4 * (k.u : ℝ)) else 0

variable (h : K ≤ K')

def credit (v : Place K') (σ : Branch D.le) : ℝ :=
  match v with
  | .infinite _ => 1
  | .finite w => R.rate (σ.target ((Fiber.mkFinite w rfl).down h))

lemma credit_pin (u : Pins K' q) (σ : Branch D.le) :
    R.credit h u.val σ = R.rate (σ.target (u.down h)) := by
  obtain ⟨w, hw, rfl⟩ : ∃ (w : FPlace K') (hw : w.p = q), Fiber.mkFinite w hw = u :=
    ⟨_, _, u.mkFinite_finite⟩
  subst q
  rfl

lemma nonneg (v) (σ) : 0 ≤ R.credit h v σ := by
  cases v with
  | infinite => exact zero_le_one
  | finite w =>
    simp only [credit, rate]
    split_ifs <;> positivity

lemma stable (v) (σ τ) (hl : Linked h v σ τ) :
    R.credit h v σ = R.credit h v τ := by
  cases v with
  | infinite => rfl
  | finite w =>
    simp only [credit]
    rw [hl.target (Fiber.mkFinite w rfl)]

lemma credit_bad (hq : q ∈ S) (u : Pins K' q) (σ) :
    R.credit h u.val σ = 1 := by
  have : q ≠ ℓ := fun he => R.out (he ▸ hq)
  simp [credit_pin, rate, this, hq]

lemma credit_special (u : Pins K' ℓ) (σ) :
    R.credit h u.val σ =
      if R.charts.Win (σ.target (u.down h)) then s.P ^ (-200 : ℝ) else 1 := by
  simp [credit_pin, rate]

lemma credit_good (hq : q ∉ S) (hne : q ≠ ℓ) (u : Pins K' q) (σ) :
    R.credit h u.val σ =
      if ∃ i, Move D q i (σ.target (u.down h)) then s.P ^ (-4 * (k.u : ℝ)) else 0 := by
  simp [credit_pin, rate, hq, hne]

lemma budget (σ) (t : Finset (Place K')) :
    ∑ v ∈ t, K'.mass v * resource K v * R.credit h v σ ≤ s.P ^ (1.05 : ℝ) := by
  refine bill_toll ?_ R.M R.out ?_ ?_ ?_ ?_ t
  · exact fun v => mul_nonneg (mul_nonneg (K'.mass_pos v).le (resource_nonneg ..)) (R.nonneg ..)
  · apply bill_const
    rintro ⟨(_|_), hu⟩
    · cases hu
    · simp [credit, resource, Fiber.mass]
  · intro q hq
    apply bill_const
    intro u
    rw [resource_pin, R.credit_bad h hq, mul_one]
    exact mul_le_mul_of_nonneg_left (R.bad hq) u.mass_pos.le
  · refine bill_special σ h (fun v => ¬ R.charts.Win v) ?_ R.charts.failure
    intro u
    rw [resource_pin, mul_assoc]
    constructor
    · apply mul_le_mul_of_nonneg_left _ u.mass_pos.le
      refine le_trans (mul_le_of_le_one_right (logDiff_nonneg ..) ?_) R.special
      rw [credit_special]
      split
      · exact Real.rpow_le_one_of_one_le_of_nonpos s.one_lt_P.le (by norm_num)
      · exact le_rfl
    · intro hh
      rw [credit_special, _root_.ite_eq_left (not_not.mp hh)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right R.special (by positivity)) u.mass_pos.le
  · intro T hT
    refine bill_good σ h (Move D) T ?_ ?_
    · intro q hq u
      obtain ⟨h1, h2⟩ := hT q hq
      have hlog : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast q.property.one_lt.le)
      rw [resource_pin, R.credit_good h h1 h2]
      split
      · rename_i hm
        refine ⟨?_, fun _ => hm⟩
        rw [mul_assoc, mul_comm (logDiff ..)]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left ((R.half h1 h2).trans (half_le_self hlog)) (by positivity))
          u.mass_pos.le
      · rw [mul_zero]
        exact ⟨mul_nonneg u.mass_pos.le (by positivity), fun hf => (lt_irrefl _ hf).elim⟩
    · intro i
      refine le_trans (le_of_eq ?_) (R.cost i T hT)
      refine Finset.sum_congr rfl (fun q hq => ?_)
      simp_rw [R.move_res (hT q hq).1]

def toll : Toll s K' (resource K) (Branch D.le) :=
  ⟨R.credit h, R.nonneg h, R.budget h⟩

lemma active_link (u : Pins K' q) (hq : q ∉ S)
    (hπ : ∃ π, u.finite.abs π = Real.exp (-(Real.log q / 2)))
    {σ τ} (hc : R.credit h u.val σ < 1) (hl : Linked h u.val σ τ) :
    D.delta σ = D.delta τ ∨
      ∃ κ, (R.toll h).License u.val σ κ (OrbitSmall D.le h u.val) ∧ Together D u σ τ κ := by
  by_cases he : q = ℓ
  · subst q
    rw [credit_special] at hc
    split at hc
    · rename_i hw
      right
      refine ⟨_, .inl ⟨?_, rfl, ?_⟩, R.special_together u hl hw⟩
      · exact le_of_eq (by simp [toll, credit_special, hw])
      · rw [resource_pin]
        exact R.special
    · exact (lt_irrefl _ hc).elim
  · by_cases hm : ∃ i, Move D q i (σ.target (u.down h))
    · right
      refine ⟨_, .inr ⟨?_, ?_, orbitSmall u (R.two' hq he _)⟩,
        R.good_together hq he u hl hπ⟩
      · exact le_of_eq (by simp [toll, R.credit_good h hq he, hm])
      · rw [resource_pin]
        exact R.half hq he
    · exact .inl (R.good_identical hq he u hl hm)

lemma eventually_paid (p : Nat.Primes) :
    ∀ᶠ K' in atTop, ∀ h : K ≤ K', Paid D p S h := by
  have ready : ∀ᶠ K' in atTop, ∀ q ∈ tests K p S, ∀ u : Pins K' q,
      ∃ π, u.finite.abs π = Real.exp (-(Real.log q / 2)) :=
    (eventually_all_finset _).mpr (fun q _ => eventually_half q)
  filter_upwards [ready] with K' hk h
  refine ⟨R.toll h, R.stable h, ?_⟩
  rintro (v|v) σ ⟨hr, hc⟩
  · let u := Fiber.mkFinite v rfl
    change R.credit h u.val σ < 1 at hc
    have hq : v.p ∉ S := fun hb => hc.ne (R.credit_bad h hb u σ)
    have ht : v.p ∈ tests K p S :=
      Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Set.Finite.mem_toFinset _ |>.mpr hr.ne', hq⟩)
    exact ⟨_, ht, u, rfl, fun _ => R.active_link h u hq (hk _ ht u) hc⟩
  · exact (show ¬ (1:ℝ) < 1 by norm_num) hc |>.elim

end Road
end Script
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
