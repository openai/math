module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Ground

/-!
# Trace lemma over a Frobenius-surjective field
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common.Hodge BSD.Modular.Geo Filter Topology

namespace BSD.P6.Spray.Drop

namespace Soundings

/-!
Suppose `U` is nonarchimedean, with dense value group and Frobenius surjective
on the integers modulo p. We need the almost-surjectivity of the trace on
integers, for finite Galois extensions `V` with isometric Galois action.

We show each nonidentity automorphism has distance 1 from identity on the
unit ball. Otherwise, build arbitrarily long lists of almost orthonormal
vectors: to add one vector, first Frobenius-transform the list (preserving
near-orthogonality with slightly worse bound) — then a new unit-ball element
with near-maximal displacement can't cancel against the others.
-/

variable {U V : Type*} [NormedField U] [NormedField V]
  [IsUltrametricDist V] [NormedAlgebra U V]

/-! ### Near-orthogonality and pth powers -/

variable (p : Nat.Primes) {n : ℕ}

private lemma binom {x y : V} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖(x+y)^p.val - (x^p.val + y^p.val)‖ ≤ ‖(p.val : V)‖ * ‖x‖ := by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq p.2 (⟨x, hx⟩ : LocalInt V) ⟨y, hy⟩
  have e := congrArg Subtype.val hr
  change (x+y)^p.val = x^p.val + y^p.val + p.val * x * y * (r : V) at e
  rw [e, add_sub_cancel_left]
  simp only [norm_mul]
  exact (mul_le_of_le_one_right (by positivity) r.property).trans
    (mul_le_of_le_one_right (by positivity) hy)

private lemma sum_close (f g : Fin n → V) (hf : ∀ i, ‖f i‖ ≤ 1)
    (h : ∀ i, ‖f i ^ p.val - g i‖ ≤ ‖(p.val : V)‖) (s : Finset (Fin n)) :
    ‖(∑ i ∈ s, f i)^p.val - ∑ i ∈ s, g i‖ ≤ ‖(p.val : V)‖ := by
  induction s using Finset.induction_on with
  | empty => simp [p.2.ne_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have ht : ‖∑ i ∈ s, f i‖ ≤ 1 :=
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => hf i
    refine NA.trans ((binom p (hf i) ht).trans (mul_le_of_le_one_right
      (norm_nonneg _) (hf i))) ?_
    rw [add_sub_add_comm]; exact NA.add (h i) ih

variable (U) in
private structure Near (v : Fin n → V) (r : ℝ) : Prop where
  integral : ∀ i, ‖v i‖ ≤ 1
  test : ∀ (a : Fin n → U), (∀ i, ‖a i‖ ≤ 1) → ‖∑ i, a i • v i‖ ≤ r → ∀ i, ‖a i‖ < 1

omit [IsUltrametricDist V] in
private lemma Near.linearIndependent {v : Fin n → V} {r : ℝ}
    (h : Near U v r) (hr : 0 ≤ r) : LinearIndependent U v := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  obtain ⟨k, _, hk⟩ := Finset.univ.exists_max_image (fun j => ‖g j‖) ⟨i, Finset.mem_univ _⟩
  by_contra hi
  have hp := (norm_pos_iff.mpr hi).trans_le (hk i (Finset.mem_univ _))
  have ha (j) : ‖(g k)⁻¹ * g j‖ ≤ 1 := by
    rw [norm_mul, norm_inv, inv_mul_le_iff₀ hp, mul_one]; exact hk j (Finset.mem_univ _)
  have := h.test _ ha (by
    simp_rw [mul_smul, ← Finset.smul_sum, hg, smul_zero, norm_zero]
    exact hr) k
  rw [norm_mul, norm_inv, inv_mul_cancel₀ hp.ne'] at this
  exact (lt_irrefl _ this).elim

local notation "κ" => ‖(p.val : V)‖
variable (U V) in
/-- Hypotheses: approximately dense values, nontrivial p-valuation and
Frobenius-surjectivity modulo p; Galois isometries. -/
structure Good : Prop where
  scale : ∀ r < (1:ℝ), ∃ x : U, r < ‖x‖ ∧ ‖x‖ < 1
  small : κ < 1
  frost : ∀ x : U, ‖x‖ ≤ 1 → ∃ y, ‖y‖ ≤ 1 ∧ ‖x - y ^ p.val‖ ≤ κ
  isometry : ∀ (g : Gal(V/U)) x, ‖g x‖ = ‖x‖

variable {p}

variable [IsUltrametricDist U]

private lemma near_pow (G : Good U V p) {r t : ℝ} (ht : 0 ≤ t)
    (hr : κ ≤ r) (hrt : r ≤ t ^ p.val) {v : Fin n → V} (h : Near U v t) :
    Near U (fun i => v i ^ p.val) r where
  integral i := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (h.integral _)
  test a ha hs i := by
    choose b hb he using fun i => G.frost _ (ha i)
    have hi : ‖b i‖ < 1 := by
      refine h.test _ hb (le_of_pow_le_pow_left₀ p.2.ne_zero ht ?_) i
      rw [← norm_pow]
      refine (NA.le ?_ hs).trans hrt
      refine (sum_close p _ _ ?_ ?_ _).trans hr
      · intro j; rw [norm_smul]
        exact _root_.le_trans (_root_.mul_le_of_le_one_left (norm_nonneg _) (hb _)) (h.integral _)
      · intro j; rw [smul_pow, norm_sub_rev, ← sub_smul, norm_smul, norm_pow]
        exact (mul_le_of_le_one_right (norm_nonneg _)
          (pow_le_one₀ (norm_nonneg _) (h.integral _))).trans (he _)
    apply NA.lt ((he i).trans_lt G.small)
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hi p.2.ne_zero

/-! ### If a nonidentity element moves points too little -/

private structure Bad (g : Gal(V/U)) (d : ℝ) : Prop where
  pos : 0 < d
  lt : d < 1
  bound : ∀ x, ‖x‖ ≤ 1 → ‖g x - x‖ ≤ d
  sharp : ∀ t < d, ∃ x, ‖x‖ ≤ 1 ∧ t < ‖g x - x‖

variable {g : Gal(V/U)} {d : ℝ}

omit [IsUltrametricDist U] [IsUltrametricDist V] in
private lemma Bad.small (B : Bad g d) (u : U) (hu : 0 < ‖u‖)
    (x : V) (hx : ‖x‖ ≤ ‖u‖) :
    ‖g x - x‖ ≤ ‖u‖ * d := by
  have := B.bound (u⁻¹ • x) (by rw [norm_smul, norm_inv, inv_mul_le_iff₀ hu, mul_one]; exact hx)
  rwa [map_smul, ← smul_sub, norm_smul, norm_inv, inv_mul_le_iff₀ hu] at this

omit [IsUltrametricDist U] in
private lemma Bad.pow (B : Bad g d) {r : ℝ} (hr : d ≤ r) (hp : κ ≤ r)
    (x : V) (hx : ‖x‖ ≤ 1) :
    ‖g (x^p.val) - x^p.val‖ ≤ r * d := by
  have hy := B.bound _ hx
  have := binom p (hy.trans B.lt.le) hx
  rw [sub_add_cancel, ← map_pow, add_comm (_ ^ _), ← sub_sub] at this
  refine NA.le (this.trans (mul_le_mul hp hy (norm_nonneg _) (B.pos.le.trans hr))) ?_
  rw [norm_pow]
  calc
    _ ≤ d ^ p.val := pow_le_pow_left₀ (norm_nonneg _) hy _
    _ ≤ d ^ 2 := pow_le_pow_of_le_one B.pos.le B.lt.le p.2.two_le
    _ ≤ _ := by rw [pow_two]; exact mul_le_mul_of_nonneg_right hr B.pos.le

omit [IsUltrametricDist U] in
private lemma prepend (B : Bad g d) (u : U) (hu : 0 < ‖u‖) {r s : ℝ}
    (hr : r ≤ ‖u‖) (hs : ‖u‖ < s) (hs' : s < 1)
    {v : Fin n → V} (hv : Near U v s) (hm : ∀ i, ‖g (v i) - v i‖ ≤ ‖u‖ * d) :
    ∃ w : Fin (n+1) → V, Near U w r := by
  have sp := hu.trans hs
  obtain ⟨x, hx, hxm⟩ := B.sharp (‖u‖ * d / s) ((div_lt_iff₀' sp).mpr
    (mul_lt_mul_of_pos_right hs B.pos))
  refine ⟨Fin.cons x v, ?_, ?_⟩
  · intro i; cases i using Fin.cases with
    | zero => exact hx
    | succ i => rw [Fin.cons_succ]; exact hv.integral i
  intro a ha h
  rw [Fin.sum_univ_succ] at h
  simp only [Fin.cons_zero, Fin.cons_succ] at h
  let y := ∑ i, a (Fin.succ i) • v i
  have hy : ‖g y - y‖ ≤ ‖u‖ * d := by
    unfold y
    rw [map_sum, ← Finset.sum_sub_distrib]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hu.le B.pos.le)
    intro i _; rw [map_smul, ← smul_sub, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ha _)).trans (hm _)
  change ‖a 0 • x + y‖ ≤ _ at h
  have h0 : ‖a 0‖ < s := by
    have := NA.sub (B.small _ hu _ (h.trans hr)) hy
    rw [map_add, add_sub_add_comm, add_sub_cancel_right, map_smul, ← smul_sub,
      norm_smul] at this
    exact lt_of_mul_lt_mul_right (this.trans_lt ((div_lt_iff₀' sp).mp hxm)) (norm_nonneg _)
  intro i
  cases i using Fin.cases with
  | zero => exact h0.trans hs'
  | succ i =>
    refine hv.test (fun i => a (Fin.succ i)) (fun _ => ha _) ?_ i
    have hb : ‖a 0 • x‖ ≤ s := by
      rw [norm_smul]; exact (mul_le_of_le_one_right (norm_nonneg _) hx).trans h0.le
    simpa using NA.sub ((h.trans hr).trans hs.le) hb

private lemma long (G : Good U V p) (B : Bad g d) (n : ℕ) (r : ℝ) (hr : r < 1) :
    ∃ w : Fin n → V, Near U w r := by
  induction n generalizing r with
  | zero => exact ⟨0, fun i => Fin.elim0 i, fun _ _ _ i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨u, hu, hu'⟩ := G.scale _ (max_lt hr (max_lt B.lt G.small))
    rw [max_lt_iff, max_lt_iff] at hu
    have up := B.pos.trans hu.2.1
    obtain ⟨s, hs, hs'⟩ := exists_between hu'
    have sp := up.trans hs
    obtain ⟨v, hv⟩ := ih (s ^ (p.val : ℝ)⁻¹)
      (Real.rpow_lt_one sp.le hs' (inv_pos.mpr (by exact_mod_cast p.2.pos)))
    exact prepend B u up hu.1.le hs hs'
      (near_pow G (by positivity) (hu.2.2.trans hs).le
        (Real.rpow_inv_natCast_pow sp.le p.2.ne_zero).symm.le hv)
      (fun i => B.pow hu.2.1.le hu.2.2.le _ (hv.integral _))

variable [FiniteDimensional U V]

lemma move (G : Good U V p) (hg : g ≠ 1) {r : ℝ} (hr : r < 1) :
    ∃ x, ‖x‖ ≤ 1 ∧ r < ‖g x - x‖ := by
  by_contra! h
  let S := (fun x => ‖g x - x‖) '' {x | ‖x‖ ≤ 1}
  have hne : S.Nonempty := ⟨_, 0, (by simp), rfl⟩
  have ub : r ∈ upperBounds S := by rintro _ ⟨x, hx, rfl⟩; exact h x hx
  have bd x (hx : ‖x‖ ≤ 1) : ‖g x - x‖ ≤ sSup S :=
    le_csSup ⟨r, ub⟩ ⟨x, hx, rfl⟩
  have B : Bad g (sSup S) := by
    refine ⟨?_, (csSup_le hne ub).trans_lt hr, bd, ?_⟩
    · by_contra! h0
      have e x (hx : ‖x‖ ≤ 1) : g x = x := by simpa [sub_eq_zero] using (bd x hx).trans h0
      apply hg
      ext x
      rcases le_total ‖x‖ 1 with hx|hx
      · exact e x hx
      · apply inv_injective; rw [← map_inv₀]
        exact e _ (by rw [norm_inv]; exact inv_le_one_of_one_le₀ hx)
    · intro t ht
      obtain ⟨_, ⟨x, hx, rfl⟩, h'⟩ := exists_lt_of_lt_csSup hne ht
      exact ⟨_, hx, h'⟩
  obtain ⟨v, hv⟩ := long G B (Module.finrank U V + 1) 0 zero_lt_one
  simpa using (hv.linearIndependent le_rfl).fintype_card_le_finrank

/-! ### Almost surjectivity on integers -/

private lemma isolate (G : Good U V p) (s : Finset (Gal(V/U))) (hs : 1 ∉ s)
    (c : V) (a : Gal(V/U) → V) {r : ℝ}
    (h : ∀ x, ‖x‖ ≤ 1 → ‖c*x + ∑ f ∈ s, a f * f x‖ ≤ r) : ‖c‖ ≤ r := by
  classical
  induction s using Finset.induction_on generalizing c a with
  | empty => simpa using h 1 (by simp)
  | @insert g s hg ih =>
    simp only [Finset.mem_insert, not_or] at hs
    by_contra! hc
    have cr := (norm_nonneg _).trans (h 1 (by simp)) |>.trans_lt hc
    obtain ⟨y, hy, hm⟩ := move G (Ne.symm hs.1) ((div_lt_one cr).mpr hc)
    refine not_le.mpr (show r < ‖(g y - y)*c‖ by rw [norm_mul]; exact (div_lt_iff₀ cr).mp hm)
      (ih hs.2 _ (fun f => a f * (g y - f y)) ?_)
    intro x hx
    let b (z : V) := ∑ f ∈ insert g s, a f * f z
    have hb : ‖g y * (c*x + b x) - (c*(y*x) + b (y*x))‖ ≤ r := by
      apply NA.sub _ (h _ (by rw [norm_mul]; exact _root_.le_trans (_root_.mul_le_of_le_one_left (norm_nonneg _) hy) hx))
      rw [norm_mul, G.isometry]
      exact (mul_le_of_le_one_left (norm_nonneg _) hy).trans (h x hx)
    have e : g y * b x - b (y*x) = ∑ f ∈ insert g s, a f * (g y - f y) * f x := by
      unfold b; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro f _; rw [map_mul]; ring
    rw [Finset.sum_insert hg, sub_self, mul_zero, zero_mul, zero_add] at e
    rwa [mul_add, add_sub_add_comm, e, show g y * (c*x) - c*(y*x) = (g y - y)*c*x by ring] at hb

theorem trace_p (G : Good U V p) :
    ∃ x : V, ‖x‖ ≤ 1 ∧ ∑ g : Gal(V/U), g x = p.val := by
  classical
  have ex : ∃ y : V, ‖y‖ ≤ 1 ∧ κ < ‖∑ g : Gal(V/U), g y‖ := by
    by_contra! h
    apply G.small.not_ge
    rw [← norm_one (α := V)]
    refine isolate G (Finset.univ.erase 1) (by simp) 1 (fun _ => 1) ?_
    intro x hx
    have := h x hx
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 1)] at this
    simpa using this
  obtain ⟨y, hy, hs⟩ := ex
  let z := ∑ g : Gal(V/U), g y
  have hz : 0 < ‖z‖ := (norm_nonneg _).trans_lt hs
  have fix (g : Gal(V/U)) : g z = z := by
    unfold z
    rw [map_sum]
    exact Equiv.sum_comp (Equiv.mulLeft g) (fun f => f y)
  refine ⟨(p.val / z) * y, ?_, ?_⟩
  · rw [norm_mul, norm_div]
    exact _root_.le_trans (_root_.mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hz).mpr hs.le)) hy
  · simp only [map_mul, map_div₀, map_natCast, fix, ← Finset.mul_sum]
    exact div_mul_cancel₀ _ (norm_pos_iff.mp hz)

end Soundings
end BSD.P6.Spray.Drop

end OAI.NumberTheory.BirchSwinnertonDyer
