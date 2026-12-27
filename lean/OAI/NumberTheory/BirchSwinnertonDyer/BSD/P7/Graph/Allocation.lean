module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Graph.Shear
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Graph.Setup
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Graph.Mix
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.NoGraph


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Graph

open P2 Real

open NumberField Arch Filter

variable {p : Plan} {c C : ℝ} {n : ℕ}
variable {pal : Palette p n c} (P : Layout pal C)

open scoped Classical
namespace Layout

/-! ## Frobenius values by time cell -/

abbrev Time : Type := Set.range (fun z => (P.fside.cell (0,z) : Slot))

def time (z : P.Zf) : P.Time := ⟨_, z, rfl⟩

/-- An edge carrying q reaches t. -/
def Sends (y : Fin p.N × P.Y) (t : P.Time) (q : Nat.Primes) : Prop :=
  ∃ z, P.time z = t ∧ P.gf.Edge pal.bad y (0,z) q

/-- Either the Frobenius value of the prime sent or zero. -/
def signal (t : P.Time) (y : Fin p.N × P.Y) : 𝓞 p.E :=
  if h : ∃ q, P.Sends y t q then pal.val h.choose else 0

variable {y : Fin p.N × P.Y} {t t' : P.Time} {q q' : Nat.Primes}

lemma prime_unique (h : P.Sends y t q) (h' : P.Sends y t q') : q = q' := by
  obtain ⟨z,rfl,h⟩ := h
  obtain ⟨z',he,h'⟩ := h'
  refine P.gf.hit_unique h.hit ?_
  rw [show (P.fside.cell (0,z) : Slot) = P.fside.cell (0,z') from congrArg Subtype.val he.symm]
  exact h'.hit

lemma time_unique (h : P.Sends y t q) (h' : P.Sends y t' q) : t = t' := by
  obtain ⟨z,rfl,h⟩ := h
  obtain ⟨z',rfl,h'⟩ := h'
  apply Subtype.ext
  refine (P.tiled z z').resolve_right (fun hd => ?_)
  exact Set.disjoint_left.mp hd (h.hit _ (P.s.cell y).mid_box) (h'.hit _ (P.s.cell y).mid_box)

lemma signal_eq {z} (h : P.gf.Edge pal.bad y (0,z) q) :
    P.signal (P.time z) y = pal.val q := by
  have hs : P.Sends y (P.time z) q := ⟨z,rfl,h⟩
  have hex := Exists.intro q hs
  rw [signal, _root_.dite_eq_left hex, P.prime_unique hex.choose_spec hs]

lemma sent_size (h : P.Sends y t q) : size q ≤ C*p.X n := by
  obtain ⟨_,_,h⟩ := h
  exact h.size_le

lemma signal_le (hc : c ≤ C) (t y j) :
    ‖embed (P.signal t y) j‖ ≤ C * (C*p.X n) ^ p.α j := by
  have := P.gf.band.c0
  have := p.X_pos n
  unfold signal
  split
  · rename_i h
    exact embed_val _ (P.sent_size h.choose_spec) hc P.gf.band.c0.le
  · rw [map_zero, Pi.zero_apply, norm_zero]
    positivity

lemma few (y) :
    (Finset.univ.filter (fun t => ∃ q, P.Sends y t q)).card ≤ (primes (C*p.X n)).card := by
  choose! f hf using fun t (h : t ∈ Finset.univ.filter (fun t => ∃ q, P.Sends y t q)) =>
    (Finset.mem_filter.mp h).2
  refine Finset.card_le_card_of_injOn f (fun t ht =>
    mem_primes.mpr (P.sent_size (hf t ht))) (fun t ht t' ht' he => ?_)
  exact P.time_unique (hf t ht) (he.symm ▸ hf t' ht')

/-! ## Periods and local directions -/

abbrev Phase := P.Time × Fin (deg p.E)

/-- Periods: one phase per time cell and integral basis element. -/
def per (a : P.Phase) (y : Fin p.N × P.Y) : 𝓞 p.E :=
  intBasis p.E a.2 * P.signal a.1 y

def usable (z : P.Zf) (a : P.Phase) : Prop :=
  ∃ row, ∀ y, 0 < P.gf.flow pal.bad y (0,z) →
    row ⬝ᵥ pal.col (P.s.cell y).g = p.wd _ (P.per a y)

lemma usable_time (z i) : P.usable z (P.time z, i) := by
  refine ⟨p.wd (p.M n) (intBasis p.E i) • pal.row (P.fside.cell (0,z)).g, fun y he => ?_⟩
  obtain ⟨q,hq⟩ := P.gf.edge_of_pos he
  unfold per
  rw [smul_dotProduct, pal.dot q hq.1 _ _ (hq.conj (pal.unram q hq.1)), map_mul]
  simp only [P.signal_eq hq, smul_eq_mul]

/-- Arbitrary archimedean multiple of the vector at the chosen time cell. -/
def direction (z : P.Zf) (x : Arch p.E) :=
  fun y => x * embed (P.signal (P.time z) y)

lemma direction_mem (z x) :
    P.direction z x ∈ Submodule.span ℝ
      ((fun a y => embed (P.per a y) / p.unit n) '' {a | P.usable z a}) := by
  have he : P.direction z x =
      ∑ i, coords p.E (x * p.unit n) i •
        (fun y => embed (P.per (P.time z,i) y) / p.unit n) := by
    funext y
    simp only [Finset.sum_apply, Pi.smul_apply, per, map_mul, div_eq_mul_inv,
      ← smul_mul_assoc, ← Finset.sum_mul, expansion, direction]
    rw [mul_right_comm x, mul_assoc, show p.unit n * (p.unit n)⁻¹ = 1 from
      funext (fun j => mul_inv_cancel₀ (p.unit_ne n j)), mul_one]
  rw [he]
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨_, P.usable_time z i, rfl⟩))

private lemma sum_per (y) :
    (∑ a, ‖embed (P.per a y) / p.unit n‖) ≤
      (∑ i, ‖embed (intBasis p.E i)‖) * ∑ t, ‖embed (P.signal t y) / p.unit n‖ := by
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum (fun t _ => ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [per, map_mul, mul_div_assoc]
  exact norm_mul_le ..

lemma period_bound (p : Plan) (hc : c ≤ C) (hC : 0 < C) :
    ∀ᶠ n in atTop, ∀ pal : Palette p n c, ∀ P : Layout pal C, ∀ y,
      ∑ a, ‖embed (P.per a y) / p.unit n‖ ≤ 1 := by
  have h : ∀ᶠ n in atTop, ∀ j, C * (C*p.X n) ^ p.α j *
      (p.slack * p.X n ^ (1-p.K)) ≤ 1/p.X n ^ 2 := by
    have := zero_lt_one.trans_le p.slack_ge
    refine eventually_all.mpr (fun j => ?_)
    monomial_speed p.scale [p.K_bound j]
  let G := ∑ i, ‖embed (intBasis p.E i)‖
  have hG : 0 ≤ G := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have h' : ∀ᶠ n in atTop, (G+1) * (C*p.X n * (1/p.X n ^ 2)) ≤ 1 := by
    monomial_speed p.scale []
  filter_upwards [h,h'] with n h h'
  intro pal P y
  have hx := p.X_pos n
  have he : 0 ≤ 1/p.X n ^ 2 := by positivity
  refine (P.sum_per y).trans (le_trans ?_ h')
  refine mul_le_mul (le_add_of_nonneg_right zero_le_one) ?_
    (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (by positivity)
  have hf := (Nat.cast_le (α:=ℝ)).mpr (P.few y)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hf.trans (card_primes (by positivity))) he)
  rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
  refine Finset.sum_le_sum (fun t _ => ?_)
  split
  · rw [pi_norm_le_iff_of_nonneg he]
    intro j
    rw [div_eq_mul_inv, Pi.mul_apply, norm_mul]
    exact (mul_le_mul (P.signal_le hc t y j)
      ((norm_le_pi_norm _ _).trans (p.unit_inv n)) (norm_nonneg _) (by positivity)).trans (h j)
  · rename_i hn
    rw [signal, _root_.dite_eq_right hn, map_zero, div_eq_mul_inv, zero_mul, norm_zero]

end Layout

/-! ## Velocities and the allocation bound -/

/-- Responses for the plan's allocations at this layout.
`a` already includes division by normalization (so its norm bound would be
the reciprocal of the strength). In `reaches`, only positive-flow terms
matter, where `Layout.signal_eq` applies. -/
structure Responses (P : Layout pal C) where
  m : Jet p C
  a : Fin p.u → P.Zf → PlaceField p.star
  reaches : ∀ i, 0 < p.e n i → ∀ y,
    ‖(∑ z, P.gf.flow pal.bad y (0,z) • (embed (P.signal (P.time z) y) p.star * a i z)) -
      m.eval (P.coord y) i p.star‖ ≤ C / ((p.q : ℝ)^p.b n)^2

def overhead (p : Plan) (C : ℝ) := p.slack * C * C ^ p.α p.star

lemma overhead_pos (p : Plan) (hc : 0 < C) : 0 < overhead p C := by
  have := zero_lt_one.trans_le p.slack_ge
  unfold overhead
  positivity

variable {P}

namespace Responses
variable (d : Responses P)

def ratio (p : Plan) (n : ℕ) (i) :=
  (p.main n).arch / (p.rowGen n i).arch

/-- Local velocities after dividing by the grid unit.
At star, for active responses, this is the local response term times
the main-to-row ratio. Otherwise it is zero. -/
def ω (i z) :=
  P.direction z (Pi.single p.star
    (if 0 < p.e n i then d.a i z * ratio p n i p.star else 0))

lemma ω_off (i z y) {j} (hj : j ≠ p.star) : d.ω i z y j = 0 := by
  rw [ω, Layout.direction, Pi.mul_apply, Pi.single_eq_of_ne hj, zero_mul]

lemma ω_star {i} (hi : 0 < p.e n i) (z y) :
    d.ω i z y p.star =
      (embed (P.signal (P.time z) y) p.star * d.a i z) * ratio p n i p.star := by
  rw [ω, Layout.direction, Pi.mul_apply, Pi.single_eq_same, _root_.ite_eq_left hi,
    mul_comm, ← mul_assoc]

def Affordable : Prop := ∀ i, 0 < p.e n i → ∀ z,
  overhead p C * (p.X n ^ p.α p.star) * p.fee n i * ‖d.a i z‖ ≤ p.vel n

lemma ω_le (hc : c ≤ C) (h : d.Affordable) (i z y) : ‖d.ω i z y‖ ≤ p.vel n := by
  have hv := (p.vel_pos n).le
  rw [pi_norm_le_iff_of_nonneg hv]
  intro j
  by_cases hj : j = p.star
  · subst j
    by_cases hi : 0 < p.e n i
    · rw [d.ω_star hi, norm_mul, norm_mul]
      have hC := P.gf.band.c0
      have hx := p.X_pos n
      refine (mul_le_mul
        (mul_le_mul_of_nonneg_right (P.signal_le hc _ _ _) (norm_nonneg _))
        ((norm_le_pi_norm (ratio p n i) p.star).trans (p.main_row n i))
        (norm_nonneg _) (by positivity)).trans ?_
      refine le_trans (le_of_eq ?_) (h i hi z)
      rw [mul_rpow hC.le hx.le, overhead]
      ring
    rwa [ω, Layout.direction, Pi.mul_apply, Pi.single_eq_same, _root_.ite_eq_right hi, zero_mul, norm_zero]
  rwa [d.ω_off _ _ _ hj, norm_zero]

def shortfall (i y) :=
  (∑ z, P.gf.flow pal.bad y (0,z) • d.ω i z y) -
    d.m.eval (P.coord y) i * (ratio p n i)

lemma kick_star {i} (hi : 0 < p.e n i) (y) :
    ‖d.shortfall i y p.star‖ ≤ (C*p.slack) / (p.q : ℝ) ^ p.b n := by
  simp only [shortfall, Pi.sub_apply, Pi.mul_apply, Finset.sum_apply,
    Pi.smul_apply, d.ω_star hi, ← smul_mul_assoc _ _ (ratio p n i p.star),
    ← Finset.sum_mul, ← sub_mul, norm_mul]
  have hq := pow_pos (zero_lt_one.trans p.one_lt_real) (p.b n)
  have hs := zero_le_one.trans p.slack_ge
  have := P.gf.band.c0
  refine (mul_le_mul (d.reaches i hi y)
    ((norm_le_pi_norm _ _).trans ((p.main_row n i).trans
      (mul_le_mul_of_nonneg_left (p.fee_le n i) hs))) (norm_nonneg _) (by positivity)).trans ?_
  apply le_of_eq
  field_simp

lemma kick {i} (hi : 0 < p.e n i) (y) :
    ‖d.shortfall i y‖ ≤ p.u * C * p.slack := by
  have := P.gf.band.c0
  have hs := zero_le_one.trans p.slack_ge
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  by_cases hj : j = p.star
  · subst j
    refine (d.kick_star hi y).trans ((div_le_self (by positivity)
      (one_le_pow₀ p.one_lt_real.le)).trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (by positivity) (by exact_mod_cast p.u_pos)) hs))
  simp only [shortfall, Pi.sub_apply, Pi.mul_apply, Finset.sum_apply,
    Pi.smul_apply, d.ω_off _ _ _ hj, smul_zero, Finset.sum_const_zero, zero_sub, norm_neg, norm_mul]
  exact mul_le_mul ((norm_le_pi_norm _ _).trans (d.m.eval_le (P.coord_le y) i))
    (p.main_row_off n i hj) (norm_nonneg _) (by positivity)

end Responses

/-- Allocation bound at large scales. The conclusion says that on some active row
the strength fails to exceed

  (a fixed overhead) × X^(α at star) × q^(allocated digits/d) / velocity allowance. -/
theorem allocation (p : Plan) (hc : c ≤ C) (hC : 8 ≤ C) :
    ∀ᶠ n in atTop, ∀ pal : Palette p n c, ∀ P : Layout pal C, ∀ d : Responses P,
      ∃ i, 0 < p.e n i ∧ ∃ z, p.vel n <
        overhead p C * (p.X n ^ p.α p.star) * p.fee n i * ‖d.a i z‖ := by
  have hpos : 0 < C := by linarith only [hC]
  obtain ⟨A,_,hn⟩ := noGraph
  obtain ⟨k,hk,h⟩ := scenes p c hC
  filter_upwards [hn p, h, Gains.eventually p hpos, Layout.period_bound p hc hpos,
    p.B_tendsto.eventually (eventually_ge_atTop A),
    p.B_tendsto.eventually (eventually_ge_atTop (p.u * C * p.slack))]
    with n hno hs hg hp ha hb
  intro pal P d
  by_contra! hd
  have ha' := ha.trans (le_mul_of_one_le_left (p.B_pos n).le hk)
  have hb' := (le_mul_of_one_le_right (by positivity) p.slack_ge).trans hb
  obtain ⟨sn,sf⟩ := hs pal P
  obtain ⟨gn⟩ := P.gains d.m hg hc hb' sn.bip rfl
  refine hno gn ?_ (sn.data ha') (sf.data ha') (copies p n) rfl rfl
  refine {
    Phase := P.Phase
    per := P.per
    per_le := hp pal P
    ω := d.ω
    span := ?_
    ω_le := d.ω_le hc hd
    kick := ?_
  }
  · intro i z
    exact P.direction_mem z _
  · intro i hi y
    rw [mul_div_assoc]
    exact (d.kick hi y).trans hb

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Graph
