module

public import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Basic
import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.FitFinite
import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Restriction

/-!
# Fitting price bounds

This is a specialization and simplification of the separation argument in the ERH
manuscript, `t:fit`, `t:proportional` and the associated selections of a spectral point.
Our main lemma `fit_prices` directly finds a single price (not a measure) simultaneously
achieving certain exact prescriptions, plus **one** possibly-slack upper bound. This on
an arbitrary type of sites — the finite-subset reductions are internal.

Here are the inputs:
* Systems of lower and upper bounds on tensor prices. They must be consistent: no
  ordinary restriction on *products* immediately contradicts the bounds.
* An anchor tensor `A` with strictly positive lower bound `R`; we will fit prices charging
  it exactly `R`. Also a target tensor with an upper bound we want to enforce.
* *Pages* in the system are site maps from some other priced space. They come with exact
  bounds for every mapped tensor. Each page must see the anchor (exactly priced at `R`).
  Every edge of a spanning star must be on some page (or be the target itself).

We fit all page prices and enforce the target's upper bound. We can also require sharpness in
the cases of already matched upper and lower bounds on a pair related by restriction.

Proof strategy:
* Consistency extends to all pointwise price comparisons, by the comparison lemma and
  using star edges to pay the bounded overhead.
* Consider nonnegative "penalties": functions on prices bounded by the price differences
  (upper-bounded tensor's actual price minus lower-bounded tensor's actual price),
  even after arbitrary amplification, at *bounded difference between prescribed bounds*.
  For each such penalty, look at prices respecting the anchor and meeting the target
  upper bound, up to some tolerance, even with the penalty added to the target price.
  These sets are nonempty (or a single comparison contradicts consistency). They are
  directed since penalties can be combined by addition. So we get a filter respecting
  the target asymptotically and with every penalty converging to zero.
* By the max-probe lemma, on each page we have penalties for detecting any reversal
  of comparisons of page tensor prices. These force convergence to all given page
  prices (compare powers against powers of the anchor). The spanning star then gives
  eventual distance bounds, so taking an ultralimit suffices.

Cf. also for related problems: `SpectralBooks` files on spectral extension (different
tensor library); TensorPrice `Stretch` (price extension).
-/

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open Filter Topology

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Fit

variable {K S : Type} [Field K]

@[expose] public section

/-- A system of upper or lower price bounds, closed under products. -/
structure Bounds (K S : Type) [Field K] where
  rel : Obj K S → ℝ → Prop
  ne {x r} : rel x r → x ≠ 0
  one : rel 1 0
  mul {x y r u} : rel x r → rel y u → rel (x * y) (r + u)

instance : CoeFun (Bounds K S) (fun _ => Obj K S → ℝ → Prop) := ⟨Bounds.rel⟩

/-- Consistency under ordinary tensor restriction. -/
def Consistent (L U : Bounds K S) : Prop :=
  ∀ ⦃x y : Obj K S⦄ ⦃r u : ℝ⦄, L x r → U y u → y.Res x → r ≤ u

/-- An exact page. Both systems specify the price of every mapped nonzero tensor.
`A` of price `R` is a common anchor. -/
structure Page (L U : Bounds K S) (A : Obj K S) (R : ℝ) where
  space : Type
  nonempty : Nonempty space
  price : Price K space
  site : space → S
  lower {x} : x ≠ 0 → L (Obj.map site x) (price x)
  upper {x} : x ≠ 0 → U (Obj.map site x) (price x)
  anchored : ∃ x, Obj.map site x = A ∧ price x = R

end

variable {L U : Bounds K S} {A T : Obj K S} {R M : ℝ}

private lemma Bounds.pow (B : Bounds K S) {x r} (hx : B x r) (n : ℕ) :
    B (x ^ n) (n * r) := by
  induction n with
  | zero => simpa using B.one
  | succ n ih => simpa [pow_succ, add_mul] using B.mul ih hx

private lemma Bounds.prod (B : Bounds K S) {ι : Type} (s : Finset ι)
    (x : ι → Obj K S) (r : ι → ℝ) (h : ∀ i, B (x i) (r i)) :
    B (∏ i ∈ s, x i) (∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using B.one
  | insert i _ hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact B.mul (h i) ih

/-! ## Consistency for comparison -/

private def Stronger (L U : Bounds K S) : Prop :=
  ∀ ⦃x y : Obj K S⦄ ⦃r u : ℝ⦄, L x r → U y u →
    (∀ q : Price K S, q x ≤ q y) → r ≤ u

private lemma stronger (nf : ¬ NumberField K) (hc : Consistent L U)
    (o : S) (edges : ∀ s, ∃ r, U (Raw.edge K s o (Fin 2)).obj r) :
    Stronger L U := by
  intro x y r u hx hy cmp
  have : Nonempty S := ⟨o⟩
  obtain ⟨s, hs⟩ := compare nf (L.ne hx) (U.ne hy) cmp
  -- Pay for the overhead of the comparison
  choose c edge using edges
  let C := ∑ i : s, c i
  let z := ∏ i : s, (Raw.edge K i.val o (Fin 2)).obj
  have hz : U z C := U.prod _ _ _ fun i => edge i
  have rz := OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.wiring (K := K) (S := S) |>.tree (Subtype.val : s → S)
    Subtype.val (fun _ : s => o) (fun _ h i j => (h i).trans (h j).symm) (Fin 2)
  -- Choose the powering so that this fixed overhead is affordable
  by_contra! he
  obtain ⟨m, hm⟩ := exists_nat_gt (C / (r - u))
  obtain ⟨n, hn, h⟩ := hs m
  have hp := hc (L.pow (L.pow hx m) n) (U.pow (U.mul hz (U.pow hy m)) n)
    (((rz.mul (.refl _)).pow n).trans h)
  rw [mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < n)] at hp
  linarith only [hp, (div_lt_iff₀ (sub_pos.mpr he)).mp hm]

/-! ## Penalties and the filter -/

/-- A nonnegative function on prices which, after arbitrary amplification, can still
be charged to price differences with bounded difference of prescribed bounds. -/
private def Penalty (L U : Bounds K S) (f : Price K S → ℝ) : Prop :=
  (∀ q, 0 ≤ f q) ∧ ∃ B, ∀ n : ℕ,
    ∃ x y r u, L x r ∧ U y u ∧ u - r ≤ B ∧ ∀ q : Price K S, n * f q ≤ q y - q x

private lemma penalty_zero : Penalty L U 0 :=
  ⟨fun _ => le_rfl, 0, fun _ => ⟨_, _, _, _, L.one, U.one, by simp, by simp⟩⟩

private lemma Penalty.add {f g} (hf : Penalty L U f) (hg : Penalty L U g) :
    Penalty L U (f + g) := by
  obtain ⟨f0, B, hf⟩ := hf
  obtain ⟨g0, C, hg⟩ := hg
  refine ⟨fun q => add_nonneg (f0 q) (g0 q), B + C, fun n => ?_⟩
  obtain ⟨_, _, _, _, x, y, b, ef⟩ := hf n
  obtain ⟨_, _, _, _, x', y', c, eg⟩ := hg n
  refine ⟨_, _, _, _, L.mul x x', U.mul y y', ?_, fun q => ?_⟩
  · rw [add_sub_add_comm]
    exact add_le_add b c
  · rw [q.mul (U.ne y) (U.ne y'), q.mul (L.ne x) (L.ne x'),
      add_sub_add_comm, Pi.add_apply, mul_add]
    exact add_le_add (ef q) (eg q)

private lemma Penalty.nsmul {f} (hf : Penalty L U f) (n : ℕ) :
    Penalty L U (n • f) := by
  induction n with
  | zero => simpa using penalty_zero
  | succ n ih => rw [succ_nsmul]; exact ih.add hf

-- A fraction in the gap, with some room for overhead.
private lemma gap {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hR : 0 < R) (B : ℝ) :
    ∃ n m : ℕ, 0 < (n : ℝ) ∧ n * a + B < m * R ∧ m * R < n * b := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((|B| + R) / (b - a))
  have hp : 0 < (n : ℝ) := lt_trans (by positivity) hn
  let x := (n * a + |B|) / R
  refine ⟨n, ⌊x⌋₊ + 1, hp, ?_, ?_⟩
  · push_cast
    exact lt_of_le_of_lt (add_le_add le_rfl (le_abs_self _))
      ((div_lt_iff₀ hR).mp (Nat.lt_floor_add_one x))
  · push_cast
    have hx : 0 ≤ x := by unfold x; positivity
    linarith only [(le_div_iff₀ hR).mp (Nat.floor_le hx),
      (div_lt_iff₀ (sub_pos.mpr hab)).mp hn]

/-- Approximate target condition, even paying the penalty. -/
private lemma approx (hc : Stronger L U)
    (hA : L A R) (hR : 0 < R) (hT : U T M)
    {f} (hf : Penalty L U f) {ε} (hε : 0 < ε) :
    ∃ q : Price K S, q A = R ∧ q T + f q ≤ M + ε := by
  obtain ⟨hf0, B, cert⟩ := hf
  have hM : 0 ≤ M := hc L.one hT (fun q => by simpa using q.nonneg T)
  obtain ⟨n, m, hn, hm, hm'⟩ := gap hM (lt_add_of_pos_right M hε) hR B
  obtain ⟨x, y, r, u, hx, hy, bound, hf⟩ := cert n
  -- Lower-bounded product would beat the upper-bounded one, so
  -- witness a strict comparison at some price.
  have hb : u + n * M < r + m * R := by linarith only [hm, bound]
  have := mt (hc (L.mul hx (L.pow hA m)) (U.mul hy (U.pow hT n))) hb.not_ge
  push Not at this
  obtain ⟨p, hp⟩ := this
  -- Read off the inequality in terms of anchor, target, and penalty
  have split (q : Price K S)
      (h : q (y * T ^ n) < q (x * A ^ m)) :
      n * (q T + f q) < m * q A := by
    rw [q.mul (U.ne hy) (U.ne (U.pow hT n)),
      q.mul (L.ne hx) (L.ne (L.pow hA m)), q.pow, q.pow] at h
    linarith only [h, hf q]
  -- Normalize at the anchor.
  have ha : 0 < p A := pos_of_mul_pos_right
    (lt_of_le_of_lt (mul_nonneg hn.le (add_nonneg (p.nonneg T) (hf0 p))) (split p hp))
    (Nat.cast_nonneg _)
  let q := p.scale (R / p A) (div_pos hR ha).le
  have qa : q A = R := div_mul_cancel₀ R ha.ne'
  refine ⟨q, qa, ?_⟩
  have h := split q (mul_lt_mul_of_pos_left hp (div_pos hR ha))
  rw [qa] at h
  exact le_of_lt ((mul_lt_mul_iff_right₀ hn).mp (h.trans hm'))

private lemma selecting (hc : Stronger L U)
    (hA : L A R) (hR : 0 < R) (hT : U T M) :
    ∃ l : Ultrafilter (Price K S),
      (∀ᶠ q in (l : Filter (Price K S)), q A = R) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ q in (l : Filter (Price K S)), q T ≤ M + ε) ∧
      (∀ f, Penalty L U f → Tendsto f (l : Filter (Price K S)) (𝓝 0)) := by
  let I := {f // Penalty L U f} × {ε : ℝ // 0 < ε}
  have : Nonempty I := ⟨⟨0, penalty_zero⟩, ⟨1, one_pos⟩⟩
  let F (i : I) := principal {q : Price K S | q A = R ∧ q T + i.1.val q ≤ M + i.2}
  have hd : Directed (· ≥ ·) F := by
    rintro ⟨⟨f, hf⟩, ε⟩ ⟨⟨g, hg⟩, δ⟩
    refine ⟨(⟨_, hf.add hg⟩, ⟨min ε.val δ.val, lt_min ε.property δ.property⟩),
      principal_mono.mpr ?_, principal_mono.mpr ?_⟩
    · exact fun ⦃q⦄ h => ⟨h.1, (add_le_add le_rfl (le_add_of_nonneg_right (hg.1 q))).trans
        (h.2.trans (add_le_add le_rfl (min_le_left _ _)))⟩
    · exact fun ⦃q⦄ h => ⟨h.1, (add_le_add le_rfl (le_add_of_nonneg_left (hf.1 q))).trans
        (h.2.trans (add_le_add le_rfl (min_le_right _ _)))⟩
  have : NeBot (iInf F) := iInf_neBot_of_directed' hd
    fun i => principal_neBot_iff.mpr (approx hc hA hR hT i.1.2 i.2.2)
  obtain ⟨l, hl⟩ := (iInf F).exists_ultrafilter_le
  have ev {f} (hf : Penalty L U f) {ε : ℝ} (hε : 0 < ε) :
      ∀ᶠ q in (l : Filter (Price K S)), q A = R ∧ q T + f q ≤ M + ε :=
    le_principal_iff.mp (hl.trans (iInf_le F (⟨_, hf⟩, ⟨ε, hε⟩)))
  refine ⟨l, ((ev penalty_zero one_pos).mono fun _ h => h.1),
    (fun ε hε => (ev penalty_zero hε).mono fun _ h => by simpa using h.2), fun f hf => ?_⟩
  refine tendsto_order.2 ⟨fun _ hb => Eventually.of_forall fun q => hb.trans_le (hf.1 q),
    fun b hb => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ((M + 1) / b)
  filter_upwards [ev (hf.nsmul n) one_pos] with q hq
  by_contra! h
  have : n * b ≤ M + 1 := calc
    (n : ℝ) * b ≤ (n : ℝ) * f q := by gcongr
    _ = (n • f) q := by simp
    _ ≤ _ := (le_add_of_nonneg_left (q.nonneg T)).trans hq.2
  exact this.not_gt ((div_lt_iff₀ hb).mp hn)

/-! ## Forcing convergence to page prices -/

private lemma Page.penalty (p : Page L U A R)
    {x y : Obj K p.space} (hy : y ≠ 0) (h : p.price x ≤ p.price y) :
    Penalty L U (fun q => max ((q.pull p.site) x - (q.pull p.site) y) 0) := by
  let := p.nonempty
  obtain ⟨B, hB⟩ := max_probe p.price x y
  refine ⟨fun _ => le_max_right .., B, fun n => ?_⟩
  obtain ⟨z, hx, hy', hz⟩ := hB n
  have hn := pow_ne_zero n hy
  refine ⟨_, _, _, _, p.lower hn, p.upper (hy'.ne hn), ?_, fun q => ?_⟩
  · rwa [max_eq_right h, ← Price.pow, ← sub_le_iff_le_add'] at hz
  · let q' := q.pull p.site
    change (n : ℝ) * max (q' x - q' y) 0 ≤ q' z - q' (y ^ n)
    rw [mul_max_of_nonneg _ _ (Nat.cast_nonneg _), mul_zero, mul_sub, ← q'.pow, ← q'.pow]
    exact max_le (sub_le_sub_right (q'.res hx) _) (sub_nonneg.mpr (q'.res hy'))

private lemma Page.tendsto_eval (p : Page L U A R) (hR : 0 < R)
    {l : Filter (Price K S)} (ha : ∀ᶠ q in l, q A = R)
    (hp : ∀ f, Penalty L U f → Tendsto f l (𝓝 0))
    (x : Obj K p.space) :
    Tendsto (fun q => (q.pull p.site) x) l (𝓝 (p.price x)) := by
  obtain ⟨a, ea, va⟩ := p.anchored
  have na : a ≠ 0 := by
    intro h
    exact hR.ne (by simpa [h] using va)
  have cmp (x y : Obj K p.space) (hy : y ≠ 0) (h : p.price x ≤ p.price y)
      (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ q in l, (q.pull p.site) x - (q.pull p.site) y < ε :=
    ((hp _ (p.penalty hy h)).eventually (gt_mem_nhds hε)).mono
      fun _ h => (le_max_left ..).trans_lt h
  have anchor (q : Price K S) : (q.pull p.site) a = q A := by
    rw [Price.pull_apply, ea]
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · rcases lt_or_ge b 0 with hb0 | hb0
    · exact Eventually.of_forall fun q => hb0.trans_le ((q.pull _).nonneg _)
    have nx : x ≠ 0 := by
      intro h
      exact (hb0.trans_lt hb).ne (by simp [h])
    obtain ⟨n, m, hn, hm, hm'⟩ := gap hb0 hb hR 0
    rw [add_zero] at hm
    have ev := cmp (a ^ m) (x ^ n) (pow_ne_zero n nx)
      (by simpa [Price.pow, va] using hm'.le) _ (sub_pos.mpr hm)
    filter_upwards [ha, ev] with q hq he
    rw [Price.pow, Price.pow, anchor, hq] at he
    exact lt_of_mul_lt_mul_left (by linarith only [he]) hn.le
  · obtain ⟨n, m, hn, hm, hm'⟩ := gap (p.price.nonneg x) hb hR 0
    rw [add_zero] at hm
    have ev := cmp (x ^ n) (a ^ m) (pow_ne_zero m na)
      (by simpa [Price.pow, va] using hm.le) _ (sub_pos.mpr hm')
    filter_upwards [ha, ev] with q hq he
    rw [Price.pow, Price.pow, anchor, hq] at he
    exact lt_of_mul_lt_mul_left (by linarith only [he]) hn.le

private lemma penalty_tight {x y : Obj K S} {r : ℝ} (hx : L x r) (hy : U y r)
    (h : y.Res x) :
    Penalty L U (fun q => q y - q x) := by
  refine ⟨fun q => sub_nonneg.mpr (q.res h), 0, fun n =>
    ⟨_, _, _, _, L.pow hx n, U.pow hy n, (sub_self _).le, fun q => ?_⟩⟩
  exact le_of_eq (by rw [q.pow, q.pow, mul_sub])

/-- Main fitting lemma. See the module docstring. -/
public theorem fit_prices (nf : ¬ NumberField K) (L U : Bounds K S)
    (hc : Consistent L U)
    (hA : L A R) (hR : 0 < R)
    (hT : U T M)
    (o : S)
    (star : ∀ s : S, (Raw.edge K s o (Fin 2)).obj = T ∨
        ∃ page : Page L U A R,
          s ∈ Set.range page.site ∧ o ∈ Set.range page.site) :
    ∃ q : Price K S, q A = R ∧ q T ≤ M ∧
      (∀ page : Page L U A R, q.pull page.site = page.price) ∧
      (∀ {x y r}, L x r → U y r → y.Res x → q y = q x) := by
  have edges (s : S) : ∃ r, U (Raw.edge K s o (Fin 2)).obj r := by
    rcases star s with h | ⟨p, ⟨s, rfl⟩, ⟨b, hb⟩⟩
    · rw [h]
      exact ⟨_, hT⟩
    · have := p.upper (Raw.edge_ne K s b (Fin 2))
      rw [← Raw.map_obj, Raw.map_edge, hb] at this
      exact ⟨_, this⟩
  obtain ⟨l, ha, ht, hp⟩ := selecting (stronger nf hc o edges) hA hR hT
  -- The star bounds distances along the filter; hence we can take the limit.
  have radial (s : S) : ∃ r, ∀ᶠ q in (l : Filter (Price K S)), q.d s o ≤ r := by
    rcases star s with h | ⟨p, ⟨s, rfl⟩, ⟨b, hb⟩⟩
    · simp only [Price.d, h]
      exact ⟨_, ht 1 one_pos⟩
    · obtain ⟨r, hr⟩ := exists_gt (p.price.d s b)
      have conv := p.tendsto_eval hR ha hp (Raw.edge K s b (Fin 2)).obj
      refine ⟨r, (conv.eventually (ge_mem_nhds hr)).mono fun q hq => ?_⟩
      rwa [← hb, ← Price.d_pull]
  choose d hd using radial
  obtain ⟨q, hq⟩ := Price.ultralimit (fun x y => d x + d y) id l fun x y => by
    filter_upwards [hd x, hd y] with v hx hy
    have tri : v.d x y ≤ v.d x o + v.d o y :=
      (v.res (OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.wiring.join x o y (Fin 2))).trans (v.mul_le _ _)
    exact tri.trans (add_le_add hx ((v.d_symm o y).le.trans hy))
  -- Interpretation at the limiting price
  have at_obj (x : Obj K S) : Tendsto (fun p : Price K S => p x) (l : Filter (Price K S))
      (𝓝 (q x)) :=
    ((Price.continuous_eval x).tendsto q).comp hq
  refine ⟨q, ?_, ?_, ?_, ?_⟩
  · exact tendsto_nhds_unique (at_obj A) (tendsto_const_nhds.congr' (ha.mono fun _ h => h.symm))
  · exact le_of_forall_pos_le_add fun ε hε => le_of_tendsto (at_obj T) (ht ε hε)
  · exact fun p => Price.ext fun x => tendsto_nhds_unique (at_obj _) (p.tendsto_eval hR ha hp x)
  · intro x y r hx hy h
    exact sub_eq_zero.mp (tendsto_nhds_unique ((at_obj y).sub (at_obj x))
      (hp _ (penalty_tight hx hy h)))

/-! ## Building systems of bounds -/

namespace Bounds

@[expose] public section

/-- Generate from two systems. -/
def join (B C : Bounds K S) : Bounds K S where
  rel z s := ∃ x y r u, B x r ∧ C y u ∧ x * y = z ∧ r + u = s
  ne := by
    rintro _ _ ⟨_, _, _, _, hx, hy, rfl, rfl⟩
    exact mul_ne_zero (B.ne hx) (C.ne hy)
  one := ⟨_, _, _, _, B.one, C.one, one_mul _, add_zero _⟩
  mul := by
    rintro _ _ _ _ ⟨_, _, _, _, x, y, rfl, rfl⟩ ⟨_, _, _, _, x', y', rfl, rfl⟩
    exact ⟨_, _, _, _, B.mul x x', C.mul y y', mul_mul_mul_comm .., add_add_add_comm ..⟩

lemma left {B C : Bounds K S} {x r} (hx : B x r) : B.join C x r :=
  ⟨_, _, _, _, hx, C.one, mul_one _, add_zero _⟩

lemma right {B C : Bounds K S} {x r} (hx : C x r) : B.join C x r :=
  ⟨_, _, _, _, B.one, hx, one_mul _, zero_add _⟩

/-- Generate from a single bound. -/
def single {x : Obj K S} (hx : x ≠ 0) (r : ℝ) : Bounds K S where
  rel y u := ∃ n : ℕ, x ^ n = y ∧ n * r = u
  ne := by rintro _ _ ⟨n, rfl, rfl⟩; exact pow_ne_zero n hx
  one := ⟨0, pow_zero _, by simp⟩
  mul := by
    rintro _ _ _ _ ⟨a, rfl, rfl⟩ ⟨b, rfl, rfl⟩
    exact ⟨a + b, pow_add .., by rw [Nat.cast_add, add_mul]⟩

lemma has_single {x : Obj K S} {hx : x ≠ 0} {r : ℝ} : single hx r x r :=
  ⟨1, pow_one _, by simp⟩

/-- Bounds prescribed by prices on a page. -/
def priced {X : Type} (p : Price K X) (f : X → S) : Bounds K S where
  rel y r := ∃ x, x ≠ 0 ∧ Obj.map f x = y ∧ p x = r
  ne := by rintro _ _ ⟨x, hx, rfl, rfl⟩; simpa using hx
  one := ⟨1, one_ne_zero, map_one _, p.one⟩
  mul := by
    rintro _ _ _ _ ⟨x, hx, rfl, rfl⟩ ⟨y, hy, rfl, rfl⟩
    exact ⟨x * y, mul_ne_zero hx hy, map_mul .., p.mul hx hy⟩

lemma has_priced {X : Type} {p : Price K X} {f : X → S} {x} (hx : x ≠ 0) :
    priced p f (Obj.map f x) (p x) :=
  ⟨x, hx, rfl, rfl⟩

end

end Bounds
end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Fit
