module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.Tail.Crossing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.TempoCyl
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootTiming
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolAlgebraAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrame

/-!
# Selection lemmas for the temporal tail

Two reductions, given here in reverse:

* `halo`: if an appropriate form can be negative on a high-frequency
  tail in a patch, it can even be negative on a tail in a single halo;
* `select`: to exclude a high-frequency tail on the target region, it
  suffices to prove a certain form inequality in a single patch.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.Tail

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix FilterAll Ultra.Auction

open RM Micro Ultra
open Filter Topology
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

section
open scoped RM.Matcalc

/-!
# Halo selection

For the ultra-high temporal tail, we can further localize in spacetime,
to take advantage of the strict smallness in negative temporal norms.
If a form is "bad" on our tail, it can still be bad even after localizing
arbitrarily finely at polynomial cost. Thus there is even a bad *halo*,
supported in a negligible neighborhood of one center.

* `Lit`: positive non-negligible.
* `Local`: operators which commute at the tail with such cutoffs.
* `halo`: selection.
-/

variable [Request] [Design] [Scene]

lemma tear : Huge 0 m⁻¹ := by
  intro x hx
  obtain ⟨a, ha⟩ := std_zero_iff.mp hx
  price [ha]

lemma coarse_tag : m⁻¹ ≐[coarse] 1 :=
  tear.same_poly

lemma faint_tag : 1 ≺[faint] m⁻¹ :=
  tear.one_strict

lemma m_deep {n : Hy ℕ} (hn : Near atTop n) : m ^ n ≺[coarse] 1 := by
  refine tear.strict_poly_iff.mpr fun r hr => ?_
  obtain ⟨d, e⟩ := std_zero_iff.mp hr
  obtain ⟨k, hk⟩ := exists_nat_gt d
  price [e, hk, near_atTop.mp hn k]

/-- Strictly positive at polynomial scale. -/
abbrev Lit (x : Hy ℝ) : Prop :=
  Ev (0 < x) ∧ 1 ≲[coarse] x

lemma Lit.pick {α : Hy Type} [∀ [UIdx], Nonempty α] (s : [UIdx] → Finset α)
    (f : [UIdx] → α → ℝ) (hs : ↑s.card ≲[coarse] 1)
    (h : Lit (∑ a ∈ s, f a)) :
    ∃ a : [UIdx] → α, Ev (a ∈ s) ∧ Lit (f a) := by
  have hm : Ev (∃ a ∈ s, ∑ b ∈ s, f b ≤ s.card * f a) := by
    filter_upwards [h.1] with i hi
    have hn : s.Nonempty := by
      by_contra he
      rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty] at hi
      exact lt_irrefl _ hi
    obtain ⟨a, ha, hb⟩ := Finset.exists_max_image s f hn
    refine ⟨a, ha, (Finset.sum_le_sum hb).trans ?_⟩
    rw [Finset.sum_const, nsmul_eq_mul]
  obtain ⟨a, ha⟩ := ev_exists'.mp hm
  obtain ⟨ha, hb⟩ := ev_and.mp ha
  exact ⟨a, ha, by aprice [h, hs, hb]⟩

/-! ## Arbitrarily fine partitions -/

namespace Grid
section
omit [Request] [Design] [Scene]
open RM.Period
variable [Period]

abbrev Cell := Fin 4 → Pane

def gFilm (q : Cell) (x : V 4) := ∏ i, window (q i) (len * bar i x)

lemma sum_sq [PaneAPI] (x : V 4) : ∑ q, gFilm q x ^ 2 = 1 := by
  simp only [gFilm, ← Finset.prod_pow]
  refine (Fintype.prod_sum (fun i j => tileFn j (len * bar i x))).symm.trans ?_
  simp_rw [sum_tileFn, Finset.prod_const_one]

lemma diam [LocalGeoAPI] {q : Cell} {x y : V 4} (hx : ‖x‖ ≤ 1/6) (hy : ‖y‖ ≤ 1/6)
    (h : gFilm q x ≠ 0) (g : gFilm q y ≠ 0) : ‖x-y‖ ≤ 2 / len := by
  refine (pi_norm_le_iff_of_nonneg (div_nonneg (by norm_num) len_pos.le)).mpr fun i => ?_
  have gap {z : V 4} (hz : ‖z‖ ≤ 1/6) (p : gFilm q z ≠ 0) :
      arc (len * z i) (mark (q i)) < 3/4 := by
    rw [← bar_eq i hz]
    contrapose! p
    exact Finset.prod_eq_zero (Finset.mem_univ i) (window_zero p)
  have hs := (arc_triangle _ (mark (q i)) _).trans (add_le_add (gap hx h).le
    ((arc_comm _ (len * y i)).le.trans (gap hy g).le))
  rw [arc, ← mul_sub, fold_self, abs_mul, abs_of_pos len_pos] at hs
  · exact (le_div_iff₀' len_pos).mpr (hs.trans (by norm_num))
  · rw [abs_mul, abs_of_pos len_pos, div_eq_mul_one_div]
    exact mul_lt_mul_of_pos_left (((norm_le_pi_norm (x-y) i).trans <|
      (norm_sub_le _ _).trans (add_le_add hx hy)).trans_lt (by norm_num)) len_pos

end

variable {p : Hy Period}

lemma count (hp : (fun [UIdx] => @Period.len p) ≲[coarse] 1) :
    ↑(Fintype.card (@Cell p)) ≲[coarse] 1 := by
  have e [Period] : Fintype.card Cell = paneCount ^ 4 := by
    simpa only [Pane, Fintype.card_fin] using (Fintype.card_fun (α := Fin 4) (β := Pane))
  simp only [e, paneCount]
  aprice [hp]

variable [PaneAPI]

lemma single (q : [UIdx] → @Pane p) (x : Hy ℝ) :
    AllJetAt coarse 1 (fun [UIdx] => @window p q) x := by
  intro k
  choose C hC using window_est
  obtain ⟨B, hB⟩ := Finite.exists_le (fun i : Fin (k+1) => C i)
  refine .of_bound (.const B) (.of_forall ⟨
    (@window_smooth _ p q).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top),
    jnorm_le_iff.mpr fun i hi => ?_⟩)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact (@hC i p q x).trans (hB ⟨i, Nat.lt_succ_of_le hi⟩)

lemma coeff [LocalGeoAPI] [LocalSobAPI] (hp : (fun [UIdx] => @Period.len p) ≲[coarse] 1)
    (q : [UIdx] → @Cell p) :
    TorCoeff coarse 1 (fun [UIdx] => @gFilm p q) := by
  constructor
  · have hp' : Ev (∀ i, TPer (bar i)) := .of_forall fun i => (screen_bar i).per
    refine hp'.mono ?_
    intro _ hi x m
    exact Finset.prod_congr rfl fun i _ => by rw [hi i x m]
  · intro x
    unfold gFilm
    generalize (Finset.univ : Finset (Fin 4)) = s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact .const (.const _)
    | @insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      have hm := ((coeff_bar i).jet x).const_smul hp
      simp only [mul_one, smul_eq_mul] at hm
      simpa only [mul_one] using (hm.comp_left (single (p := p) (q i) _)).mul ih

end Grid

/-! ## The tail and operators -/

section
variable {ι κ : Type} [RateTag ι] [RateTag κ]

structure Drift (x : Hy (Arr ι)) : Prop where
  nimble : Nimble x
  tier : Tier 0 x
  dust : Dust (-1) x

variable {x : Hy (Arr ι)}

lemma Drift.ap (hx : Drift x) {A : Hy (MatOp ι κ)} (h : Flight 0 0 A) :
    Drift (A x) :=
  ⟨hx.nimble.ap h.swift, hx.tier.ap (h.basic (by norm_num)), hx.dust.ap (h.basic (by norm_num))⟩

lemma Drift.smul (hx : Drift x) {c : Hy ℂ} (h : ‖c‖ ≲[coarse] 1) :
    Drift (c • x) :=
  ⟨hx.nimble.smul _, hx.tier.smul h, hx.dust.smul h⟩

def form (A : MatOp ι ι) (x : Arr ι) : ℝ := (pair x (A x)).re

variable {A : Hy (MatOp ι ι)}

lemma tier_form (hx : Tier 0 x) (h : Cost 0 0 A) : form A x ≲[coarse] 1 := by
  have hp := Tier.pair (s := 0) (x := x) (by simpa only [neg_zero] using hx) (hx.ap h)
  have e : Ev (|form A x| ≤ ‖pair x (A x)‖) := .of_forall (Complex.abs_re_le_norm _)
  aprice [hp, e]

lemma pair_dust {y : Hy (Arr ι)} (hx : Tier 0 x) (hy : Dust 0 y) :
    (pair x y).re ≺[coarse] 1 := by
  have hp := Dust.pair_right (x := x) (by simpa only [neg_zero] using hx) hy
  have e : Ev (|(pair x y).re| ≤ ‖pair x y‖) := .of_forall (Complex.abs_re_le_norm _)
  aprice [hp, e]

lemma lit_norm (hx : Tier 0 x) (h : Cost 0 0 A) (hf : 1 ≲[coarse] form A x) :
    Lit (wnorm 1 x) := by
  have h' : ¬ wnorm 1 x ≺[coarse] 1 := by
    intro hn
    have hd := dust0.mpr (RBall.iff.mpr ⟨(tier0.mp hx).fits, by aprice [hn]⟩)
    have e : form A x ≺[coarse] 1 := pair_dust hx (hd.ap h)
    aprice [e, hf]
  have : Ev (0 ≤ wnorm 1 x) := .of_forall (wnorm_nonneg _ _)
  aprice [this, h']

end

variable {I J : Type}

lemma Elev.flight {A : Hy (TM I J)} {s : ℝ} (h : Elev coarse s A) (hs : s ≤ 0) :
    Flight s 0 A :=
  .of_all le_rfl hs h

/-- Order-zero, commuting with position cutoffs to negative order. -/
structure Local (A : Hy (TM I J)) : Prop where
  flight : Flight 0 0 A
  comm {f : Hy (V 4 → ℝ)} (hf : TorCoeff coarse 1 f) :
    Flight (-1) 0 (A ⊚ view f - view f ⊚ A)

lemma screen_of {f : Hy (V 4 → ℝ)} (h : TorCoeff coarse 1 f) : Ev (Screen f) :=
  filter_all _ => Screen.of_cont ¡h.per (¡(h.cd 0)).continuous

variable [Fintype I]

lemma flight_view {f : Hy (V 4 → ℝ)} (hf : TorCoeff coarse 1 f) :
    Flight 0 0 (view (I := I) f) :=
  (elev_view hf).flight le_rfl

variable {A S : Hy (TM I I)} {x : Hy (FSeq 4 I)}

lemma Local.swipe (h : Local A) (hx : Drift x)
    {f : Hy (V 4 → ℝ)} (hf : TorCoeff coarse 1 f) :
    Dust 0 (A (view f x) - view f (A x)) := by
  refine (hx.dust.ap ((h.comm hf).path ?_ ?_ ?_ ?_ ?_)).congr ?_
  rotate_left 5
  · matcalc using [h.flight.swift, (flight_view (I := I) hf).swift, hx.nimble]
  all_goals norm_num

/-! ## Localization preserves badness -/

def loss (S : TM I I) (e : ℝ) (x : FSeq 4 I) :=
  -form S x - e * (pair x x).re

variable {e : Hy ℝ}

omit [Fintype I] in
lemma earn (hx : Drift x) (hb : Lit (-form S x)) :
    ∃ e : Hy ℝ, Lit e ∧ Lit (loss S e x) := by
  have hp : (pair x x).re ≲[coarse] 1 := by
    simpa only [form, MatOp.one_ap] using tier_form hx.tier Cost.one
  let e : Hy ℝ := -form S x / (2 * (1 + |(pair x x).re|))
  have he : Ev (e * (pair x x).re ≤ -form S x / 2) := by
    filter_upwards [hb.1] with i hi
    unfold e
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    rw [mul_comm (2:ℝ), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)) hi.le) zero_le_two
  have hi : Ev (-form S x ≤ 2 * loss S e x) := by
    unfold loss
    filter_upwards [he]
    intros
    linarith
  exact ⟨e, by unfold e; aprice [hb, hp], by aprice [hb, hi]⟩

def share (S : TM I I) (e : ℝ) (x : FSeq 4 I) (f : V 4 → ℝ) :=
  -(pair (view (f * f) x) (S x)).re - e * (pair (view (f * f) x) x).re

variable [LocalSobAPI]

lemma loss_view (h : Local S) (hx : Drift x) {f : Hy (V 4 → ℝ)}
    (hf : TorCoeff coarse 1 f) (h₁ : Lit (share S e x f)) :
    Lit (loss S e (view f x)) := by
  have k := flight_view (I := I) hf
  have p := hx.ap k
  have err := pair_dust p.tier (h.swipe hx hf)
  have g : Ev (share S e x f - loss S e (view f x) =
      (pair (view f x) (S (view f x) - view f (S x))).re) := by
    filter_upwards [screen_of hf, k.swift.mul_ap k.swift hx.nimble,
      k.swift.law p.nimble (hx.ap h.flight).nimble,
      k.swift.law p.nimble hx.nimble] with i hf h₁ h₂ h₃
    rw [share, loss, ← hf.prod hf, h₁, h₂, h₃, view_dag, form, pair_sub_right, Complex.sub_re]
    ring
  aprice [err, g, h₁]

open Grid

omit [Request] [Design] [Scene] in
lemma share_sum [PaneAPI] [Period] (S : TM I I) (e : ℝ) (x : FSeq 4 I) :
    ∑ q, share S e x (gFilm q) = loss S e x := by
  have h : ∑ q, gFilm q * gFilm q = 1 := by
    ext y
    simpa only [Finset.sum_apply, Pi.mul_apply, Pi.one_apply, sq] using sum_sq y
  have p : ∑ q, view (I := I) (gFilm q * gFilm q) = 1 := by
    refine (map_sum (AddMonoidHom.ofMapSub view view_sub) (fun q => gFilm q * gFilm q)
      Finset.univ).symm.trans ?_
    rw [h]; exact view_one
  simp only [share, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
    ← Complex.re_sum, ← pair_sum_left, ← MatOp.sum_ap, p, MatOp.one_ap]
  rfl

lemma finer [LocalGeoAPI] [PaneAPI] (h : Local S) (hx : Drift x) (h₁ : Lit (loss S e x))
    (n : ℕ) :
    ∃ f : Hy (V 4 → ℝ), TorCoeff coarse 1 f ∧ Lit (loss S e (view f x)) ∧
      Ev (∀ u v, ‖u‖ ≤ 1/6 → ‖v‖ ≤ 1/6 → f u ≠ 0 → f v ≠ 0 → ‖u-v‖ ≤ m ^ n) := by
  let p : Hy Period := ⟨max (m^n)⁻¹ 1, le_max_right ..⟩
  have hp : (fun [UIdx] => @Period.len p) ≲[coarse] 1 := by
    change 2 * Real.pi * max (m^n)⁻¹ 1 ≲[coarse] 1
    price [coarse_tag]
  have ht : Ev (2 / @Period.len p ≤ m ^ n) := by
    change Ev (2 / (2 * Real.pi * max (m^n)⁻¹ 1) ≤ m^n)
    exact .of_forall (by
      intro i
      rw [div_le_iff₀ (mul_pos (mul_pos zero_lt_two Real.pi_pos)
        (lt_of_lt_of_le one_pos (le_max_right ..))), mul_left_comm]
      exact (le_mul_of_one_le_right zero_le_two (one_le_two.trans Real.two_le_pi)).trans
        (le_mul_of_one_le_right (by positivity)
          ((inv_le_iff_one_le_mul₀' (pow_pos m_pos n)).mp (le_max_left ..))))
  have hc : ↑(Finset.univ (α:=@Cell p)).card ≲[coarse] 1 := by
    simp only [Finset.card_univ]
    exact count hp
  have hb : Lit (∑ q, share S e x (@gFilm p q)) := by simpa only [share_sum]
  obtain ⟨q, _, hq⟩ := Lit.pick Finset.univ (fun q => share S e x (@gFilm p q)) hc hb
  have cf := coeff hp q
  refine ⟨_, cf, loss_view h hx cf hq, ?_⟩
  filter_upwards [ht] with i hi
  intro u v hu hv a b
  let := p
  exact (diam hu hv a b).trans hi

/-! ## Support and normalization -/

/-- Exact localization, property tested in the cube. -/
def Lives (u : FSeq 4 I) (p : V 4 → Prop) :=
  ∃ r, TorRep u r ∧ ∀ x, r x ≠ 0 → p (intoCube x)

section
omit [Request] [Design] [Scene] [LocalSobAPI]

variable {u : FSeq 4 I} {p p' : V 4 → Prop}

lemma Lives.mono (h : Lives u p) (g : ∀ x, p x → p' x) : Lives u p' := by
  obtain ⟨r, hr, h⟩ := h
  exact ⟨r, hr, fun x hx => g _ (h x hx)⟩

lemma Lives.smul (h : Lives u p) (c : ℂ) : Lives (c • u) p := by
  obtain ⟨r, hr, h⟩ := h
  refine ⟨c • r, ⟨fun x n => congrArg (c • ·) (hr.per x n),
    hr.memLp.const_smul c, by rw [map_smul, hr.vanalyze_eq]⟩, ?_⟩
  exact fun x hx => h x fun he => hx (by rw [Pi.smul_apply, he, smul_zero])

lemma per_cube [LocalGeoAPI] {E : Type} {g : V 4 → E} (hp : TPer g) (x : V 4) :
    g (intoCube x) = g x := by
  obtain ⟨n, e⟩ := intoCube_shift x
  rw [e]
  exact hp _ _

end

variable [LocalGeoAPI]

omit [Request] [Design] [Scene] in
lemma narrow {u : FSeq 4 I} {r R : ℝ} {f : V 4 → ℝ}
    (hr : r ∈ Set.Icc 0 (1/6)) (hf : Screen f)
    (h : Lives u (‖·‖ ≤ r))
    (g : ∀ x y, ‖x‖ ≤ 1/6 → ‖y‖ ≤ 1/6 → f x ≠ 0 → f y ≠ 0 → ‖x-y‖ ≤ R) :
    ∃ y, ‖y‖ ≤ r ∧ Lives (view f u) (fun x => ‖x‖ ≤ r ∧ ‖x-y‖ ≤ R) := by
  obtain ⟨y, hy, hg⟩ : ∃ y, ‖y‖ ≤ r ∧ ∀ x, ‖x‖ ≤ r → f x ≠ 0 → ‖x-y‖ ≤ R := by
    by_cases he : ∃ x, ‖x‖ ≤ r ∧ f x ≠ 0
    · obtain ⟨y, hy, fy⟩ := he
      exact ⟨y, hy, fun x hx fx => g x y (hx.trans hr.2) (hy.trans hr.2) fx fy⟩
    · exact ⟨0, (norm_zero.trans_le hr.1), fun x hx fx => (he ⟨x, hx, fx⟩).elim⟩
  obtain ⟨v, hv, h⟩ := h
  refine ⟨y, hy, _, hf.rep hv, fun x hx => ?_⟩
  have h1 := h x (fun he => hx (by rw [he, smul_zero]))
  exact ⟨h1, hg _ h1 (by
    rw [per_cube hf.per]; exact fun he => hx (by rw [he, Complex.ofReal_zero, zero_smul]))⟩

section
omit [Request] [Design] [Scene] [LocalGeoAPI] [LocalSobAPI] [Fintype I]

lemma normalize {S : TM I I} {u : FSeq 4 I} {e : ℝ}
    (hu : Fits 1 u) (hp : 0 < wnorm 1 u) (hl : 0 < loss S e u) :
    let w := ((wnorm 1 u)⁻¹ : ℝ)
    wnorm 1 ((w:ℂ) • u) = 1 ∧ e ≤ -form S ((w:ℂ) • u) := by
  intro w
  have h : (pair u u).re = wnorm 1 u ^ 2 := by rw [hu.pair_self, Complex.ofReal_re]
  have k : w ^ 2 * (pair u u).re = 1 := by
    rw [h, ← mul_pow, inv_mul_cancel₀ hp.ne', one_pow]
  have g (v : FSeq 4 I) :
      (pair ((w:ℂ) • u) ((w:ℂ) • v)).re = w ^ 2 * (pair u v).re := by
    rw [pair_smul_left, pair_smul_right, Complex.conj_ofReal,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul, sq, mul_assoc]
  constructor
  · have t := g u
    rw [(hu.smul _).pair_self, Complex.ofReal_re, k] at t
    exact (sq_eq_sq₀ (wnorm_nonneg ..) zero_le_one).mp (by rw [t, one_pow])
  · rw [form, map_smul, g, ← mul_neg]
    exact le_trans (by rw [mul_left_comm, k, mul_one])
      (mul_le_mul_of_nonneg_left (sub_pos.mp hl).le (sq_nonneg w))

end

/-! ## Overspill to a negligible halo -/

structure Point [UIdx] (r R s e : ℝ) (A S : TM I I) (u : FSeq 4 I) (y : V 4) : Prop where
  norm : wnorm 1 u = 1
  bad : e ≤ -form S u
  fits : Fits (rate s) u
  high : wnorm (rate (-1)) u ≤ R
  kill : wnorm 1 (A u) ≤ R
  center : ‖y‖ ≤ r
  lives : Lives u (fun v => ‖v‖ ≤ r ∧ ‖v-y‖ ≤ R)

variable {r : ℝ} [PaneAPI]

lemma point (hr : r ∈ Set.Icc 0 (1/6)) (ha : Local A) (hs : Local S)
    (hx : Drift x) (hk : Dust 0 (A x))
    (he : Lit e) (hb : Lit (loss S e x)) (hl : Ev (Lives x (‖·‖ ≤ r))) (n : ℕ) :
    Ev (∃ u y, Point r (m ^ n) n e A S u y) := by
  obtain ⟨f, hf, h₁, h₂⟩ := finer hs hx hb n
  let v : Hy (FSeq 4 I) := view f x
  change Lit (loss S e v) at h₁
  have k := flight_view (I := I) hf
  have hv : Drift v := hx.ap k
  have vk : Dust 0 (A v) :=
    ((ha.swipe hx hf).add (hk.ap (k.basic (by norm_num)))).congr (.of_forall (sub_add_cancel ..))
  have vp : Lit (wnorm 1 v) := by
    apply lit_norm hv.tier (hs.flight.basic (by norm_num))
    have h : Ev (loss S e v ≤ -form S v) := by
      filter_upwards [he.1, hv.nimble.fits] with i hi hv
      rw [loss, hv.pair_self, Complex.ofReal_re]
      exact sub_le_self _ (mul_nonneg hi.le (sq_nonneg _))
    aprice [h₁, h]
  let c : Hy ℂ := Complex.ofReal ((wnorm 1 v)⁻¹)
  have hc : ‖c‖ ≲[coarse] 1 := by
    simp only [c, Complex.norm_real, Real.norm_eq_abs]
    aprice [vp]
  have hu := hv.smul hc
  have uk : Dust 0 (A (c • v)) := (vk.smul hc).congr (.of_forall (map_smul ..).symm)
  have g₁ : Ev (wnorm (rate (-1)) (c • v) ≤ m ^ n) := by price [hu.dust.norm, coarse_tag]
  have g₂ : Ev (wnorm 1 (A (c • v)) ≤ m ^ n) := by price [(dust0.mp uk).norm, coarse_tag]
  filter_upwards [screen_of hf, hl, h₂, hv.nimble.fits, vp.1, h₁.1, hu.nimble n, g₁, g₂]
    with i hf hl h₂ hv vp h₁ h g₁ g₂
  obtain ⟨y, hy, hl⟩ := narrow hr hf hl h₂
  obtain ⟨hn, hb⟩ := normalize hv vp h₁
  exact ⟨c • v, y, hn, hb, h, g₁, g₂, hy, hl.smul c⟩

def Zone (r R : ℝ) (y v : V 4) : Prop :=
  ‖v‖ ≤ r ∧ ‖v-y‖ ≤ R

/-- A normalized field in the tail and localized at one spacetime halo.
The center is either on the wall or we have a gap. -/
structure Halo (r : ℝ) (R : Hy ℝ) (y : Hy (V 4)) (u : Hy (FSeq 4 I)) : Prop extends Drift u where
  norm : Ev (wnorm 1 u = 1)
  small : R ≺[coarse] 1
  center : Ev (‖y‖ ≤ r)
  lives : Ev (Lives u (Zone r R y))
  gap : Ev (y 3 = 0 ∨ R < |y 3|)

omit [LocalSobAPI] [LocalGeoAPI] [PaneAPI] in
lemma snap {y : Hy (V 4)} {R : Hy ℝ}
    (hx : Drift x) (hn : Ev (wnorm 1 x = 1)) (hs : R ≺[coarse] 1)
    (hc : Ev (‖y‖ ≤ r)) (hl : Ev (Lives x (Zone r R y))) :
    ∃ R y, Halo r R y x := by
  by_cases h : Ev (R < |y 3|)
  · exact ⟨R, y, hx, hn, hs, hc, hl, h.mono (fun hi => Or.inr hi)⟩
  have h' : Ev (|y 3| ≤ R) := by aprice [h]
  let z : Hy (V 4) := Function.update y 3 0
  have g : Ev (z 3 = 0) := .of_forall (Function.update_self ..)
  refine ⟨2*R, z, hx, hn, by aprice [hs], ?_, ?_, g.mono (fun hi => Or.inl hi)⟩
  · filter_upwards [hc] with i hi
    refine le_trans ((pi_norm_le_iff_of_nonneg (norm_nonneg y)).mpr fun j => ?_) hi
    simp only [z, Function.update_apply]
    split
    · rw [norm_zero]; exact norm_nonneg _
    · exact norm_le_pi_norm y j
  · filter_upwards [h', hl] with i hi hl
    have h0 := (abs_nonneg _).trans hi
    have d : ‖y-z‖ ≤ R := by
      refine (pi_norm_le_iff_of_nonneg h0).mpr fun j => ?_
      simp only [z, Pi.sub_apply, Function.update_apply]
      split
      · subst j; rwa [sub_zero]
      · rwa [sub_self, norm_zero]
    exact hl.mono fun v hv => ⟨hv.1, by
      rw [← sub_add_sub_cancel v y z, two_mul]
      exact (norm_add_le ..).trans (add_le_add hv.2 d)⟩

/-- For local operators A and S, if we have negative form of S on an
approximate nullvector of A in the tail and supported within radius r,
we can also have such a failure within a single halo. -/
lemma halo (hr : r ∈ Set.Icc 0 (1/6)) (ha : Local A) (hs : Local S)
    (hx : Drift x) (hk : Dust 0 (A x))
    (hb : Lit (-form S x)) (hl : Ev (Lives x (‖·‖ ≤ r))) :
    ∃ u : Hy (FSeq 4 I), ∃ R y, Halo r R y u ∧ Dust 0 (A u) ∧ Lit (-form S u) := by
  obtain ⟨e, he, h⟩ := earn hx hb
  obtain ⟨n, hn, h⟩ := overspill (fun n => ∃ u y, Point r (m ^ n) n e A S u y)
    (point hr ha hs hx hk he h hl)
  obtain ⟨u, h⟩ := ev_exists.mp h
  obtain ⟨y, h⟩ := ev_exists.mp h
  have hu : Nimble u := by
    intro s
    obtain ⟨k, hk⟩ := exists_nat_gt s
    filter_upwards [h, near_atTop.mp hn k] with i h hi
    exact h.fits.wmono (rate.mono (hk.le.trans (Nat.cast_le.mpr hi)))
  have un := h.mono Point.norm
  have ud : Drift u := by
    refine ⟨hu, tier0.mpr (RBall.iff.mpr ⟨hu.fits, by aprice [un]⟩),
      RBall.iff.mpr ⟨hu _, ?_⟩⟩
    have : Ev (0 ≤ wnorm (rate (-1)) u) := .of_forall (wnorm_nonneg ..)
    aprice [m_deep hn, h.mono Point.high, this]
  obtain ⟨R, z, hz⟩ := snap ud un (m_deep hn) (h.mono Point.center) (h.mono Point.lives)
  refine ⟨u, R, z, hz, dust0.mpr (RBall.iff.mpr ⟨(ud.ap ha.flight).nimble.fits, ?_⟩),
    by aprice [he, h.mono Point.bad]⟩
  have : Ev (0 ≤ wnorm 1 (A u)) := .of_forall (wnorm_nonneg ..)
  aprice [m_deep hn, h.mono Point.kill, this]

end

/-!
# Selecting a patch

For the tail estimate (ADS YEscape).
We will use local commutators. Consider also an auxiliary *isotropic*
symbol in each patch, to arrange an exact payout of the cutoff terms which
will be generated when differentiating the mesh. Total such payout zero.

Arguing by contradiction, suppose there is a non-negligible tail on the
target. Then testing the tail with a time weight gives a positive and
non-negligible form. With a couple different prefactors (both small), this
suggests a form inequality in a single patch (`select` below is the reduction;
the inequality itself will take the positive commutator).

* Leases (nested cutoffs).
* Payout and principal symbol.
* Wallet (weight) positivity.
* The form in a single patch.
* The patch is fully within scope for testing positivity.
-/

open scoped ContDiff Years.TimePrice
open Years

/-! ## Leases

Fixed smooth cutoffs, nested inside the patch:

* 0: to test the equation;
* 1: intermediate for such tests;
* 2: to localize the unknown;
* 3: helper;
* 4: to pull operators;
* 5: extra room.
-/

def rim (i : Fin 6) : ℝ := (34 + (i.val : ℝ)) / 240

def lip (i : Fin 6) := rim i - 1/480

lemma eighth_lip (i) : 1/8 < lip i := by
  unfold lip rim; linarith only [Nat.cast_nonneg (α:=ℝ) i.val]

lemma lip_rim (i) : lip i < rim i := sub_lt_self _ (by norm_num)

lemma rim_sixth (i) : rim i < 1/6 := by
  have : (i.val:ℝ) < 6 := by exact_mod_cast i.isLt
  unfold rim; linarith

lemma rim_lip {i j} (h : i < j) : rim i < lip j := by
  have : (i.val:ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ _ from h)
  unfold lip rim
  linarith

lemma rim_bounds (i) : rim i ∈ Set.Icc 0 (1/6) :=
  ⟨by unfold rim; positivity, (rim_sixth i).le⟩

structure Term (i : Fin 6) (f : V 4 → ℝ) : Prop where
  cd : ContDiff ℝ ∞ f
  inner {x} : ‖x‖ ≤ lip i → f x = 1
  outer {x} : rim i ≤ ‖x‖ → f x = 0
  bound (x) : |f x| ≤ 1

def lease (i : Fin 6) : V 4 → ℝ := Classical.epsilon (Term i)

section

variable [LocalGeoAPI]

lemma lease_term (i) : Term i (lease i) := by
  apply Classical.epsilon_spec
  obtain ⟨f, h, g, k⟩ := exists_cube_cap (n := 4) (lip_rim i)
  refine ⟨fun x => Real.smoothTransition (f x), Real.smoothTransition.contDiff.comp h,
    fun hx => ?_, fun hx => ?_, fun x => ?_⟩
  · rw [g _ hx, Real.smoothTransition.one_of_one_le le_rfl]
  · rw [k _ hx, Real.smoothTransition.zero_of_nonpos le_rfl]
  · rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _

lemma lease_bump (i) (b : Budget) : Bump b 1 (lease i) :=
  .of_standard b (lease_term i).cd ((rim_sixth i).trans (by norm_num))
    (fun _ h => (lease_term i).outer h.le)

lemma lease_keep {i j} (h : i < j) {x} (hx : lease i x ≠ 0) :
    ∀ᶠ y in 𝓝 x, lease j y = 1 := by
  have hr : ‖x‖ < rim i := lt_of_not_ge (fun h => hx ((lease_term i).outer h))
  filter_upwards [continuous_norm.continuousAt.eventually
    (gt_mem_nhds (hr.trans (rim_lip h)))] with y hy
  exact (lease_term j).inner (le_of_lt hy)

end

section

variable [Period]

def rent (s : Patch) (i) := s.weight (lease i)

def strip (s : Patch) (y : ESU) := (s.weight mesh y)^2

variable [LocalGeoAPI] (s : Patch)

lemma wt_pt (f : V 4 → ℝ) {x} (h : ‖x‖ ≤ 25/64) :
    s.weight f (s.pt x) = f x := by
  simp [Patch.weight, s.valid_pt, s.focus_pt h]

lemma strip_pt {x} (h : ‖x‖ ≤ 1/6) : strip s (s.pt x) = petal x := by
  rw [petal_pt h, strip, wt_pt _ _ (h.trans (by norm_num))]

lemma rent_bound (i) (y) : |rent s i y| ≤ 1 := by
  rw [rent, Patch.weight]
  split
  · exact (lease_term _).bound _
  · norm_num

omit [LocalGeoAPI] in
lemma rent_iff (i) (y) :
    rent s i y ≠ 0 ↔ s.valid y ∧ lease i (s.focus y) ≠ 0 := by
  simp [rent, Patch.weight]

lemma rent_small {i y} (h : rent s i y ≠ 0) :
    ‖s.focus y‖ ≤ rim i := by
  by_contra! g
  exact ((rent_iff ..).mp h).2 ((lease_term _).outer g.le)

lemma mesh_keep {y} (h : s.weight mesh y ≠ 0) (i) : rent s i y = 1 := by
  unfold rent
  simp only [Patch.weight] at *
  split_ifs at * <;> try contradiction
  refine (lease_term i).inner (le_of_not_gt fun g => h ?_)
  exact mesh_eq_zero ((eighth_lip i).trans g).le

lemma rent_keep {i j} (h : i < j) {y} (hy : rent s i y ≠ 0) :
    rent s j y = 1 := by
  obtain ⟨hv, g⟩ := (rent_iff ..).mp hy
  simpa only [rent, Patch.weight, ite_eq_left hv] using (lease_keep h g).self_of_nhds

end

section

variable [LocalGeoAPI]

lemma coeff_rent [HPeriod] (s : Hy Patch) (i) (b : Budget) :
    Coeff b 1 (rent s i) :=
  (lease_bump i b).coeff_weight s

lemma coeff_strip [RoughAPI] [HPeriod] (s : Hy Patch) (b : Budget) :
    Coeff b 1 (strip s) := by
  have h := (bump_mesh b).coeff_weight s
  unfold strip
  simpa only [sq, mul_one] using h.mul h

end

/-! ## Cylinder real multipliers -/

variable {I J : Type}

def formLin {ι : Type} (x : Arr ι) : MatOp ι ι →ₗ[ℝ] ℝ where
  toFun A := form A x
  map_add' A B := by rw [form, MatOp.add_ap, pair_add_right, Complex.add_re]; rfl
  map_smul' c A := by
    rw [form, ← Complex.coe_smul c A, MatOp.smul_ap, pair_smul_right, Complex.re_ofReal_mul]
    rfl

lemma form_sub {ι : Type} (A B : MatOp ι ι) (x) :
    form (A-B) x = form A x - form B x := map_sub (formLin x) A B

lemma form_smul {ι : Type} (c : ℝ) (A : MatOp ι ι) (x) :
    form (c • A) x = c * form A x := map_smul (formLin x) c A

open MeasureTheory

section

variable [Period]

def meter : (ESU → ℝ) →ₗ[ℝ] COp I I :=
  (scalarOp.restrictScalars ℝ) ∘ₗ {
    toFun := fun f y => f y
    map_add' := fun _ _ => funext fun _ => Complex.ofReal_add ..
    map_smul' := fun _ _ => funext fun _ => Complex.ofReal_mul ..
  }

lemma meter_eq (f) : meter (I := I) f = scalarOp (fun y => f y) := rfl

lemma meter_dag (f) : (meter (I := I) f)† = meter f := by
  rw [meter_eq, dag_scalarOp]
  simp only [Complex.conj_ofReal]

variable [BaseAPI] [Fintype I] {x : CField I} {f g : ESU → ℝ}

abbrev Soft (f : ESU → ℝ) := MemLp f ⊤ cylVol

lemma meter_maps (hf : Soft f) : MMaps 1 1 (meter (I := I) f) :=
  mmaps_scalarOp hf.ofReal

lemma meter_mul (hx : Fits 1 x) (hf : Soft f) (hg : Soft g) :
    meter f (meter g x) = meter (f*g) x := by
  rw [← (meter_maps hf).mul_ap (meter_maps hg) hx, meter_eq, meter_eq, meter_eq]
  erw [scalarOp_mul_scalarOp ((hf.mono_exponent le_top).ofReal) ((hg.mono_exponent le_top).ofReal)]
  simp only [Pi.mul_apply, Complex.ofReal_mul]
  rfl

lemma meter_sq (hx : Fits 1 x) (hf : Soft f) :
    wnorm 1 (meter f x) ^ 2 = form (meter (f*f)) x := by
  have hy := (meter_maps hf).ap hx
  have e := (meter_maps hf).law hx (by rw [inv_one]; exact hy)
  rw [hy.pair_self, meter_dag, meter_mul hx hf hf] at e
  rw [form, ← e, Complex.ofReal_re]

lemma meter_nonneg (hx : Fits 1 x) (hf : Soft f) (h : 0 ≤ f) :
    0 ≤ form (meter f) x := by
  let g y := Real.sqrt (f y)
  have hg : Soft g := by
    refine (hf.add (memLp_const 1)).mono (Real.continuous_sqrt.comp_aestronglyMeasurable
      hf.aestronglyMeasurable) (.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact le_trans (by nlinarith only [Real.sq_sqrt (h y)]) (le_abs_self (f y + 1))
  rw [← show g*g=f from funext fun y => Real.mul_self_sqrt (h y), ← meter_sq hx hg]
  exact sq_nonneg _

lemma meter_mono (hx : Fits 1 x) (hf : Soft f) (hg : Soft g) (h : f ≤ g) :
    form (meter f) x ≤ form (meter g) x := by
  have k := meter_nonneg hx (hg.sub hf) (sub_nonneg.mpr h)
  rwa [map_sub, form_sub, sub_nonneg] at k

lemma meter_contract (hx : Fits 1 x) (hf : Soft f) (hg : Soft g)
    (h : ∀ y, |g y| ≤ 1) (hn : 0 ≤ f) :
    form (meter f) (meter g x) ≤ form (meter f) x := by
  have hfg : Soft (f*g) := hf.mul hg
  rw [form, meter_mul hx hf hg, (meter_maps hg).law hx (by
    rw [inv_one]; exact (meter_maps hfg).ap hx), meter_dag, meter_mul hx hg hfg]
  refine meter_mono hx (hg.mul hfg) hf (fun y => ?_)
  simp only [Pi.mul_apply]
  rw [mul_left_comm]
  exact mul_le_of_le_one_right (hn y)
    ((le_abs_self _).trans (by rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (h y)).trans (h y)))

end

/-! ## The symbol -/

section

variable [Request] [Design] [Moment]
variable (B : Nib I J) (P : Pen) (s : Patch)

def bonus := N ^ (-kap/50)
def debt := N ^ (-kap/5)

def cash (P : Pen) (y : ESU) := P.w y.1

def wallet : COp I I := meter (cash P)

def coeffPay (y) := bonus * strip s y * cash P y

variable [DecidableEq I]

def band : FSym I I := fun y _ => strip s y • 1

variable [Fintype I]

/-- The mesh compensation, using the isotropic symbol. -/
def award : FSym I I := fun y p =>
  (-p 0 * P.mic y p) • poisson B.k (band s) y p

def paySymbol : FSym I I := fun y p =>
  award B P s y p + coeffPay P s y • 1

def pay : COp I I :=
  leftOp (award B P s) + meter (coeffPay P s)

def owed : FSym I I := fun y p =>
  paySymbol B P s y p - debt • cash P y • 1

def owe : COp I I := pay B P s - debt • wallet P

end

variable [Request] [Design]

section
variable [Moment] [LocalGeoAPI]

lemma strip_sum (y) : ∑ i, strip (meshChart i) y = 1 := sum_mesh y

lemma mesh_smooth (s : Patch) : Cm ESU 1 (s.weight mesh) :=
  s.cm_weight (fun x h => mesh_eq_zero (by linarith))
    (by simp) (contDiff_mesh.of_le (by simp))

lemma strip_smooth (s) : Cm ESU 1 (strip s) := by
  unfold strip
  simp only [sq]
  exact (mesh_smooth s).mul (mesh_smooth s)

lemma strip_sum_deriv (y) (i) :
    ∑ j, Ederiv i (strip (meshChart j)) y = 0 := by
  refine (frD_sum ESU.frame
    (fun j _ => (strip_smooth (meshChart j)).cmAt) i).symm.trans ?_
  simp only [strip_sum, frD_const]

omit [LocalGeoAPI] in
lemma strip_zero {s : Patch} {y} (h : s.weight mesh y = 0) : strip s y = 0 := by
  rw [strip, h, sq, zero_mul]

lemma strip_deriv_zero {s : Patch} {y} (h : s.weight mesh y = 0) (i) :
    Ederiv i (strip s) y = 0 := by
  unfold Ederiv strip
  simp only [sq]
  rw [frD_mul _ (mesh_smooth s).cmAt (mesh_smooth s).cmAt,
    h, zero_mul, mul_zero, add_zero]

variable [Fintype I] [DecidableEq I]
variable (B : Nib I J) (P : Pen)

lemma strip_poisson (s : Patch) (y p) :
    poisson B.k (band s) y p =
      ∑ i, Ederiv i (strip s) y • pd i (B.k y) p := by
  unfold poisson band
  simp only [pd_const, mul_zero, smul_zero, Finset.sum_const_zero, add_zero, sub_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Ederiv, frD_smul _ (strip_smooth s).cmAt cmAt_const, frD_const, smul_zero, add_zero,
    Matrix.mul_smul, Matrix.mul_one]

lemma paySymbol_mesh {s : Patch} {y p}
    (h : paySymbol B P s y p ≠ 0) : s.weight mesh y ≠ 0 := by
  contrapose! h
  simp [paySymbol, award, strip_poisson, strip_deriv_zero h, coeffPay, strip_zero h]

omit [LocalGeoAPI] in
lemma paySymbol_ink [Horizon] (hp : P.Rules) {s : Patch} {y p} (hf : 1 < ‖p‖)
    (h : paySymbol B P s y p ≠ 0) : foldTime y.1 ∈ ink := by
  contrapose! h
  have hn : p ≠ 0 := norm_pos_iff.mp (one_pos.trans hf)
  simp [paySymbol, award, hp.mic_zero _ _ h hn, coeffPay, cash, hp.w_zero _ h]

lemma sum_award : ∑ j, award B P (meshChart j) = 0 := by
  funext y p
  simp only [Finset.sum_apply, award, strip_poisson, ← Finset.smul_sum]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, strip_sum_deriv, zero_smul, Finset.sum_const_zero,
    smul_zero, Pi.zero_apply]

lemma sum_pay : ∑ j, pay B P (meshChart j) = bonus • wallet P := by
  simp only [pay, wallet, Finset.sum_add_distrib, ← map_sum, sum_award,
    map_zero, zero_add]
  rw [← map_smul]
  refine congrArg _ (funext fun y => ?_)
  simp only [Finset.sum_apply, coeffPay, ← Finset.sum_mul, ← Finset.mul_sum,
    strip_sum, mul_one, Pi.smul_apply, smul_eq_mul]

def net := bonus - Fintype.card (Pane × Bool) * debt

lemma sum_owe (x) :
    ∑ j, form (owe B P (meshChart j)) x = net * form (wallet P) x := by
  refine (map_sum (formLin x) _ _).symm.trans ?_
  simp only [owe, Finset.sum_sub_distrib, sum_pay, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℝ, ← mul_smul, ← sub_smul]
  exact form_smul ..

end

/-! ## Poly budgets and principal calculus -/

variable [Scene]

lemma f2c : faint ≤ coarse := by aprice [faint_tag, coarse_tag]

omit [Scene] in
lemma card_eq [Moment] : Fintype.card (Pane × Bool) = ⌈Yperiod⌉₊ * 2 := by
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  rfl

lemma card_bound : ↑(Fintype.card (Pane × Bool)) ≲[coarse] 1 := by
  simp only [card_eq]
  price [Yperiod_bounds, coarse_tag]

lemma debt_ok : Ev (0 < debt) ∧ debt ≲[coarse] 1 := by
  unfold debt; price []

lemma net_lit [Sparse] : Lit net := by
  unfold net debt bonus
  simp only [card_eq]
  price [Yperiod_bounds, coarse_tag]

variable [Fintype I]

lemma principal_meter [DecidableEq I] [SymbolAPI] [RoughAPI]
    {f : Hy (ESU → ℝ)} (h : Coeff coarse 1 f) :
    Principal coarse 1 0 (meter (I := I) f) (fun y _ => f y • 1) :=
  (h.ofReal.principal_scalarOp (I := I)).congr (.of_forall rfl)
    (.of_forall (fun _ _ _ => Complex.coe_smul ..))

variable [Span] {B : Hy (Nib I J)} {P : Hy Pen} {s : Hy Patch}

lemma coeff_cash (hp : Policy P) : Coeff coarse 1 (cash P) := hp.w

section

variable [LocalGeoAPI] [SymbolAlg] [SymbolAPI] [RoughAPI]
variable [DecidableEq I] [Fintype J]

lemma symbol_award (hb : Nib.OK B) (hp : Policy P) (s : Hy Patch) :
    Symbol coarse 1 0 (award B P s) := by
  have h : Symbol coarse 1 1 (fun _ p => -p 0) :=
    .map (-ContinuousLinearMap.proj (R := ℝ) (φ:=fun _ : Fin 4 => ℝ) 0) .covector
  have g : Symbol coarse 1 0 (band (I := I) s) :=
    (principal_meter (coeff_strip s coarse)).symbol
  simpa only [mul_one, add_zero, show (1:ℝ)+(0-1)=0 by norm_num] using!
    (h.mul hp.mic).smul (((hb.vac.mono_budget f2c).symbol).poisson g)

lemma principal_pay (hb : Nib.OK B) (hp : Policy P) (s : Hy Patch) :
    Principal coarse 1 0 (pay B P s) (paySymbol B P s) := by
  have h : Coeff coarse 1 (coeffPay P s) := by
    have k : Coeff coarse 1 (fun _ => bonus) := .const (by unfold bonus; price [])
    simpa only [mul_one] using! (k.mul (coeff_strip s coarse)).mul (coeff_cash hp)
  exact (symbol_award hb hp s).principal_leftOp.add (principal_meter h)

lemma principal_owe (hb : Nib.OK B) (hp : Policy P) (s : Hy Patch) :
    Principal coarse 1 0 (owe B P s) (owed B P s) :=
  (principal_pay hb hp s).sub
    (((principal_meter (coeff_cash hp)).rsmul debt).adjust (by simpa using debt_ok.2) le_rfl)

end

/-! ## Wallet positivity and selection -/

variable {x : Hy (CField I)}

section
omit [Scene] [Span]
variable [Moment]
open Classical in
def bulb (S : Set ℝ) (y : ESU) : ℝ := if foldTime y.1 ∈ S then 1 else 0

omit [Fintype I] in
lemma bulb_gate (S) : gate (I := I) S = meter (bulb S) := by
  rw [gate, meter_eq]
  refine congrArg _ (funext fun y => ?_)
  rw [bulb]; split <;> simp

lemma bulb_soft {S} (h : MeasurableSet S) : Soft (bulb S) := by
  rw [show bulb S = fun y => (switch S y).re by funext y; simp [switch, bulb]; split <;> simp]
  exact (memLp_switch h).re

end

variable [BaseAPI] [RoughAPI]

omit [BaseAPI] in
lemma cash_soft (h : Policy P) : Ev (Soft (cash P)) := (coeff_cash h).memLp

omit [BaseAPI] [RoughAPI] in
lemma cash_nonneg (h : Policy P) : Ev (0 ≤ cash P) :=
  h.rules.mono (fun hi _ => hi.nonneg _)

lemma wallet_nonneg (hp : Policy P) (hx : Ev (Fits 1 x)) :
    Ev (0 ≤ form (wallet P) x) :=
  filter_all _ => meter_nonneg ¡hx ¡(cash_soft hp) ¡(cash_nonneg hp)

lemma wallet_lit (hp : Policy P) (hx : Tier 0 x)
    (h : ¬ Moot (gate target x)) : Lit (form (wallet P) x) := by
  obtain ⟨c, hc, ch, g⟩ := coarse.uniform (fun t => foldTime t ∈ target) (fun _ => 1) P.w hp.target
  have ht : Ev (MeasurableSet target) := .of_forall measurableSet_Icc
  have tk := tier0.mp (hx.ap (.gate ht))
  have lo : 1 ≲[coarse] wnorm 1 (gate target x) := by
    by_contra hm
    exact h (RBall.iff.mpr ⟨tk.fits, by aprice [hm]⟩)
  have k : Ev (wnorm 1 (gate target x) ^ 2 ≤ c * form (wallet P) x) := by
    filter_upwards [(tier0.mp hx).fits, ch, g, ht, cash_soft hp, hp.rules]
      with i hx ch g ht hf hp
    have hb := bulb_soft ht
    rw [bulb_gate, meter_sq hx hb, wallet, ← form_smul, ← map_smul]
    refine meter_mono hx (hb.mul hb) (hf.const_smul _) (fun y => ?_)
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, bulb, cash]
    split
    · rename_i hy
      simpa only [one_mul, abs_one, abs_of_nonneg (hp.nonneg _)] using g y.1 hy
    · rw [mul_zero]
      exact mul_nonneg ch.le (hp.nonneg _)
  aprice [lo, ch, hc, k]

variable [LocalGeoAPI] [DecidableEq I]

lemma select_owe [Sparse] (hp : Policy P) (hx : Tier 0 x)
    (h : ¬ Moot (gate target x)) (B : Hy (Nib I J)) :
    ∃ s : Hy Patch, Lit (form (owe B P s) x) := by
  have ha : Lit (∑ i, form (owe B P (meshChart i)) x) := by
    simp only [sum_owe]
    aprice [wallet_lit hp hx h, net_lit]
  obtain ⟨i, _, hi⟩ := Lit.pick Finset.univ (fun i => form (owe B P (meshChart i)) x)
    (by simp only [Finset.card_univ]; exact card_bound) ha
  exact ⟨meshChart i, hi⟩

/-! ## Cropping to the lease -/

section
omit [Request] [Design] [Scene] [Span]
def crop [Period] (s : Patch) : COp I I := meter (rent s 2)
end

omit [Span] [BaseAPI] [DecidableEq I] in
lemma flight_crop (s : Hy Patch) : Flight 0 0 (crop (I := I) s) :=
  Mask.flight (coeff_rent s 2 coarse).ofReal

omit [DecidableEq I] in
lemma crop_wallet (hp : Policy P) (hx : Drift x) (s : Hy Patch) :
    Ev (form (wallet P) (crop s x) ≤ form (wallet P) x) := by
  filter_upwards [hx.nimble.fits, cash_soft hp, cash_nonneg hp,
    (coeff_rent s 2 coarse).memLp (p := ⊤)] with i hx hf hp hg
  exact meter_contract hx hf hg (rent_bound s 2) hp

omit [LocalGeoAPI] in
lemma pay_lit (hp : Policy P) (hx : Drift x)
    (h : Lit (form (owe B P s) x)) : Lit (form (pay B P s) x) := by
  have t : Ev (form (owe B P s) x ≤ form (pay B P s) x) := by
    filter_upwards [debt_ok.1, wallet_nonneg hp hx.nimble.fits] with i hd hi
    rw [owe, form_sub, form_smul]
    exact sub_le_self _ (mul_nonneg hd.le hi)
  aprice [h, t]

section

variable [SymbolAPI]

omit [BaseAPI] [Span] [LocalGeoAPI] [DecidableEq I] in
lemma form_negl {T : Hy (COp I I)} {a : Hy (FSym I I)}
    (ha : Principal coarse 1 0 T a)
    (he : Ev (∀ y p, 1 < ‖p‖ → a y p = 0)) (hx : Drift x) :
    form T x ≺[coarse] 1 := by
  have hp : Principal coarse 1 0 T 0 := ha.congr (.of_forall rfl) he
  have ht : Cost (-1) 0 T :=
    (.smooth (hp.lower Symbol.zero) (by norm_num) 0 : Cost (0+(0-1)) 0 T).raise (by norm_num)
  exact pair_dust hx.tier (hx.dust.ap ht)

variable [SymbolAlg] [Fintype J]

omit [BaseAPI] in
lemma crop_pay (hb : Nib.OK B) (hp : Policy P) (hx : Drift x) (s : Hy Patch) :
    form (pay B P s) (crop s x) - form (pay B P s) x ≺[coarse] 1 := by
  have hc : Principal coarse 1 0 (crop (I := I) s) (fun y _ => rent s 2 y • 1) :=
    principal_meter (coeff_rent s 2 coarse)
  have ht := principal_pay hb hp s
  have hf : form (crop s ⊚ (pay B P s ⊚ crop s) - pay B P s) x ≺[coarse] 1 := by
    have h := hc.mul (ht.mul hc)
    simp only [zero_add, mul_one] at h
    refine form_negl (h.sub ht) (.of_forall ?_) hx
    intro i y p _
    simp only [Pi.sub_apply]
    by_cases g : paySymbol B P s y p = 0
    · rw [g, Matrix.zero_mul, Matrix.mul_zero, sub_self]
    · rw [mesh_keep _ (paySymbol_mesh B P g) 2, one_smul, Matrix.one_mul, Matrix.mul_one, sub_self]
  have e : Ev (form (crop s ⊚ (pay B P s ⊚ crop s)) x =
      form (pay B P s) (crop s x)) := by
    have k := (Flight.smooth ht.smooth le_rfl).swift
    have l := (flight_crop (I := I) s).swift
    filter_upwards [l.mul_ap (k.mul l) hx.nimble, k.mul_ap l hx.nimble,
      l.law hx.nimble (k.ap (l.ap hx.nimble))] with i hi g u
    rw [show (crop (I := I) s)† = crop s from meter_dag _] at u
    rw [form, hi, g, ← u, form]
  simp only [form_sub] at hf
  exact fun h => hf (h.trans (.of_ev_eq (by filter_upwards [e] with i hi; rw [hi])))

lemma crop_lit (hb : Nib.OK B) (hp : Policy P) (hx : Drift x)
    (h : Lit (form (owe B P s) x)) : Lit (form (owe B P s) (crop s x)) := by
  have t : Ev (form (owe B P s) x +
      (form (pay B P s) (crop s x) - form (pay B P s) x) ≤
      form (owe B P s) (crop s x)) := by
    simp only [owe, form_sub, form_smul]
    filter_upwards [debt_ok.1, crop_wallet hp hx s] with i hd h
    linarith only [mul_le_mul_of_nonneg_left h hd.le]
  aprice [crop_pay hb hp hx s, t, h]

omit [BaseAPI] in
lemma ink_near (hb : Nib.OK B) (hp : Policy P) (hx : Drift x)
    (h : Lit (form (pay B P s) x)) :
    Ev (∃ t, foldTime t ∈ ink ∧ arc t s.t ≤ 4) := by
  have e : Ev (∃ y p, 1 < ‖p‖ ∧ paySymbol B P s y p ≠ 0) := by
    by_contra ha
    have g := ev_not.mpr ha
    push Not at g
    aprice [h, form_negl (principal_pay hb hp s) g hx]
  filter_upwards [e, hp.rules]
  rintro i ⟨y, p, hp, h⟩ hi
  refine ⟨_, paySymbol_ink B P hi hp h, arc_of_focus s ?_⟩
  exact (rent_small s (by rw [mesh_keep s (paySymbol_mesh B P h) 2]; exact one_ne_zero)).trans
    ((rim_sixth 2).le.trans (by norm_num))

end

/-! ## The patch is active -/

section
omit [DecidableEq I] [Fintype I] [Scene] [Span] [BaseAPI] [RoughAPI]
variable [Moment] [Horizon]

def Active (s : Patch) :=
  ∀ t, arc t s.t ≤ 4 → foldTime t ∈ lit ∧ foldTime t ∈ stage

omit [Horizon] in
lemma arc_rent {s : Patch} {i y} (h : rent s i y ≠ 0) : arc y.1 s.t ≤ 4 :=
  arc_of_focus s ((rent_small _ h).trans ((rim_sixth _).le.trans (by norm_num)))

lemma Active.site {s : Patch} (h : Active s) {x} (hx : ‖x‖ ≤ 1/4) :
    (Site.mk s x).active := by
  have h' := hx.trans (show (1/4:ℝ) ≤ 25/64 by norm_num)
  refine ⟨hx, (h _ (arc_of_focus (p := s.pt x) s ?_)).1⟩
  rw [s.focus_pt h']
  exact h'

lemma Active.inside {s : Patch} (h : Active s) (i) :
    ActiveIn (fun y => rent s i y) stage :=
  fun _ hy => (h _ (arc_rent (Complex.ofReal_ne_zero.mp hy))).2

omit [LocalGeoAPI] in
lemma active_aux {s : Patch} (hL : 1000 ≤ L) (hT : L ≤ tT) (ht : 4*tT ≤ Yperiod)
    {u v : ℝ}
    (hu : foldTime u ∈ ink) (ha : arc u s.t ≤ 4)
    (hv : -0.60 * L < foldTime v) (hb : arc v s.t ≤ 4) : Active s := by
  change -0.85 * L ≤ fold u ∧ fold u ≤ tT - 0.06 * L at hu
  change -0.60 * L < fold v at hv
  change _ ≤ Period.len at ht
  have dist (t) (hc : arc t s.t ≤ 4) : |foldTime t - fold u| ≤ 8 := by
    have d : |fold (t-u)| ≤ 8 := (arc_triangle t s.t u).trans
      ((add_le_add hc ((arc_comm ..).le.trans ha)).trans (by norm_num))
    have e : foldTime t = fold (t-u) + fold u := by
      rw [← fold_self (t := fold (t-u)+fold u), fold_add_fold, fold_fold_add, sub_add_cancel]
      · rfl
      · exact (abs_add_le ..).trans_lt ((add_le_add d (abs_le.mpr
          ⟨by linarith, hu.2⟩)).trans_lt (by linarith))
    rwa [e, add_sub_cancel_right]
  intro t hc
  have dv : |fold v - fold u| ≤ 8 := dist v hb
  have dt := dist t hc
  rw [abs_le] at dv dt
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

end

lemma late_near (hx : Residual B x) (h : Lit (form (owe B P s) (crop s x))) :
    Ev (∃ t, -0.60 * L < foldTime t ∧ arc t s.t ≤ 4) := by
  have hf : Mask (fun y => rent s 2 y) := (coeff_rent ..).ofReal
  filter_upwards [hx.early, hx.nimble.fits, h.1, hf.memLp (p := ⊤)] with i he hx h hf
  by_contra! g
  have hu := absorb_gate hf (measurableSet_Iic (a:= -0.60 * L))
    (fun y hy => le_of_not_gt fun ht => (g _ ht).not_ge
      (arc_rent (Complex.ofReal_ne_zero.mp hy))) hx
  rw [he, map_zero] at hu
  rw [crop, meter_eq, ←hu, form, pair_zero_left, Complex.zero_re] at h
  exact lt_irrefl _ h

variable [SymbolAPI] [SymbolAlg] [Fintype J]
variable [Sparse] [Pace] [GoodSpan] [Timing]

lemma select (hb : Nib.OK B) (hp : Policy P)
    (hx : Residual B x) (h : ¬ Moot (gate target x)) :
    ∃ s : Hy Patch, Ev (Active s) ∧ Lit (form (owe B P s) (crop s x)) := by
  obtain ⟨s, hs⟩ := select_owe hp hx.tier h B
  have g : Drift x := ⟨hx.nimble, hx.tier, hx.dust⟩
  have hi := ink_near hb hp g (pay_lit hp g hs)
  have hl := crop_lit hb hp g hs
  refine ⟨s, ?_, hl⟩
  have ht : Ev (1000 ≤ L ∧ L ≤ tT ∧ 4*tT ≤ Yperiod) := by
    price [Timing.tT_bounds, Yperiod_bounds]
  filter_upwards [hi, late_near hx hl, ht]
  rintro i ⟨u, hu, ha⟩ ⟨v, hv, hb⟩ ⟨h₁, h₂, h₃⟩
  exact active_aux h₁ h₂ h₃ hu ha hv hb

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.Tail
