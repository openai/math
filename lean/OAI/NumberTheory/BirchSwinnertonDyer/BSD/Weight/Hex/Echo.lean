module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Hex.Products
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Spread.Ground
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Powers
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Hex.Angles
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProductTopology
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Local
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BettiPair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Spread.Prove

/-!
# Discrepancy implies weights

For a suitable cut in an r-fold power, we use point-count discrepancy
to bound traces of powers of the relative action. This applies in
positive dimension d. In dimension zero a finite-order argument suffices.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry Filter Function
open BSD.Plate
open BSD.Common hiding Test
open scoped Analytic

namespace BSD.Weight.Hex

open Spread Sing

variable {A : Type} [CommRing A]
  {ℓ : ℕ} [Fact ℓ.Prime]

private lemma eventually_trace [Ground A] (ℓ : ℕ) [Fact ℓ.Prime]
    (W : QP A) {m : ℕ} (h : W.Dim m) :
    ∀ᶠ t in Test.generic A, (t.f.q : ℚ_[ℓ]) ^ m * χ ℓ _ (t.symm W) = t.count W :=
  works ℓ W h

section

variable (ℓ) {X Y : QP K} {σ : K →+* K}
  {s : Step X.space σ} {t : Step Y.space σ}
  (u : X ⟶ Y) (w : s.Over t u.hom)

private lemma iter_sq {X Y : DG} {a : X.Hom X} {b : Y.Hom Y} {f : X → Y}
    (n : ℕ) (h : ∀ x, b (f x) = f (a x)) : ∀ x, f (iter a n x) = iter b n (f x) := by
  rw [iter_coe, iter_coe]
  exact Semiconj.iterate_right (fun x => (h x).symm) n

-- Compare `χ_triangle` in `OAI/NumberTheory/BirchSwinnertonDyer/BSD/Weight/Triangle.lean`.
private lemma pair (n : ℕ) :
    str ℚ_[ℓ] (iter (relAct ℚ_[ℓ] u w) n) =
      str ℚ_[ℓ] (iter (act ℚ_[ℓ] Y t) n) - str ℚ_[ℓ] (iter (act ℚ_[ℓ] X s) n) := by
  have := b_finite X cx ℚ_[ℓ]; have := b_finite Y cx ℚ_[ℓ]
  have := relB_finite X Y u cx ℚ_[ℓ]
  have ex := rel_les (u.cont cx) ℚ_[ℓ]
  exact eq_sub_of_add_eq (str_triangle
    (iter_linear (relAct_linear _ _ _) n)
    (iter_linear (act_linear _ _ _) n)
    (iter_linear (act_linear _ _ _) n)
    (bRelOut_linear _ _ _) (u.B_linear _ _ _) (bRelIn_linear _ _ _)
    ex.middle ex.right ex.left
    (iter_sq n (act_bRelOut _ u w)) (iter_sq n (act_B _ u w))
    (iter_sq n (relAct_bRelIn _ u w))).symm

variable [Algebra ℚ_[ℓ] ℂ]

private lemma rel_note {z : ℂ} {i : ℤ}
    (van : ∀ x, (X.B cx ℚ_[ℓ]).Deg i x → x = 0)
    (h : Note (act_linear ℚ_[ℓ] Y t) i z) :
    Note (relAct_linear ℚ_[ℓ] u w) i z := by
  have := relB_finite X Y u cx ℚ_[ℓ]
  apply (h.either (hr := act_linear _ X s)
    (bRelOut_linear _ _ _) (u.B_linear _ _ _) 1 (act_bRelOut _ u w)
    (fun y => by rw [one_smul]; exact act_B _ u w y) (rel_les _ _).middle).resolve_right
  rw [add_zero]
  intro h'
  obtain ⟨x,dx,nx⟩ := h'.nonempty
  exact nx (van x dx)

end

private lemma trace_iter {k : Type} [Field k] [Algebra k ℂ] {V : DG} [Module k V] [V.Linear k]
    [FiniteDimensional k V] {f : V.Hom V} (hf : f.Linear k) (n : ℕ)
    {i : ℤ} (h : V.Single i) :
    ‖LinearMap.trace ℂ _ ((hf.map.baseChange ℂ)^n)‖ =
      ‖algebraMap k ℂ (str k (iter f n))‖ := by
  rw [← LinearMap.baseChange_pow, LinearMap.trace_baseChange, str_single (iter_linear hf n) h,
    iter_map]
  unfold tw
  split
  · rfl
  · simp

private lemma discrepancy {k : Type} [Field k] [Algebra k ℂ]
    (q a b m : ℕ) (hm : 0 < m) (x y : k)
    (ha : (q:k)^m * x = a) (hb : (q:k)^(m-1) * y = b) :
    ((q:ℝ)^m * ‖algebraMap k ℂ (x-y)‖)^2 = ((a:ℝ) - q * b)^2 := by
  have e : (q:k)^m * (x-y) = (a:k) - q * b := by
    rw [mul_sub, ha, ← hb, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hm]
  have c := congrArg (algebraMap k ℂ) e
  rw [map_mul, map_pow, map_sub _ (a:k), map_mul, map_natCast, map_natCast, map_natCast] at c
  have r : (a:ℂ) - q * b = (((a:ℝ) - q * b : ℝ) : ℂ) := by simp
  rw [← Complex.norm_natCast q, ← norm_pow, ← norm_mul, c, r, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, Complex.norm_natCast]

lemma lower_echo [Ground A] {X H : QP A} {d r : ℕ} {ε : ℝ}
    (hd : 0 < d) (hr : 0 < r) (he : d+2 ≤ ε*r)
    (hw : (Panel X r).Dim (d*r)) (hh : H.Dim (d*r-1)) (u : H ⟶ Panel X r)
    (van : ∀ b x, (H.B b ℚ_[ℓ]).Deg (d*r) x → x = 0)
    (single : ∀ᶠ t in Test.generic A, (u.relB (cx.comp t.gen) ℚ_[ℓ]).Single (d*r))
    (c : ℝ)
    (bound : ∀ t : Test A, ((t.count (Panel X r):ℝ) - t.f.q * t.count H)^2 ≤
      c * (t.f.q : ℝ)^(d*(r+1)+2)) :
    LowerAt ℓ X d ε := by
  filter_upwards [Test.eventually_power (eventually_trace ℓ _ hw),
    Test.eventually_power (eventually_trace ℓ _ hh),single] with t w h single
  rintro _ j z hz rfl
  rw [Int.cast_natCast]
  have := relB_finite _ _ (u.bc t.gen) cx ℚ_[ℓ]
  have note := rel_note ℓ _ (t.symm_over u) (van _) (hz.panel hr)
  refine lower_via_trace d r t.f.q ε c hr he t.f.one_lt_q _ z hz.ne
    (Module.End.hasEigenvalue_iff_mem_spectrum.mp note.total) ?_
  intro n hn
  rw [trace_iter _ _ (show ((u.bc t.gen).relB cx ℚ_[ℓ]).Single _ from single), pair,
    ← t.χ_power _ _ _ hn, ← t.χ_power _ _ _ hn,
    ← Nat.cast_pow, ← t.power_q n hn, discrepancy _ _ _ _ (by positivity) _ _ (w n hn) (h n hn)]
  exact bound _

private lemma finite_order (X : QP K) (h : Finite (X.space.pt (.id K)))
    {σ : K →+* K} (s : Step X.space σ)
    (L : Type) [Field L] [GalTag L] :
    ∃ n : ℕ, 0 < n ∧ ∀ x, (act_linear L X s).map^[n] x = x := by
  let g : Equiv.Perm _ := Equiv.ofBijective _ (s.run_bijective (bijective_K σ))
  let f := (act_linear L X s).map
  have := (finite_cx_iff X).mpr h
  have := X.space.t2Space_pt cx
  let e := Weight.discreteEquiv (X.space.pt cx) L _ _ (bijective_cx X h)
  refine ⟨orderOf g, orderOf_pos _, fun x => e.injective (funext fun y => ?_)⟩
  have aux (n : ℕ) : e (f^[n] x) ((g^n) y) = e x y := by
    induction n with
    | zero => rw [pow_zero]; rfl
    | succ n ih =>
      rw [iterate_succ_apply', pow_succ', Equiv.Perm.mul_apply]
      exact (bAtPt_act L X ((g^n) y) s _).trans ih
  have := aux (orderOf g)
  rw [pow_orderOf_eq_one] at this
  exact this

lemma lower_zero {X : QP A} (hd : X.Dim 0) {ε : ℝ} (he : 0 < ε) :
    LowerAt ℓ X 0 ε := by
  refine Eventually.of_forall ?_
  rintro t _ j z hz rfl
  obtain ⟨n,hn,e⟩ := finite_order _ (finite_dim_zero X hd t.gen) (t.symm X) ℚ_[ℓ]
  have h := Module.End.HasEigenvalue.pow hz.total n
  rw [← LinearMap.baseChange_pow] at h
  have w := wt_pow t.f.q z n
  rw [Tone.eq_one h (fun x => by rw [Module.End.pow_apply]; exact e x), wt_one] at w
  rw [(mul_eq_zero.mp w.symm).resolve_left (by positivity), Int.cast_zero]
  exact sub_nonpos.mpr he.le

end BSD.Weight.Hex

end OAI.NumberTheory.BirchSwinnertonDyer
