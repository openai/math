module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsErgoWeight

/-!
# A Sylvester estimate

Let `A,B` be bounded, `A` self-adjoint and at least one, `B` nonnegative (or more
generally, `1 - B/S` contractive for some positive `S`). Suppose `X` is bounded and we
control `D X := A X + X B`. Then we control `X` with gain of fractional regularity on
the left: `‖√A X‖ ≤ ‖D X‖`. In fact we use just quadratic forms instead of square roots.
Two iterations give

`‖A X‖ ≤ ‖D² X‖`.

Importantly the estimate is uniform in the sizes of `A`, `B`. Thus we may use it on
truncations and pass to a limit. Typically `X` results from crossing a gap (left and
right projections in complementary ranges), and `D` amounts to a commutator.

Here is the idea of one step. With notation `|x|_Q² = Re ⟨x, Q x⟩`, for
`Q` an appropriate positive weight (first `Q = 1`, then `Q = A`), we want

`|X u|_{QA}² ≤ c := sup_{‖w‖≤1} |D X w|_Q²`, for `‖u‖≤1`.

Let `v = (1 - B/S) u`, still in the ball. By plugging
`D X u = A X u + S(X u - X v)`, we find

`|D X u|_Q² ≥ (1+S)|X u|_{QA}² - S |X v|_{QA}²`.

This uses `|A X u|_Q² ≥ |X u|_{QA}²` (completion of squares, `QA ≥ Q`).
Taking supremum in the rearranged inequality proves the claim.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

noncomputable section

open Micro

variable {I J : Type}

/-- The Sylvester map. -/
@[expose] public def sylvPair (A : MatOp J J) (B : MatOp I I) (X : MatOp I J) :=
  A ⊚ X + X ⊚ B

variable {A Q R : MatOp J J} {B : MatOp I I} {X : MatOp I J} {c S : ℝ}

namespace SylvPairProof

private def e (Q : MatOp J J) (x y : Arr J) : ℝ := (pair x (Q y)).re

private structure Good (Q : MatOp J J) : Prop where
  m : MMaps 1 1 Q
  herm : Q† = Q
  pos {x} : Fits 1 x → 0 ≤ e Q x x

private theorem Good.twice (h : Good Q) {x y} (hx : Fits 1 x) (hy : Fits 1 y) :
    2 * e Q x y ≤ e Q x x + e Q y y := by
  have h0 := h.pos (hx.sub hy)
  unfold e at *
  rw [map_sub, pair_sub_left, pair_sub_right, pair_sub_right,
    ← conj_pair (Q x) y, h.m.law hx (by rwa [inv_one]), h.herm] at h0
  simp only [Complex.sub_re, Complex.conj_re] at h0
  linarith

private theorem good_one : Good (1 : MatOp J J) := by
  refine ⟨.one, MatOp.dag_one, fun {x} hx => ?_⟩
  rw [e, MatOp.one_ap, hx.pair_self, Complex.ofReal_re]
  exact sq_nonneg _

private theorem take_sup {α : Type} [Nonempty α] (f : α → ℝ)
    (hb : BddAbove (Set.range f)) (hS : 0 < S)
    (h : ∀ x, ∃ y, (1 + S) * f x ≤ c + S * f y) (x : α) :
    f x ≤ c := by
  let m := ⨆ x, f x
  have hm (y) : f y ≤ m := le_ciSup hb y
  have hdiv : 0 < 1 + S := by positivity
  have hbound : m ≤ (c + S * m) / (1 + S) := ciSup_le fun z => by
    rw [le_div_iff₀' hdiv]
    obtain ⟨y, hy⟩ := h z
    exact hy.trans (by gcongr; exact hm y)
  rw [le_div_iff₀' hdiv] at hbound
  linarith [hm x]

/-- Gain `A` in the output form, from `Q` to `R = QA`. We assume positivity and
`Q ≤ R`. In the application we use `Q = 1`, then `Q = A`. -/
private theorem step (hX : MMaps 1 1 X) (hA : MMaps 1 1 A) (hB : MMaps 1 1 B)
    (hS : 0 < S) (hcon : MBd 1 1 (1 - S⁻¹ • B) 1)
    (hQ : Good Q) (hR : Good R) (hQA : Q ⊚ A = R)
    (hmono : ∀ x, Fits 1 x → e Q x x ≤ e R x x)
    (hd : ∀ u, Ball 1 u 1 →
      e Q (sylvPair A B X u) (sylvPair A B X u) ≤ c) :
    ∀ u, Ball 1 u 1 → e R (X u) (X u) ≤ c := by
  intro u hu
  let f (u : {x : Arr I // Ball 1 x 1}) := e R (X u) (X u)
  have : Nonempty {x : Arr I // Ball 1 x 1} := ⟨u, hu⟩
  refine take_sup f ?_ hS ?_ ⟨u, hu⟩
  · obtain ⟨a, ha⟩ := hX
    obtain ⟨b, hb⟩ := hR.m
    refine ⟨a * (b * a), ?_⟩
    rintro _ ⟨⟨v, hv⟩, rfl⟩
    have hx := ha.ap_one hv
    exact (Complex.re_le_norm _).trans (hx.pair_le_one (hb.ap hx))
  clear hu u
  rintro ⟨u, hu⟩
  let v := (1 - S⁻¹ • B) u
  have hv : Ball 1 v 1 := hcon.ap_one hu
  let x := X u
  let y := X v
  let z := sylvPair A B X u
  have hzval : z = A x + S • (x - y) := by
    have hb : B u = S • (u - v) := by
      rw [show v = _ from MatOp.sub_ap .., MatOp.one_ap, MatOp.smul_ap,
        sub_sub_cancel, smul_smul, mul_inv_cancel₀ hS.ne', one_smul]
    dsimp only [z, sylvPair, x, y]
    rw [MatOp.add_ap, hA.mul_ap hX hu.fits, hX.mul_ap hB hu.fits, hb,
      LinearMap.map_smul_of_tower, map_sub]
  have hx : Fits 1 x := hX.ap hu.fits
  have hy : Fits 1 y := hX.ap hv.fits
  have hz : Fits 1 z := ((hA.mul hX).add (hX.mul hB)).ap hu.fits
  refine ⟨⟨v, hv⟩, show (1 + S) * e R x x ≤ c + S * e R y y from ?_⟩
  have hqa (t) : e Q t (A x) = e R t x := by
    rw [e, e, ← hQ.m.mul_ap hA hx, hQA]
  have h1 := hQ.twice hx (hA.ap hx)
  have h2 := hQ.twice hz (hA.ap hx)
  rw [hqa, hqa] at h1 h2
  have hr : e R z x = e R (A x) x + S * (e R x x - e R y x) := by
    unfold e
    rw [hzval, pair_add_left, pair_rsmul_left, pair_sub_left, Complex.add_re,
      Complex.mul_re, Complex.ofReal_re, Complex.sub_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hr] at h2
  have h3 : e Q z z ≤ c := hd u hu
  linear_combination h1 + h2 + h3 + hmono x hx + S * hR.twice hy hx

end SylvPairProof

open SylvPairProof

/-- Two-step Sylvester estimate. -/
public theorem MBd.of_sylvPair (hd : MBd 1 1 (sylvPair A B (sylvPair A B X)) c)
    (hX : MMaps 1 1 X) (hA : MMaps 1 1 A) (hB : MMaps 1 1 B) (hadj : A† = A)
    (hpos : ∀ u, Fits 1 u → (pair u u).re ≤ (pair u (A u)).re)
    (hS : 0 < S) (hcon : MBd 1 1 (1 - S⁻¹ • B) 1) :
    MBd 1 1 (A ⊚ X) c := by
  have mono x (hx : Fits 1 x) : e 1 x x ≤ e A x x := by
    rw [e, MatOp.one_ap]
    exact hpos x hx
  have sq x (hx : Fits 1 x) : e (A ⊚ A) x x = e 1 (A x) (A x) := by
    rw [e, e, hA.mul_ap hA hx, MatOp.one_ap, hA.law hx (by rw [inv_one]; exact hA.ap hx), hadj]
  have g : Good A := ⟨hA, hadj, fun hx => (good_one.pos hx).trans (mono _ hx)⟩
  have g' : Good (A ⊚ A) := by
    refine ⟨hA.mul hA, by rw [MatOp.dag_mul, hadj], fun {x} hx => ?_⟩
    rw [sq x hx]
    exact good_one.pos (hA.ap hx)
  have mono' x (hx : Fits 1 x) : e A x x ≤ e (A ⊚ A) x x := by
    rw [sq x hx]
    have h := good_one.twice hx (hA.ap hx)
    rw [show e 1 x (A x) = e A x x by rw [e, MatOp.one_ap]; rfl] at h
    linarith only [mono x hx, h]
  suffices h : ∀ u, Ball 1 u 1 → e (A ⊚ A) (X u) (X u) ≤ c ^ 2 by
    refine .of_unit_ball fun u hu => ?_
    have hx := hX.ap hu.fits
    rw [hA.mul_ap hX hu.fits, (hA.ap hx).ball_iff_wpair, wpair_one]
    specialize h u hu
    rw [sq _ hx, e, MatOp.one_ap] at h
    exact ⟨hd.nonneg, h⟩
  apply step hX hA hB hS hcon g g' rfl mono'
  have hm : MMaps 1 1 (sylvPair A B X) := (hA.mul hX).add (hX.mul hB)
  apply step hm hA hB hS hcon good_one g (MatOp.one_mul _) mono
  intro u hu
  have h := hd.ap_one hu
  rw [h.fits.ball_iff_wpair, wpair_one] at h
  rw [e, MatOp.one_ap]
  exact h.2

/-- A nonnegative bounded operator satisfies the contraction hypothesis. -/
public theorem MMaps.exists_contract (hB : MMaps 1 1 B) (hadj : B† = B)
    (hpos : ∀ x, Fits 1 x → 0 ≤ (pair x (B x)).re) :
    ∃ S : ℝ, 0 < S ∧ MBd 1 1 (1 - S⁻¹ • B) 1 := by
  obtain ⟨b, hb⟩ := hB
  have hb0 := hb.nonneg
  let s := b + 1
  have hs : 0 < s := by unfold s; positivity
  refine ⟨s, hs, ?_⟩
  have hd : MBd 1 1 (s⁻¹ • B) 1 := (MBd.rsmul hb _).mono (by
    rw [abs_of_pos (inv_pos.mpr hs), inv_mul_le_iff₀ hs, mul_one]
    exact le_add_of_nonneg_right zero_le_one)
  let Q := 1 - s⁻¹ • B
  have g : Good Q := by
    refine ⟨MMaps.one.sub hd.maps, ?_, fun {x} hx => ?_⟩
    · unfold Q
      rw [MatOp.dag_sub, MatOp.dag_one, MatOp.dag_rsmul, hadj]
    · unfold Q
      rw [e, MatOp.sub_ap, MatOp.one_ap, pair_sub_right, Complex.sub_re,
        sub_nonneg, hx.pair_self, Complex.ofReal_re, sq]
      simpa only [one_mul] using
        (Complex.re_le_norm _).trans (hx.self.pair_le_one (hd.ap hx.self))
  have h x (hx : Ball 1 x 1) : e Q x x ≤ 1 := by
    unfold Q
    rw [e, MatOp.sub_ap, MatOp.one_ap, pair_sub_right, Complex.sub_re,
      MatOp.smul_ap, pair_rsmul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    apply (sub_le_self _ (mul_nonneg (inv_nonneg.mpr hs.le) (hpos _ hx.fits))).trans
    simpa only [one_mul] using (Complex.re_le_norm _).trans (hx.pair_le_one hx)
  refine .of_unit_ball fun x hx => .of_dual_re fun y _ hy => ?_
  rw [inv_one] at hy
  change e Q y x ≤ 1
  linarith only [g.twice hy.fits hx.fits, h x hx, h y hy]

private theorem SylvPairProof.good_square {C : MatOp I J} (h : MMaps 1 1 C) : Good (C† ⊚ C) := by
  have hd : MMaps 1 1 (C†) := by simpa only [inv_one] using h.dag
  refine ⟨hd.mul h, by rw [MatOp.dag_mul, MatOp.dag_dag], fun {x} hx => ?_⟩
  have hy := h.ap hx
  rw [e, hd.mul_ap h hx, ← h.law hx (by rwa [inv_one]), hy.pair_self, Complex.ofReal_re]
  exact sq_nonneg _

/-- Factorized corollary. -/
public theorem MBd.sylvPair_square {K L : Type} {C : MatOp J K} {D : MatOp I L}
    (hd : MBd 1 1 (sylvPair A B (sylvPair A B X)) c)
    (hX : MMaps 1 1 X) (hC : MMaps 1 1 C) (hD : MMaps 1 1 D)
    (hA : A = 1 + C† ⊚ C) (hB : B = D† ⊚ D) :
    MBd 1 1 (A ⊚ X) c := by
  subst A B
  have g := good_square hC
  have g' := good_square hD
  obtain ⟨s, hs, hcon⟩ := g'.m.exists_contract g'.herm fun _ => g'.pos
  refine hd.of_sylvPair hX (MMaps.one.add g.m) g'.m ?_ (fun u hu => ?_) hs hcon
  · rw [MatOp.dag_add, MatOp.dag_one, g.herm]
  · rw [MatOp.add_ap, MatOp.one_ap, pair_add_right, Complex.add_re]
    exact le_add_of_nonneg_right (g.pos hu)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
