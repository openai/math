module

public import OAI.NumberTheory.BSD.C05.Energy.EI
import OAI.NumberTheory.BSD.C05.Energy.Promotion
import OAI.NumberTheory.RankCircuits.Cash

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.Paints
open HeckeWeil.AR

namespace Paint

variable (P : Paint)

def blend (i : P.I) (x y : P.axis i → ℝ) :=
  P.probe i x + P.probe i y + (2 * P.k i) • P.mix i x y

lemma blend_nonneg (i) (x y) : 0 ≤ P.blend i x y := by
  let B := P.probe i x + P.probe i y
  have e : P.blend i x y = (1 - P.k i) • B + P.k i • P.probe i (x+y) := by
    rw [probe_add, smul_add (P.k i), ← add_assoc, ← add_smul, sub_add_cancel, one_smul,
      smul_smul, mul_comm]
    rfl
  exact e ▸ add_nonneg
    (P.smul_nonneg (sub_nonneg.mpr (P.k_le i))
      (add_nonneg (P.probe_nonneg _ _) (P.probe_nonneg _ _)))
    (P.smul_nonneg (P.k_pos i).le (P.probe_nonneg _ _))

abbrev Peg := Σ i, P.axis i

open Classical in
def pin (i : P.I) (j : P.axis i) : P.axis i → ℝ := Pi.single j 1

lemma pin_eq (i : P.I) (j : P.axis i) [DecidableEq (P.axis i)] :
    P.pin i j = Pi.single j 1 := by
  ext k
  by_cases h : k = j <;> simp [pin, h]

lemma mix_pin_dot (i) (j l) (X) :
    P.mix i (P.pin i j) (P.pin i l) ⬝ₘ X = (X i).mat j l := by
  simp [mix_dot, pin]

lemma mix_pin_sum (X : P.Swatch) :
    (∑ i, ∑ j, ∑ l, (X i).mat j l • P.mix i (P.pin i l) (P.pin i j)) = X := by
  apply P.eq_of_dot_right
  intro Y
  simp only [dot_sum_left, dot_smul_left, mix_pin_dot]
  simp only [dot, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]

def peg (x : P.Peg) := P.probe x.1 (P.pin x.1 x.2)

lemma peg_nonneg (x) : 0 ≤ P.peg x := P.probe_nonneg _ _

lemma peg_dot (x) (X) : P.peg x ⬝ₘ X = (X x.1).mat x.2 x.2 := by
  rw [peg, ← mix_self, mix_pin_dot]

lemma sum_peg : ∑ x, P.peg x = 1 := by
  apply P.eq_of_dot_right
  intro X
  simp only [dot_sum_left, peg_dot, Fintype.sum_sigma]
  classical
  simp [dot, Matrix.trace, Herm.mat_one]

private abbrev Row := Σ i, P.axis i × P.axis i

private def datum (z : P.Row × Bool) :=
  P.blend z.1.1 (P.pin _ z.1.2.1) (if z.2 then P.pin _ z.1.2.2 else -P.pin _ z.1.2.2)

private lemma datum_nonneg (z) : 0 ≤ P.datum z := P.blend_nonneg _ _ _

private lemma sum_datum (z : P.Row) : ∑ b, P.datum (z,b) =
    (2 : ℝ) • (P.peg ⟨z.1,z.2.1⟩ + P.peg ⟨z.1,z.2.2⟩) := by
  rw [Fintype.sum_bool]
  simp only [datum, blend, peg, ite_true, Bool.false_eq_true, ite_false, probe_neg,
    mix_neg_right, smul_neg, two_smul]
  abel

private lemma span_datum : Submodule.span ℝ (Set.range P.datum) = ⊤ := by
  let S := Submodule.span ℝ (Set.range P.datum)
  rw [eq_top_iff]
  intro X _
  rw [← P.mix_pin_sum X]
  refine S.sum_mem fun i _ => S.sum_mem fun j _ => S.sum_mem fun l _ => S.smul_mem _ ?_
  have h (b) : P.datum (⟨i,l,j⟩, b) ∈ S := Submodule.subset_span ⟨_,rfl⟩
  have g := S.sub_mem (h true) (h false)
  simp only [datum, blend, ite_true, Bool.false_eq_true, ite_false, probe_neg, mix_neg_right,
    smul_neg, add_sub_add_left_eq_sub, sub_neg_eq_add, ← add_smul] at g
  have hp := P.k_pos i
  exact (S.smul_mem_iff (by positivity)).mp g

end Paint

lemma Biform.exists_eval_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] {p : ι → E}
    (hp : Submodule.span ℝ (Set.range p) = ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ e : Biform E, ∀ b : ℝ, 0 ≤ b →
      (∀ i j, |e (p i) (p j)| ≤ b) → ‖e‖ ≤ C * b := by
  let f : Biform E →ₗ[ℝ] (ι × ι → ℝ) :=
    LinearMap.pi fun z => (Biform.atPair (p z.1) (p z.2)).toLinearMap
  have hs : Dense (Submodule.span ℝ (Set.range p) : Set E) := by simp [hp]
  have hf : Function.Injective f := by
    intro e g h
    change e.clm = g.clm
    apply ContinuousLinearMap.ext_on hs
    rintro _ ⟨i,rfl⟩
    apply ContinuousLinearMap.ext_on hs
    rintro _ ⟨j,rfl⟩
    exact congrFun h (i,j)
  obtain ⟨C,-,hc⟩ := f.injective_iff_antilipschitz.mp hf
  refine ⟨C,C.coe_nonneg,fun e b hb h => ?_⟩
  have k := hc.le_mul_dist e 0
  rw [map_zero, dist_zero_right, dist_zero_right] at k
  exact k.trans (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hb).mpr fun _ => h _ _)
    C.coe_nonneg)

namespace MatrixDegree

universe u
variable {P : Paint} {L : Type u} [RankLat L]
variable {D : MatrixDegree P L} {e : P.Euler} {q r : Request P L}
variable {X Y : P.Swatch}

private lemma OK.product_le (h : D.OK q) (k : D.OK r) :
    size (D.opt q) * size (D.opt r) ≤ D.energy q + D.energy r := by
  cash only [h.size_sq, k.size_sq, sq_nonneg (size (D.opt q) - size (D.opt r))]

private lemma Basic.estimate (h : D.Basic e) (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    e X Y ≤ D.energy (bare X) + D.energy (bare Y) :=
  (h.euler_le hx hy).trans ((h.finite.ok (bare_nonneg hx)).product_le
    (h.finite.ok (bare_nonneg hy)))

namespace EI
variable (h : D.EI e)
include h

lemma blend_bound (i : P.I) (x y) :
    D.energy (bare (P.blend i x y)) ≤
      8 * (D.energy (bare (P.probe i x)) + D.energy (bare (P.probe i y))) -
        4 * e (P.probe i x) (P.probe i y) := by
  have hx := h.finite.ok (bare_nonneg (P.probe_nonneg i x))
  have hy := h.finite.ok (bare_nonneg (P.probe_nonneg i y))
  have hz := h.finite.ok (bare_nonneg (P.blend_nonneg i x y))
  have ht : (0 : ℝ) ≤ (1/4) := by norm_num
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < (1/4)^2 by norm_num)
  rw [← hz.energy_smul ht]
  apply D.energy_le (hz.smul ht).nonneg
  intro F hF
  rw [obj, eval_smul, eval_bare, Paint.blend, Paint.dot_add_left, Paint.dot_add_left,
    Paint.dot_smul_left]
  have j := (Request.joint_bare (P.probe_nonneg i x) (P.probe_nonneg i y) (P.mix i x y)).add
    (Request.joint_atom hF zero_le_one zero_le_one (c := -1) (by norm_num))
  have p := (h.pay_mix_le_simple (i := i) (x := x) (y := y) j
    (by simp) (by simp) (by simp)).trans
    (((hx.add_atom F zero_le_one).product_le (hy.add_atom F zero_le_one)).trans
      (add_le_add (hx.energy_add_atom F) (hy.energy_add_atom F)))
  simp only [pay_add_left, pay_add_right] at p
  simp only [ pay_bare_bare, pay_atom_left, pay_atom_right,
    tax_add, tax_bare, tax_atom, eval_atom, eval_bare, pair_self, one_mul] at p
  cash only [p, mul_nonneg (sub_nonneg.mpr (P.k_le i)) (sq_nonneg (size F))]

variable {b : ℝ}
  (hb : 0 ≤ b)
  (he : ∀ u, D.energy (bare (P.peg u)) ≤ b)
  (hl : ∀ u v, -b ≤ e (P.peg u) (P.peg v))

include he hl

private lemma datum_energy (z) : D.energy (bare (P.datum z)) ≤ 20 * b := by
  rcases z with ⟨⟨i,j,l⟩,d⟩
  apply (h.blend_bound ..).trans
  have eq : P.probe i (if d then P.pin i l else -P.pin i l) = P.probe i (P.pin i l) := by
    split <;> simp [Paint.probe_neg]
  rw [eq]
  unfold Paint.peg at he hl
  cash only [he ⟨i,j⟩, he ⟨i,l⟩, hl ⟨i,j⟩ ⟨i,l⟩]

private lemma datum_upper (z w) : e (P.datum z) (P.datum w) ≤ 40 * b := by
  apply (h.toBasic.estimate (P.datum_nonneg z) (P.datum_nonneg w)).trans
  cash only [h.datum_energy he hl z, h.datum_energy he hl w]

omit h he in
private lemma datum_sum (z w : P.Row) :
    -16 * b ≤ ∑ t : Bool × Bool, e (P.datum (z,t.1)) (P.datum (w,t.2)) := by
  simp only [Fintype.sum_prod_type, ← Biform.sum_right, ← Biform.sum_left]
  simp only [P.sum_datum, Biform.smul_left, Biform.smul_right]
  simp only [Biform.add_left, Biform.add_right]
  rw [show -16 * b = 2 * (2 * ((-b + -b) + (-b + -b))) by ring]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (hl _ _) (hl _ _)) (add_le_add (hl _ _) (hl _ _)))
    (show (0:ℝ) ≤ 2 by norm_num)) (by norm_num)

include hb

private lemma datum_abs (z w) : |e (P.datum z) (P.datum w)| ≤ 136 * b := by
  rw [abs_le]
  refine ⟨?_,(h.datum_upper he hl z w).trans (mul_le_mul_of_nonneg_right (by norm_num) hb)⟩
  rcases z with ⟨z,s⟩
  rcases w with ⟨w,t⟩
  have k := Finset.single_le_sum (f := fun u : Bool × Bool =>
    40 * b - e (P.datum (z,u.1)) (P.datum (w,u.2)))
    (fun _ _ => sub_nonneg.mpr (h.datum_upper he hl _ _)) (Finset.mem_univ (s,t))
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_bool] at k
  cash only [k, datum_sum hl z w]

omit hl in
private lemma energy_sum :
    D.energy (bare 1) ≤ (Fintype.card P.Peg : ℝ)^2 * b := by
  have g (s : Finset P.Peg) :
      size (D.opt (bare (∑ u ∈ s, P.peg u))) ≤ (s.card : ℝ) * Real.sqrt (2*b) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert u s hu ih =>
      have ok := h.finite.ok (bare_nonneg (P.peg_nonneg u))
      rw [Finset.sum_insert hu, bare_add, Finset.card_insert_of_notMem hu, Nat.cast_add,
        Nat.cast_one, add_mul, one_mul, add_comm (_ * _)]
      refine (ok.triangle (h.finite.ok (bare_nonneg
        (Finset.sum_nonneg fun v _ => P.peg_nonneg v)))).trans (add_le_add ?_ ih)
      apply Real.le_sqrt_of_sq_le
      rw [ok.size_sq]
      exact mul_le_mul_of_nonneg_left (he u) (by norm_num)
  have k := pow_le_pow_left₀ (size_nonneg _) (g Finset.univ) 2
  rw [P.sum_peg, (h.finite.ok (bare_nonneg P.pd_one.nonneg)).size_sq, mul_pow,
    Real.sq_sqrt (by positivity), Finset.card_univ] at k
  cash only [k]

omit he hl hb h

end EI

private lemma Basic.bound_by_identity (h : D.Basic e) (hx : 0 ≤ X) :
    D.energy (bare X) ≤ ‖X‖^2 *
      (D.energy (bare 1) + ‖e‖ * (‖(1 : P.Swatch)‖ + 1)) := by
  have d := h.dec_bare hx (sub_nonneg.mpr (P.le_norm_smul_one X))
  rw [add_sub_cancel, bare_smul,
    (h.finite.ok (bare_nonneg P.pd_one.nonneg)).energy_smul (norm_nonneg _),
    Biform.sub_right, Biform.smul_right] at d
  cash only [d, mul_le_mul_of_nonneg_left (abs_le.mp (e.abs_le X 1)).1 (norm_nonneg X),
             (abs_le.mp (e.abs_le X X)).2]

/-- Coercivity bound: the constant is uniform over degrees and lattices. -/
lemma coercivity (P : Paint) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {L : Type u} [RankLat L] {D : MatrixDegree P L} {e}, D.EI e →
      ∀ {b : ℝ}, 0 ≤ b →
        (∀ x, (D.view (P.peg x)).energy ≤ b) →
        (∀ x y, -b ≤ e (P.peg x) (P.peg y)) →
        ‖e‖ ≤ C * b ∧ ∀ X, 0 ≤ X → (D.view X).energy ≤ ‖X‖^2 * (C * b) := by
  obtain ⟨K,hK,h⟩ := Biform.exists_eval_bound P.span_datum
  let C := (Fintype.card P.Peg : ℝ)^2 + (K * 136) * (‖(1 : P.Swatch)‖ + 1)
  refine ⟨C,by unfold C; positivity,?_⟩
  intro L _ D e hD b hb he hl
  simp_rw [← energy_bare] at he ⊢
  have a := h e _ (by positivity) (hD.datum_abs hb he hl)
  rw [← mul_assoc] at a
  refine ⟨a.trans (mul_le_mul_of_nonneg_right ?_ hb),fun X hx => ?_⟩
  · exact (le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_left (norm_nonneg _))).trans (le_add_of_nonneg_left (sq_nonneg _))
  · refine (hD.bound_by_identity hx).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    unfold C
    rw [add_mul, mul_right_comm (K * 136)]
    exact add_le_add (hD.energy_sum hb he)
      (mul_le_mul_of_nonneg_right a (by positivity))

open Filter Topology

section Families

variable {ι : Type*} {l : Filter ι} {M : ι → Type u} [∀ i, RankLat (M i)]
variable {D : ∀ i, MatrixDegree P (M i)} {e : ι → P.Euler}

/-- Energies tending to zero and Euler bounded from below asymptotically
on coordinate probes imply Euler tends to zero and energies tend uniformly
to zero on bounded tests. -/
lemma tendsto_zero_of_peg
    (h : ∀ i, (D i).EI (e i))
    (he : ∀ x, Tendsto (fun i => ((D i).view (P.peg x)).energy) l (𝓝 0))
    (hl : ∀ x y, ∀ b : ℝ, 0 < b → ∀ᶠ i in l, -b ≤ e i (P.peg x) (P.peg y)) :
    Tendsto e l (𝓝 0) ∧
      ∀ {T : ι → P.Swatch}, (∀ i, 0 ≤ T i) →
        l.IsBoundedUnder (· ≤ ·) (fun i => ‖T i‖) →
        Tendsto (fun i => ((D i).view (T i)).energy) l (𝓝 0) := by
  obtain ⟨C,hC,g⟩ := coercivity.{u} P
  have ev (b : ℝ) (hb : 0 < b) :
      ∀ᶠ i in l, ‖e i‖ ≤ C*b ∧
        ∀ X, 0 ≤ X → ((D i).view X).energy ≤ ‖X‖^2 * (C*b) := by
    filter_upwards [
      eventually_all.mpr fun x => (he x).eventually (ge_mem_nhds hb),
      eventually_all.mpr fun x => eventually_all.mpr fun y => hl x y b hb]
    exact fun i => g (h i) hb.le
  have small (k : ℝ) (hk : 0 ≤ k) (ε : ℝ) (hε : 0 < ε) :
      ∃ b : ℝ, 0 < b ∧ k*b < ε := by
    have p : 0 < k+1 := by positivity
    refine ⟨ε/(k+1),by positivity,?_⟩
    rw [← mul_div_assoc, div_lt_iff₀ p]
    cash only [hε]
  constructor
  · rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨b,hb,hb'⟩ := small C hC ε hε
    filter_upwards [ev b hb] with i hi
    rw [dist_zero_right]
    exact hi.1.trans_lt hb'
  · rintro T ht ⟨B,hB⟩
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨b,hb,hb'⟩ := small (B^2*C) (by positivity) ε hε
    rw [mul_assoc] at hb'
    filter_upwards [ev b hb, hB] with i hi hi'
    rw [dist_zero_right, Real.norm_of_nonneg ((h i).finite (ht i)).energy_nonneg]
    exact lt_of_le_of_lt ((hi.2 _ (ht i)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hi' 2) (by positivity))) hb'

private lemma uniform_bdd {J : Type*} [_root_.Finite J] {f : J → ι → ℝ}
    (h : ∀ j, l.IsBoundedUnder (· ≤ ·) (f j)) :
    ∃ C, ∀ᶠ i in l, ∀ j, f j i ≤ C := by
  choose c hc using h
  obtain ⟨C,hC⟩ := (Set.finite_range c).bddAbove
  exact ⟨C, eventually_all.mpr fun j => (hc j).mono fun _ hi => le_trans hi (hC ⟨j,rfl⟩)⟩

lemma bounded_of_peg
    (h : ∀ i, (D i).EI (e i))
    (he : ∀ x, l.IsBoundedUnder (· ≤ ·) (fun i => ((D i).view (P.peg x)).energy))
    (hl : ∀ x y, l.IsBoundedUnder (· ≥ ·) (fun i => e i (P.peg x) (P.peg y))) :
    l.IsBoundedUnder (· ≤ ·) (fun i => ‖e i‖) ∧
      ∀ X, 0 ≤ X → l.IsBoundedUnder (· ≤ ·) (fun i => ((D i).view X).energy) := by
  obtain ⟨C,-,g⟩ := coercivity.{u} P
  obtain ⟨b,hb⟩ := uniform_bdd he
  obtain ⟨c,hc⟩ := uniform_bdd
    (f := fun t : P.Peg × P.Peg => fun i => -e i (P.peg t.1) (P.peg t.2))
    (l := l) (by
      intro t
      obtain ⟨c,hc⟩ := hl t.1 t.2
      exact ⟨-c, hc.mono fun _ hi => neg_le_neg hi⟩)
  let m := max 0 (max b c)
  have k : ∀ᶠ i in l, ‖e i‖ ≤ C*m ∧
      ∀ X, 0 ≤ X → ((D i).view X).energy ≤ ‖X‖^2 * (C*m) := by
    filter_upwards [hb,hc] with i hi hj
    exact g (h i) (le_max_left ..)
      (fun x => (hi x).trans (le_max_of_le_right (le_max_left ..)))
      (fun x y => neg_le.mp ((hj (x,y)).trans (le_max_of_le_right (le_max_right ..))))
  exact ⟨⟨_,k.mono fun _ hi => hi.1⟩, fun X hX => ⟨_,k.mono fun _ hi => hi.2 X hX⟩⟩

end Families

end MatrixDegree
end OAI.NumberTheory.BSD.Paints
