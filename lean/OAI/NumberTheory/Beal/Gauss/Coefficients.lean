module

public import OAI.NumberTheory.Beal.Gauss.Core
public import OAI.NumberTheory.Beal.Gauss.Integral
import OAI.NumberTheory.Beal.Gauss.Power
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sum
import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Support

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open Cone OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor Filter Topology

variable {A B ν X : Type} [Field A] [Field B] [Finite ν] [Finite X]

/-- Polynomial tensor price. -/
def poly (a : Arena A B) (p : PriceAt B) (L : Layout Plane X)
    (P : X → MvPolynomial ν A) (w : ν → ℝ) :=
  p.price.real L (a.eval w ∘ P)

variable {P : X → MvPolynomial ν A} {L : Layout Plane X}

/-- Witness: lower coefficient-price estimate at every good price. -/
structure PowerCoeff (L : Layout Plane X) (P : X → MvPolynomial ν A)
    (ε : ℝ) (n : ℕ) (d : ν →₀ ℕ) : Prop where
  pos : 0 < n
  ne : coeff (tpow P n) d ≠ 0
  le {B : Type} [Field B] {a : Arena A B} {p : PriceAt B} (hg : Good a p) (w) :
    p.price.real (L.pow n) (a.emb ∘ coeff (tpow P n) d) - wt d w ≤
      n * poly a p L P w + n * ε

omit [Finite ν] [Finite X] in
theorem int_coeff_pow (hi : ∀ x, P x ∈ intPoly ν A) (n : ℕ) (d : ν →₀ ℕ)
    (x : Fin n → X) : IsIntegral ℤ (coeff (tpow P n) d x) :=
  intPoly_coeff ((intPoly ν A).prod_mem fun _ _ => hi _) _

omit [Finite ν] [Finite X] in
private theorem eval_pow (f : MvPolynomial ν A →+* B) (n : ℕ) :
    f ∘ tpow P n = tpow (f ∘ P) n := by
  funext x; simp [tpow, tpi]

private theorem small_overhead (P : X → MvPolynomial ν A) {c ε : ℝ}
    (hc : 0 ≤ c) (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∃ D : Finset (ν →₀ ℕ),
      (∀ x, (tpow P n x).support ⊆ D) ∧ c * Real.log D.card ≤ n * ε := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite ν
  let m := Finset.univ.sup fun x => (P x).totalDegree
  let k : ℝ := Fintype.card ν
  have hl := (tendsto_log_linear m (by positivity)).const_mul (c*k)
  rw [mul_zero] at hl
  obtain ⟨n,hn,hl⟩ := ((eventually_gt_atTop (0:ℕ)).and (hl.eventually_le_const hε)).exists
  let D := Finset.univ.biUnion fun x => (tpow P n x).support
  refine ⟨n,hn,D,fun x d hd => Finset.mem_biUnion.mpr ⟨x,Finset.mem_univ _,hd⟩, ?_⟩
  rcases D.eq_empty_or_nonempty with hd | hd
  · rw [hd, Finset.card_empty, Nat.cast_zero, Real.log_zero, mul_zero]; positivity
  have hcard : D.card ≤ (n*m+1)^Fintype.card ν := by
    apply Finsupp.card_le_of_degree_le
    intro d hd
    obtain ⟨x,_,hx⟩ := Finset.mem_biUnion.mp hd
    calc
      _ ≤ (tpow P n x).totalDegree := MvPolynomial.degree_le_totalDegree hx
      _ ≤ ∑ j, (P (x j)).totalDegree := MvPolynomial.totalDegree_finsetProd _ _
      _ ≤ ∑ _j : Fin n, m := Finset.sum_le_sum fun j _ =>
        Finset.le_sup (f := fun y => (P y).totalDegree) (Finset.mem_univ (x j))
      _ = _ := by simp
  rw [← mul_div_assoc, mul_assoc, div_le_iff₀' (by positivity)] at hl
  apply le_trans _ hl
  apply mul_le_mul_of_nonneg_left _ hc
  unfold k
  rw [← Real.log_pow]
  exact Real.log_le_log (by exact_mod_cast hd.card_pos) (by exact_mod_cast hcard)

omit [Finite ν] in
private theorem expand_price (p : PriceAt B) (e : A →+* B) (z : ν → B)
    (w : ν → ℝ) (hz : ∀ j, p.av (z j) = Real.exp (-w j))
    (hn : MvPolynomial.eval₂Hom e z ∘ P ≠ 0)
    {s : Finset Plane} (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {D : Finset (ν →₀ ℕ)} (hD : ∀ x, (P x).support ⊆ D) :
    ∃ d, coeff P d ≠ 0 ∧
      p.price.real L (MvPolynomial.eval₂Hom e z ∘ P) ≤
      p.price.real L (e ∘ coeff P d) - wt d w + Flat.width s * Real.log D.card := by
  have dec : MvPolynomial.eval₂Hom e z ∘ P =
      ∑ d : D, mon d.val z • (e ∘ coeff P d.val) := by
    funext x
    rw [Finset.sum_apply]
    exact expand (hD x) _ _
  rw [dec] at hn
  obtain ⟨d,hne,h⟩ := p.price.exists_term_real hs hL hn
  have hd : e ∘ coeff P d.val ≠ 0 := fun h => hne (by rw [h, smul_zero])
  have hz' : mon d.val z ≠ 0 := fun h => hne (by rw [h, zero_smul])
  rw [← dec, real_smul _ _ hz' hd, Fintype.card_coe,
    mon_radius (f := p.av) (w := -w) hz, Real.log_exp, map_neg] at h
  refine ⟨_, fun hh => hd (by rw [hh]; funext; exact map_zero _), ?_⟩
  rwa [sub_eq_neg_add]

theorem extract_eval (p : PriceAt B) (e : A →+* B) (z : ν → B)
    (w : ν → ℝ) (hz : ∀ j, p.av (z j) = Real.exp (-w j))
    (L : Layout Plane X)
    (hne : MvPolynomial.eval₂Hom e z ∘ P ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ n d, PowerCoeff L P ε n d ∧
      n * p.price.real L (MvPolynomial.eval₂Hom e z ∘ P) ≤
      p.price.real (L.pow n) (e ∘ coeff (tpow P n) d) - wt d w + n * ε := by
  classical
  let s := insert 0 L.finite_supp.toFinset
  have hs : s.Nonempty := Finset.insert_nonempty ..
  have hL : L.supp ⊆ s := by simp [s]
  obtain ⟨n,hn,D,hD,hsmall⟩ := small_overhead P (p.price.width_nonneg _ hs) hε
  have hL' := (L.supp_pow n).trans hL
  obtain ⟨d,hd,h⟩ := expand_price p e z w hz (by rw [eval_pow]; exact tpow_ne_zero hne n)
    hs hL' hD
  rw [eval_pow, real_tpow _ _ hne] at h
  refine ⟨n,d,⟨hn,hd,?_⟩, h.trans (by gcongr)⟩
  have hP : P ≠ 0 := fun h => hne (by rw [h]; funext; exact map_zero _)
  intro B' _ a q hg w'
  have h' := hg.lower w' hs hL' hD hd
  rw [eval_pow, real_tpow _ _ (eval_ne (hg.inj w') hP)] at h'
  exact h'.trans (add_le_add le_rfl hsmall)

variable {a b : Arena A B} {p q : PriceAt B}

theorem Good.extract (hg : Good a p) (L : Layout Plane X)
    (hP : P ≠ 0) (w : ν → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n d, PowerCoeff L P ε n d ∧
      n * poly a p L P w ≤
      p.price.real (L.pow n) (a.emb ∘ coeff (tpow P n) d) - wt d w + n * ε :=
  extract_eval p a.emb (a.x w) w (hg.generic.av_x w) L (eval_ne (hg.inj w) hP) hε

theorem Dominates.eval (h : Dominates a p b q) (hg : Good a p) (L : Layout Plane X)
    (hi : ∀ x, P x ∈ intPoly ν A)
    (z : ν → B) (w : ν → ℝ) (hz : ∀ j, q.av (z j) = Real.exp (-w j))
    (hne : MvPolynomial.eval₂Hom b.emb z ∘ P ≠ 0) :
    q.price.real L (MvPolynomial.eval₂Hom b.emb z ∘ P) ≤ poly a p L P w := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨n,d,e,h₁⟩ := extract_eval _ _ _ _ hz L hne (half_pos hε)
  have h₂ := h (L.pow n) (int_coeff_pow hi n d)
  have h₃ := e.le hg w
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr e.pos)
  linarith only [h₁, h₂, h₃]

theorem Dominates.poly_le (h : Dominates a p b q) (hp : Good a p) (hq : Good b q)
    (L : Layout Plane X) (hP : P ≠ 0) (hi : ∀ x, P x ∈ intPoly ν A) (w : ν → ℝ) :
    poly b q L P w ≤ poly a p L P w :=
  h.eval hp L hi _ _ (hq.generic.av_x w) (eval_ne (hq.inj w) hP)

theorem Good.scale (h : Good a p) {g : ℝ} (hg : 0 < g) :
    Good (a.scale g) (p.scale hg) where
  inj w := h.inj _
  generic := h.generic.scale hg
  lower := by
    classical
    intro ν X _ _ w L s hs hL P D hD d hd
    have hm : (L.map (g • ·)).supp ⊆ (s.image (g • ·) : Set Plane) := by
      rw [Layout.supp_map, Finset.coe_image]
      exact Set.image_mono hL
    have h' := h.lower (g • w) (hs.image _) hm hD hd
    rw [map_smul, smul_eq_mul, width_scale _ hg.le] at h'
    rw [PriceAt.scale_real, PriceAt.scale_real, Arena.scale_eval, Arena.scale_emb]
    apply le_of_mul_le_mul_left _ hg
    rwa [mul_sub, mul_inv_cancel_left₀ hg.ne', mul_add, mul_inv_cancel_left₀ hg.ne',
      ← mul_assoc]

end OAI.NumberTheory.Beal.Gauss
