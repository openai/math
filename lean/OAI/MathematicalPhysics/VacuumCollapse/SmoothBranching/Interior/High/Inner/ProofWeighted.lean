module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.High.Inner.ProofSymbol

/-!
# Weighted energy estimate

We derive the weighted energy estimate on a `Sheet` — one real
principal symbol acting on finitely many components, coupled through
first-order terms. The estimate propagates control from the early
strip to the final target at high frequencies.

The symbol calculus with large weight is reduced to the ordinary
(1, δ) calculus by finite expansion. Assuming some maximum bound on
the weighted energy, we obtain *improved*, strictly smaller estimates
for lower-order remainders. In doing the positive commutator
calculation we must also track the weight's drift; the
construction of `Escape` ensures pointwise positivity survives
exactly with that drift (see `score_le`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.High.Inner

set_option autoImplicit false

@[expose] public section
noncomputable section

set_option genSizeOf false
set_option genInjectivity false

open Filter Set
open scoped ContDiff Topology ComplexConjugate Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

open scoped VacuumCollapse.Extensions.Matrix RealArith Ultra.Grow

open Ultra Micro
sb_fix_matrix

/-! ## Basic bounds on Fourier arrays -/

abbrev Vec := Arr (Λ 4)
abbrev EndV := Op (Λ 4) (Λ 4)
abbrev Q : Sym →ₗ[ℂ] EndV := weylC

section
variable [Lab] [Scene]

abbrev Sob (s : ℝ) : Wt (Λ 4) := Micro.sob s
abbrev Big (s : ℝ) (x : Hy Vec) (r : Hy ℝ) := OBall b (Sob s) x r
abbrev Tiny (s : ℝ) (x : Hy Vec) (r : Hy ℝ) := RBall b.Little (Sob s) x r

variable {s t ℓ d : ℝ} {a c : Hy Sym} {x y z : Hy Vec} {r u : Hy ℝ}

theorem Big.order (hx : Big s x r) (h : t ≤ s) : Big t x r := hx.sob_mono (.of_forall h)
theorem Tiny.order (hx : Tiny s x r) (h : t ≤ s) : Tiny t x r := hx.sob_mono (.of_forall h)

theorem Big.tiny (hx : Big s x r) (h : r ≺₀[b] u) : Tiny s x u := hx.trans_rel h

theorem Tiny.sub_trans (hx : Tiny s (x-y) r) (hy : Tiny s (y-z) r) : Tiny s (x-z) r := by
  simpa only [sub_add_sub_cancel] using! hx.add hy

theorem Tiny.sub_symm (hx : Tiny s (x-y) r) : Tiny s (y-x) r := by simpa using! hx.neg

theorem Tiny.cmul (hx : Tiny s x r) (u : ℂ) : Tiny s (u • x) r :=
  (hx.smul (a:=u) (.const _)).trans (by ugrow [])

theorem tiny_ord {D : Hy EndV} (hD : OrdC b s D) (hx : Tiny ℓ x r) (h : t + s ≤ ℓ) :
    Tiny t (D x) r := by simpa only [one_mul] using! (hD.bd_le h).ap_right hx

structure Soft (x : Hy Vec) (r : Hy ℝ) : Prop where
  big : Big 0 x r
  low : ∀ {s : ℝ}, s < 0 → Tiny s x r

theorem Tiny.soft (hx : Tiny s x r) (hh : Big 0 x r) : Soft x r :=
  ⟨hh, fun h => RBall.little_lower (n:=4) (s:=0) (t:=s) id hx hh h⟩

/-! ## Weyl operators -/

def terms (a c : Sym) (x : Vec) (n : ℕ) : Vec :=
  ∑ j ∈ Finset.range n, Q (mix j a c) x

omit [Lab] [Scene] in
theorem terms_one (a c : Sym) (x : Vec) : terms a c x 1 = Q (a*c) x := by
  simp only [terms, Finset.sum_range_one, mix, mixTermC_zero]

omit [Lab] [Scene] in
theorem terms_two (a c : Sym) (x : Vec) :
    terms a c x 2 = Q (a*c) x + Q (mix 1 a c) x := by
  rw [←terms_one, terms, Finset.sum_range_succ]; rfl

def coarse (a : Hy Sym) : Prop := ∃ s, G s a

theorem G.any (ha : G s a) : coarse a := ⟨_, ha⟩

variable [QTAPI]

theorem G.ord (ha : G s a) : OrdC b s (Q a) := ha.qtC_order qt_good _

theorem G.big (ha : G s a) (hx : Big ℓ x r) (h : t+s ≤ ℓ) : Big t (Q a x) r :=
  (ha.ord.bd_le h).ap₁ hx

theorem G.tiny (ha : G s a) (hx : Tiny ℓ x r) (h : t+s ≤ ℓ) : Tiny t (Q a x) r :=
  tiny_ord ha.ord hx h

theorem G.quiet (ha : G s a) (hx : Soft x r) (h : t+s < 0) : Tiny t (Q a x) r :=
  ha.tiny (hx.low h) le_rfl

/--
The two symbols may be quite costly; if all expansion terms after
a given depth are negligible *individually*, then that's sufficient.
Just take the global unweighted expansion deep enough; we have at least
some Sobolev order where the input itself is already negligible.
-/
theorem coarse.expand (ha : coarse a) (hc : coarse c) (hx : Tiny ℓ x r)
    (n : ℕ) (h : ∀ j ≥ n, Tiny t (Q (mix j a c) x) r) :
    Tiny t (Q a (Q c x) - terms a c x n) r := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hc
  obtain ⟨k, hk, hd⟩ := qt_good.exists_deep (u+v) (ℓ-t) n
  have hd' : t + (u+v-k*(1-δ)) ≤ ℓ := by rarith [hd]

  refine Tiny.sub_trans (y := terms a c x k) ?_ ?_
  · simpa only [terms, map_sum, LinearMap.sub_apply, LinearMap.sum_apply] using!
      tiny_ord (hu.qtC_comp hv qt_good (1/2) (1/2) (1/2) k) hx hd'
  · simp only [terms, ← Finset.sum_Ico_eq_sub _ hk]
    exact .sum fun j hj => h j (Finset.mem_Ico.mp hj).1

theorem coarse.zero (ha : coarse a) (hc : coarse c) (hx : Tiny ℓ x r)
    (h : ∀ j, Tiny t (Q (mix j a c) x) r) :
    Tiny t (Q a (Q c x)) r := by
  simpa only [terms, Finset.sum_range_zero, sub_zero] using! ha.expand hc hx 0 (fun j _ => h j)

theorem coarse.one (ha : coarse a) (hc : coarse c) (hx : Tiny ℓ x r)
    (h : ∀ j ≥ 1, Tiny t (Q (mix j a c) x) r) :
    Tiny t (Q a (Q c x) - Q (a*c) x) r := by
  simpa only [terms_one] using! ha.expand hc hx 1 h

theorem coarse.big (ha : coarse a) (hc : coarse c) (hx : Tiny ℓ x r)
    (h : ∀ j, Big t (Q (mix j a c) x) r) : Big t (Q a (Q c x)) r := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hc
  obtain ⟨k, _, hd⟩ := qt_good.exists_deep (u+v) (ℓ-t) 0
  have hd' : t + (u+v-k*(1-δ)) ≤ ℓ := by rarith [hd]
  have hd : Tiny t (Q a (Q c x) - terms a c x k) r := by
    simpa only [terms, map_sum, LinearMap.sub_apply, LinearMap.sum_apply] using!
      tiny_ord (hu.qtC_comp hv qt_good (1/2) (1/2) (1/2) k) hx hd'
  have hn : Big t (terms a c x k) r := .sum fun j _ => h j
  simpa using! hd.bound.add hn

/-! ## Product and commutator on soft inputs -/

theorem G.product (ha : G s a) (hc : G d c) (hx : Soft x r) (h : t+(s+d) ≤ 0) :
    Tiny t (Q a (Q c x) - Q (a*c) x) r := by
  refine ha.any.one hc.any (hx.low (show (-1:ℝ)<0 by norm_num)) fun j hj => ?_
  have hgap : 0 < j * (1-δ) := mul_pos (by exact_mod_cast hj) gap_pos
  exact G.quiet (ha.mixC hc σW j) hx (by rarith [h, hgap])

theorem Strong.two (ha : Strong s a) (hc : Strong d c) (hx : Soft x r) (h : t+(s+d-1) ≤ 0) :
    Tiny t (Q a (Q c x) - terms a c x 2) r := by
  refine ha.g.any.expand hc.g.any (hx.low (show (-1:ℝ)<0 by norm_num)) 2 ?_
  rintro (_|j) hj
  · omega
  · have hg : 0 < j * gap := mul_pos (by exact_mod_cast (show 0 < j by omega)) gap_pos
    exact (ha.mix hc j).quiet hx (by rarith [h, hg])

theorem Strong.comm (ha : Strong s a) (hc : Strong d c) (hx : Soft x r) (h : t+(s+d-1) ≤ 0) :
    Tiny t ((Q a (Q c x) - Q c (Q a x)) - (-Complex.I) • Q (pbracketC a c) x) r := by
  refine ((ha.two hc hx h).sub (hc.two ha hx (by rarith [h]))).congr (.of_forall ?_)
  intro
  rw [sub_sub_sub_comm, terms_two, terms_two, mul_comm a c, add_sub_add_left_eq_sub]
  unfold Inner.mix σW
  rw [mixTermC_one_weyl, mixTermC_one_weyl, bracket_skew c, smul_neg, map_neg, LinearMap.neg_apply,
    sub_neg_eq_add, map_smul, LinearMap.smul_apply, ←add_smul, mul_inv, Complex.inv_I]
  rw [show (2:ℂ)⁻¹ * -Complex.I + 2⁻¹ * -Complex.I = -Complex.I from by ring]

/-! ## Inverting the large weight -/

variable [WeightTheory]

structure Capped (x : Hy Vec) (r : Hy ℝ) : Prop where
  tiny : Tiny m x r
  cap : Big 0 (Q W x) r

theorem Capped.soft (hx : Capped x r) : Soft (Q W x) r :=
  let ⟨u, hu⟩ := W_coarse
  Tiny.soft (hu.tiny (t:=m-u) hx.tiny (by rarith [])) hx.cap

/-- If the weighted input is capped, quantizing *any* strictly
lower-order weighted symbol gives negligible output. Induct on
order, factoring by W symbolically and moving W to act directly
on the input. -/
theorem Weighted.tiny (ha : Weighted s a) (hx : Capped x r) (h : t+s < 0) :
    Tiny t (Q a x) r := by
  obtain ⟨u, hu⟩ := paid_cost
  obtain ⟨n, -, hn⟩ := qt_good.exists_deep (t+s+u) m 0
  change t+s+u-n*gap ≤ m at hn
  induction n generalizing a s with
  | zero =>
    rw [Nat.cast_zero] at hn
    exact (hu ha).tiny hx.tiny (by rarith [hn])
  | succ n ih =>
    obtain ⟨c, hc, he⟩ := ha.factor
    rw [Nat.cast_add, Nat.cast_one] at hn
    have hd : Tiny t (Q c (Q W x) - Q (c*W) x) r := by
      refine hc.any.one W_coarse hx.tiny fun j hj => ?_
      have hg : gap ≤ j * gap := le_mul_of_one_le_left gap_pos.le (by exact_mod_cast hj)
      exact ih (hc.mixW j) (by rarith [h, hg, gap_pos]) (by rarith [hn, hg])
    refine ((hc.quiet hx.soft h).sub hd).congr (he.mono fun e => ?_)
    rw [sub_sub_cancel, e]

omit [QTAPI] [WeightTheory] in
private theorem pos_gap {j : ℕ} (hj : j ≥ 1) : 0 < j * gap := mul_pos (by exact_mod_cast hj) gap_pos

theorem G.weight_right (ha : G s a) (hx : Capped x r) (h : t+s ≤ 0) :
    Tiny t (Q a (Q W x) - Q (a*W) x) r :=
  ha.any.one W_coarse hx.tiny fun j hj =>
    (ha.mixW j).tiny hx (by rarith [h, pos_gap hj])

theorem Weighted.big (ha : Weighted s a) (hx : Capped x r) (h : t+s ≤ 0) :
    Big t (Q a x) r := by
  obtain ⟨c, hc, he⟩ := ha.factor
  exact ((hc.big hx.cap h).sub (hc.weight_right hx h).bound).congr
    (he.mono fun e => by rw [sub_sub_cancel, e])

theorem G.conjugate (ha : G s a) (hx : Capped x r) (h : t+s ≤ 0) :
    Tiny t (Q W (Q a x) - Q a (Q W x)) r := by
  refine Tiny.sub_trans ?_ (ha.weight_right hx h).sub_symm
  have e [UIdx] := mul_comm a W
  simp only [e]
  exact coarse.one W_coarse ha.any hx.tiny fun j hj =>
    (ha.mixW' j).tiny hx (by rarith [h, pos_gap hj])

/-- More precise version retaining the drift term; for strong symbols. -/
theorem Strong.conjugate (ha : Strong s a) (hx : Capped x r) (h : t+(s-1) ≤ 0) :
    Tiny t (Q W (Q a x) - (Q a (Q W x) + Complex.I • Q (drift a) (Q W x))) r := by
  have h₁ : Tiny t (Q W (Q a x) - terms W a x 2) r :=
    coarse.expand W_coarse ha.g.any hx.tiny 2 (by
      rintro (_|j) hj
      · omega
      exact (ha.mixW' j).tiny hx (by rarith [h, pos_gap (show j ≥ 1 by omega)]))
  have h₂ : Tiny t (Q a (Q W x) - terms a W x 2) r :=
    ha.g.any.expand W_coarse hx.tiny 2 (by
      rintro (_|j) hj
      · omega
      exact (ha.mixW j).tiny hx (by rarith [h, pos_gap (show j ≥ 1 by omega)]))

  refine ((h₁.sub h₂).sub ((ha.drift_g.weight_right hx h).cmul Complex.I)).congr (.of_forall ?_)
  intro
  rw [sub_sub_sub_comm (Q W (Q a x)), terms_two, terms_two, mul_comm a W, add_sub_add_left_eq_sub,
    ←LinearMap.sub_apply, ←map_sub, drift_formula, map_smul, LinearMap.smul_apply, smul_sub]
  abel

end

/-! ## Pairing tools -/

def Rapid (x : Hy Vec) : Prop := ∀ s : ℝ, Ev (Fits (Sob s) x)
def size (x : Vec) : ℝ := wnorm 1 x

theorem Rapid.fits {x : Hy Vec} (hx : Rapid x) : Ev (Fits 1 x) := by
  simpa only [Sob, sob_zero] using hx 0

theorem Q_const (c : ℂ) (x : Vec) : Q (fun _ => c) x = c • x := by
  rw [show Q (fun _ => c) = _ from qtC_freq (1/2) (fun _ => c)]
  rfl

theorem Q_one (x : Vec) : Q 1 x = x := (Q_const 1 x).trans (one_smul ..)

theorem Q_real (u : ℝ) (a : Sym) : Q (u • a) = u • Q a := LinearMap.map_smul_of_tower Q u a

theorem Q_real_apply (u : ℝ) (a : Sym) (x : Vec) : Q (u • a) x = u • Q a x := by rw [Q_real]; rfl

section
open scoped FilterAll
variable [Lab] [Scene] [QTAPI]
variable {s : ℝ} {a : Hy Sym} {x y : Hy Vec} {r : Hy ℝ}

theorem G.rapid (ha : G s a) (hx : Rapid x) : Rapid (Q a x) :=
  fun t => filter_all _ => (¡((ha.ord.bd t).maps)).ap ¡(hx (t+s))

theorem coarse.rapid (ha : coarse a) (hx : Rapid x) : Rapid (Q a x) :=
  let ⟨_, h⟩ := ha
  h.rapid hx

theorem G.pair_adj (ha : G s a) (hx : Rapid x) (hy : Rapid y) :
    Ev (pair x (Q a y) = pair (Q (star a) x) y) := by
  filter_upwards [ha.ord.pair_adj (show s ≤ s + 0 by simp), ha.ord.adj_qtC 0, hx 0, hy s]
    with i hp he hx hy
  have hd : pair y (Q (star a) x) = pair (Q a y) x := by
    rw [show Q (star a) x = _ from by
      simpa only [show (1:ℝ)-1/2 = 1/2 from by norm_num] using! (he x hx).symm]
    exact hp _ _ hy hx
  rw [←conj_pair, ←hd, conj_pair]

theorem G.pair_real {a : Hy RSym} (ha : G s (cx a)) (hx : Rapid x) (hy : Rapid y) :
    Ev (pair x (Q (cx a) y) = pair (Q (cx a) x) y) :=
  (ha.pair_adj hx hy).mono fun he => by
    rw [he, show star (cx a) = cx a from funext fun _ => Complex.conj_ofReal _]

/-- A positive expectation of definite size for an order-zero
symbol whose real part is nonpositive is impossible on a soft vector;
the output may be perturbed slightly. -/
theorem G.impossible (ha : G 0 a) (hn : Ev (∀ z, (a z).re ≤ 0))
    (hr : Ev (0 < r)) (hx : Soft x r) (he : Tiny 0 (Q a x - y) r)
    (hy : Ev (r^2 ≤ (pair x y).re)) : False := by
  obtain ⟨C, hC, h⟩ := ha.gardingC qt_good (r:= -gap) (by unfold gap; rarith []) (by
    intro z _
    ugrow [hn.mono (fun h => max_eq_left (h z))])
  have hf := hx.big.fits
  have hl := hx.low (show -gap/2 < 0 by rarith [gap_pos])
  obtain ⟨v, hv, _, hb⟩ := hl.out
  have hp : ‖pair x (y-Q a x)‖ ≺₀[b] r * r :=
    RBall.pair_right (by simpa only [Big, Sob, sob_zero, inv_one] using! hx.big) he.sub_symm
  have hs : Ev (C*(v*|r|)^2 + ‖pair x (y-Q a x)‖ < r^2) := by ugrow [hr, hC, hv, hp]
  suffices Ev False from this.exists.choose_spec
  filter_upwards [h, hf, hb, hs, hy] with i h hf hb hs hy
  rw [zero_div] at h
  have ht := h x hf _ hb
  have hr' := Complex.re_le_norm (pair x (y-Q a x))
  rw [pair_sub_right, Complex.sub_re] at hr'
  rw [pair_sub_right] at hs
  rarith [ht, hr', hs, hy]

end

/-! ## Weighted estimate on a sheet -/

section
variable [Lab] [Scene]
namespace Sheet

variable (d : Sheet)

def equation : Hy ((J → Vec) → J → Vec) :=
  fun u i => Q d.pc (u i) + ∑ j, Q (d.low i j) (u j)

def conjugated : Hy ((J → Vec) → J → Vec) :=
  fun v i => Q d.pc (v i) + Complex.I • Q d.dc (v i) + ∑ j, Q (d.low i j) (v j)

def weigh : Hy ((J → Vec) → J → Vec) := fun u i => Q W (u i)

structure Ctest (v : Hy (J → Vec)) (r : Hy ℝ) : Prop where
  rapid : ∀ i : J, Rapid (v i)
  soft : ∀ i : J, Soft (v i) r
  eqn : ∀ i : J, Tiny (-1) (d.conjugated v i) r
  edge : ∀ i : J, Tiny 0 (Q (cx spill) (v i)) r

def corr : Hy (Vec → Vec) :=
  fun x => Complex.I • (Q d.pc (Q d.sc x) + Q d.sc (Q d.pc x))

def square : Hy ((J → Vec) → J → J → Vec) :=
  fun v i j =>
    Q (d.cross i j) (Q (star (d.cross i j)) (v i)) + (2*Complex.I) • Q (d.cross i j) (v j)

/-- Ideal vector to which the score operator's output will be compared. -/
def ideal : Hy ((J → Vec) → J → Vec) :=
  fun v i => d.corr (v i) + (∑ j, d.square v i j) + (((count+1:ℝ):ℂ)) • v i

variable [QTAPI]
variable {x : Hy Vec} {v : Hy (J → Vec)} {r : Hy ℝ}

theorem corr_skew (hx : Rapid x) : Ev ((pair x (d.corr x)).re = 0) := by
  have h₁ : Ev (pair x (Q d.pc (Q d.sc x)) = pair (Q d.pc x) (Q d.sc x)) :=
    G.pair_real d.pc_s.g hx (d.sc_s.g.rapid hx)
  have h₂ : Ev (pair x (Q d.sc (Q d.pc x)) = pair (Q d.sc x) (Q d.pc x)) :=
    G.pair_real d.sc_s.g hx (d.pc_s.g.rapid hx)
  filter_upwards [h₁, h₂] with i h₁ h₂
  rw [corr, pair_smul_right, pair_add_right, h₁, h₂, ←conj_pair, Complex.I_mul_re, Complex.add_im,
    Complex.conj_im, neg_add_cancel, neg_zero]

theorem square_le (hv : ∀ i : J, Rapid (v i)) (i j : J) (hb : Ev (Ball 1 (v j) r)) :
    Ev (-(r^2) ≤ (pair (v i) (d.square v i j)).re) := by
  let y : Hy Vec := Q (star (d.cross i j)) (v i)
  have hy : Rapid y := (d.star_cross_g i j).rapid (hv i)
  have h := d.cross_g i j
  filter_upwards [hb, hy.fits, h.pair_adj (hv i) hy, h.pair_adj (hv i) (hv j)] with n hb hy h₁ h₂
  rw [square, pair_add_right, h₁, pair_smul_right, h₂, hy.pair_self, Complex.add_re, Complex.ofReal_re,
    two_mul, add_mul, Complex.add_re, Complex.I_mul_re]
  have hc : (pair y (v j)).im ≤ wnorm 1 y * r :=
    (Complex.im_le_norm _).trans (hy.self.pair_le_one hb)
  rarith [hc, sq_nonneg (wnorm 1 y-r)]

theorem ideal_pair (hv : ∀ i : J, Rapid (v i)) (hb : ∀ i : J, Ev (Ball 1 (v i) r)) (i : J)
    (hi : Ev (size (v i) = r)) : Ev (r^2 ≤ (pair (v i) (d.ideal v i)).re) := by
  have hs : Ev (∀ j : J, -(r^2) ≤ (pair (v i) (d.square v i j)).re) :=
    eventually_all.mpr fun j => d.square_le hv i j (hb j)
  unfold size at hi
  filter_upwards [hs, hi, (hv i).fits, d.corr_skew (hv i)] with n hs hi hf hc
  rw [ideal, pair_add_right, pair_add_right, pair_sum_right, pair_smul_right, hf.pair_self, hi,
    ←Complex.ofReal_mul, Complex.add_re, Complex.ofReal_re, Complex.add_re, hc, Complex.re_sum]
  have h : count * -(r^2) ≤ ∑ j, (pair (v i) (d.square v i j)).re := by
    simpa [count] using Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hs j)
  rarith [h]

variable [WeightTheory]

/-- Weak energy identity for the principal part, modulo
a skew correction expressed as a vector rather than a pairing. -/
theorem transport_approx (hx : Soft x r) :
    Tiny 0 ((Q d.transport x - d.corr x)
      + (2*Complex.I) • Q d.sc (Q d.pc x + Complex.I • Q d.dc x)) r := by

  have hp := d.pc_s.comm d.sc_s hx (t:=0) (by norm_num)
  have hd := d.sc_s.g.product d.dc_g hx (t:=0) (by norm_num)

  refine ((hp.cmul (-Complex.I)).sub (hd.cmul 2)).congr (.of_forall ?_)
  intro
  simp only [transport, corr, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]

  simp only [smul_sub, smul_add, smul_smul, neg_mul_neg, mul_assoc, Complex.I_mul_I, mul_neg_one]
  simp only [neg_smul, one_smul, two_mul, add_smul]
  abel

omit [WeightTheory] in
theorem charge_approx (hv : ∀ i : J, Soft (v i) r) (i j : J) :
    Tiny 0 (Q (d.charge i j) (v i) - d.square v i j
      + (2*Complex.I) • Q d.sc (Q (d.low i j) (v j))) r := by
  have hc := (d.cross_g i j).product (d.star_cross_g i j) (hv i) (t:=0) (by norm_num)
  have hl := d.sc_s.g.product (d.low_g i j) (hv j) (t:=0) (by norm_num)
  refine ((hl.cmul (2*Complex.I)).sub hc).congr (.of_forall ?_)
  intro
  rw [smul_sub, square, charge]
  unfold cross
  abel

variable {d}

theorem ideal_approx (hv : d.Ctest v r) (i : J) : Tiny 0 (Q (d.score i) (v i) - d.ideal v i) r := by
  have ht := d.transport_approx (hv.soft i)
  have hs : Tiny 0 (∑ j, (Q (d.charge i j) (v i) - d.square v i j
      + (2*Complex.I) • Q d.sc (Q (d.low i j) (v j)))) r :=
    .sum fun j _ => d.charge_approx hv.soft i j
  have he := d.sc_s.g.tiny (hv.eqn i) (t:=0) (by norm_num)

  refine ((ht.add hs).sub (he.cmul (2*Complex.I))).congr (.of_forall ?_)
  intro
  simp only [conjugated, map_add, smul_add, ideal, score, Finset.sum_add_distrib, ←Finset.smul_sum,
    Finset.sum_sub_distrib, map_sum, LinearMap.add_apply, LinearMap.sum_apply, Q_const]
  abel

/-- Principal symbol negligible at its nominal order by the equation. -/
theorem principal_small (hv : d.Ctest v r) (i : J) : Tiny (-2) (Q d.pc (v i)) r := by
  have he := Tiny.order (t:= -2) (hv.eqn i) (by norm_num)
  have hd := (d.dc_g.quiet (hv.soft i) (t:= -2) (by norm_num)).cmul Complex.I
  have hl : Tiny (-2) (∑ j, Q (d.low i j) (v j)) r :=
    .sum fun j _ => (d.low_g i j).quiet (hv.soft j) (by norm_num)
  simpa only [conjugated, add_sub_cancel_right] using! (he.sub hl).sub hd

theorem bad_small (hv : d.Ctest v r) (i : J) : Tiny 0 (Q (cx d.bad) (v i)) r := by
  let g : Hy Sym := cx (fun z => d.waveRatio z * B z^(-2:ℝ))
  have hg : G (-2) g :=
    ((d.waveRatio_g.mul (SymOn.brk_power le_rfl _)).cong_order (zero_add _)).map Complex.ofRealCLM
  have hp := hg.product d.pc_s.g (hv.soft i) (t:=0) (by norm_num)
  have ht := hg.tiny (principal_small hv i) (t:=0) (by norm_num)
  have h : Tiny 0 (Q (g*d.pc) (v i)) r := by simpa only [sub_sub_cancel] using! ht.sub hp
  let lam : Sym := cx (fun z => (B z)⁻¹)
  have l : G (-1) lam := (Strong.of_std StdSym.invB).g.map Complex.ofRealCLM
  refine (((hv.edge i).add (l.quiet (hv.soft i) (by norm_num))).add h).congr (.of_forall ?_)
  intro
  have e : cx d.bad = cx spill + lam + g*d.pc := by

    funext z
    simp only [cx, Function.comp_apply, bad, Complex.ofReal_add, sq, Pi.add_apply, Pi.mul_apply,
      lam, g, pc, ←Complex.ofReal_mul, mul_assoc, waveRatio]
  rw [e, map_add, map_add]
  rfl

theorem conflict (hw : Wins S) (hf : d.Fit) (hv : d.Ctest v r)
    (hr : Ev (0 < r)) (hb : ∀ j : J, Ev (Ball 1 (v j) r)) (i : J)
    (hi : Ev (size (v i) = r)) : False := by
  obtain ⟨C, hC, h⟩ := score_le hw hf i
  let a : Hy Sym := d.score i - C • cx d.bad
  have hC' : G 0 (fun _ : PZ => C) := .const_bound (by ugrow [hC])
  have ha : G 0 a :=
    (d.score_g i).sub ((hC'.smul (d.bad_g.map Complex.ofRealCLM)).cong_order (zero_add _))
  have hn : Ev (∀ z, (a z).re ≤ 0) :=
    h.mono fun h z => by
      simp only [a, Pi.sub_apply, Pi.smul_apply, cx, Function.comp_apply, Complex.real_smul,
        ←Complex.ofReal_mul, Complex.sub_re, Complex.ofReal_re]
      exact sub_nonpos.mpr (h z)
  refine ha.impossible hn hr (hv.soft i) ?_ (d.ideal_pair hv.rapid hb i hi)
  have hb' := (bad_small hv i).rsmul hC
  simp only [one_mul] at hb'
  refine ((ideal_approx hv i).sub hb').congr (.of_forall ?_)
  intro
  unfold a
  rw [map_sub, LinearMap.sub_apply, Q_real_apply, sub_right_comm]

end Sheet
end

/-! ## Position localization near the edge -/

variable [Lab] [Scene]

section

variable {s d : ℝ} {r : Hy ℝ} {a : Hy Sym}

theorem G.pos_price (ha : ∀ z, SJ z s (h^d) a) : G s (h^(-d) • a) :=
  G.of_sj fun z => ((ha z).income .rfl).mono (by ugrow [hp])

theorem priced [QTAPI] {x : Hy Vec} {ℓ t : ℝ} (ha : G s (h^d • a)) (hx : Big ℓ x r)
    (hst : t+s ≤ ℓ) :
    Big t (Q a x) (h^(-d)*r) := by
  refine ((ha.big hx hst).rsmul (a:=h^(-d)) .rfl).congr ?_
  filter_upwards [h_neg d, hpow d] with i hi hp
  rw [Q_real_apply, hi, inv_smul_smul₀ hp.ne']

end

def stoop : Hy Sym := cx (hint porch)

def stepOut : Hy Sym := cx spill * W

theorem stoop_g : G 0 stoop := porch_valid.hint_g.map Complex.ofRealCLM

theorem away_g : G 0 (1-stoop) := (SymOn.const 1).sub stoop_g

theorem spill_c : G 0 (cx spill) := spill_g.map Complex.ofRealCLM

theorem zero_step {z : Hy PZ} (hz : Ev (loc z.1 ∈ core 6)) : Ev (stepOut =ᶠ[𝓝 z] 0) := by
  filter_upwards [hearth_one, hz] with i hh hz
  filter_upwards [continuous_fst.continuousAt.eventually (hh _ hz)] with y hy
  change Complex.ofReal (1-pull hearth y.1) * W y = 0
  change pull hearth y.1 = 1 at hy
  simp [hy]

theorem zero_away {z : Hy PZ} (hz : Ev (loc z.1 ∈ early)) : Ev (1-stoop =ᶠ[𝓝 z] 0) := by
  filter_upwards [porch_one, hz] with i hh hz
  filter_upwards [continuous_fst.continuousAt.eventually (hh _ hz)] with y hy
  change 1 - Complex.ofReal (pull porch y.1) = 0
  change pull porch y.1 = 1 at hy
  simp [hy]

variable [WeightTheory]

theorem step_w : Weighted 0 stepOut := spill_c.Wmul

theorem step_coarse : coarse stepOut :=
  let ⟨_, h⟩ := paid_cost
  (h step_w).any

theorem step_edge : G m (h^(-(q.P₀+1-M)) • stepOut) := by
  refine G.pos_price fun z => ?_
  by_cases hz : Ev (loc z.1 ∈ core 6)
  · exact .of_germ_zero (step_w z).per (zero_step hz)
  · have h : Real.exp (ψphase z) ≲[b] _ := esc.edge _ (ev_not.mpr hz)
    refine (step_w z).relax ?_
    have he := wt_eq.mono fun e => e z
    unfold T at he
    ugrow [h, he, hp, Bpos z]

theorem step_far {z : Hy PZ} (hz : Ev (loc z.1 ∉ early)) : SJ z m 1 stepOut := by
  by_cases hx : Ev (loc z.1 ∈ core 6)
  · exact .of_germ_zero (step_w z).per (zero_step hx)
  · have h : Real.exp (ψphase z) ≲[b] _ := esc.far T _ (ev_not.mpr hx) hz
    exact (step_w z).relax (by ugrow [h, Bpos z, hp, wt_eq.mono (fun e => e z)])

theorem step_mix (j : ℕ) : G m (mix j stepOut (1-stoop)) := by
  refine G.of_sj fun z => ?_
  by_cases hz : Ev (loc z.1 ∈ early)
  · have h : SJ z 0 0 (1-stoop) := .of_germ_zero (away_g.sj z).per (zero_away hz)
    exact ((step_w z).mix h j).relax (by ugrow [])
  · have h : m+0-j*gap ≤ m := by
      rarith [mul_nonneg (Nat.cast_nonneg j) gap_pos.le]
    exact (((step_far (ev_not.mpr hz)).mix (away_g.sj z) j).order h).mono (by ugrow [])

variable [QTAPI]

theorem edge_weighted {x : Hy Vec} (hx : Tiny m x 1)
    (hst : Big m (Q stoop x) (h^(M-q.P₀))) : Tiny 0 (Q stepOut x) 1 := by
  have ha : Tiny 0 (Q stepOut (Q stoop x)) 1 := by
    refine (priced step_edge hst (by rarith [])).tiny ?_
    ugrow [hp, small_h]
  have hb : Tiny 0 (Q stepOut (Q (1-stoop) x)) 1 :=
    step_coarse.zero away_g.any hx fun j => (step_mix j).tiny hx (by rarith [])
  refine (hb.add ha).congr (.of_forall ?_)
  intro
  rw [map_sub, LinearMap.sub_apply, Q_one, map_sub, sub_add_cancel]

/-! ## Weighted estimate -/

namespace Sheet

/-- Inputs on a sheet: negligible defect, and data on the early edge. -/
structure Wave (d : Sheet) (u : Hy (J → Vec)) : Prop where
  rapid : ∀ i : J, Rapid (u i)
  tiny : ∀ i : J, Tiny m (u i) 1
  eqn : ∀ i : J, Tiny (-1) (Q W (d.equation u i)) 1
  initial : ∀ i : J, Big m (Q stoop (u i)) (h^(M-q.P₀))

variable {d : Sheet} {u : Hy (J → Vec)}

theorem Wave.standard (hu : d.Wave u) {r : Hy ℝ} (hr : 1 ≲[b] r)
    (hb : ∀ i : J, Ev (Ball 1 (weigh u i) r)) : d.Ctest (weigh u) r := by
  have cap (i : J) : Capped (u i) r :=
    ⟨(hu.tiny i).trans hr, .of_ball (by simpa only [Sob, sob_zero] using! hb i)⟩
  refine ⟨fun i => coarse.rapid W_coarse (hu.rapid i), fun i => (cap i).soft, fun i => ?_, fun i => ?_⟩
  · have hp := d.pc_s.conjugate (cap i) (t:= -1) (by norm_num)
    have hl : Tiny (-1) (∑ j, (Q W (Q (d.low i j) (u j)) - Q (d.low i j) (Q W (u j)))) r :=
      .sum fun j _ => (d.low_g i j).conjugate (cap j) (by norm_num)
    refine (((hu.eqn i).trans hr).sub (hp.add hl)).congr (.of_forall ?_)
    intro
    rw [equation, map_add, map_sum, Finset.sum_sub_distrib, ←add_sub_add_comm, sub_sub_cancel]
    rfl
  · have he : Tiny 0 (Q (cx spill * W) (u i)) r := (edge_weighted (hu.tiny i) (hu.initial i)).trans hr
    simpa only [sub_add_cancel] using!
      (spill_c.weight_right (cap i) (t:=0) (by norm_num)).add he

theorem Wave.max_le (hw : Wins S) (hf : d.Fit) (hu : d.Wave u) (i : J) :
    Ev ((∀ j, size (weigh u j) ≤ size (weigh u i)) → size (weigh u i) ≤ 1) := by
  rw [ev_imp]
  intro h
  let r : Hy ℝ := size (weigh u i)
  by_contra hn
  have hr : Ev (1 < r) := (ev_not.mpr hn).mono fun e => lt_of_not_ge e
  have hb (j : J) : Ev (Ball 1 (weigh u j) r) := by
    filter_upwards [h, (coarse.rapid W_coarse (hu.rapid j)).fits] with n h hf'
    exact hf'.ball_iff.mpr (h j)
  exact conflict hw hf (hu.standard (by ugrow [hr]) hb) (by ugrow [hr]) hb i (.of_forall rfl)

/-- Main weighted estimate. -/
theorem Wave.capped (hw : Wins S) (hf : d.Fit) (hu : d.Wave u) (i : J) : Capped (u i) 1 := by
  have hi : Ev (∀ k, (∀ j, size (weigh u j) ≤ size (weigh u k)) → size (weigh u k) ≤ 1) :=
    eventually_all.mpr (hu.max_le hw hf)
  refine ⟨hu.tiny i, .of_ball ?_⟩
  simp only [Sob, sob_zero]
  filter_upwards [hi, (coarse.rapid W_coarse (hu.rapid i)).fits] with n hi hf'
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ (fun j => size (weigh u j))
    ⟨i, Finset.mem_univ _⟩
  exact hf'.ball_iff.mpr ((hk i (Finset.mem_univ _)).trans (hi k (fun j => hk j (Finset.mem_univ _))))

end Sheet

/-! ## High projector -/

section
omit [WeightTheory] [QTAPI]

abbrev onset := 1 + 2*q.ε/3
abbrev finish := 1 + q.ε

def high : Hy (X → ℂ) :=
  fun ξ => Real.smoothTransition (Real.log (brk ξ) - onset*L)
def liftHigh : Hy Sym := fun z => high z.2
def sky : Hy Sym := h^(-T) • liftHigh
def target : Hy Sym := cx (hint centre)

theorem target_g : G 0 target := centre_valid.hint_g.map Complex.ofRealCLM

theorem high_g : G 0 liftHigh := by
  apply Strong.g
  apply Strong.of_std
  let u : Hy RSym := fun z => ell z - onset*L
  have hu : StdSym 0 (Real.smoothTransition ∘ u) := by
    refine ⟨fun _ => .of_forall (fun _ _ _ => rfl), fun z _ j _ => ?_⟩
    simp only [Real.rpow_zero]
    exact (AllJetAt.comp_centered (f:=fun y => u (testMap z y)) (x:=0) (jet_transition _) (by
      simp only [u, testMap, symZoom_zero, sub_sub_sub_cancel_right]
      exact ell_jet z)) j
  exact hu.map Complex.ofRealCLM

theorem sky_sj (z : Hy PZ) : SJ z 0 (h^(-T)) sky := by
  simpa only [mul_one] using! (high_g.sj z).income (u:= h^(-T)) .rfl

theorem zero_sky {z : Hy PZ} (hz : Ev (ell z < onset*L)) : SJ z 0 0 sky := by
  refine .of_germ_zero (sky_sj z).per (hz.mono fun hz => ?_)
  have he : Continuous ell :=
    (continuous_brk.comp continuous_snd).log (fun _ => (brk_pos _).ne')
  filter_upwards [he.continuousAt.eventually (gt_mem_nhds hz)] with y hy
  change h^(-T) • Complex.ofReal (Real.smoothTransition (ell y - onset*L)) = 0
  rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hy.le), Complex.ofReal_zero, smul_zero]

theorem zero_target {z : Hy PZ} (hz : Ev (loc z.1 ∉ halo 2)) : SJ z 0 0 target := by
  refine .of_germ_zero (target_g.sj z).per ?_
  filter_upwards [centre_zero, hz] with n he hz
  filter_upwards [continuous_fst.continuousAt.eventually (he _ hz)] with y hy
  change Complex.ofReal (pull centre y.1) = 0
  rw [hy]
  rfl

theorem sky_any : coarse sky := by
  refine ⟨|T|, G.of_sj fun z => ?_⟩
  by_cases hz : Ev (ell z < onset*L)
  · exact (zero_sky hz).relax (by ugrow [])
  have he := ell_above z onset ((ev_not.mpr hz).mono fun e => le_of_not_gt e) (abs_nonneg T)
  have ho : 1 ≤ onset := by unfold onset; rarith [hq.ε.1]
  have hi : -(onset*|T|) ≤ -T := neg_le_neg
    ((le_abs_self T).trans (le_mul_of_one_le_left (abs_nonneg T) ho))

  exact (sky_sj z).relax (by ugrow [Bpos z, he, h_mono hi])

end

omit [QTAPI] in
theorem sky_mix (j : ℕ) : Weighted (-m) (mix j sky target) := by
  intro z
  by_cases hz : Ev (loc z.1 ∈ halo 2)
  · by_cases hx : Ev (onset*L ≤ ell z)
    · have hf : 1 ≲[b] Real.exp (ψphase z) := esc.final _ hz hx
      have h : 0 + 0 - j*gap ≤ 0 :=
        by rarith [mul_nonneg (Nat.cast_nonneg j) gap_pos.le]
      exact (((sky_sj z).mix (target_g.sj z) j).order h).relax (by
        ugrow [Bpos z, hf, wt_eq.mono (fun e => e z)])
    · have hs := zero_sky ((ev_not.mpr hx).mono fun h => lt_of_not_ge h)
      exact (hs.mix (target_g.sj z) j).relax (by ugrow [])
  · exact ((sky_sj z).mix (zero_target (ev_not.mpr hz)) j).relax (by ugrow [])

theorem Capped.sky {x : Hy Vec} (hx : Capped x 1) :
    Big m (Q sky (Q target x)) 1 :=
  sky_any.big target_g.any hx.tiny fun j =>
    (sky_mix j).big hx (by rarith [])

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.High.Inner
