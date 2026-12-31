module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierScale
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobProductsConv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierHaar -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierParamSeries -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMass -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Rules -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Exact -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan.Compose -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobProductsMult

-- internal

/-!
# A tame skew estimate for classical PDOs with a rough multiplication factor

Think of the top-order energy pairing with the RHS of a first-order
equation. A rough real coefficient can appear next to the first-order
operator. `dom_pdo_skew`: given skew cancellation of principal symbols,
bound at the energy level, moreover paying the high norm on at most
two of the three inputs.

Here the PDOs themselves are smooth, `(1,0)` symbols, and we work with
the polarized form. We do not build a symbolic calculus including
the rough multiplier; just estimate the form directly in Fourier.
`Match` below packages the principal cancellation conditions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus

set_option autoImplicit false

public section
noncomputable section

open scoped ComplexConjugate

variable {d : ℕ} (P : PDO.Plan d)

-- begin internal

/-!
Proof guide (all helpers private):
Rebase to left symbols. Expand into absolutely summable four-fold series.
Index by a `Quad` of symbol x-frequencies i,j and input frequencies k,l;
pair output k+i against output l+j after multiplying by the coefficient f.
Summand splits as `chunk` of symbol Fourier coefficients times `pulse` of inputs
(the latter reads the Fourier coefficient of f at `k-l-j+i`).
The second series matches up by `rev` (negate i,j and swap k,l),
which keeps pulse (up to conjugation). Thus can add chunks before estimating.

For low k-l, the paired chunk gains order one by principal hypotheses and symbol
frequency-variable differences (`low`). High region needs no cancellation.
Both estimates fit into templates `bed` by simple power counting on
the `k, l, k-l` frequency triangle (see Conv). The low estimate fits a
template with powers `s, s, r` there. The high estimate uses two
templates: powers `s, min r s, max r s`, and similarly with legs
swapped. See `paired`. There's a similar, cruder estimate for just
one chunk (`chunk0`, with `s+1, s+1, max r s`, used for summability).

Series estimates reduce to `bed_sum`: for fixed i,j, a Sobolev convolution
against a shifted copy of f. Shift costs polynomial in i,j; summed away
using symbol x smoothness. Thus a `bed` costs the triple Sobolev product `toll`.
-/

namespace Skew
open scoped Dominance Price
open PDO Gauge Filter
variable {P} {q : ℝ} {a : ℋ (Symb d)}

/-! ## The chunks and their sizes -/

private structure Classical (P : Plan d) : Prop where
  R : Ev (P.R = 1)
  gain : P.gain = 1

private theorem priceL (h : Classical P) (ξ : ℋ (X d)) : Ev (P.L ξ = br ξ) := by
  evt [h.R] with H
  rw [Plan.L, H]
  rfl

private theorem swap (ha : P.S q 1 a) (h : Classical P) (ξ x : ℋ (X d)) :
    P.g.Sym ⊤ (fun z => a (z.2, z.1)) (ξ, x)
      (Sum.elim (fun _ => (br ξ)⁻¹) (fun _ => 1)) (br ξ ^ q) := by
  let L := (ContinuousLinearEquiv.prodComm ℝ (X d) (X d)).toContinuousLinearMap
  refine ((ha.jet (L (ξ, x))).comp (Fits.of_linear L ?_)).mono ?_
  · intro i j
    have e : L (axis _ i) = axis _ i.swap := by cases i <;> rfl
    by_cases hij : j = i.swap
    · subst j
      refine Dom.refl.congr_right ?_
      evt [priceL h ξ] with hh
      rw [e]
      cases i with
      | inl i =>
        have hr : P.ρ i = 1 := by price only [P.gain_le i, h.gain, P.delta_nn i, P.rho_le i]
        simp [Plan.cap, Rates.cost, hr, L, hh, Real.rpow_neg (br_pos ξ).le]
      | inr i =>
        have hr : P.δ i = 0 := by price only [P.gain_le i, h.gain, P.delta_nn i, P.rho_le i]
        simp [Plan.cap, Rates.cost, hr]
    · simpa [e, hij] using Dom.zero
  · refine Dom.refl.congr_right ?_
    evt [priceL h ξ] with hh
    simp [L, hh]

private theorem w1 (i : ℋ (Z d)) : Ev (1 ≤ wt i) := Ev.all (one_le_wt _)
private theorem w0 (i : ℋ (Z d)) : Ev (0 ≤ wt i) := Ev.all (wt_nonneg _)

private theorem col (ha : P.S q 1 a) (h : Classical P) (ξ : ℋ (X d))
    (i : ℋ (Z d)) (t : ℝ) :
    P.g.Sym ⊤ (fun η => hat a η i) ξ (fun _ => (br ξ)⁻¹) (wt i ^ t * br ξ ^ q) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (-t)
  have h₀ := sym_param_fc (m := ⊤) (f := fun z => a (z.2, z.1)) 1
    (Ev.all fun _ => zero_lt_one) (ha.per.mono fun h => Eventually.of_forall h)
    (fun x => (swap ha h ξ x).mask le_top) i n
  refine h₀.mono (Dom.of_le (Ev.all ?_))
  intro
  rw [div_one]
  change |br ξ ^ q * (wt i ^ n)⁻¹| ≤ _
  rw [← Real.rpow_natCast]
  price +logs only [one_le_wt i, br_pos ξ, hn]

private def row (a : Symb d) (i k : Z d) := hat a (lat k) i

private theorem row_val (ha : P.S q 1 a) (h : Classical P) (i k : ℋ (Z d)) (t : ℝ) :
    P.g.Dom (row a i k) (wt i ^ t * wt k ^ q) :=
  (col ha h (lat k) i t).val

private theorem row_diff (ha : P.S q 1 a) (h : Classical P) (i k l : ℋ (Z d)) (t : ℝ)
    (hk : Ev (wt (k - l) ≤ wt l / 2)) :
    P.g.Dom (row a i k - row a i l) (wt i ^ t * wt (k - l) * wt l ^ (q - 1)) := by
  let p : ℋ (X d → ℂ) := fun ξ => hat a ξ i
  obtain ⟨C, _, H⟩ := multBd_of_C1 d q
  suffices ∃ c : ℋ ℝ, P.g.Dom c 1 ∧ Ev (1 ≤ c ∧ MultBd q (row a i) (C * (|c| * wt i ^ t))) from by
    obtain ⟨c, hc, hC⟩ := this
    refine Dom.apply (hc.abs_left.const_mul C) ?_
    evt [hk, hC]
    rw [abs_of_nonneg (by positivity : 0 ≤ wt i ^ t * wt (k - l) * wt l ^ (q - 1))]
    exact (hC.2.diff k l hk).trans (le_of_eq (by ring))
  apply Dom.underspill (p := fun c => MultBd q (row a i) (C * (|c| * wt i ^ t)))
  intro c hc _
  have reg : Ev (∀ ξ, CAt 1 p ξ) := Ev.forall_iff.mpr fun ξ => (col ha h ξ i t).uc 1 le_top
  have val : Ev (∀ ξ, ‖p ξ‖ ≤ |c| * wt i ^ t * br ξ ^ q) := by
    refine Ev.forall_iff.mpr fun ξ => ?_
    evt [(col ha h ξ i t).val.factor_big hc] with hh
    rw [mul_assoc]
    simpa only [abs_of_pos (by positivity : 0 < wt i ^ t * br ξ ^ q)] using hh
  have der : Ev (∀ j ξ, ‖pd j p ξ‖ ≤ |c| * wt i ^ t * br ξ ^ (q - 1)) := by
    apply eventually_all.mpr
    intro j
    change Ev (∀ ξ, ‖pd j p ξ‖ ≤ |c| * wt i ^ t * br ξ ^ (q - 1))
    refine Ev.forall_iff.mpr fun ξ => ?_
    evt [((col ha h ξ i t).bound [j] le_top).factor_big hc] with hh
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hh
    rw [abs_of_pos (by positivity : 0 < wt i ^ t * br ξ ^ q * (br ξ)⁻¹)] at hh
    rw [Real.rpow_sub_one (br_pos ξ).ne', div_eq_mul_inv, mul_assoc, ← mul_assoc (wt _ ^ _)]
    exact hh
  evt [reg, val, der]
  exact H _ _ (contDiff_iff_contDiffAt.mpr reg) val der

private structure Match (P : Plan d) (s : ℝ) (a b c : ℋ (Symb d)) : Prop where
  h : Classical P
  a' : P.S (2*s) 1 a
  b' : P.S 1 1 b
  c' : P.S 1 1 c
  symm : P.S (2*s-1) 1 (fun z => a z - conj (a z))
  skew : P.S 0 1 (fun z => b z + conj (c z))

variable {s r : ℝ} {b c : ℋ (Symb d)}

private theorem symm (m : Match P s a b c) (i k l : ℋ (Z d)) (t : ℝ)
    (hk : Ev (wt (k - l) ≤ wt l / 2)) :
    P.g.Dom (conj (row a i k) - row a (-i) l) (wt i ^ t * wt (k-l) * wt l ^ (2*s-1)) := by
  have e : Ev (conj (row a i k) - row a (-i) l =
      conj (row a i k - row a i l) + conj (row (fun z => a z - conj (a z)) i l)) := by
    evt [m.a'.continuous] with H
    have hh : Continuous (fun x => a (x, lat l)) := H.comp (continuous_id'.prodMk continuous_const)
    unfold row hat
    rw [fc_sub (integrable_μ hh) (integrable_μ (f := fun x => conj (a (x, lat l))) hh.star),
      fc_conj]
    simp [conjD]
  refine Dom.congr ?_ (e.mono Eq.symm)
  dominance only [row_val m.symm m.h i l t, row_diff m.a' m.h i k l t hk,
    w1 (k-l), w0 (k-l), w0 i, w0 l]

private theorem skewer (m : Match P s a b c) (j k l : ℋ (Z d)) (t : ℝ)
    (hk : Ev (wt (k - l) ≤ wt l / 2)) :
    P.g.Dom (row b j l + conj (row c (-j) k)) (wt j ^ t * wt (k-l)) := by
  have e : Ev (row b j l + conj (row c (-j) k) =
      row (fun z => b z + conj (c z)) j k - (row b j k - row b j l)) := by
    evt [m.b'.continuous, m.c'.continuous] with H H'
    have hξ := continuous_id' (X := X d) |>.prodMk (continuous_const (y := lat k))
    unfold row hat
    have hb : Continuous (fun x => b (x, lat k)) := H.comp hξ
    have hc : Continuous (fun x => c (x, lat k)) := H'.comp hξ
    rw [fc_add (integrable_μ hb) (integrable_μ (f := fun x => conj (c (x, lat k))) hc.star),
      fc_conj]
    simp [conjD, add_comm]
  refine Dom.congr ?_ (e.mono Eq.symm)
  dominance only [row_val m.skew m.h j k t, row_diff m.b' m.h j k l t hk,
    w1 (k-l), w0 (k-l), w0 j, w0 l, w0 k]

private abbrev Quad (d : ℕ) := (Z d × Z d) × Z d × Z d

private def chunk (a b : Symb d) (w : Quad d) : ℂ :=
  conj (row a w.1.1 w.2.1) * row b w.1.2 w.2.2

private def rev : Quad d ≃ Quad d where
  toFun | ((i, j), k, l) => ((-i, -j), l, k)
  invFun | ((i, j), k, l) => ((-i, -j), l, k)
  left_inv := by rintro ⟨⟨i, j⟩, k, l⟩; simp
  right_inv := by rintro ⟨⟨i, j⟩, k, l⟩; simp

/-- Monomial bound at any decay order in the two spatial frequencies.
`p` on rough factor frequency (before shift), `α` on k, `β` on l. -/
private def Size (P : Plan d) (w : ℋ (Quad d)) (z : ℋ ℂ) (p α β : ℝ) : Prop :=
  ∀ t : ℝ, P.g.Dom z (wt w.1.1 ^ t * wt w.1.2 ^ t *
    (wt w.2.1 ^ α * wt (w.2.1 - w.2.2) ^ p * wt w.2.2 ^ β))

private theorem low (m : Match P s a b c) (i j k l : ℋ (Z d))
    (hk : Ev (wt (k - l) ≤ wt l / 2)) :
    Size P ((i, j), k, l) (chunk a b ((i, j), k, l) + conj (chunk a c (rev ((i, j), k, l))))
      1 0 (2*s) := by
  intro t
  have A := (symm m i k l t hk).mul (row_val m.b' m.h j l t)
  have B := (row_val m.a' m.h (-i) l t).mul (skewer m j k l t hk)
  refine Dom.congr ((A.congr_right (Ev.all ?_)).add (B.congr_right (Ev.all ?_))) (Ev.all ?_)
  · intro
    dsimp only
    rw [Real.rpow_zero, Real.rpow_one (wt (k-l)), Real.rpow_one, Real.rpow_sub_one (wt_pos l).ne']
    field_simp
  · intro; dsimp only; rw [wt_neg, Real.rpow_zero, Real.rpow_one]; ring
  · intro; simp only [chunk, rev, Equiv.coe_fn_mk, map_mul, starRingEnd_self_apply]; ring

private theorem crude (h : Classical P) (ha : P.S (2*s) 1 a) (hb : P.S 1 1 b)
    (w : ℋ (Quad d)) : Size P w (chunk a b w) 0 (2*s) 1 := by
  intro t
  have hh := row_val ha h w.1.1 w.2.1 t
  refine ((hh.mono_left ?_).mul (row_val hb h _ _ t)).congr_right ?_
  · exact Ev.all (by simp)
  · exact Ev.all (by intro; rw [Real.rpow_zero, mul_one, mul_mul_mul_comm])

/-! ## Fit the chunks into beds -/

private def taper (d : ℕ) (p : ℝ) : ℝ := -p-d-1

private def bed (r p α β : ℝ) : Quad d → ℝ
  | ((i, j), k, l) => wt i ^ taper d p * wt j ^ taper d p *
      trefoil (r-1) α p β k (k-l)

private def Low (w : ℋ (Quad d)) : Prop :=
  Ev (wt (w.2.1 - w.2.2) ≤ wt w.2.2 / 2)

private theorem Size.place {w : ℋ (Quad d)} {z : ℋ ℂ} {p α β p' α' β' : ℝ}
    (h : Size P w z p α β) (hr : 1 ≤ r)
    (ht : α+p+β+(r-1) ≤ α'+p'+β')
    (hl : Low w → α+β ≤ α'+β')
    (hh : ¬ Low w → p+α ≤ p'+α' ∧ p+β ≤ p'+β') :
    P.g.Dom z (bed r p' α' β' w) := by
  refine (h (taper d p')).trans (Dom.mul_left ?_ _)
  by_cases e : Low w
  · apply Dom.of_const (C := (3:ℝ)^|α-α'|)
    evt [show Ev _ from e] with H
    rw [Real.norm_of_nonneg (by positivity), abs_of_pos (trefoil_pos ..)]
    conv_lhs => rhs; rw [← sub_sub_cancel w.2.1 w.2.2]
    exact trefoil_low (by simpa only [sub_sub_cancel] using H) (sub_nonneg.mpr hr) ht (hl e)
  · apply Dom.of_const (C := (3:ℝ)^|p-p'|)
    evt [Ev.not_iff.mpr e] with H
    rw [Real.norm_of_nonneg (by positivity), abs_of_pos (trefoil_pos ..)]
    conv_lhs => rhs; rw [← sub_sub_cancel w.2.1 w.2.2]
    exact trefoil_high (by simpa only [sub_sub_cancel] using le_of_not_ge H)
      (sub_nonneg.mpr hr) ht (hh e).1 (hh e).2

private theorem reverse {p α β : ℝ} {w : ℋ (Quad d)} {z : ℋ ℂ}
    (h : Size P (rev w) z p α β) : Size P w (conj z) p β α := by
  intro t
  refine ((h t).mono_left (Ev.all (by simp))).congr_right (Ev.all ?_)
  intro
  simp only [rev, Equiv.coe_fn_mk, wt_neg]
  rw [← neg_sub w.2.1 w.2.2, wt_neg]
  ring

private theorem bed0 (r p α β : ℝ) (w : Quad d) : 0 ≤ bed r p α β w :=
  mul_nonneg (by positivity) (trefoil_pos ..).le

private theorem chunk0 (h : Classical P) (ha : P.S (2*s) 1 a) (hb : P.S 1 1 b)
    (hs : 0 ≤ s) (hr : 1 ≤ r) (w : ℋ (Quad d)) :
    P.g.Dom (chunk a b w) (bed r (max r s) (s+1) (s+1) w) :=
  (crude h ha hb w).place hr (by price) (fun _ => by price) (fun _ => by price)

private theorem paired (m : Match P s a b c) (hs : 0 ≤ s) (hr : 1 ≤ r) (w : ℋ (Quad d)) :
    P.g.Dom (chunk a b w + conj (chunk a c (rev w)))
      (bed r r s s w + (bed r (max r s) s (min r s) w + bed r (max r s) (min r s) s w)) := by
  let X : ℋ ℝ := bed r r s s w
  let Y : ℋ ℝ := bed r (max r s) s (min r s) w
  let Z : ℋ ℝ := bed r (max r s) (min r s) s w
  have nn : Ev (0 ≤ X ∧ 0 ≤ Y ∧ 0 ≤ Z) := Ev.all ⟨bed0 .., bed0 .., bed0 ..⟩
  change P.g.Dom _ (X + (Y + Z))
  by_cases h : Low w
  · apply Dom.mono (a := X) _ (by evt [nn] with h; price only [h])
    exact (low m _ _ _ _ h).place hr (by price) (fun _ => by price) (fun hn => (hn h).elim)
  · apply Dom.mono (a := |Y| ⊔ |Z|) _ (by evt [nn] with h; price only [h])
    apply Dom.add_max
    · exact (crude m.h m.a' m.b' w).place hr
        (by price) (fun hl => (h hl).elim) (fun _ => by price)
    · exact (reverse (crude m.h m.a' m.c' (rev w))).place hr
        (by price) (fun hl => (h hl).elim) (fun _ => by price)

/-! ## Bed costs and series estimates -/

/-- Product of signal coefficients, independent of symbols. -/
private def pulse (f u v : D d) : Quad d → ℂ
  | ((i, j), k, l) => f (k-l-j+i) * conj (u k) * v l

private def toll (p α β : ℝ) (f u v : D d) :=
  (tor d).norm p f * (tor d).norm α u * (tor d).norm β v

private theorem toll0 (p α β : ℝ) (f u v : D d) : 0 ≤ toll p α β f u v :=
  mul_nonneg (mul_nonneg ((tor d).norm_nonneg ..) ((tor d).norm_nonneg ..)) ((tor d).norm_nonneg ..)

private theorem bed_sum (d : ℕ) {p : ℝ} (hp : 0 ≤ p) (hr : d/2+1 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃α β : ℝ⦄ ⦃f u v : D d⦄,
      (tor d).Has p f → (tor d).Has α u → (tor d).Has β v →
      SumBd (fun w => bed r p α β w * ‖pulse f u v w‖) (C * toll p α β f u v) := by
  obtain ⟨D, hD, h⟩ := bessel_tri d (r-1) (by price)
  let t := taper d p
  have ht : Summable (fun k : Z d => wt k ^ (t+p)) := by
    apply summable_wt; dsimp [t, taper]; price
  have H : Summable (fun ij : Z d × Z d => ‖wt ij.1 ^ (t+p) * wt ij.2 ^ (t+p)‖) :=
    (ht.mul_of_nonneg ht (by intro; positivity) (by intro; positivity)).norm
  have HS := SumBd.of_abs H
  refine ⟨D * (2^p)^2 * (∑' ij : Z d × Z d, ‖wt ij.1 ^ (t+p) * wt ij.2 ^ (t+p)‖), by positivity, ?_⟩
  intro α β f u v hf hu hv
  let T := D * (2^p)^2 * toll p α β f u v
  have hT : 0 ≤ T := mul_nonneg (by positivity) (toll0 ..)
  rw [mul_right_comm _ _ (toll ..)]
  refine (HS.scale (g := fun ij => T * (wt ij.1 ^ (t+p) * wt ij.2 ^ (t+p))) hT
    (by intro; rw [norm_mul, Real.norm_of_nonneg hT])).bind ?_
  rintro ⟨i, j⟩
  dsimp only
  have S := (hf.bd.freq_shift (-i)).freq_shift j
  simp only [sub_neg_eq_add, wt_neg, Real.mul_rpow zero_le_two (wt_nonneg _), abs_of_nonneg hp] at S
  have M := (h hv.bd S).bound (profile_sq hu.bd)
  refine SumBd.weaken (M.scale (by positivity : 0 ≤ wt i ^ t * wt j ^ t) ?_) ?_
  · rintro ⟨k, l⟩
    dsimp [profile, pulse, bed, trefoil]
    have : tri (r-1) k (k-l) = tri (r-1) k l := by
      rw [tri, tri, sub_sub_cancel, min_comm (wt (k-l))]
    rw [this, sub_sub_cancel]
    simp only [norm_mul, abs_mul, abs_of_nonneg (tri_pos ..).le, abs_of_nonneg
      (Real.rpow_nonneg (wt_nonneg _) _), abs_norm, Complex.norm_conj]
    exact le_of_eq (by dsimp [t]; ring)
  · refine le_trans ?_ (le_abs_self _)
    rw [Real.rpow_add (wt_pos _), Real.rpow_add (wt_pos _)]
    exact le_of_eq (by dsimp [T, toll]; ring)

variable {f u v : ℋ (D d)}

private structure BedCost (f u v : ℋ (D d)) (p : Quad d → ℝ) (a : ℋ ℝ) : Prop where
  cost : Ev (0 ≤ a)
  bound : ∃ C : ℝ, 0 ≤ C ∧ Ev (SumBd (fun w => p w * ‖pulse f u v w‖) (C * a))

private theorem BedCost.add {p q : Quad d → ℝ} {a b : ℋ ℝ}
    (h : BedCost f u v p a) (h' : BedCost f u v q b) :
    BedCost f u v (fun w => p w + q w) (a+b) := by
  refine ⟨by evt [h.cost, h'.cost]; positivity, ?_⟩
  obtain ⟨C, hC, H⟩ := h.bound
  obtain ⟨D, hD, J⟩ := h'.bound
  refine ⟨C+D, by positivity, ?_⟩
  evt [H, J, h.cost, h'.cost] with H J ha hb
  simp only [add_mul]
  exact (H.add J).weaken (by price only [hC, hD, ha, hb])

private theorem BedCost.tsum {g : Gauge} {K : ℋ (Quad d → ℂ)} {p : Quad d → ℝ} {a : ℋ ℝ}
    (h : BedCost f u v p a) (hk : ∀ w : ℋ (Quad d), g.Dom (K w) (p w)) :
    Ev (Summable fun w => K w * pulse f u v w) ∧
    g.Dom (∑' w, K w * pulse f u v w) a := by
  obtain ⟨C, hC, H⟩ := h.bound
  obtain ⟨c, hc, J⟩ := Dom.uniform (x := K) (a := p) (p := fun _ => True) (fun w _ => hk w)
  have B : Ev (SumBd (fun w => K w * pulse f u v w) (C*c*|a|)) := by
    evt [H, J, h.cost] with H J ha
    rw [abs_of_nonneg ha, mul_comm C, mul_assoc]
    refine H.scale (zero_le_one.trans J.1) (fun w => ?_)
    rw [norm_mul, norm_mul, norm_norm, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (J.2 w trivial) (norm_nonneg _)
  exact ⟨B.mono (fun h => h.summable), Dom.apply (hc.const_mul C) (B.mono fun h => h.le)⟩

section
variable (hs : 0 ≤ s) (hr : d / 2 + 1 < r)
    (hf : Ev ((tor d).Has (max r s) f))
    (hu : Ev ((tor d).Has (s+1) u)) (hv : Ev ((tor d).Has (s+1) v))
include hr hf hu hv

private theorem cost (p α β : ℝ)
    (hp : 0 ≤ p) (hp' : p ≤ max r s) (hα : α ≤ s+1) (hβ : β ≤ s+1) :
    BedCost f u v (bed r p α β) (toll p α β f u v) := by
  obtain ⟨C, hC, H⟩ := bed_sum d hp hr
  refine ⟨Ev.all (toll0 ..), C, hC, ?_⟩
  evt [hf, hu, hv]
  exact H (hf.lower hp') (hu.lower hα) (hv.lower hβ)

include hs

private theorem sum_chunk (h : Classical P) (ha : P.S (2*s) 1 a) (hb : P.S 1 1 b) :
    Ev (Summable fun w => chunk a b w * pulse f u v w) := by
  have X := cost hr hf hu hv (max r s) (s+1) (s+1) (by price only [hs]) le_rfl le_rfl le_rfl
  exact (X.tsum (chunk0 h ha hb hs (by price only [hr]))).1

omit hs hr hf hu hv in
private def total (r s : ℝ) (f u v : D d) :=
  toll r s s f u v +
  (toll (max r s) s (min r s) f u v + toll (max r s) (min r s) s f u v)

private theorem sum_pair (m : Match P s a b c) :
    P.g.Dom (∑' w, (chunk a b w + conj (chunk a c (rev w))) * pulse f u v w)
      (total r s f u v) := by
  have hr' : 1 ≤ r := by price only [hr]
  have h₁ : s ≤ s+1 := by price only []
  have h₂ : min r s ≤ s+1 := (min_le_right ..).trans h₁
  have h₃ : 0 ≤ max r s := le_max_of_le_right hs
  have X := cost hr hf hu hv r s s (by price only [hr']) (le_max_left ..) h₁ h₁
  have Y := cost hr hf hu hv (max r s) s (min r s) h₃ le_rfl h₁ h₂
  have Z := cost hr hf hu hv (max r s) (min r s) s h₃ le_rfl h₂ h₁
  exact ((X.add (Y.add Z)).tsum
    (K := fun w => chunk a b w + conj (chunk a c (rev w))) (paired m hs hr')).2

end

/-! ## Identify the series with the operator expressions -/

private abbrev List4 (d : ℕ) := Z d × Z d × Z d × Z d

private def coords : List4 d ≃ Quad d where
  toFun | (n, k, h, l) => ((-n-k, -n-h-l), k, l)
  invFun | ((i, j), k, l) => (-k-i, k, k-l-j+i, l)
  left_inv := by rintro ⟨n, k, h, l⟩; dsimp; congr 3 <;> abel
  right_inv := by rintro ⟨⟨i, j⟩, k, l⟩; dsimp; congr 2 <;> abel

private def pair0 (a b : Symb d) (f u v : D d) :=
  pair (conjD (op 0 a u)) (mulD f (op 0 b v))

private theorem expand {a b : Symb d} {f u v : D d}
    (H : Summable fun w => chunk a b w * pulse f u v w) :
    ∑' w, chunk a b w * pulse f u v w = pair0 a b f u v := by
  have h := (coords (d := d)).summable_iff.mpr H
  simp only [Function.comp_def] at h
  rw [← coords.tsum_eq, h.tsum_prod]
  refine tsum_congr fun n => ?_
  rw [(h.prod_factor n).tsum_prod]
  rw [conjD, op, Complex.conj_tsum, ← tsum_mul_right]
  refine tsum_congr fun k => ?_
  rw [((h.prod_factor n).prod_factor k).tsum_prod, mulD, ← tsum_mul_left]
  refine tsum_congr fun j => ?_
  rw [op, ← mul_assoc, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  have e : k-l-(-n-j-l) + (-n-k) = j := by abel
  simp only [coords, Equiv.coe_fn_mk, chunk, pulse, kernel, row, zero_smul, add_zero, e, map_mul]
  ring

private theorem rev_pulse {f : D d} (hf : conjD f = f) (u v : D d) (w : Quad d) :
    conj (pulse f v u (rev w)) = pulse f u v w := by
  rcases w with ⟨⟨i, j⟩, k, l⟩
  simp only [rev, pulse, Equiv.coe_fn_mk, map_mul, starRingEnd_self_apply]
  have h : conj (f (l-k - -j + -i)) = f (k-l-j+i) := by
    rw [show l-k - -j + -i = -(k-l-j+i) by abel]
    exact congrFun hf _
  rw [h]; ring

private theorem skew0 (hs : 0 ≤ s) (hr : d / 2 + 1 < r) (m : Match P s a b c)
    (hf : Ev ((tor d).Has (max r s) f)) (hreal : Ev (conjD f = f))
    (hu : Ev ((tor d).Has (s+1) u)) (hv : Ev ((tor d).Has (s+1) v)) :
    P.g.Dom ((pair0 a b f u v).re + (pair0 a c f v u).re) (total r s f u v) := by
  refine (sum_pair hs hr hf hu hv m).mono_left ?_
  evt [hreal, sum_chunk hs hr hf hu hv m.h m.a' m.b',
    sum_chunk hs hr hf hv hu m.h m.a' m.c'] with hf hb hc
  rw [← Complex.conj_re (pair0 a c ..), ← Complex.add_re, ← expand hb, ← expand hc,
    ← rev.tsum_eq (f := fun w => chunk a c w * _), Complex.conj_tsum, ← hb.tsum_add]
  · simpa [rev_pulse hf, add_mul] using Complex.abs_re_le_norm _
  · exact (rev.summable_iff.mpr hc).star

/-! ## Rebase the symbols and conclude -/

private theorem move (h : Classical P) (ha : P.S q 1 a) (τ : ℝ) :
    P.S (q-1) 1 (rebase τ a - a) := by
  simpa [rebaseRem, rebaseTerm, h.gain] using ha.rebaseRem τ 1

private theorem Match.moveAll (m : Match P s a b c) (τ σ : ℝ) :
    Match P s (rebase τ a) (rebase σ b) (rebase σ c) := by
  refine ⟨m.h, m.a'.rebase τ, m.b'.rebase σ, m.c'.rebase σ, ?_, ?_⟩
  · have h := move m.h m.a' τ
    refine (m.symm.add (h.sub h.conj)).congr ?_
    apply Ev.all; intro; funext z; simp only [Pi.add_apply, Pi.sub_apply, map_sub]; ring
  · have h := (move m.h m.b' σ).add (move m.h m.c' σ).conj
    rw [sub_self] at h
    refine (m.skew.add h).congr ?_
    apply Ev.all; intro; funext z; simp only [Pi.add_apply, Pi.sub_apply, map_sub]; ring

end Skew

open Skew

-- end internal

/-- Polarized skew estimate. Orders 2s on one side, 1 on the other;
a real multiplier inserted in between. Principal hypotheses at symbol
level: a real modulo lower order, b and c skew partners modulo lower order.
The high norm of the multiplier costs the low norm on one input. -/
theorem dom_pdo_skew
    (hR : Ev (P.R = 1)) (hgain : P.gain = 1)
    (s r : ℝ) (hs : 0 ≤ s) (hr : d / 2 + 1 < r)
    (τ σ : ℝ)
    (a b c : ℋ (PDO.Symb d))
    (ha : P.S (2*s) 1 a) (ha' : P.S (2*s-1) 1 (fun z => a z - conj (a z)))
    (hb : P.S 1 1 b) (hc : P.S 1 1 c)
    (hbc : P.S 0 1 (fun z => b z + conj (c z)))
    (f u v : ℋ (D d))
    (hf : Ev ((tor d).Has (max r s) f)) (hreal : Ev (conjD f = f))
    (hu : Ev ((tor d).Has (s + 1) u))
    (hv : Ev ((tor d).Has (s + 1) v)) :
    P.g.Dom
      ((pair (conjD (PDO.op τ a u)) (mulD f (PDO.op σ b v))).re +
       (pair (conjD (PDO.op τ a v)) (mulD f (PDO.op σ c u))).re)
      ((tor d).norm r f * (tor d).norm s u * (tor d).norm s v +
       (tor d).norm (max r s) f *
         ((tor d).norm s u * (tor d).norm (min r s) v +
          (tor d).norm (min r s) u * (tor d).norm s v)) := /-impl-/ by
  have m : Match P s a b c := ⟨⟨hR, hgain⟩, ha, hb, hc, ha', hbc⟩
  refine ((skew0 hs hr (m.moveAll (τ-0) (σ-0)) hf hreal hu hv).congr ?_).congr_right ?_
  · evt [ha.op_rebase τ 0, hb.op_rebase σ 0, hc.op_rebase σ 0] with A B C
    rw [pair0, pair0, A, B, C]
  · apply Ev.all; intro; unfold total toll; ring

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus
