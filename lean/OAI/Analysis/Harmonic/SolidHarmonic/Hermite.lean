module

public import OAI.Analysis.Harmonic.SolidHarmonic.Theory
import OAI.Analysis.VectorCalculus.Identities

/-! # Two-center Hermite interpolation of harmonic gradients

For Paper II CW.h. We only need a linear bound on degree, not the sharp one.
Rather than span by null powers, we use polynomial Cauchy-Kovalevskaya between two
centers in the plane `x=0`.

1. Blend scalar potentials with a (nonharmonic) polynomial cutoff.
2. Correct Laplacian. For `f` of degree `d` solve `Δq=x^m f` by induction on `d`.
   Take a multiple of `x^(m+2) f`; remainder has multiplicity factor `x^(m+1)`
   times a polynomial of degree `d−1`. This solution raises degree by `m+2`
   but also vanishing order at *every* point of the plane by `m+2`.
3. Use VJet/HPoly Taylor theory to package the result.
-/

open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.Analysis.Harmonic

open Set
open scoped ContDiff

namespace SolidHarmonic

noncomputable section

namespace HarmHermite

open scoped FastVector FastNormed FastRealJet

-- Multiplicity ≥ a at p; degree ≤ d.
structure Band (p : R3) (f : R3 → ℝ) (a d : ℤ) : Prop where
  smooth : ContDiff ℝ ω f
  bounds : ∀ (l : List (Fin 3)) x, iteratedPartialDeriv l f x ≠ 0 →
    l.length ≤ d ∧ (x = p → a ≤ l.length)

variable {p : R3} {f g : R3 → ℝ} {a b d e : ℤ}

lemma Band.atPt (h : Band p f a d) {n : WithTop ℕ∞} {x} : ContDiffAt ℝ n f x :=
  h.smooth.contDiffAt.of_le le_top

lemma Band.widen (h : Band p f a d) (ha : b ≤ a := by omega)
    (hd : d ≤ e := by omega) : Band p f b e :=
  ⟨h.smooth, fun l x hx =>
    ⟨(h.bounds l x hx).1.trans hd, fun he => ha.trans ((h.bounds l x hx).2 he)⟩⟩

lemma band_zero : Band p 0 a d :=
  ⟨contDiff_const, fun _ _ h => (h (by simp)).elim⟩

lemma band_const (c : ℝ) : Band p (fun _ => c) 0 0 := by
  refine ⟨contDiff_const, fun l x h => ?_⟩
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l i _ =>
    rw [iteratedPartialDeriv_append, iteratedPartialDeriv_cons,
      iteratedPartialDeriv_nil, show partialDeriv i (fun _ : R3 => c) = 0 from
      funext (partialDeriv_const i c), iteratedPartialDeriv_zero] at h
    exact (h rfl).elim

lemma Band.add (h : Band p f a d) (k : Band p g a d) :
    Band p (f + g) a d := by
  refine ⟨h.smooth.add k.smooth, fun l x e => ?_⟩
  change iteratedPartialDeriv l (fun y => f y + g y) x ≠ 0 at e
  by_cases hx : iteratedPartialDeriv l f x = 0
  · rw [iteratedPartialDeriv_add _ h.atPt k.atPt, hx, zero_add] at e
    exact k.bounds _ _ e
  exact h.bounds _ _ hx

lemma Band.mul (h : Band p f a d) (k : Band p g b e) :
    Band p (f * g) (a + b) (d + e) := by
  refine ⟨h.smooth.mul k.smooth, fun l x hn => ?_⟩
  change iteratedPartialDeriv l (fun y => f y * g y) x ≠ 0 at hn
  rw [iteratedPartialDeriv_mul _ h.atPt k.atPt] at hn
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  rw [← length_pdLeft_add l i, Nat.cast_add]
  obtain ⟨l₁, l₂⟩ := h.bounds _ _ (left_ne_zero_of_mul hi)
  obtain ⟨r₁, r₂⟩ := k.bounds _ _ (right_ne_zero_of_mul hi)
  exact ⟨add_le_add l₁ r₁, fun he => add_le_add (l₂ he) (r₂ he)⟩

lemma Band.smul (c : ℝ) (h : Band p f a d) : Band p (c • f) a d :=
  ((band_const c).mul h).widen

lemma Band.sub (h : Band p f a d) (k : Band p g a d) :
    Band p (f - g) a d := by
  simpa only [neg_one_smul, ← sub_eq_add_neg] using h.add (k.smul (-1))

lemma Band.dif (h : Band p f a d) (i : Fin 3) :
    Band p (partialDeriv i f) (a - 1) (d - 1) := by
  refine ⟨contDiff_partialDeriv h.smooth i le_top, fun l x e => ?_⟩
  have := h.bounds (l ++ [i]) x (by rw [iteratedPartialDeriv_append]; exact e)
  simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one] at this
  exact ⟨le_sub_iff_add_le.mpr this.1, fun he => sub_le_iff_le_add.mpr (this.2 he)⟩

lemma Band.del (h : Band p f a d) :
    Band p (coordLaplacian f) (a - 2) (d - 2) := by
  rw [show coordLaplacian f = partialDeriv 0 (partialDeriv 0 f) +
    partialDeriv 1 (partialDeriv 1 f) + partialDeriv 2 (partialDeriv 2 f) by
    ext x; simp [coordLaplacian, Fin.sum_univ_three]]
  exact ((((h.dif _).dif _).add ((h.dif _).dif _)).add ((h.dif _).dif _)).widen

lemma Band.vanish {n : ℕ} {x} (h : Band p f a d)
    (hn : d < n ∨ x = p ∧ n < a) : iteratedFDeriv ℝ n f x = 0 := by
  apply norm_le_zero_iff.mp
  refine (norm_iteratedFDeriv_le_sum_iteratedPartialDeriv _ h.atPt).trans_eq
    (Finset.sum_eq_zero fun l hl => ?_)
  apply norm_eq_zero.mpr
  by_contra hx
  have := h.bounds l x hx
  rw [mem_pdLists.mp hl] at this
  rcases hn with hn | ⟨he, hn⟩
  · exact hn.not_ge this.1
  · exact hn.not_ge (this.2 he)

def coord (i : Fin 3) (x : R3) := x i

lemma band_coord (i : Fin 3) : Band p (coord i) 0 1 := by
  refine ⟨?_, fun l x h => ?_⟩
  · exact (EuclideanSpace.proj i : R3 →L[ℝ] ℝ).contDiff
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l j _ =>
    let c : ℝ := if i = j then 1 else 0
    rw [iteratedPartialDeriv_append, iteratedPartialDeriv_cons, iteratedPartialDeriv_nil,
      show partialDeriv j (coord i) = fun _ => c from funext (partialDeriv_coord j i)] at h
    have := ((band_const (p := p) c).bounds _ _ h).1
    rw [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
    exact ⟨by omega, fun _ => by omega⟩

lemma Band.zero_at (h : Band p f 0 d) (hp : f p = 0) : Band p f 1 d := by
  refine ⟨h.smooth, fun l x e => ⟨(h.bounds l x e).1, ?_⟩⟩
  rintro rfl
  cases l
  · exact (e hp).elim
  · rw [List.length_cons, Nat.cast_add, Nat.cast_one]
    omega

lemma band_X_pow (hp : p 0 = 0) (n : ℕ) :
    Band p (coord 0 ^ n) n n := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero]; exact band_const 1
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    exact ih.mul ((band_coord 0).zero_at hp)

local notation "X" => coord 0

lemma smooth_X : ContDiff ℝ ω X :=
  (band_coord (p := 0) 0).smooth

lemma partialDeriv_X_mul (i) (hf : ContDiff ℝ ω f) :
    partialDeriv i (X * f) = (if 0 = i then 1 else 0 : ℝ) • f + X * partialDeriv i f := by
  ext x
  change partialDeriv i (fun y => X y * f y) x = _
  rw [partialDeriv_mul _ (smooth_X.differentiable (by simp) _) (hf.differentiable (by simp) _),
    show partialDeriv i X x = _ from partialDeriv_coord i 0 x]
  rfl

lemma coordLaplacian_X_mul (hf : ContDiff ℝ ω f) (x : R3) :
    coordLaplacian (X * f) x = 2 * partialDeriv 0 f x + X x * coordLaplacian f x := by
  have dd (i) : partialDeriv i (partialDeriv i (X * f)) x =
    X x * partialDeriv i (partialDeriv i f) x +
      (if 0 = i then 1 else 0) * (2 * partialDeriv i f x) := by
    have hd : ContDiff ℝ ω (partialDeriv i f) := contDiff_partialDeriv hf i le_top
    rw [partialDeriv_X_mul i hf,
      partialDeriv_add_pi (g := X * partialDeriv i f) _ ((hf.differentiable (by simp) x).const_smul _)
        ((smooth_X.mul hd).differentiable (by simp) x),
      partialDeriv_const_smul_pi, partialDeriv_X_mul _ hd]
    simp only [Pi.smul_apply, Pi.add_apply, Pi.mul_apply, smul_eq_mul]
    ring
  simp [coordLaplacian, dd, Finset.sum_add_distrib, Finset.mul_sum]
  ac_rfl

def tail (m : ℕ) (f : R3 → ℝ) :=
  (2 * (m + 2 : ℝ)) • partialDeriv 0 f + X * coordLaplacian f

lemma coordLaplacian_X_pow_mul (hf : ContDiff ℝ ω f) (x : R3) (m : ℕ) :
    coordLaplacian (X ^ (m + 2) * f) x =
      (m + 2 : ℝ) * (m + 1 : ℝ) * ((X ^ m * f) x) + ((X ^ (m + 1) * tail m f) x) := by
  unfold tail
  induction m generalizing f with
  | zero =>
    rw [show (0 : ℕ) + 2 = 2 from rfl, pow_two, mul_assoc,
      coordLaplacian_X_mul (show ContDiff ℝ ω (X * f) from smooth_X.mul hf),
      partialDeriv_X_mul _ hf, coordLaplacian_X_mul hf]
    simp
    ring
  | succ m ih =>
    rw [show m.succ + 2 = m + 2 + 1 from rfl, pow_succ _ (m + 2), mul_assoc,
      ih (f := X * f) (smooth_X.mul hf), partialDeriv_X_mul _ hf]
    simp only [ite_true, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, Pi.pow_apply,
      smul_eq_mul, coordLaplacian_X_mul hf, Nat.cast_succ]
    ring

lemma Band.coordLaplacian_sub_pi (h : Band p f a d) (k : Band p g b e) :
    coordLaplacian (f - g) = coordLaplacian f - coordLaplacian g :=
  funext fun _ => coordLaplacian_sub h.atPt k.atPt

lemma coordLaplacian_right_inv (n m : ℕ) (f : R3 → ℝ) :
    ∃ g : R3 → ℝ, ∀ (p : R3) (a d : ℤ), p 0 = 0 → d < n → Band p f a d →
      Band p g (a + m + 2) (d + m + 2) ∧ coordLaplacian g = X ^ m * f := by
  induction n generalizing m f with
  | zero =>
    refine ⟨0, fun p a d _ hd h => ⟨band_zero, ?_⟩⟩
    have : f = 0 := by
      ext x
      by_contra hx
      have := (h.bounds [] x hx).1
      simpa using hd.not_ge this
    rw [coordLaplacian_zero, this, mul_zero]
  | succ n ih =>
    obtain ⟨g, hg⟩ := ih (m + 1) (tail m f)
    let c := (m + 2 : ℝ) * (m + 1 : ℝ)
    refine ⟨c⁻¹ • (X ^ (m + 2) * f - g), fun p a d hp hd h => ?_⟩
    have ht : Band p (tail m f) (a - 1) (d - 1) :=
      ((h.dif _).smul _).add ((((band_coord 0).zero_at hp).mul h.del).widen)
    obtain ⟨h₁, h₂⟩ := hg p _ _ hp (by omega) ht
    have hf := (band_X_pow hp (m + 2)).mul h
    refine ⟨(hf.widen.sub h₁.widen).smul _, ?_⟩
    ext x
    refine (coordLaplacian_const_smul c⁻¹ (X ^ (m + 2) * f - g) x).trans ?_
    rw [hf.coordLaplacian_sub_pi h₁, h₂, Pi.sub_apply, coordLaplacian_X_pow_mul h.smooth,
      add_sub_cancel_right]
    exact inv_mul_cancel_left₀ (show c ≠ 0 by unfold c; positivity) _

lemma band_one : Band p 1 0 0 := band_const 1

lemma cutoff (p : R3) (hp : p 2 ≠ 0) (m n : ℕ) :
    ∃ χ, Band 0 χ m ((m : ℤ) + n) ∧ Band p (1 - χ) n ((m : ℤ) + n) := by
  let z := (p 2)⁻¹ • coord 2
  have hz q : Band q z 0 1 := (band_coord _).smul _
  have hw q : Band q (1 - z) 0 1 := band_one.widen.sub (hz q)
  have hz' := (hz 0).zero_at (by simp [z, coord])
  have hw' := (hw p).zero_at (by simp [z, coord, hp])
  induction m generalizing n with
  | zero =>
    refine ⟨1, band_one.widen, ?_⟩
    rw [sub_self]
    exact band_zero
  | succ m hm =>
    induction n with
    | zero =>
      refine ⟨0, band_zero, ?_⟩
      rw [sub_zero]
      exact band_one.widen
    | succ n hn =>
      obtain ⟨a, ha, ha'⟩ := hm (n + 1)
      obtain ⟨b, hb, hb'⟩ := hn
      refine ⟨z * a + (1 - z) * b, (hz'.mul ha).widen.add ((hw 0).mul hb).widen, ?_⟩
      rw [show 1 - (z * a + (1 - z) * b) = z * (1 - a) + (1 - z) * (1 - b) by ring]
      exact ((hz p).mul ha').widen.add (hw'.mul hb').widen

lemma blend (p : R3) (hp : p 2 ≠ 0) (hp₀ : p 0 = 0)
    (m n k : ℕ) (hk : (m : ℤ) + n + d ≤ k)
    (hf : ∀ q, Band q f 0 d) (hg : ∀ q, Band q g 0 d)
    (hf0 : coordLaplacian f = 0) (hg0 : coordLaplacian g = 0) :
    ∃ w, Band 0 w 0 k ∧ coordLaplacian w = 0 ∧ Band 0 (w - f) m k ∧ Band p (w - g) n k := by
  obtain ⟨χ, hχ, hχ'⟩ := cutoff p hp m n
  let u := f + χ * (g - f)
  have hm : Band 0 (u - f) m k := by
    rw [show u - f = χ * (g - f) by unfold u; ring]
    exact (hχ.mul ((hg 0).sub (hf 0))).widen
  have hn : Band p (u - g) n k := by
    rw [show u - g = (1 - χ) * (f - g) by unfold u; ring]
    exact (hχ'.mul ((hf p).sub (hg p))).widen
  have hu : Band 0 u 0 k := by
    rw [← sub_add_cancel u f]
    exact hm.widen.add (hf 0).widen
  have hu' : Band p u 0 k := by
    rw [← sub_add_cancel u g]
    exact hn.widen.add (hg p).widen
  have hm' := hm.del
  have hn' := hn.del
  rw [hu.coordLaplacian_sub_pi (hf 0), hf0, sub_zero] at hm'
  rw [hu'.coordLaplacian_sub_pi (hg p), hg0, sub_zero] at hn'
  obtain ⟨c, hc⟩ := coordLaplacian_right_inv k 0 (coordLaplacian u)
  obtain ⟨hm'', hc'⟩ := hc 0 _ _ rfl (by omega) hm'
  obtain ⟨hn'', -⟩ := hc p _ _ hp₀ (by omega) hn'
  refine ⟨u - c, hu.sub hm''.widen, ?_, ?_, ?_⟩
  · rw [hu.coordLaplacian_sub_pi hm'', hc', pow_zero, one_mul, sub_self]
  · rw [sub_right_comm]
    exact hm.sub hm''.widen
  · rw [sub_right_comm]
    exact hn.sub hn''.widen

variable [HarmTheory]

def atCenter {m : ℕ} (p : R3) (j : VJet m) : R3 → ℝ :=
  fun y => j.potential (-p + y)

lemma pot_band {m : ℕ} (p : R3) (j : VJet m) (q : R3) :
    Band q (atCenter p j) 0 ((m : ℤ) + 1) := by
  unfold atCenter
  have hs : ContDiff ℝ ω j.potential :=
    contDiff_iff_contDiffAt.mpr fun _ => (j.harm_potential _).contDiffAt
  refine ⟨hs.comp (contDiff_const.add contDiff_id),
    fun l x e => ⟨?_, fun _ => Int.natCast_nonneg _⟩⟩
  by_contra h
  apply e
  rw [iteratedPartialDeriv_comp_add_left,
    iteratedPartialDeriv_eq_iteratedFDeriv _ (hs.contDiffAt.of_le le_top),
    VJet.high_deriv_potential _ (by omega)]
  rfl

lemma pot_coordLaplacian {m : ℕ} (p : R3) (j : VJet m) :
    coordLaplacian (atCenter p j) = 0 :=
  funext fun _ =>
    (IsHarmonicAt.comp_add_left (p := -p) (VJet.harm_potential j _)).coordLaplacian_zero

lemma cut_eq {m k : ℕ} {j : VJet m} {J : VJet k}
    (hf : ContDiff ℝ ω f) (hh : ∀ y, IsHarmonicAt f y)
    (he : Band p (f - atCenter p j) (m + 2 : ℕ) d)
    (hJ : J.eval = fun x => grad f (p + x)) :
    VJet.cut m J = j := by
  have ht : VJet.ofScalar m (fun x => f (p + x)) 0 =
      VJet.ofScalar m j.potential 0 := by
    funext i
    rw [VJet.ofScalar, VJet.ofScalar, iteratedFDeriv_comp_add_left, add_zero]
    have h := he.vanish (n := i.1 + 1) (Or.inr ⟨rfl, by omega⟩)
    rw [iteratedFDeriv_sub (hf.of_le le_top)
      ((pot_band p j p).smooth.of_le le_top), Pi.sub_apply] at h
    unfold atCenter at h
    rw [iteratedFDeriv_comp_add_left, neg_add_cancel, sub_eq_zero] at h
    rw [h]
  have hv : J.eval = grad (fun x => f (p + x)) := by
    rw [hJ]
    ext
    simp only [grad_apply, partialDeriv_comp_add_left]
  rw [← VJet.taylor_eval, hv, VJet.taylor_grad _ (.comp_add_left (hh _)),
    ht, ← VJet.taylor_grad _ (VJet.harm_potential j 0), VJet.grad_potential,
    VJet.taylor_eval, VJet.cut_self]

lemma pair {m n k : ℕ} (hk : 2 * (m + n) + 4 ≤ k)
    (hp : p 2 ≠ 0) (hp₀ : p 0 = 0)
    (j : VJet m) (j' : VJet n) :
    ∃ J : VJet k, VJet.cut m J = j ∧ VJet.cut n (VJet.translate p J) = j' := by
  obtain ⟨w, hw, hlap, h, h'⟩ :=
    blend (d := (m : ℤ) + n + 1) p hp hp₀ (m + 2) (n + 2) (k + 1) (by omega)
      (fun q => (pot_band 0 j q).widen) (fun q => (pot_band p j' q).widen)
      (pot_coordLaplacian 0 j) (pot_coordLaplacian p j')
  let J := HPoly.taylor k w 0
  have hh y : IsHarmonicAt w y :=
    ⟨hw.atPt, Filter.Eventually.of_forall (fun x => congrFun hlap x)⟩
  have hj : J.eval = w := by
    funext x
    unfold J
    rw [HPoly.eval_taylor_of_high _ (fun y _ => hh y)
      (funext fun _ => hw.vanish (Or.inl (by omega))), zero_add]
  have hv : (HPoly.grad J).eval = grad w := by rw [← HPoly.grad_eval, hj]
  refine ⟨HPoly.grad J, cut_eq hw.smooth hh h (by simp only [hv, zero_add]),
    cut_eq hw.smooth hh h' ?_⟩
  funext
  rw [VJet.eval_translate, hv]

end HarmHermite

/-- Harmonic velocity jets can be prescribed independently at two points. -/
public theorem VJet.pair_cut_surjective [HarmTheory] {p : R3} {m n k : ℕ}
    (hk : 2 * (m + n) + 4 ≤ k) (hp : p 2 ≠ 0) (hp₀ : p 0 = 0) :
    Function.Surjective (fun j : VJet k => (cut m j, cut n (translate p j))) := by
  rintro ⟨j, j'⟩
  obtain ⟨J, h, h'⟩ := HarmHermite.pair hk hp hp₀ j j'
  exact ⟨J, Prod.ext h h'⟩

end
end SolidHarmonic

end OAI.Analysis.Harmonic
