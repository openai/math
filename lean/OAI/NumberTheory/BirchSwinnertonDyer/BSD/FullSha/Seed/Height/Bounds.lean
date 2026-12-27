module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.Height.Canonical
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.Height.Determinant
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.GeoAPI

/-!
# Batch bounds by a determinant

Assume a system b of degree d with zeros on the abelian variety A only outside a fixed
hyperplane π=0. Use the space V of degree D evaluations on A at a Macaulay threshold D.
As probes we can take evaluations at torsion points; these have controlled heights.
Root evaluations are independent in this degree.
For each coordinate i, degree D monomial multiples of b or π^d give a spanning family
of V easy on the probes; simultaneous multiples of 0 or X_i^d have their values on
the roots scaled by (X_i/π)^d. Thus the paired-columns determinant lemma applies.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.Height

open Common P2
open MvPolynomial Module

open P2.Pole hiding H eval
open P2.Pole.VectorGrowth

variable {A : Surface} {d D : ℕ}

private lemma root_cut (b : Batch A d) : Cut A d b.roots := by
  refine ⟨Set.range b.f, ?_, ?_⟩
  · rintro _ ⟨i,rfl⟩; exact b.hom _
  · intro x z hz
    simpa using b.mem_roots hz

private lemma tors_detect (u : H A D)
    (h : ∀ x, ht A x = 0 → u.val x = 0) : u = 0 := by
  obtain ⟨f,hf,he⟩ := u.property
  have e (x : A.Pt) : f.eval (A.coords x) = u.val x := by
    rw [← val_apply]; exact congrFun he _
  let Z := {x | f.eval (A.coords x) = 0}
  have hz : Cut A D Z := by
    refine ⟨{f},by simpa,?_⟩
    intro x z hx
    simpa [Z] using eval_coords_iff hf (A.coords_spec x) hx
  obtain ⟨C⟩ := cutFacts A
  have all : Z = Set.univ := C.tors hz (by
    rintro x ⟨n,hn,hx⟩
    exact (e x).trans (h _ (ht_tors A hn hx)))
  refine Subtype.ext (funext fun x => (e x).symm.trans ?_)
  exact show x ∈ Z by rw [all]; trivial

private lemma fits_small {f : Poly A.I} (hf : f.IsHomogeneous d)
    {R : ℝ} (hs : Small R f) (z : A.I → Qbar) :
    (d • vecGrowth z + (R + A.n * (d : ℝ)) • Pole.H).Fits (f.eval z) := by
  rw [add_smul]
  have hlog : Real.log f.support.card ≤ A.n * (d : ℝ) := by
    apply log_nat_le (by positivity)
    rw [Real.exp_nat_mul]
    apply le_trans _ (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp d) _)
    have h := (card_support_le hf).trans (Index.card_le _)
    rw [Fintype.card_fin] at h
    exact_mod_cast h
  refine (fits_eval z hf (p := R • Pole.H) hs).mono ?_
  have := Pole.H_nonneg
  gcongr

private lemma fits_multiply {f : Poly A.I} {p : Pole} {x : A.Pt}
    (hf : (d • vecGrowth (A.coords x) + p).Fits (f.eval (A.coords x)))
    (m : A.I →₀ ℕ) (hm : m.degree + d = D) :
    (D • vecGrowth (A.coords x) + p).Fits (val A (monomial m 1 * f) x) := by
  rw [← hm, add_smul, add_assoc, val_apply, map_mul]
  exact (fits_monomial _ rfl).mul hf

private abbrev Probe (A : Surface) := {x : A.Pt // ht A x = 0}

private def purse (D : ℕ) (p : Pole) (t : Probe A) :=
  D • vecGrowth (A.coords t.val) + p

section pairs

variable (E : Equations A) (b : Batch A d) (F : Poly A.I) (hF : F.IsHomogeneous 1)
    (ne : ∀ x ∈ b.roots, F.eval (A.coords x) ≠ 0)
    (p : Pole) (hp : 0 ≤ p)
    (hf : ∀ i z, (d • vecGrowth z + p).Fits ((b.f i).eval z))
    (hpow : ∀ z, (d • vecGrowth z + p).Fits ((F^d).eval z))

private def ratio (i : A.I) (x : b.roots) :=
  (A.coords x.val i / F.eval (A.coords x.val)) ^ d

include hF ne hp hf hpow

private lemma paired_span (i : A.I) :
    ⊤ ≤ Submodule.span Qbar
      {u : H A (bound E d) |
        (∀ t : Probe A, (purse (bound E d) p t).Fits (u.val t.val)) ∧
        ∃ v : H A (bound E d),
          (∀ x : b.roots, v.val x.val = ratio b F i x * u.val x.val) ∧
          ∀ t : Probe A, (purse (bound E d) p t).Fits (v.val t.val)} := by
  let V := H A (bound E d)
  have hF' : (F^d).IsHomogeneous d := by simpa using hF.pow d
  have red (W : Submodule Qbar V) (h : V ≤ W.map V.subtype) : ⊤ ≤ W := by
    intro u _
    obtain ⟨v,hv,hvu⟩ := h u.property
    rwa [← Subtype.ext hvu]
  apply red
  refine generation E (D := bound E d) (by unfold bound; omega)
    (fun n f => n = d ∧ (f ∈ Set.range b.f ∨ f = F ^ d))
    ?_ ?_ _ ?_
  · rintro _ _ ⟨rfl,(⟨k,rfl⟩|rfl)⟩
    · exact ⟨b.hom _,by unfold bound; omega⟩
    exact ⟨hF',by unfold bound; omega⟩
  · intro x
    by_cases hx : ∀ k, (b.f k).eval (A.coords x) = 0
    · exact ⟨d,F^d,⟨rfl,.inr rfl⟩,by rw [map_pow]; exact pow_ne_zero _ (ne x hx)⟩
    obtain ⟨k,hk⟩ := not_forall.mp hx
    exact ⟨d,b.f k,⟨rfl,.inl ⟨k,rfl⟩⟩,hk⟩
  · rintro n f ⟨en,he⟩ m hm
    subst n
    have makes (g : Poly A.I) (hg : g.IsHomogeneous d) :
        val A (monomial m 1 * g) ∈ V := by
      apply val_mem
      rw [← hm]
      exact (hom_monomial rfl _).mul hg
    rcases he with ⟨k,rfl⟩|rfl
    · refine ⟨⟨_,makes _ (b.hom k)⟩, Submodule.subset_span ?_,rfl⟩
      refine ⟨fun t => fits_multiply (hf k _) m hm,0,fun x => ?_,fun _ => Fits.zero _⟩
      change 0 = _ * val A _ _
      rw [val_apply, map_mul, x.property k, mul_zero, mul_zero]
    · refine ⟨⟨_,makes _ hF'⟩, Submodule.subset_span ?_,rfl⟩
      refine ⟨fun t => fits_multiply (hpow _) m hm, ⟨_,makes _ (isHomogeneous_X_pow i d)⟩,?_,?_⟩
      · intro x
        change val A _ _ = _ * val A _ _
        rw [val_apply, val_apply, map_mul, map_mul, map_pow, map_pow, eval_X,
          mul_left_comm (ratio ..), ratio, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ (ne _ x.property))]
      · intro t
        apply fits_multiply _ _ hm
        rw [map_pow, eval_X]
        exact ((vecGrowth_fits _ i).pow d).mono (le_add_of_nonneg_right hp)

omit hF hp hf hpow in
private lemma ratio_bound (x : b.roots) :
    d * naive A x.val ≤ ∑ i, hgt (ratio b F i x) := by
  let w := (F.eval (A.coords x.val))⁻¹ • A.coords x.val
  have hw : A.Coords x.val w := (A.coords_spec _).smul (inv_ne_zero (ne _ x.property))
  let q := ∑ i, (growth (ratio b F i x))⁺
  have h : d • vecGrowth w ≤ q.pin := by
    refine vec_le_of_fits_pow w hw.ne_zero d q fun i => ?_
    have e : w i ^ d = ratio b F i x := by rw [ratio, div_eq_inv_mul]; rfl
    rw [e]
    exact (fits_posPart_growth _).mono
      (Finset.single_le_sum (f := fun i => (growth (ratio b F i x))⁺)
        (fun _ _ => posPart_nonneg _) (Finset.mem_univ i))
  have hq : 0 ≤ q := Finset.sum_nonneg (fun _ _ => posPart_nonneg _)
  rw [naive_eq A hw, ← width_nsmul]
  exact (width_le_width (h.trans (pin_le hq))).trans_eq (width_sum ..)

private lemma naive_bound [Fintype b.roots] (R L : ℝ)
    (hr : ∀ t : Probe A, (purse (bound E d) p t).pin.width ≤ R)
    (hL : Real.log 2 ≤ L) (hn : (finrank Qbar (H A (bound E d)) : ℝ) ≤ Real.exp L) :
    (d : ℝ) * ∑ x : b.roots, naive A x.val ≤
      A.n * (finrank Qbar (H A (bound E d)) * (R + 4 * L)) := by
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (fun x _ => ratio_bound b F ne x)).trans ?_
  rw [Finset.sum_comm]
  let S := (finrank Qbar (H A (bound E d)) * (R + 4 * L))
  rw [show _ * S = ∑ _i : A.I, S by simp [Surface.I]]
  refine Finset.sum_le_sum fun i _ => ?_
  exact paired_bound (fun t : Probe A => ev A _ t.val) (fun x : b.roots => ev A _ x.val)
    (ratio b F i) _ R L
    (fun u h => tors_detect u (fun x hx => h ⟨x,hx⟩))
    (independent E (root_cut b) F hF ne)
    hr hL hn (paired_span E b F hF ne p hp hf hpow i)

end pairs

private lemma exp_budget (k g : ℕ) (B : ℝ) (hb : 1 ≤ B) :
    Real.log 2 ≤ ((k:ℝ) + 1 + g) * B ∧
      k * B ^ g ≤ Real.exp (((k:ℝ) + 1 + g) * B) := by
  have hb0 : 0 ≤ B := by positivity
  constructor
  · have : 1 ≤ ((k:ℝ) + 1 + g) * B := one_le_mul_of_one_le_of_one_le (by linarith) hb
    exact (Real.log_le_sub_one_of_pos (by norm_num)).trans (by linarith)
  rw [add_mul, Real.exp_add, Real.exp_nat_mul]
  have h₁ : (k:ℝ) ≤ Real.exp (((k:ℝ)+1)*B) := by
    nlinarith [Real.add_one_le_exp (((k:ℝ)+1)*B), Nat.cast_nonneg (α := ℝ) k]
  have h₂ : B ≤ Real.exp B := by linarith [Real.add_one_le_exp B]
  gcongr

private lemma apply_naive (E : Equations A)
    (c : ℝ) (c0 : 0 ≤ c) (hc : ∀ t : Probe A, naive A t.val ≤ c)
    (F : Poly A.I) (hF : F.IsHomogeneous 1) (S : ℝ) (s0 : 1 ≤ S) (hs : Small S F)
    (hd : 0 < d) (b : Batch A d) [Fintype b.roots]
    (ne : ∀ x ∈ b.roots, F.eval (A.coords x) ≠ 0)
    (B : ℝ) (hb : (d:ℝ) ≤ B) (hf : ∀ i, Small B (b.f i)) :
    let R := (bound E 1 : ℝ) * c + (S + A.n)
    let L := (cost E : ℝ) + 1 + A.g
    (d : ℝ) * ∑ x : b.roots, naive A x.val ≤
      (A.n * cost E * (R + 4 * L) : ℝ) * (d:ℝ)^A.g * B := by
  intro R L
  have hb1 : 1 ≤ B := (by exact_mod_cast hd : (1:ℝ) ≤ d).trans hb
  have hb0 : 0 ≤ B := by positivity
  have hs0 : 0 ≤ S := by positivity
  have hn : (finrank Qbar (H A (bound E d)) : ℝ) ≤ (cost E : ℝ) * (d:ℝ)^A.g := by
    exact_mod_cast cost_bound E hd le_rfl
  obtain ⟨hl,he⟩ := exp_budget (cost E) A.g B hb1
  let p := ((S + A.n) * B) • Pole.H
  refine (naive_bound E b F hF ne p (smul_nonneg (by positivity) Pole.H_nonneg) ?_ ?_
    (R * B) (L * B) ?_ hl (hn.trans (le_trans (by gcongr) he))).trans ?_
  · intro i z
    refine (fits_small (b.hom i) (hf i) z).mono ?_
    unfold p
    rw [add_mul]
    have h := Pole.H_nonneg
    have : B ≤ S * B := le_mul_of_one_le_left hb0 s0
    gcongr
  · intro z
    rw [map_pow]
    refine ((fits_small hF hs z).pow d).mono ?_
    rw [one_smul, Nat.cast_one, mul_one, smul_add]
    unfold p
    refine add_le_add le_rfl ?_
    rw [← Nat.cast_smul_eq_nsmul ℝ, ← mul_smul, mul_comm (d:ℝ)]
    exact smul_le_smul_of_nonneg_right (by gcongr) Pole.H_nonneg
  · intro t
    unfold purse p R
    rw [pin_add, pin_nsmul, (isPin_vecGrowth _).pin_eq, pin_smul, isPin_H.pin_eq, width_add,
      width_nsmul, width_smul, width_H, mul_one, add_mul (_ * c), mul_right_comm _ c]
    refine add_le_add (mul_le_mul ?_ (hc t) (naive_nonneg _ _) (by positivity)) le_rfl
    unfold bound
    push_cast
    rw [one_mul, add_mul, mul_comm (d:ℝ)]
    exact add_le_add (le_mul_of_one_le_right (by positivity) hb1) (by gcongr)
  · calc
      _ ≤ A.n * (((cost E : ℝ) * (d:ℝ)^A.g) * (R * B + 4 * (L * B))) := by
        have : 0 ≤ R := by unfold R; positivity
        have : 0 ≤ L := by unfold L; positivity
        gcongr
      _ = _ := by ring

lemma batch_bounds (A : Surface) (P : Projection A) :
    ∃ C : ℕ, ∀ d : ℕ, 0 < d → ∀ b : Batch A d, b.Regular P →
      b.roots.Finite ∧ b.roots.ncard ≤ C * d^A.g ∧
      ∀ B : ℝ, (d : ℝ) ≤ B → (∀ i, Small B (b.f i)) →
        (d : ℝ) * ∑ᶠ x : b.roots, ht A x.val ≤ (C : ℝ) * (d : ℝ)^A.g * B := by
  obtain ⟨c,hc⟩ : ∃ c, ∀ x, |ht A x - naive A x| ≤ c :=
    let ⟨c,h⟩ := ht_cmp A
    ⟨c, fun x => h x _ (A.coords_spec x)⟩
  have c0 := (abs_nonneg _).trans (hc 0)
  have hc' (t : Probe A) : naive A t.val ≤ c := by
    have := abs_le.mp (hc t.val)
    rw [t.property] at this
    linarith
  obtain ⟨S,s0,hs⟩ : ∃ S, 1 ≤ S ∧ Small S (P.π 0) :=
    let ⟨_,h⟩ := P.small 0
    ⟨_,le_max_left 1 _,h.mono (le_max_right ..)⟩
  obtain ⟨E⟩ := equations A
  let R := (bound E 1 : ℝ) * c + (S + A.n)
  let L := (cost E : ℝ) + 1 + A.g
  let M := (A.n * cost E * (R + 4 * L) : ℝ)
  obtain ⟨C,hC⟩ := exists_nat_gt (max (cost E : ℝ) (M + cost E * c))
  have ⟨hc₁,hc₂⟩ := max_le_iff.mp hC.le
  refine ⟨C,fun d hd b reg => ?_⟩
  have ne := fun x hx => reg hx (A.coords_spec x)
  have hf := cut_finite (root_cut b) _ (P.hom 0) ne
  have hn := (card_le E (root_cut b) hf).trans (cost_bound E hd le_rfl)
  refine ⟨hf, hn.trans (Nat.mul_le_mul_right _ (by exact_mod_cast hc₁)), fun B hb h => ?_⟩
  let := hf.fintype
  have hb0 : 0 ≤ B := (Nat.cast_nonneg _).trans hb
  have en : (Fintype.card b.roots : ℝ) ≤ (cost E : ℝ) * (d:ℝ)^A.g := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at hn
    exact_mod_cast hn
  rw [finsum_eq_sum_of_fintype]
  calc
    _ ≤ (d:ℝ) * ∑ x : b.roots, (naive A x.val + c) := by
      gcongr with x
      linarith [(abs_le.mp (hc x.val)).2]
    _ ≤ M * (d:ℝ)^A.g * B + B * ((cost E * (d:ℝ)^A.g) * c) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_add]
      refine add_le_add (apply_naive E c c0 hc' _ (P.hom 0) S s0 hs hd b ne B hb h) ?_
      gcongr
    _ = (M + cost E * c) * (d:ℝ)^A.g * B := by ring
    _ ≤ _ := by gcongr

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.Height
