module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Strip.BornBand
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRadTorus
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRadL2 -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.SobFourierRegT

-- internal

/-!
# Strip algebra

The class of regular fields subject to the rectangular spectral constraint
of a `Fourth.Strip`, at any longitudinal frequency center. Stable under
addition, differentiation, multiplication (adding centers) etc.
See `Rad.Spectrum` for the power spectrum calculus.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Strip

set_option autoImplicit false

open Torus
open scoped ComplexConjugate

variable (S : Strip)

/-- Coordinate exponents, with t-cost assigned. -/
@[expose] def cost (t : ℝ) (i : Fin 4) : ℝ :=
  if i = 0 then S.w else if i = 1 then t else S.q

lemma cost_u (t : ℝ) : S.cost t 0 = S.w := rfl
lemma cost_t (t : ℝ) : S.cost t 1 = t := rfl
lemma cost_y (t : ℝ) (i : Fin 2) : S.cost t i.succ.succ = S.q := by
  rfl

/-- Coordinate rates, with t-cost exponent assigned. -/
@[expose] def rates (t : ℝ) : ℋ (Fin 4 → ℝ) :=
  fun i => S.K.val ^ S.cost t i

lemma m_pos : 0 < S.m := lt_of_lt_of_le S.dpos S.dle

variable {S} {t t' : ℋ ℝ} {ξ ξ' : ℋ (X 4)}

/-- Change the center and frequency on an exceptional set. -/
lemma Rect.congr (h : S.Rect t ξ) (ht : Ev (t = t')) (he : Ev (ξ = ξ')) :
    S.Rect t' ξ' := /-impl-/
  ⟨h.u.congr (by evt [he]; rw [he]), h.t.congr (by evt [he, ht]; rw [he, ht]),
   fun i => (h.y i).congr (by evt [he]; rw [he])⟩

lemma Rect.add (h : S.Rect t ξ) (h' : S.Rect t' ξ') :
    S.Rect (t+t') (ξ+ξ') := /-impl-/
  ⟨h.u.add h'.u, (h.t.add h'.t).congr (by evt []; rw [Pi.add_apply]; abel),
    fun i => (h.y i).add (h'.y i)⟩

lemma Rect.neg (h : S.Rect t ξ) : S.Rect (-t) (-ξ) := /-impl-/
  ⟨h.u.neg, h.t.neg.congr (by evt []; rw [Pi.neg_apply]; abel), fun i => (h.y i).neg⟩

lemma rect_zero : S.Rect 0 0 := /-impl-/
  ⟨.zero, by simp only [Pi.zero_apply, sub_self]; exact .zero, fun _ => .zero⟩

lemma Rect.coord (h : S.Rect t ξ) (ht : S.K.Bd S.m t) (i : Fin 4) :
    S.K.Bd (S.cost S.m i) (ξ i) := /-impl-/ by
  cases i using Fin.cases with
  | zero => exact h.u
  | succ i =>
    cases i using Fin.cases with
    | zero =>
      exact ((h.t.mono (sub_le_self _ S.dpos.le)).add ht).congr (by
        evt []; rw [sub_add_cancel]; rfl)
    | succ i => rw [cost_y]; exact h.y i

lemma Rect.mag (h : S.Rect S.τ ξ) : S.K.Mag S.m (ξ 1) := /-impl-/ by
  have hlo : ¬ S.K.Lo S.m (ξ 1 - S.τ) :=
    fun hlo => (sub_lt_self _ S.dpos).not_ge (hlo.le h.t)
  exact (S.hτ.add hlo).congr (by evt []; abel)

lemma Rect.cap (h : S.Rect S.τ ξ) : S.K.Bd S.w ξ := /-impl-/
  .pi (Fin.cases h.u (Fin.cases (h.mag.1.mono (S.mq.trans S.qw)) (fun i => (h.y i).mono S.qw)))

variable {f g : ℋ (X 4 → ℂ)}

lemma In.on_spec (h : S.In t f) {k : ℋ (Z 4)} (hk : S.K.Spec f k) : S.Rect t (lat k) := /-impl-/
  h.rect k hk

lemma In.congr (h : S.In t f) (he : Ev (f = g)) : S.In t g := /-impl-/ by
  refine ⟨h.reg.congr he, fun k hk => h.on_spec ?_⟩
  exact Scale.Spec.congr hk (by evt [he]; exact he.symm) (by evt []; rfl)

lemma In.zero : S.In t (fun _ => 0) := /-impl-/
  ⟨.zero, fun _ hk => (Scale.not_spec_zero hk).elim⟩

lemma mult_const {z : ℋ ℂ} (h : S.K.Modt z) : S.Mult (fun _ => z) := /-impl-/ by
  refine ⟨.const h, fun k hk => rect_zero.congr (by evt []; rfl) ?_⟩
  evt [Scale.Spec.of_const hk] with hk; rw [hk, lat_zero]

lemma In.add (h : S.In t f) (h' : S.In t g) : S.In t (f+g) := /-impl-/
  ⟨h.reg.add h'.reg, fun _ hk =>
    (Scale.Spec.of_add hk h.reg h'.reg).elim h.on_spec h'.on_spec⟩

lemma In.neg (h : S.In t f) : S.In t (-f) := /-impl-/
  ⟨h.reg.neg, fun _ hk => h.on_spec (Scale.Spec.of_neg hk)⟩

lemma In.sub (h : S.In t f) (h' : S.In t g) : S.In t (f-g) := /-impl-/ by
  simpa only [sub_eq_add_neg] using h.add h'.neg

lemma In.mul_add (h : S.In t f) (h' : S.In t' g) : S.In (t+t') (f*g) := /-impl-/ by
  refine ⟨h.reg.mul h'.reg, ?_⟩
  intro k hk
  obtain ⟨i, hi, hi'⟩ := Scale.Spec.of_mul hk h.reg h'.reg
  apply ((h.on_spec hi).add (h'.on_spec hi')).congr (by evt []; rfl)
  evt []; rw [← lat_add, add_sub_cancel]

lemma In.mul (h : S.Mult f) (h' : S.In t g) : S.In t (f*g) := /-impl-/ by
  simpa only [zero_add] using h.mul_add h'

lemma In.mul_right (h : S.In t f) (h' : S.Mult g) : S.In t (f*g) := /-impl-/ by
  simpa only [add_zero] using h.mul_add h'

lemma In.smul (h : S.In t f) {z : ℋ ℂ} (hz : S.K.Modt z) : S.In t (z • f) := /-impl-/
  (mult_const hz).mul h

lemma In.conj (h : S.In t f) : S.In (-t) (fun x => conj (f x)) := /-impl-/ by
  refine ⟨h.reg.conj, ?_⟩
  intro k hk
  apply (h.on_spec (Scale.Spec.of_conj hk)).neg.congr (by evt []; rfl)
  evt []; rw [lat_neg, neg_neg]

lemma In.pd (h : S.In t f) (i : Fin 4) : S.In t (pd i f) := /-impl-/
  ⟨h.reg.pd i, fun _ hk => h.on_spec (Scale.Spec.of_pd hk h.reg)⟩

lemma In.pds (h : S.In t f) (w : List (Fin 4)) : S.In t (pds w f) := /-impl-/
  ⟨h.reg.pds w, fun _ hk => h.on_spec (Scale.Spec.of_pds hk h.reg)⟩

lemma In.finsetSum {ι : Type*} {s : ℋ (Finset ι)} {f : ℋ (ι → X 4 → ℂ)}
    (hs : S.K.Modt (Nat.cast (R := ℝ) s.card))
    (hf : ∀ i : ℋ ι, Ev (i ∈ s) → S.In t (f i)) :
    S.In t (∑ i ∈ s, f i) := /-impl-/ by
  constructor
  · simpa only [← Finset.sum_apply] using
      Scale.RegT.finsetSum (f := f) hs (fun i hi => (hf i hi).reg)
  · intro k hk
    obtain ⟨i, hi, hs⟩ := Scale.Spec.of_sum hk hs (fun i hi => (hf i hi).reg)
    exact (hf i hi).on_spec hs

lemma In.sum {ι : Type*} [Fintype ι] {f : ℋ (ι → X 4 → ℂ)}
    (hf : ∀ i : ι, S.In t (f i)) :
    S.In t (∑ i, f i) := /-impl-/ by
  rw [← Finset.sum_fn]
  exact Finset.sum_induction _ (S.In t) (fun _ _ => In.add) In.zero (fun i _ => hf i)

/-- Bernstein bound on the strip. -/
lemma In.sym (h : S.In t f) (ht : S.K.Bd S.m t)
    {b : ℝ} (hb : S.K.SupT b f) (x : ℋ (X 4)) :
    S.K.g.Sym ⊤ f x (S.rates S.m) (S.K.val ^ b) := /-impl-/
  h.reg.sym hb _ (fun _ hk i => (h.on_spec hk).coord ht i) x

/-- Coarse Bernstein estimate with the largest strip exponent. -/
lemma In.sup_of_l2 (h : S.Band f) {a} (hb : S.K.L2T a f) :
    S.K.SupT (a + 2*S.w) f := /-impl-/
  (hb.sup h.reg ((S.m_pos.le.trans S.mq).trans S.qw) (fun _ hk => (h.on_spec hk).cap)).mono
    (by push_cast; apply le_of_eq; ring)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Strip
