module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Audit.Fee
public import OAI.NumberTheory.Langlands.FinPlace.PrimeWeight
public import OAI.Combinatorics.Langlands.Pi

/-!
# Weighted portrait on sectors above a prime
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp

open Filter ArithmeticIntersections
open Arith (Excess Coherent Complete)


namespace Audit

open Combinatorics.Langlands

section
variable {R : Arith}

/-- Prefix cut through d in window [l,D]. -/
def needle (v : R.Place) (A : R.Bundle) (l D d) :=
  (v.slide l d l D A.obj).range
end

/-- Prefix laws needed here; to be supplied by window APIs. -/
class NeedleAPI : Prop where
  mono {R : Arith} (v : R.Place) (A : R.Bundle) {l D d d' : ℝ} :
    l ≤ d → d ≤ d' → d' ≤ D → needle v A l D d ≤ needle v A l D d'
  vol {R : Arith} (v : R.Place) (s : Arith.Specialization v) [s.Good]
    (A : R.Bundle) {l D d} : l ≤ d → d ≤ D → ∀ x,
      rk (needle v A l D d ⊓ s.sp l D A x) = v.weight * (d-l) * rk x
  bot {R : Arith} (v : R.Place) (A : R.Bundle) {l D} :
    l ≤ D → needle v A l D l = ⊥
  top {R : Arith} (v : R.Place) (A : R.Bundle) {l D} :
    l ≤ D → needle v A l D D = ⊤
  transfer {R : Arith} (v : R.Place) (s : Arith.Specialization v) [s.Good]
    (A : R.Bundle) {l D x y} : l ≤ x → x ≤ y → y ≤ D → ∀ {U V},
      s.sp x y A U ≤ s.sp x y A V →
      needle v A l D y ⊓ s.sp l D A U ≤ needle v A l D x ⊔ s.sp l D A V

variable {B : Base} (A : B.R.Bundle) (F : LField) (p : Nat.Primes)

abbrev prism (d) :=
  (v : FinPlace.placesOver F p) → Sb ((pt B v.1).reduce 0 d A.obj)

variable {T H : ℝ}

variable [B.Regular] [Excess B.R] [∀ v : B.R.Place, v.canSpec.Good]
variable [Coherent B.R] [Complete B.R] [Arith.IsDense B.R] [NeedleAPI]

omit [NeedleAPI] in
private lemma total : ∑ v : FinPlace.placesOver F p, v.val.toPlace.weight = 1 :=
  (Finset.sum_attach (FinPlace.placesOver F p) (fun v => v.toPlace.weight)).trans (FinPlace.sum_weight_placesOver ..)

def portrait (hT : 0 ≤ T) (hH : 0 ≤ H) :
    Portrait A.Cut (prism A F p (H*T)) T H where
  sp x v := sp A v.1 (H*T) x
  mono _ _ h v := Arith.Specialization.sp_mono _ _ _ _ h

  pre t v := needle (pt B v.1) A 0 (H*T) (H*t)
  ord a b c v := NeedleAPI.mono _ _ (mul_nonneg hH a)
    (mul_le_mul_of_nonneg_left b hH) (mul_le_mul_of_nonneg_left c hH)
  bot := by simp
  length x := by
    rw [rk_pi]
    simp only [sp,pt,Arith.Specialization.rk_sp, Base.Regular.weight,
      Arith.width,sub_zero,max_eq_left (mul_nonneg hH hT), ←Finset.sum_mul]
    rw [total]
    ring
  vol {t} a b x := by
    rw [rk_pi]
    simp only [Pi.inf_apply,sp,pt,
      NeedleAPI.vol _ _ _ (mul_nonneg hH a) (mul_le_mul_of_nonneg_left b hH),
      Base.Regular.weight,sub_zero, ←Finset.sum_mul]
    rw [total]
    ring

omit [B.R.Excess] [B.R.Coherent] [B.R.IsDense] in
lemma excess (hT : 0 ≤ T) (hH : 0 ≤ H) (x y) :
    (portrait A F p hT hH).excess x y =
      ∑ v ∈ FinPlace.placesOver F p, loss A v (H*T) x y := by
  rw [Portrait.excess, rk_pi, rk_pi, ←Finset.sum_sub_distrib]
  exact Finset.sum_attach _ (fun v => loss A v (H*T) x y)

variable (hT : 0 ≤ T) {E : ℝ → A.Cut} (he : Antitone E)

def plate (hT : 0 ≤ T) (he : Antitone E) :
    Plate (fun n => prism A F p (rise n * T)) T E where
  nonneg := hT
  anti := he
  frame n := portrait A F p hT (rise_pos n).le
  exact := exact_of_dense _ hT A.dense fun _ hx _ hy =>
    ⟨_,fun _ => (excess ..).le.trans (sum_loss A _ _ hx hy)⟩

lemma plate_super {t} (a : 0 ≤ t) (b : t ≤ T) (X Y : ℕ → A.Cut)
    (h : ∀ n (v : FinPlace F), v.p = p → loss A v (rise n*T) (X n) (Y n) = 0) :
    let f Z := (plate A F p hT he).pressure.f Z t
    f X + f Y ≤ f (X ⊓ Y) + f (X ⊔ Y) := by
  let r := plate A F p hT he
  refine ((r.speed X a b).add (r.speed Y a b)).le
    ((r.speed (X ⊓ Y) a b).add (r.speed (X ⊔ Y) a b)) (fun n => ?_)
  have zero : (r.frame n).excess (X n) (Y n) = 0 :=
    (excess A F p hT (rise_pos n).le _ _).trans
      (Finset.sum_eq_zero fun v hv => h n v (by simpa only [FinPlace.mem_placesOver] using hv))
  simpa [zero] using (r.frame n).see_super E (X n) (Y n) t

variable {F} in
def shade (v : FinPlace F) (T H : ℝ) (E : ℝ → A.Cut) :=
  ⨆ x, ⨆ (_ : 0 ≤ x), ⨆ (_ : x ≤ T),
    needle (pt B v) A 0 (H*T) (H*x) ⊓ sp A v (H*T) (E x)

lemma plate_paid (X : ℕ → A.Cut)
    {t} (a : 0 ≤ t) (b : t ≤ T)
    (h : ∀ v : FinPlace F, v.p = p → ∀ᶠ n in atHigh,
      needle (pt B v) A 0 (rise n*T) (rise n*t) ⊓ sp A v (rise n*T) (X n)
        ≤ shade A v T (rise n) E) :
    (plate A F p hT he).pressure.f X t = t * bulk X := by
  refine Plate.paid _ _ a b (eventually_all.mpr fun v => ?_)
  refine (h v.val (by simpa only [FinPlace.mem_placesOver] using v.2)).mono
    (fun n hn => hn.trans ?_)
  exact iSup_le fun _ => iSup_le fun a => iSup_le fun b =>
    (portrait A F p hT (rise_pos n).le).pre_lit E a b v

variable (q : Nat.Primes) {E' : ℝ → A.Cut} (he' : Antitone E')

/-- Submodularity after subtracting both pressures. -/
lemma submod_pair (ne : p ≠ q) {X Y} (h : Fin A X) (k : Fin A Y) :
    let f Z := fee A Z - ((plate A F p hT he).pressure.f Z T +
      (plate A F q hT he').pressure.f Z T)
    f (X ⊓ Y) + f (X ⊔ Y) ≤ f X + f Y := by
  let P := plate A F p hT he
  let Q := plate A F q hT he'
  have speed (Z) (g : Fin A Z) := g.2.sub ((P.pace Z).add (Q.pace Z))
  refine ((speed _ (h.inf k)).add (speed _ (h.sup k))).le
    ((speed _ h).add (speed _ k)) fun n => ?_
  classical
  have d : Disjoint (FinPlace.placesOver F p) (FinPlace.placesOver F q) := by
    rw [Finset.disjoint_left]
    simp only [FinPlace.mem_placesOver]
    exact fun _ a b => ne (a.symm.trans b)
  have g := sum_loss A (FinPlace.placesOver F p ∪ FinPlace.placesOver F q)
    (fun _ => rise n*T) (h.1 n) (k.1 n)
  rw [Finset.sum_union d,← excess _ _ _ hT (rise_pos n).le,
    ← excess _ _ _ hT (rise_pos n).le] at g
  change (P.frame n).excess _ _ + (Q.frame n).excess _ _ ≤ _ at g
  simp only [Pi.inf_apply,Pi.sup_apply]
  linarith only [g,(P.frame n).see_super E (X n) (Y n) T,
    (Q.frame n).see_super E' (X n) (Y n) T]

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Audit
