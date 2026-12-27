module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Twice.Kappa

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Twice.Lantern

open Common BSDSpec.P8.VII


variable {R : Type} [CommRing R]

def cubic (h s t r : R) :=
  4*s^3 + 4*s^2*t + 4*s*t^2 + 2*s*t*r + 2*t^3 + 4*t*r^2
  + h*(-(4*s*t) + 2*s*r - 3*t^2 + 4*t*r + h*(4*s + 2*t + 4*r + 3*h))

theorem S_cubic (h s t r : R) :
    S ![h,s,t,r] = (s*r-t^2)^2 - h*cubic h s t r := by
  simp [cubic, S, surfaceForm]
  grobner

section Gram
open PairPt Polynomial
variable (s t r : R)
def μ := r+s^3-s*t+s+1
def ν := 1-t*(s^2-t+1)-s*(r+s*t)
def ω := 1+t*(r+s*t)

theorem discr : S ![1,s,t,r] = ν s t r ^ 2 - 4 * μ s t r * ω s t r := by
  simp [S, surfaceForm, ν, μ, ω]
  grobner

end Gram

section
open PairPt Polynomial
variable (p : PairPt R)

local notation "s" => p.s
local notation "t" => p.t
local notation "a" => p.a
local notation "b" => p.b
local notation "r" => fourth p

theorem gram : a^2 = μ s t r ∧ 2*a*b = ν s t r ∧ b^2 = ω s t r := by
  nontriviality R
  have e : quintic R - p.v^2 =
      p.u * (lin (3*s^2 - 2*t + 1) (-r - 3*s*t) + p.u*(X+C (2*s))) +
      lin (ν s t r - 2*a*b) (ω s t r - b^2) := by
    unfold quintic v u quad lin ν ω fourth
    simp only [map_add, map_mul, map_sub, map_neg, map_pow, map_one, map_ofNat]
    grobner
  have h := p.divides
  rw [e, dvd_add_right (dvd_mul_right _ _), ← modByMonic_eq_zero_iff_dvd p.monic,
    (modByMonic_eq_self_iff p.monic).mpr (by
      rw [degree_eq_natDegree p.monic.ne_zero, p.udeg]; exact lin_degree ..)] at h
  refine ⟨?_, Eq.symm ?_, Eq.symm ?_⟩
  · unfold μ fourth; grobner
  · simpa [sub_eq_zero] using congrArg (fun l => l.coeff 1) h
  · simpa [sub_eq_zero] using congrArg (fun l => l.coeff 0) h

theorem S_mainVec : S (mainVec p) = 0 := by
  obtain ⟨h,k,l⟩ := gram p
  rw [mainVec, discr, ← h, ← k, ← l]
  grobner

end

variable {K : Type} [Field K] [CharZero K]

theorem chart_pair (p : PairPt K) :
    J.chart.app (algebraMap ℚ K) p = rep p := by
  let i := algebraMap K (AlgebraicClosure K)
  have h : i.comp (algebraMap ℚ K) = algebraMap ℚ _ := Subsingleton.elim _ _
  apply J.toGS.map_injective i h
  rw [map_rep]
  refine (J.chart.naturality i h p).symm.trans ?_
  rw [rep, J.α.rep_eq_mum]
  exact J.chart_app _ (p.map i)

theorem theta_rep (p : PairPt K) :
    J.θ.app (rep p) ≠ 0 := (J.theta_chart ..).mpr ⟨p, chart_pair _⟩

theorem theta_iff (x : J.pts K) :
    J.θ.app x ≠ 0 ↔ κ x 0 ≠ 0 := by
  constructor
  · intro h
    obtain ⟨p,rfl⟩ := (J.theta_chart ..).mp h
    rw [chart_pair, κ_rep]; exact one_ne_zero
  · rcases cases_J x with rfl|⟨p,rfl⟩|⟨p,rfl⟩
    · rw [κ_zero]; exact fun h => (h rfl).elim
    · rw [κ_onePt]; exact fun h => (h rfl).elim
    · exact fun _ => theta_rep p

theorem theta_onePt (q : Cpt K) : J.θ.app (onePt q) = 0 :=
  of_not_not (by rw [← ne_eq, theta_iff, κ_onePt]; exact fun h => h rfl)

@[ext] structure Card where
  i : ℕ
  j : Fin 2
  k : ℕ
  h : Fin 2

def Card.val (c : Card) (s t r d : R) :=
  s ^ c.i * r ^ c.k * (t ^ c.j.val * d ^ c.h.val)

def bend (p : PairPt R) := p.s * fourth p - p.t ^ 2

def card (p : PairPt R) (c : Card) := c.val p.s p.t (fourth p) (bend p)

theorem card_map {T : Type} [CommRing T] (i : R →+* T) (p : PairPt R) (c : Card) :
    card (p.map i) c = i (card p c) := by simp [card, Card.val, bend, fourth_map]

variable [Algebra ℚ R]

def deck (p : PairPt R) := Submodule.span ℚ (Set.range (card p))

theorem card_mem (p : PairPt R) (c : Card) : card p c ∈ deck p :=
  Submodule.subset_span ⟨c,rfl⟩

@[instance_reducible]
def stable (p : PairPt R) : Subalgebra ℚ R where
  carrier := {x | ∀ y ∈ deck p, x * y ∈ deck p}
  mul_mem' hx hy y h := by rw [mul_assoc]; exact hx _ (hy y h)
  one_mem' y h := by rwa [one_mul]
  add_mem' hx hy y h := by rw [add_mul]; exact (deck p).add_mem (hx y h) (hy y h)
  zero_mem' y _ := by rw [zero_mul]; exact (deck p).zero_mem
  algebraMap_mem' q y h := by rw [← Algebra.smul_def]; exact (deck p).smul_mem q h

theorem keep {p : PairPt R} {x y : R} (hx : x ∈ stable p) (hy : y ∈ deck p) :
    x * y ∈ deck p := hx y hy

section
variable (p : PairPt R)
local notation "s" => p.s
local notation "t" => p.t
local notation "r" => fourth p
local notation "d" => bend p

theorem into_stable (x : R) (h : ∀ c, x * card p c ∈ deck p) : x ∈ stable p := by
  intro y hy
  induction hy using Submodule.span_induction with
  | mem => next a ha => obtain ⟨c,rfl⟩ := ha; exact h c
  | zero => simp
  | add _ _ _ _ ha hb => rw [mul_add]; exact (deck p).add_mem ha hb
  | smul q y _ ih => rw [mul_smul_comm]; exact (deck p).smul_mem _ ih

theorem s_stable : s ∈ stable p :=
  into_stable p _ fun c => by
    convert card_mem p {c with i := c.i + 1} using 1
    simp [card, Card.val, pow_succ', mul_assoc]

theorem r_stable : r ∈ stable p :=
  into_stable p _ fun c => by
    convert card_mem p {c with k := c.k + 1} using 1
    simp [card, Card.val, pow_succ', mul_assoc, mul_left_comm]

theorem one_deck : (1 : R) ∈ deck p := by
  simpa [card, Card.val] using card_mem p ⟨0,0,0,0⟩

theorem deck_of {x : R} (hx : x ∈ stable p) : x ∈ deck p := by
  simpa using keep hx (one_deck p)

theorem t_stable : t ∈ stable p := by
  have hs := s_stable p
  have hr := r_stable p
  have hsr := mul_mem hs hr
  have ht : t ∈ deck p := by simpa [card, Card.val] using card_mem p ⟨0,1,0,0⟩
  have hd : d ∈ deck p := by simpa [card, Card.val] using card_mem p ⟨0,0,0,1⟩
  have htd : t * d ∈ deck p := by simpa [card, Card.val] using card_mem p ⟨0,1,0,1⟩
  have ht2 : t * t ∈ deck p := by simpa [bend,sq] using sub_mem (deck_of p hsr) hd
  have ht3 : t ^ 3 ∈ deck p := by
    convert sub_mem (keep hsr ht) htd using 1; unfold bend; ring
  have hc : d ^ 2 =
      ((4*s^3 + 2*s*r + 4*s + 4*r + 3)
        + (4*s^2 + 2*s*r + 4*r^2 - 4*s + 4*r + 2) * t + (4*s-3) * (t*t) + 2*t^3) := by
    have h := S_mainVec p
    rw [mainVec, S_cubic, one_mul, sub_eq_zero] at h
    rw [bend, h]; unfold cubic; ring
  have hd2 : d ^ 2 ∈ deck p := by
    rw [hc]
    refine add_mem (add_mem (add_mem (deck_of p ?_) (keep ?_ ht)) (keep ?_ ht2)) (keep ?_ ht3)
    all_goals repeat' first | assumption | apply add_mem | apply sub_mem | apply mul_mem |
                            apply pow_mem | exact ofNat_mem ..
  have hend : t * (t * d) ∈ deck p := by
    convert sub_mem (keep hsr hd) hd2 using 1; unfold bend; ring
  apply into_stable
  rintro ⟨i,j,k,h⟩
  change t * (s ^ i * r ^ k * (t ^ j.val * d ^ h.val)) ∈ _
  rw [mul_left_comm]
  refine keep (mul_mem (pow_mem hs i) (pow_mem hr k)) ?_
  fin_cases j <;> fin_cases h <;> simp [ht,ht2,htd,hend]

end

theorem gram_stable (p : PairPt R) :
    p.a ^ 2 ∈ stable p ∧ p.a*p.b ∈ stable p ∧ p.b ^ 2 ∈ stable p := by
  have hs := s_stable p; have ht := t_stable p; have hr := r_stable p
  let h := algebraMap ℚ R (1/2)
  have hh : h ∈ stable p := Subalgebra.algebraMap_mem _ _
  have he : h * 2 = 1 := by
    unfold h
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]
    norm_num
  rw [show p.a*p.b = h * (2*p.a*p.b) by rw [← mul_assoc, ← mul_assoc, he, one_mul]]
  obtain ⟨a,b,c⟩ := gram p
  rw [a,b,c]
  unfold μ ν ω
  refine ⟨?_, ?_, ?_⟩
  all_goals repeat' first | assumption | apply add_mem | apply sub_mem | apply mul_mem |
                          apply pow_mem | apply one_mem

theorem deck_reduce (p : PairPt R) (i : PairSpace.P ℚ →+* R)
    (s : i (MvPolynomial.X 0) = p.s) (t : i (MvPolynomial.X 1) = p.t)
    (a : i (MvPolynomial.X 2) = p.a) (b : i (MvPolynomial.X 3) = p.b)
    (w : PairSpace.P ℚ) :
    ∃ x ∈ deck p, ∃ y ∈ deck p, ∃ z ∈ deck p, i w = x + y*p.a + z*p.b := by
  induction w using MvPolynomial.induction_on with
  | C q =>
    have h : i.comp MvPolynomial.C = algebraMap ℚ R := Subsingleton.elim _ _
    exact ⟨_, deck_of p (Subalgebra.algebraMap_mem _ q), 0, zero_mem _, 0, zero_mem _,
      by simpa using DFunLike.congr_fun h q⟩
  | add u v hu hv =>
    obtain ⟨x,hx,y,hy,z,hz,e⟩ := hu
    obtain ⟨x',hx',y',hy',z',hz',e'⟩ := hv
    rw [map_add,e,e']
    exact ⟨_,add_mem hx hx',_,add_mem hy hy',_,add_mem hz hz',by ring⟩
  | mul_X u n hu =>
    obtain ⟨x,hx,y,hy,z,hz,e⟩ := hu
    rw [map_mul,e]
    obtain ⟨aa,ab,bb⟩ := gram_stable p
    rcases (by fin_cases n <;> decide : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3) with rfl|rfl|rfl|rfl
    · rw [s]
      have g := s_stable p
      exact ⟨_,keep g hx,_,keep g hy,_,keep g hz,by ring⟩
    · rw [t]
      have g := t_stable p
      exact ⟨_,keep g hx,_,keep g hy,_,keep g hz,by ring⟩
    · rw [a]
      exact ⟨_,add_mem (keep aa hy) (keep ab hz),_,hx,_,zero_mem _,by ring⟩
    · rw [b]
      exact ⟨_,add_mem (keep ab hy) (keep bb hz),_,zero_mem _,_,hx,by ring⟩

def spread (f : Card →₀ ℚ) (p : PairPt R) :=
  ∑ c ∈ f.support, algebraMap ℚ R (f c) * card p c

theorem spread_map {T : Type} [CommRing T] [Algebra ℚ T] (i : R →+* T) (p : PairPt R)
    (f : Card →₀ ℚ) :
    spread f (p.map i) = i (spread f p) := by
  have h : algebraMap ℚ T = i.comp (algebraMap ℚ R) := Subsingleton.elim _ _
  simp only [spread, h, card_map, RingHom.comp_apply, map_sum, map_mul]

theorem spread_flip (f : Card →₀ ℚ) (p : PairPt K) :
    spread f (flipPair p) = spread f p := by
  simp [spread, card, bend, fourth]

theorem spread_exists {p : PairPt R} {x} (hx : x ∈ deck p) :
    ∃ f, spread f p = x := by
  obtain ⟨f,h⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
  exact ⟨f, by simpa [spread, Algebra.smul_def, Finsupp.sum] using h⟩

open PairSpace

theorem spread_coord (x : Coord ℚ) :
    let p := universal ℚ
    ∃ f g h, x = spread f p + spread g p * p.a + spread h p * p.b := by
  obtain ⟨w,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y,hy,z,hz,t,ht,e⟩ := deck_reduce (universal ℚ) (Ideal.Quotient.mk _)
    rfl rfl rfl rfl w
  obtain ⟨f,rfl⟩ := spread_exists hy
  obtain ⟨g,rfl⟩ := spread_exists hz
  obtain ⟨h,rfl⟩ := spread_exists ht
  exact ⟨f,g,h,e⟩

/-- An even function on pairs, represented by an element of the affine
coordinate ring, is a linear combination of the card monomials. -/
theorem spread_of_even
    (ratio : ∀ {k : Type} [Field k] [CharZero k], PairPt k → k)
    (even : ∀ {k : Type} [Field k] [CharZero k] (p : PairPt k), ratio (flipPair p) = ratio p)
    (x : Coord ℚ)
    (hx : ∀ {k : Type} [Field k] [CharZero k] (i : Coord ℚ →+* k),
      ratio ((universal ℚ).map i) = i x) :
    ∃ f, ∀ {k : Type} [Field k] [CharZero k] (p : PairPt k), ratio p = spread f p := by
  obtain ⟨f,g,h,rfl⟩ := spread_coord x
  refine ⟨f, ?_⟩
  intro k _ _ p
  have e (d : PairPt k) : ratio d = spread f d + spread g d * d.a + spread h d * d.b := by
    obtain ⟨i,rfl⟩ := (bijective (algebraMap ℚ k)).surjective d
    simpa [spread_map] using hx i.1
  have t := e (flipPair p)
  rw [even, spread_flip, spread_flip, spread_flip, flipPair_a, flipPair_b] at t
  linear_combination (t + e p) / 2

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Twice.Lantern
