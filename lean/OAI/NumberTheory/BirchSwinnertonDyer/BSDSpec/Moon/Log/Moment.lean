module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Definitions
public import Mathlib.FieldTheory.IntermediateField.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Rational.Top
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Geo.Count
import Mathlib.FieldTheory.Finite.Extension

/-!
# The closed-point form of the trace formula

Suppose a family Λ on X pushes along X → B with data M (see
`Definitions`). Take a closed point y of B and an integer n > 0.
We know the alternating nth moment at y by a sum over points of X
lifting the κ(y)_n-point of B. Group these by underlying closed points
x over y. They have residue degree r dividing n; each contributes r
times the (n/r)th moment at x.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory

namespace BSDSpec.Moon.Log

variable {X B : Scheme.{0}} [FiniteTypeZ X] [FiniteTypeZ B]

/-- Power sum of local roots. -/
@[expose] public def moment (Λ : Factors X) (x : CP X) (n : ℕ) : ℂ :=
  ((Λ x).map (· ^ n)).sum

/-! ## Indexing the terms in the log -/

/-- Push a pair (closed point, exponent minus one). -/
@[expose] public def map (g : X ⟶ B) (xn : CP X × ℕ) : CP B × ℕ :=
  (xn.1.map g, g.residueDegree xn.1 * (xn.2+1) - 1)

public abbrev Fiber (g : X ⟶ B) (y : CP B) (m : ℕ) :=
  {xn // map g xn = (y, m)}

variable {g : X ⟶ B} {y : CP B} {m : ℕ}

public lemma maps (t : Fiber g y m) : t.val.1.map g = y :=
  congrArg Prod.fst t.property

public lemma deg (t : Fiber g y m) :
    g.residueDegree t.val.1 * (t.val.2+1) = m+1 := by
  have h : _ - 1 = m := congrArg Prod.snd t.property
  rw [← congrArg (· + 1) h, Nat.sub_add_cancel (Nat.mul_pos (t.val.1.degree_pos g) (Nat.succ_pos _))]

public lemma norm_pow (t : Fiber g y m) :
    t.val.1.q ^ (t.val.2+1) = y.q ^ (m+1) := by
  rw [← deg t, ← t.val.1.pow_q g, maps, pow_mul]

private lemma fiber_ext {t u : Fiber g y m} (e : t.val.1 = u.val.1) : t = u := by
  apply Subtype.ext
  refine Prod.ext e (Nat.succ.inj ?_)
  exact Nat.eq_of_mul_eq_mul_left (t.val.1.degree_pos g) (by rw [deg, e, deg])

public instance : Finite (Fiber g y m) := by
  have := Geo.finite_le (X := X) (y.q ^ (m+1))
  let u (t : Fiber g y m) : {x : CP X // x.q ≤ y.q ^ (m+1)} :=
    ⟨t.val.1, by rw [← norm_pow t]; exact Nat.le_self_pow (by simp) _⟩
  exact Finite.of_injective u (fun _ _ e => fiber_ext (congrArg Subtype.val e))

/-! ## Counting lifts -/

variable {K : Type} [Field K] [Finite K]

private abbrev Lift (g : X ⟶ B) (p : Spec (.of K) ⟶ B) :=
  {l : Spec (.of K) ⟶ X // l ≫ g = p}

private lemma factor (x : CP X) (l : Spec (.of K) ⟶ X) (h : CP.atPt l = x) :
    ∃ i : X.residueField x ⟶ .of K, Spec.map i ≫ X.fromSpecResidueField x = l := by
  subst x
  exact ⟨_, Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K X l⟩

private lemma ff {F L : Type} [Field F] [Field L] [Finite F] [Finite L]
    (i : CommRingCat.of F ⟶ .of K) (j : CommRingCat.of F ⟶ .of L) {m n : ℕ}
    (hm : Nat.card F ^ m = Nat.card L) (hn : Nat.card F ^ n = Nat.card K)
    (hd : m ∣ n) :
    Nat.card {t // j ≫ t = i} = m := by
  let : Algebra F L := j.hom.toAlgebra
  let : Algebra F K := i.hom.toAlgebra
  let u : (L →ₐ[F] K) ≃ {t // j ≫ t = i} := {
    toFun a := ⟨CommRingCat.ofHom a.toRingHom,
      ConcreteCategory.hom_ext _ _ (fun r => a.commutes r)⟩
    invFun t := ⟨t.1.hom, ConcreteCategory.congr_hom t.2⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  have h := Nat.pow_right_injective (Finite.one_lt_card : 2 ≤ Nat.card F)
  have e : m = Module.finrank F L := h (hm.trans Module.natCard_eq_pow_finrank)
  have d : n = Module.finrank F K := h (hn.trans Module.natCard_eq_pow_finrank)
  rw [e, d] at hd
  rw [← Nat.card_congr u, FiniteField.natCard_algHom_of_finrank_dvd hd, e]

private lemma lift_count (p : Spec (.of K) ⟶ B) (x : CP X)
    (hx : CP.atPt p = x.map g) (hd : g.residueDegree x ∣ CP.degPt p) :
    Nat.card {l : Lift g p // CP.atPt l.val = x} = g.residueDegree x := by
  obtain ⟨i, hi⟩ := factor _ p hx
  change B.residueField (g x) ⟶ .of K at i
  change Spec.map i ≫ B.fromSpecResidueField (g x) = p at hi
  have lift (t) :
      (Spec.map t ≫ X.fromSpecResidueField x) ≫ g = p ↔ g.residueFieldMap x ≫ t = i := by
    rw [Category.assoc, ← g.SpecMap_residueFieldMap_fromSpecResidueField x,
      ← Spec.map_comp_assoc, ← hi, cancel_mono, Spec.map_inj]
  let v (t : {t // g.residueFieldMap x ≫ t = i}) : {l : Lift g p // CP.atPt l.val = x} :=
    ⟨⟨_, (lift t.1).mpr t.2⟩, by
      apply Subtype.ext
      simp [CP.atPt_val]⟩
  have bij : Function.Bijective v := by
    constructor
    · intro a b e
      apply Subtype.ext
      rw [← Spec.map_inj, ← cancel_mono (X.fromSpecResidueField x)]
      exact congrArg (fun z => z.val.val) e
    · rintro ⟨⟨l, hl⟩, e⟩
      obtain ⟨t, rfl⟩ := factor x l e
      exact ⟨⟨t, (lift t).mp hl⟩, rfl⟩
  have H : (x.map g).q ^ CP.degPt p = Nat.card K := by rw [← hx, CP.pow_atPt]
  rw [← Nat.card_congr (Equiv.ofBijective v bij)]
  exact ff (F := B.residueField (x.map g)) (L := X.residueField x)
    i (g.residueFieldMap x) (x.pow_q g) H hd

private lemma group {I : Type*} {J : Type*} [Finite J]
    (u : I → J) (z : J → ℂ) (c : J → ℕ) (hc : ∀ j, 0 < c j)
    (h : ∀ j, Nat.card {i // u i = j} = c j) :
    ∑ᶠ i, z (u i) = ∑ᶠ j, (c j : ℂ) * z j := by
  have (j : J) : Finite {i // u i = j} := Nat.finite_of_card_ne_zero (by rw [h]; exact (hc _).ne')
  let (j : J) := Fintype.ofFinite {i // u i = j}
  let := Fintype.ofFinite J
  rw [← finsum_comp_equiv (Equiv.sigmaFiberEquiv u),
    finsum_eq_sum_of_fintype, Fintype.sum_sigma, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e (x : {i // u i = j}) : u x.val = j := x.property
  simp [e, ← h, Nat.card_eq_fintype_card]

private lemma fiber_sum (Λ : Factors X)
    (p : Spec (.of K) ⟶ B) (hy : CP.atPt p = y) (hm : CP.degPt p = m+1) :
    ∑ᶠ l : Lift g p, tracePt Λ l.val =
      ∑ᶠ t : Fiber g y m, (g.residueDegree t.val.1 : ℂ) * moment Λ t.val.1 (t.val.2+1) := by
  let u (l : Lift g p) : Fiber g y m :=
    ⟨(CP.atPt l.val, CP.degPt l.val - 1), by
      simp [map, Nat.sub_add_cancel (CP.degPt_pos _), ← CP.degPt_comp,
        ← CP.atPt_comp, l.property, hy, hm]⟩
  refine Eq.trans ?_ (group u (fun t => moment Λ t.val.1 (t.val.2+1))
    (fun t => g.residueDegree t.val.1) (fun _ => CP.degree_pos _ _) ?_)
  · refine finsum_congr (fun l => ?_)
    simp [tracePt, moment, u, Nat.sub_add_cancel (CP.degPt_pos _)]
  · intro t
    refine Eq.trans (Nat.card_congr (Equiv.subtypeEquivRight ?_)) (lift_count _ _
      (hy.trans (maps t).symm) (by rw [hm]; exact ⟨_, (deg t).symm⟩))
    intro l
    exact ⟨fun h => congrArg (fun e : Fiber g y m => e.val.1) h, fun h => fiber_ext h⟩

private lemma test (y : CP B) (m : ℕ) :
    ∃ (L : Type) (_ : Field L) (_ : Finite L) (p : Spec (.of L) ⟶ B),
      CP.atPt p = y ∧ CP.degPt p = m+1 := by
  let F := B.residueField y
  let r := ringChar F
  have : Fact r.Prime := ⟨CharP.char_is_prime F r⟩
  let L := FiniteField.Extension F r (m+1)
  let i : B.residueField y ⟶ .of L := CommRingCat.ofHom (algebraMap F L)
  let p : Spec (.of L) ⟶ B := Spec.map i ≫ B.fromSpecResidueField y
  have e : CP.atPt p = y := Subtype.ext (by simp [p, CP.atPt_val])
  refine ⟨L, _, inferInstance, p, e, Nat.pow_right_injective (CP.atPt p).one_lt ?_⟩
  beta_reduce
  rw [CP.pow_atPt, e]
  exact FiniteField.natCard_extension _ _ _

public lemma pushed_moment {d : ℕ} {Λ : Factors X} {M : ℕ → Factors B}
    (h : Pushes d g Λ M) (y : CP B) (m : ℕ) :
    ∑ᶠ t : Fiber g y m, (g.residueDegree t.val.1 : ℂ) * moment Λ t.val.1 (t.val.2+1) =
      ∑ i ∈ Finset.range (2*d+1), (-1)^i * moment (M i) y (m+1) := by
  obtain ⟨F, _, _, p, hy, hm⟩ := test y m
  rw [← fiber_sum _ p hy hm, h]
  simp only [tracePt, hy, hm, moment]

public theorem top_moment {d w : ℕ} {Λ : Factors X} {M : ℕ → Factors B}
    (h : Pushes d g Λ M)
    (hlo : Lower w d M) {E : IntermediateField ℚ ℂ}
    (hE : ∀ x : CP X, ∀ n : ℕ, ((Λ x).map (· ^ n)).sum ∈ E)
    (y : CP B)
    (hy : ∀ z ∈ M (2*d) y, ∀ σ : ℂ →+* ℂ,
      ‖σ z‖ = (y.q : ℝ) ^ ((↑(w+2*d : ℕ) : ℝ) / 2))
    (n : ℕ) :
    ((M (2*d) y).map (· ^ n)).sum ∈ E := by
  have hq : (1:ℝ) < y.q := by exact_mod_cast y.one_lt
  refine BSD.Moon.Rational.top_moment (fun i => M i y) (2*d) ?_ (by positivity) ?_ hy n
  · rintro (_ | m) hm
    · omega
    change ∑ i ∈ Finset.range (2*d+1), (-1)^i * moment (M i) y (m+1) ∈ E
    rw [← pushed_moment h]
    let := Fintype.ofFinite (Fiber g y m)
    rw [finsum_eq_sum_of_fintype]
    exact sum_mem fun _ _ => mul_mem (natCast_mem _ _) (hE _ _)
  · intro i hi z hz
    exact (((hlo i hi).norm_le y z hz).trans_lt (Real.rpow_lt_rpow_of_exponent_lt hq
      (by linarith))).ne

end BSDSpec.Moon.Log

end OAI.NumberTheory.BirchSwinnertonDyer
