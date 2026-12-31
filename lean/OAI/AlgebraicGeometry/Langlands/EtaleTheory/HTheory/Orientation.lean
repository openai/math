module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Palette

/-!
# Integrating, via pieces

Here is the formal implication from diagonal-style orientation
and front geometry in the connected case, to the full Numerical
properties.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory

open CategoryTheory NumberTheory.Langlands.AG Space

set_option autoImplicit false

variable {K R : Type} [Field K] [Field R]
variable {X : Over (spec K)} {d : ℕ}

/-- Front dots are nonempty and restrict in pieces. -/
structure Dotted (K : Type) [Field K] : Prop where
  dots {X : Over (spec K)} {d : ℕ} (hx : SPD X d)
    (ne : Nonempty X.left.Pt) (p : Front X d) : Nonempty p.Dots
  restrict {ι : Type} {X : Over (spec K)} {Y : ι → Over (spec K)} {f : ∀ i, Y i ⟶ X}
    (pieces : Pieces f) (hx : SP X) (hy : ∀ i, SP (Y i))
    {d : ℕ} (p : Front X d) :
    ∃ (q : ∀ i, Front (Y i) d) (e : (Σ i, (q i).Dots) ≃ p.Dots),
      (∀ i, Pic.pull (f i).left p.line = (q i).line) ∧
      (∀ i x, (e ⟨i,x⟩).1 = x.1 ≫ f i)

variable (T : HTheory K R)

structure DualityBounds (X : Over (spec K)) (d : ℕ) : Prop where
  finite (i) : Module.Finite R (T.H X i)
  zero (i) : 2*d < i → Subsingleton (T.H X i)
  mirrors {i j : ℕ} : i+j=2*d → Module.finrank R (T.H X i) = Module.finrank R (T.H X j)

def Front.value (p : Front X d) : T.H X (2*d) :=
  (T.H X).pow (T.c X p.line) d

lemma Front.lift_one (p : Front X d) : p.lift T (T.H X).one = p.value T :=
  (T.H X).cup_one rfl _

def Oriented : Prop :=
  ∀ {X : Over (spec K)} {d : ℕ}, SPD X d → ConnectedSpace X.left.Pt →
    T.DualityBounds X d ∧
    ∃ tr : T.H X (2*d) ≃ₗ[R] R, ∀ p : Front X d, tr (p.value T) = Nat.card p.Dots

structure Normalized (X : Over (spec K)) (d : ℕ) : Prop extends T.DualityBounds X d where
  integrates : T.Integrates (T.integral X d)
  surj : ∀ p : Front X d, Function.Surjective (p.lift T)

variable {T} [ProjectiveFacts K] {ι : Type} [Fintype ι]
variable {Y : ι → Over (spec K)} {f : ∀ i, Y i ⟶ X}

lemma Dotted.count (dots : Dotted K) (hx : SPD X d)
    (hne : Nonempty X.left.Pt) (p : Front X d) :
    0 < Nat.card p.Dots := by
  have := dots.dots hx hne p
  have := p.finite_dots
  exact Nat.card_pos

lemma Integrates.value (h : T.Basic) {tr : T.H X (2*d) →ₗ[R] R} (ht : T.Integrates tr)
    (p : Front X d) :
    tr (p.value T) = Nat.card p.Dots := by
  apply h.point.1.1
  beta_reduce
  rw [← p.lift_one, ht]
  have := p.finite_dots
  let := Fintype.ofFinite p.Dots
  simp [finsum_eq_sum_of_fintype, Nat.cast_smul_eq_nsmul, Nat.card_eq_fintype_card]

lemma Oriented.normalized_conn [CharZero R] (o : T.Oriented) (h : T.Basic)
    (dots : Dotted K) (hx : SPD X d) (conn : ConnectedSpace X.left.Pt) :
    T.Normalized X d := by
  obtain ⟨bounds, tr, ht⟩ := o hx conn
  refine ⟨bounds, Classical.epsilon_spec ⟨tr.toLinearMap, ?_⟩, ?_⟩
  · intro p a
    obtain ⟨r,rfl⟩ := (h.connected hx.toSP conn).2 a
    rw [map_smul, p.lift_one, LinearEquiv.coe_coe, map_smul, ht, smul_eq_mul, mul_comm]
    have := p.finite_dots
    let := Fintype.ofFinite p.Dots
    simp [finsum_eq_sum_of_fintype, Nat.cast_smul_eq_nsmul, Nat.card_eq_fintype_card, mul_smul]
  · intro p x
    refine ⟨(tr x / Nat.card p.Dots) • (T.H X).one, tr.injective ?_⟩
    have := dots.count hx inferInstance p
    rw [map_smul, p.lift_one, map_smul, ht, smul_eq_mul, div_mul_cancel₀]
    exact_mod_cast this.ne'

omit [ProjectiveFacts K] in
lemma DualityBounds.pieces (h : T.Basic) (hx : SP X) (hy : ∀ i, SP (Y i))
    (hf : Pieces f) (u : ∀ i, T.DualityBounds (Y i) d) :
    T.DualityBounds X d := by
  let e n := LinearEquiv.ofBijective _ (h.disjoint hx hy hf n)
  have fin n i := (u i).finite n
  refine ⟨fun n => Module.Finite.equiv (e n).symm, ?_, ?_⟩

  · intro n hn
    have sub i := (u i).zero n hn
    exact (e n).injective.subsingleton
  · intro n m eq
    rw [(e n).finrank_eq, (e m).finrank_eq, Module.finrank_pi_fintype, Module.finrank_pi_fintype]
    exact Finset.sum_congr rfl fun i _ => (u i).mirrors eq

omit [ProjectiveFacts K] in
lemma Basic.pull_lift (h : T.Basic) {A : Over (spec K)} (hx : SP X) (ha : SP A)
    {g : A ⟶ X} {p : Front X d} {q : Front A d}
    (he : Pic.pull g.left p.line = q.line) (a : T.H X 0) :
    T.pull g _ (p.lift T a) = q.lift T (T.pull g _ a) := by
  rw [Front.lift, GAlg.Hom.map_cup (e := show 2*d + 0 = 2*d from rfl), GAlg.Hom.map_pow, h.pull_c ha hx, he]
  rfl

lemma Integrates.pieces (h : T.Basic) (dots : Dotted K)
    (hx : SP X) (hy : ∀ i, SP (Y i)) (hf : Pieces f)
    {tr : ∀ i, T.H (Y i) (2*d) →ₗ[R] R} (ht : ∀ i, T.Integrates (tr i)) :
    T.Integrates (∑ i, (tr i).comp (T.pull (f i) _)) := by
  intro p a
  obtain ⟨q,e,hq,he⟩ := dots.restrict hf hx hy p
  have := p.finite_dots
  have fq i := (q i).finite_dots
  let := Fintype.ofFinite p.Dots
  let fqn i := Fintype.ofFinite (q i).Dots
  rw [finsum_eq_sum_of_fintype, ← e.sum_comp, Fintype.sum_sigma,
    LinearMap.sum_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.comp_apply, h.pull_lift hx (hy i) (hq i), ht i, finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun x _ => by rw [he,T.pull_comp_apply]

lemma Normalized.pieces (h : T.Basic) (dots : Dotted K)
    (hx : SP X) (hy : ∀ i, SP (Y i)) (hf : Pieces f)
    (u : ∀ i, T.Normalized (Y i) d) :
    T.Normalized X d where
  toDualityBounds := .pieces h hx hy hf fun i => (u i).toDualityBounds
  integrates := Classical.epsilon_spec
    ⟨_, .pieces h dots hx hy hf fun i => (u i).integrates⟩
  surj p x := by
    obtain ⟨q,_,hq,_⟩ := dots.restrict hf hx hy p
    choose a ha using fun i => (u i).surj (q i) (T.pull (f i) _ x)
    obtain ⟨a,rfl⟩ := (h.disjoint hx hy hf 0).2 a
    exact ⟨a, (h.disjoint hx hy hf _).1
      (funext fun i => (h.pull_lift hx (hy i) (hq i) a).trans (ha i))⟩

lemma Oriented.normalized [CharZero R] (o : T.Oriented) (h : T.Basic)
    (dots : Dotted K) (hx : SPD X d) : T.Normalized X d := by
  obtain ⟨ι,_,Y,f,hf,hy,hc,-⟩ := hx.comps
  exact .pieces h dots hx.toSP (fun i => (hy i).toSP) hf fun i =>
    o.normalized_conn h dots (hy i) (hc i)

lemma Oriented.numerical [Palette K] [CharZero R] (o : T.Oriented)
    (h : T.Basic) (u : T.Bundles) (dots : Dotted K) :
    T.Numerical where
  toBasic := h
  bundles := u
  finite hx := (o.normalized h dots hx).finite
  zero hx := (o.normalized h dots hx).zero
  mirrors hx := (o.normalized h dots hx).mirrors
  integrates hx := (o.normalized h dots hx).integrates
  surj hx := (o.normalized h dots hx).surj
  positive hx hc l hl := by
    obtain ⟨p,rfl⟩ := Palette.hyper hx hl
    refine ⟨1, _,Nat.zero_lt_one, dots.count hx inferInstance p, ?_⟩
    rw [Nat.cast_one, one_mul]
    exact (o.normalized h dots hx).integrates.value h p
  pieces hx hy _ hf x := by
    obtain ⟨p⟩ := Palette.fronts _ _ hx
    have t := Integrates.pieces h dots hx.toSP (fun i => (hy i).toSP) hf
      (fun i => (o.normalized h dots (hy i)).integrates)
    rw [← t.eq_integral h.point.1 p ((o.normalized h dots hx).surj p), LinearMap.sum_apply]
    rfl

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
