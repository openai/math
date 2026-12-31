module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthNilCosts
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcAsymptoticJet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Diff.GeoTensorDiffJet

/-!
# Reduction of the differential ring of priced jets

Every price tolerance allows an exact-equation quotient after
normalization to price zero. The `Cut` interface permits the
calculation to be written still in unnormalized prices. Also:
`logFactor`, for a physical scale before reduction.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

namespace Worth

variable {ι R : Type} [CommRing R] [Algebra ℚ R]

/-- Price units for normalization. -/
public structure Coins (W : Worth R) (D : Diff ι R) where
  t : ℝ → R
  one : t 0 = 1
  mul (a b) : t (a+b) = t a * t b
  cost (a) : W.pay a (t a)
  diff (i : ι) (a) : D i (t a) = 0

section Coins
variable {W : Worth R} {D : Diff ι R} (c : W.Coins D)
variable {x : R} {a b : ℝ}

public theorem Coins.inv (a) : c.t (-a) * c.t a = 1 := by rw [← c.mul, neg_add_cancel, c.one]

public theorem Coins.cancel :
    W.pay (a+b) (c.t a * x) ↔ W.pay b x := by
  refine ⟨fun h => ?_, (c.cost a).mul⟩
  have := (c.cost (-a)).mul h
  rwa [← mul_assoc, c.inv, one_mul, neg_add_cancel_left] at this

end Coins

private theorem quotient_diff {A : Type} [CommRing A] [Algebra ℚ A] (I : Ideal A)
    (D : Diff ι A) (h : ∀ i x, x ∈ I → D i x ∈ I) :
    ∃ S : Type, ∃ _ : CommRing S, ∃ _ : Algebra ℚ S,
    ∃ Q : A →ₐ[ℚ] S, ∃ E : Diff ι S, (∀ x, Q x = 0 ↔ x ∈ I) ∧ ∀ i x, E i (Q x) = Q (D i x) := by
  let Q := Ideal.Quotient.mkₐ ℚ I
  let E : Diff ι (A ⧸ I) := {
    D i := Quotient.map' (D i) fun x y => by
      rw [Submodule.quotientRel_def, Submodule.quotientRel_def]
      have t := D.add i (x-y) y
      rw [sub_add_cancel] at t
      rw [t, add_sub_cancel_right]
      exact h _ _
    add i := by rintro ⟨x⟩ ⟨y⟩; exact congrArg Q (D.add i x y)
    mul i := by rintro ⟨x⟩ ⟨y⟩; exact congrArg Q (D.mul i x y)
    swap i j := by rintro ⟨x⟩; exact congrArg Q (D.swap i j x) }
  exact ⟨_, inferInstance, inferInstance, Q, E,
    fun _ => Ideal.Quotient.eq_zero_iff_mem, fun _ _ => rfl⟩

/-- Reduce through tolerance q using coins: the price-zero ring with rescaled derivations,
modulo the ideal at q; at each price, reduce by first normalizing to price zero. -/
public theorem exists_cut {W : Worth R} {D : Diff ι R} {d q : ℝ}
    (s : W.Slope d D) (c : W.Coins D) (hq : q ≤ 0) :
    ∃ S : Type, ∃ _ : CommRing S, ∃ _ : Algebra ℚ S,
    ∃ E : Diff ι S, ∃ P : RateLink d D E, W.Cut q P := by
  let A : Subalgebra ℚ R := {
    carrier := {x | W.pay 0 x}
    mul_mem' := fun hx hy => zero_add (0 : ℝ) ▸ W.mul' hx hy
    add_mem' := W.add'
    algebraMap_mem' := W.rat' }
  let I : Ideal A := {
    carrier := {x | W.pay q x.1}
    zero_mem' := W.zero'
    add_mem' := fun hx hy => W.add' hx hy
    smul_mem' := fun x _ hy => zero_add q ▸ W.mul' x.2 hy }
  have next {a x} (hx : W.pay a x) (i) : W.pay a (c.t (-d) * D i x) :=
    ((c.cost _).mul (s hx i)).mono (by rw [add_comm a, neg_add_cancel_left])
  let F : Diff ι A := {
    D i x := ⟨_, next x.2 i⟩
    add i x y := Subtype.ext (show c.t _ * D i (x.1+y.1) = _ by rw [D.add, mul_add]; rfl)
    mul i x y := Subtype.ext (show c.t _ * D i (x.1*y.1) =
      c.t _ * D i x.1 * y.1 + x.1 * (c.t _ * D i y.1) by rw [D.mul, mul_add]; ac_rfl)
    swap i j x := Subtype.ext (show c.t _ * D i (c.t _ * D j x.1) =
      c.t _ * D j (c.t _ * D i x.1) by
        rw [D.mul, D.mul, c.diff, c.diff, zero_mul, zero_mul, D.swap]) }
  obtain ⟨S, _, _, Q, E, kernel, hE⟩ := quotient_diff I F (fun i x hx => next hx i)
  let P : RateLink d D E := {
    rel a x y := ∃ u : A, c.t (-a) * x = u.1 ∧ Q u = y
    zero' := ⟨0, mul_zero _, Q.map_zero'⟩
    add' {_ _ _ _ _} := by
      rintro ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
      exact ⟨u + v, by rw [mul_add, hu, hv]; rfl, Q.map_add' u v⟩
    mul' {_ _ _ _ _ _} := by
      rintro ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
      refine ⟨u * v, ?_, Q.map_mul' u v⟩
      rw [neg_add_rev, add_comm, c.mul, mul_mul_mul_comm, hu, hv]
      rfl
    rat' r := ⟨algebraMap ℚ A r, by rw [neg_zero, c.one, one_mul]; rfl, Q.commutes r⟩
    diff' {a x y} i := by
      rintro ⟨u, hu, rfl⟩
      refine ⟨F i u, ?_, (hE i u).symm⟩
      change _ = c.t (-d) * D i u.1
      rw [neg_add_rev, c.mul, ← hu, D.mul, c.diff, zero_mul, zero_add, mul_assoc] }
  refine ⟨_, inferInstance, inferInstance, E, P, ⟨?_, ?_, ?_⟩⟩
  · rintro a x _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    exact congrArg _ (Subtype.ext (hu.symm.trans hv))
  · intro a x
    rw [← c.cancel (a := -a), neg_add_cancel]
    constructor
    · exact fun hx => ⟨_, ⟨_, hx⟩, rfl, rfl⟩
    · rintro ⟨_, u, hu, -⟩
      rw [hu]
      exact u.2
  · intro a x
    rw [← c.cancel (a := -a), neg_add_cancel_left]
    constructor
    · exact fun hx => ⟨⟨_, hx.mono hq⟩, rfl, (kernel _).mpr hx⟩
    · rintro ⟨u, hu, hv⟩
      rw [hu]
      exact (kernel u).mp hv

end Worth

namespace Scale

variable {K : Scale} {ι : Type} (d : ℝ)

/-- Symbol pricing on jets (loss d per derivative). -/
@[expose] public def jetWorth (K : Scale) (d : ℝ) : Worth (K.J ι ℂ) where
  pay := JBd d
  mono' := JBd.mono
  zero' := JBd.zero
  add' := JBd.add
  mul' := JBd.mul
  rat' q := by
    change JBd d 0 (Jet.const (algebraMap ℚ _ q) : K.J ι ℂ)
    apply JBd.const
    have h : algebraMap ℚ (K.A ℂ) = A.const.comp (algebraMap ℚ ℂ) :=
      Subsingleton.elim ..
    rw [h]
    exact A.Bd.const _

public theorem jetSlope (K : Scale) :
    (jetWorth (ι := ι) K d).Slope d (Diff.jet _ _) :=
  fun _ _ hx i => JBd.diff hx i

@[expose] public def coin (K : Scale) (a : ℝ) : K.J ι ℂ :=
  Jet.const (A.ofReal (K.asc (K.val ^ a)))

variable (K)

public theorem coin_zero : K.coin 0 = (1 : K.J ι ℂ) := by
  simp only [coin, Real.rpow_zero, asc_one, map_one]
  rfl

public theorem coin_add (a b : ℝ) :
    K.coin (a + b) = (K.coin a * K.coin b : K.J ι ℂ) := by
  unfold coin
  rw [asc_congr (Ev.all (Real.rpow_add K.pos a b))]
  rw [asc_mul (K.pow_mag a).bd.modt (K.pow_mag b).bd.modt, map_mul]
  exact map_mul (algebraMap (K.A ℂ) (K.J ι ℂ)) _ _

public theorem coin_bd (a : ℝ) : JBd d a (K.coin a : K.J ι ℂ) :=
  JBd.const (A.bd_ofReal.mpr (K.pow_mag _).bd.asc)

@[expose] public def jetCoins :
    (jetWorth (ι := ι) K d).Coins (Diff.jet _ _) where
  t := coin K
  one := coin_zero K
  mul := coin_add K
  cost := coin_bd (K := K) d
  diff i _ := Jet.diff_const i _

public theorem jetCut {q : ℝ} (hq : q ≤ 0) :
    ∃ R : Type, ∃ _ : CommRing R, ∃ _ : Algebra ℚ R, ∃ D : Diff ι R,
    ∃ P : RateLink d (Diff.jet _ _) D, (K.jetWorth d).Cut q P :=
  Worth.exists_cut (K.jetSlope d) (K.jetCoins d) hq

end Scale

/-! ## Priced scale with given log derivative -/

private theorem factor {ι R : Type} [CommRing R]
    (a : ι → Jet ι R) (ha : ∀ i j, (a j).diff i = (a i).diff j) :
    ∃ m : Jet ι R, m.coeff [] = 1 ∧ ∀ i, m.diff i = a i * m := by
  -- Primitive by consing coefficients; then formal exponential.
  have cons (f : Jet ι R) i w : f.coeff (i :: w) = (f.diff i).coeff w :=
    f.perm (List.perm_append_singleton ..).symm
  let g : Jet ι R := ⟨(fun | [] => 0 | i :: w => (a i).coeff w), fun {u v} h => by
    induction h with
    | nil => rfl
    | cons i h => exact (a i).perm h
    | swap i j w =>
      change (a j).coeff (i :: w) = (a i).coeff (j :: w)
      rw [cons, cons, ha]
    | trans _ _ ih ih' => exact ih.trans ih'⟩
  have grad i : g.diff i = a i := Jet.ext fun w => (cons g i w).symm
  let ex : Jet Unit R := ⟨fun _ => 1, fun _ => rfl⟩
  refine ⟨Jet.subst (fun _ => g) ex, rfl, fun i => ?_⟩
  rw [Jet.diff_subst, Fintype.sum_unique, grad]
  rfl

open Scale

/-- Square-scale: log derivative twice the given closed one-form;
priced at zero when the one-form is priced at the differential degree. -/
public theorem Scale.logFactor {K : Scale} {ι : Type} {d : ℝ} {z : ι → K.J ι ℂ}
    (hz : ∀ i j, (z j).diff i = (z i).diff j)
    (p : ∀ i, JBd d d (z i)) :
    ∃ m n : K.J ι ℂ, m*n = 1 ∧ (∀ i, m.diff i = 2 * z i * m) ∧ JBd d 0 m ∧ JBd d 0 n := by
  obtain ⟨m, e, grad⟩ := factor (fun i => z i + z i) (fun _ _ => by rw [Jet.diff_add, Jet.diff_add, hz])
  have mul {a : ℝ} {x : K.J ι ℂ} (hx : JBd d a x) : JBd d a (x * m) := by
    intro w
    induction w using List.reverseRecOn generalizing a x with
    | nil => rw [Jet.coeff_mul_nil, e, mul_one]; exact hx []
    | append_singleton w i ih =>
      rw [Jet.coeff_snoc, Jet.diff_mul, grad, ← mul_assoc, ← add_mul,
        List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one,
        add_mul, one_mul, add_comm _ d, ← add_assoc]
      exact ih ((hx.diff i).add (hx.mul ((p i).add (p i))))
  have hm : JBd d 0 m := one_mul m ▸ mul JBd.one
  have u := (Jet.isUnit_iff m).mpr (e.symm ▸ isUnit_one)
  exact ⟨_, _, Ring.mul_inverse_cancel _ u, by simpa only [two_mul] using grad, hm,
    neg_zero (G := ℝ) ▸ hm.inv (by rw [e]; exact A.Mag.one.2)⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
