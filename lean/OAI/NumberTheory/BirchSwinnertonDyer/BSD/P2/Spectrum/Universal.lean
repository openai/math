module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum.Test
public import Mathlib.Order.Filter.AtTopBot.Finset
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum


open Ops Filter
open MvPolynomial (X aeval)

variable {d : Type} {P : Shifts d} {n : ℕ}

@[simp] theorem TestAlg.eval_letter (T : TestAlg P) (x : Fin n → T.A) (l : P.Letter) :
    T.eval x (X (.inl l)) = T.letter l := by simp [TestAlg.eval]

@[simp] theorem TestAlg.eval_input (T : TestAlg P) (x : Fin n → T.A) (i : Fin n) :
    T.eval x (X (.inr i)) = x i := by simp [TestAlg.eval]

@[simp] theorem TestAlg.coeff_X (T : TestAlg P) (l : P.Letter) :
    T.coeff (X l) = T.letter l := by simp [TestAlg.coeff]

section
variable [Fintype d]

structure Universal (T : TestAlg P) : Prop where
  rel (e : P.EqIdx) : T.coeff (P.rel e) = 0
  solve (p : Test P) : (∀ j, T.eval 0 (p.term j) = 0) → ∃ x, Solves p T x

end

universe v

theorem quotient_test
    {R : Type v} [CommRing R] [Algebra ℚ R]
    (I : Ideal R) (hsq : ∀ x : R, x * x ∈ I → x ∈ I)
    (letter : P.Letter → R)
    (W : Band d → Submodule ℚ R) (mono : Monotone W)
    (sat : ∀ {x}, x ∈ I → ∀ b, x ∈ W b)
    (empty : ∀ {x}, x ∈ W ⊥ → x ∈ I)
    (meet : ∀ {b c x}, x ∈ W b → x ∈ W c → x ∈ W (b ⊓ c))
    (mul : ∀ {b c x y}, x ∈ W b → y ∈ W c → x * y ∈ W (b + c))
    (shift : ∀ {b x} l, x ∈ W b → letter l * x ∈ W (b.shift (P.shape l))) :
    ∃ (T : TestAlg.{v} P) (q : R →ₐ[ℚ] T.A),
      (∀ l, q (letter l) = T.letter l) ∧
      (∀ x, q x = 0 ↔ x ∈ I) ∧
      (∀ x b, q x ∈ T.W b ↔ x ∈ W b) := by
  let q := Ideal.Quotient.mkₐ ℚ I
  have hz (x) : q x = 0 ↔ x ∈ I := Ideal.Quotient.eq_zero_iff_mem
  let V b := (W b).map q.toLinearMap
  have hm (x b) : q x ∈ V b ↔ x ∈ W b := by
    refine ⟨?_, fun h => ⟨x, h, rfl⟩⟩
    rintro ⟨y, hy, e : q y = q x⟩
    have : x - y ∈ I := (hz _).mp (by rw [map_sub, e, sub_self])
    simpa using (W b).add_mem (sat this b) hy
  have surj : Function.Surjective q := Ideal.Quotient.mk_surjective
  refine ⟨{
    A := R ⧸ I
    square := ?_
    letter := fun l => q (letter l)
    W := V
    mono := fun _ _ h => Submodule.map_mono (mono h)
    empty := ?_
    meet := ?_
    mul := ?_
    shift := ?_
  }, q, fun _ => rfl, hz, hm⟩
  · intro x; obtain ⟨x, rfl⟩ := surj x
    rw [← map_mul, hz, hz]
    exact hsq x
  · intro x; obtain ⟨x, rfl⟩ := surj x
    rw [hm,hz]
    exact empty
  · intro b c x; obtain ⟨x, rfl⟩ := surj x
    rw [hm, hm, hm]
    exact meet
  · rintro b c _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨_, mul hx hy, map_mul q _ _⟩
  · rintro b _ l ⟨x, hx, rfl⟩
    exact ⟨_, shift l hx, map_mul q _ _⟩

/-- Transport evaluation through polynomial substitution. -/
theorem TestAlg.eval_comp (T : TestAlg P) {R : Type*} [CommRing R] [Algebra ℚ R]
    (q : R →ₐ[ℚ] T.A) (letter : P.Letter → R) (hl : ∀ l, q (letter l) = T.letter l)
    (x : Fin n → R) (t : Term P n) :
    q (aeval (Sum.elim letter x) t) = T.eval (q ∘ x) t := by
  have eq : q.comp (aeval (Sum.elim letter x)) = T.eval (q ∘ x) := by
    ext (l|i) <;> simp [hl]
  rw [← eq]; rfl

theorem TestAlg.coeff_comp (T : TestAlg P) {R : Type*} [CommRing R] [Algebra ℚ R]
    (q : R →ₐ[ℚ] T.A) (letter : P.Letter → R) (hl : ∀ l, q (letter l) = T.letter l)
    (t : P.Poly) :
    q (aeval letter t) = T.coeff t := by
  have eq : q.comp (aeval letter) = T.coeff := by
    ext l; simp [hl]
  rw [← eq]; rfl

private theorem limit_test
    {R : Type} [CommRing R] [Algebra ℚ R]
    (letter : P.Letter → R)
    {ι : Type} (l : Filter ι) (M : ι → TestAlg P)
    (f : ∀ i, R →ₐ[ℚ] (M i).A)
    (hl : ∀ i a, f i (letter a) = (M i).letter a) :
    ∃ (T : TestAlg.{0} P) (q : R →ₐ[ℚ] T.A),
      (∀ a, q (letter a) = T.letter a) ∧
      (∀ x, q x = 0 ↔ ∀ᶠ i in l, f i x = 0) ∧
      (∀ x b, q x ∈ T.W b ↔ ∀ᶠ i in l, f i x ∈ (M i).W b) := by
  let I : Ideal R := {
    carrier := {x | ∀ᶠ i in l, f i x = 0}
    zero_mem' := Eventually.of_forall fun i => map_zero _
    add_mem' := fun h g => Eventually.mp (Eventually.and h g)
      (Eventually.of_forall fun i e => by rw [map_add,e.1,e.2,add_zero])
    smul_mem' := fun r _ h => Eventually.mono h fun i e => by rw [smul_eq_mul,map_mul,e,mul_zero]
  }
  let W (b) : Submodule ℚ R := {
    carrier := {x | ∀ᶠ i in l, f i x ∈ (M i).W b}
    zero_mem' := Eventually.of_forall fun i => by simp
    add_mem' := fun h g => (Eventually.and h g).mono fun i e =>
      by rw [map_add]; exact Submodule.add_mem _ e.1 e.2
    smul_mem' := fun r _ h => Eventually.mono h fun i e =>
      by rw [map_smul]; exact Submodule.smul_mem _ _ e
  }
  refine quotient_test I ?_ letter W ?_ ?_ ?_ ?_ ?_ ?_

  · exact fun x h => Eventually.mono h fun i e =>
      (M i).square (by rwa [← map_mul])
  · exact fun a b hab _ h => Eventually.mono h fun i e => (M i).mono hab e
  · exact fun h b => Eventually.mono h fun i e => by simp [e]
  · exact fun h => Eventually.mono h fun i => (M i).empty
  · exact fun hx hx' => (Eventually.and hx hx').mono
      fun i e => (M i).meet e.1 e.2
  · exact fun hx hy => (Eventually.and hx hy).mono
      fun i e => by rw [map_mul]; exact (M i).mul e.1 e.2
  · exact fun a h => Eventually.mono h fun i e =>
      by rw [map_mul, hl]; exact (M i).shift a e

theorem Solvable.universal [Fintype d] (hs : Solvable P)
    : ∃ T : TestAlg.{0} P, Universal T := by
  classical
  let ι := Test P × Finset P.EqIdx
  choose M x hrel hsolve using fun i : ι => hs i.1 i.2
  let l : Filter ι := comap Prod.snd atTop
  let R := MvPolynomial (P.Letter ⊕ (Σ p : Test P, Fin p.n)) ℚ
  let letter (a : P.Letter) : R := X (.inl a)
  let input (p : Test P) (j : Fin p.n) : R := X (.inr ⟨p,j⟩)
  let f (i : ι) : R →ₐ[ℚ] (M i).A := aeval (Sum.elim (M i).letter
    fun z => if h : z.1 = i.1 then x i (Fin.cast (congrArg Test.n h) z.2) else 0)
  have fl (i a) : f i (letter a) = (M i).letter a := by simp [R, f,letter]
  have diag (i) : f i ∘ input i.1 = x i := by funext; simp [R, input,f]
  have off (p : Test P) (i) (h : p ≠ i.1) : f i ∘ input p = 0 := by
    funext; simp [R, input,f,h]
  obtain ⟨T,q,ql,hz,hm⟩ := limit_test letter l M f fl
  refine ⟨T, ?_, ?_⟩
  · intro e
    rw [← T.coeff_comp q _ ql, hz]
    have tend : Tendsto Prod.snd l atTop := tendsto_comap
    filter_upwards [tend.eventually (eventually_finset_mem_atTop e)] with i hi
    rw [(M i).coeff_comp (f i) _ (fl i)]
    exact hrel i e hi
  intro p h0
  refine ⟨q ∘ input p, ?_, ?_, ?_⟩
  · intro he
    have hev : ∀ᶠ i in l, ∀ j, f i (input p j) = 0 :=
      eventually_all.mpr fun j => (hz _).mp (congrFun he j)
    have tend : Tendsto (Prod.mk p) atTop l := tendsto_comap_iff.mpr tendsto_id
    obtain ⟨E,hE⟩ := (tend.eventually hev).exists
    apply (hsolve (p,E)).ne
    rw [← diag]
    exact funext hE
  · intro j
    refine (hm _ _).mpr (Eventually.of_forall fun i => ?_)
    change (f i ∘ input p) j ∈ _
    by_cases h : p = i.1
    · subst p
      rw [diag]
      exact (hsolve i).mem j
    · rw [off p i h]; simp
  · intro j
    rw [← T.eval_comp q _ ql, hm, hz]
    intro hev
    have hev0 : ∀ᶠ i in l, f i (aeval (Sum.elim letter 0) (p.term j)) = 0 := by
      rw [← hz, T.eval_comp q _ ql]
      simpa [Function.comp_def] using! h0 j
    filter_upwards [hev, hev0] with i hi hi0
    rw [(M i).eval_comp (f i) _ (fl i)] at hi hi0 ⊢
    by_cases h : p = i.1
    · subst p
      rw [diag] at hi ⊢
      exact (hsolve i).test j hi
    · rw [off p i h]
      simpa [Function.comp_def] using! hi0

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum
