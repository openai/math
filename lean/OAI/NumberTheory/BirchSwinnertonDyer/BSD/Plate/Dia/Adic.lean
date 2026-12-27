module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.FiniteType.AdicFit

/-!
# Adic API

* `S.red p n`: reduction map to mod p^n; `S.rational p`: push ℤp to ℚp.
* `h.adic p` for `h : S.FiniteType`: properties, including
  `red_ext`, `red_lift`, `red_ker`, `rat_span`, `rat_ker`, weak continuity
  criterion `tendsto`. See `AdicBase`.
* Given a family of transformations `u : S.AdicSeed T` on finite rings,
  compatible with all additive maps, we get `u.extend A` for all
  GalTags. Defeq `u.app A` on finite. Linear. Compatible with
  ring maps if S,T finite type.
* Propagation of identities that behave well along coefficient maps:
  `adic_eq₀`, `adic_eq₁`, `adic_eq₂`. Template:

```
example : ∀ (A : Type) [CommRing A] [GalTag A] x, f A x = g A x := by
  refine adic_eq₁ h k ?_ ?_ ?_
  · -- finite case
  · -- compatibility with coefficients from ℤp
    simp only [ ... ]
  · -- compatibility with natural scaling (over ℚp)
    simp only [map_nsmul]
```

* Continuity: for a family `f` of transformations over ℚp,
  `tendsto_adic` reduces continuity (scalar-valued via any test
  vector and functional) by giving compatible family over ℤp
  with locally constant reductions of outputs.
  Variant `tendsto_galTag` for families varying over all GalTag.

-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology

namespace BSD.Plate.Dia

variable {S T V : Dia TopCat.{0}}

lemma AdicSeed.grow (u : AdicSeed S T) (h : S.FiniteType) (k : T.FiniteType) :
    ∃ v, Grows v u :=
  u.grow_of_fit (fun _ => h.adic _) (fun _ => k.adic _)

lemma AdicSeed.extB_extend (u : AdicSeed S T) (h : S.FiniteType) (k : T.FiniteType)
    {A B : Type} [CommRing A] [CommRing B] [GalTag A] [GalTag B]
    (c : A →+* B) (x) :
    T.extB c (u.extend A x) = u.extend B (S.extB c x) := by
  rw [u.extend_eq (u.grow h k), u.extend_eq (u.grow h k)]
  exact u.full.extB c x

@[instance_reducible] def AdicSeed.map (u : AdicSeed S T) (h : S.FiniteType) (k : T.FiniteType) :
    AdicMap S T where
  app := u.extend
  linear := u.linear_extend
  extB := u.extB_extend h k

lemma adic_eq₀ (k : T.FiniteType)
    {f g : ∀ (A : Type) [CommRing A] [GalTag A], T.B A}
    (fin : ∀ (A : Type) [CommRing A] [Finite A], f A = g A)
    (coeff : ∀ (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [GalTag A]
      (u : ℤ_[p] →+* A),
      T.extB u (f ℤ_[p]) = T.extB u (g ℤ_[p]) ↔ f A = g A) :
    ∀ (A : Type) [CommRing A] [GalTag A], f A = g A := by

  have int (p : ℕ) [Fact p.Prime] : f ℤ_[p] = g ℤ_[p] :=
    (k.adic p).red_ext _ _ fun n => (coeff ..).mpr (fin _)
  intro A _ tag
  cases tag
  · exact fin _
  · exact int _
  · rename_i p _
    exact (coeff p _ (algebraMap _ _)).mp (congrArg _ (int p))

lemma adic_eq₁ (h : S.FiniteType) (k : T.FiniteType)
    {f g : ∀ (A : Type) [CommRing A] [GalTag A], S.B A → T.B A}
    (fin : ∀ (A : Type) [CommRing A] [Finite A] x, f A x = g A x)
    (coeff : ∀ (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [GalTag A]
      (u : ℤ_[p] →+* A) x,
      T.extB u (f ℤ_[p] x) = T.extB u (g ℤ_[p] x) ↔
        f A (S.extB u x) = g A (S.extB u x))
    (scale : ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) x,
      m • f ℚ_[p] x = m • g ℚ_[p] x ↔ f ℚ_[p] (m • x) = g ℚ_[p] (m • x)) :
    ∀ (A : Type) [CommRing A] [GalTag A] x, f A x = g A x := by
  have int (p : ℕ) [Fact p.Prime] (x) : f ℤ_[p] x = g ℤ_[p] x :=
    (k.adic p).red_ext _ _ fun n => (coeff ..).mpr (fin _ _)
  intro A _ tag
  cases tag
  · exact fin _
  · exact int _
  · rename_i p _

    intro x
    obtain ⟨n,a,e⟩ := (h.adic p).rat_span x
    apply p_pow_smul_injective p n
    rw [scale,← e]
    exact (coeff ..).mp (congrArg _ (int p _))

lemma adic_eq₂ (h : S.FiniteType) (l : V.FiniteType) (k : T.FiniteType)
    {f g : ∀ (A : Type) [CommRing A] [GalTag A], S.B A → V.B A → T.B A}
    (fin : ∀ (A : Type) [CommRing A] [Finite A] x y, f A x y = g A x y)
    (coeff : ∀ (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [GalTag A]
      (u : ℤ_[p] →+* A) x y,
      T.extB u (f ℤ_[p] x y) = T.extB u (g ℤ_[p] x y) ↔
        f A (S.extB u x) (V.extB u y) = g A (S.extB u x) (V.extB u y))
    (scale : ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) x y,
      m • m • f ℚ_[p] x y = m • m • g ℚ_[p] x y ↔
      f ℚ_[p] (m • x) (m • y) = g ℚ_[p] (m • x) (m • y)) :
    ∀ (A : Type) [CommRing A] [GalTag A] x y, f A x y = g A x y := by
  have int (p : ℕ) [Fact p.Prime] (x y) : f ℤ_[p] x y = g ℤ_[p] x y :=
    (k.adic p).red_ext _ _ fun n => (coeff ..).mpr (fin _ _ _)

  intro A _ tag
  cases tag
  · exact fin _
  · exact int _
  · rename_i p _
    intro x y
    obtain ⟨n,⟨a,e⟩,b,d⟩ := AdicFit.two p (h.adic p) (l.adic p) x y
    apply p_pow_smul_injective p n
    apply p_pow_smul_injective p n
    rw [scale,← e,← d]
    exact (coeff ..).mp (congrArg _ (int p _ _))

namespace AdicMap

@[instance_reducible] def comp (v : AdicMap T V) (u : AdicMap S T) : AdicMap S V where
  app A := (v.app A).comp (u.app A)
  linear A := (v.linear A).comp (u.linear A)
  extB c x := by rw [DG.Hom.comp_apply, DG.Hom.comp_apply,v.extB,u.extB]

@[instance_reducible] def id (S : Dia TopCat.{0}) : AdicMap S S where
  app A := (S.B A).id
  linear _ := fun _ _ => rfl
  extB _ _ := rfl

lemma eq_of_finite (u v : AdicMap S T) (h : S.FiniteType) (k : T.FiniteType)
    (fin : ∀ (A : Type) [CommRing A] [Finite A] x, u.app A x = v.app A x) :
    ∀ (A : Type) [CommRing A] [GalTag A] x, u.app A x = v.app A x := by
  refine adic_eq₁ h k ?_ ?_ ?_
  · exact fin
  · simp only [u.extB, v.extB, implies_true]
  · simp only [map_nsmul, implies_true]

end AdicMap

variable {I : Type*} {l : Filter I}

lemma FiniteType.tendsto_integral (k : T.FiniteType)
    (p : ℕ) [Fact p.Prime] (y : I → T.B ℤ_[p]) (x)
    (e : ∀ n, ∀ᶠ i in l, T.red p n (y i) = T.red p n x)
    (w : T.B ℚ_[p] →ₗ[ℚ_[p]] ℚ_[p]) :
    Tendsto (fun i => w (T.rational p (y i))) l (𝓝 (w (T.rational p x))) :=
  (k.adic p).tendsto y x e w

lemma tendsto_adic (h : S.FiniteType) (k : T.FiniteType)
    {d : ℤ}
    (p : ℕ) [Fact p.Prime]
    (f : I → (S.B ℚ_[p]).Hom (T.B ℚ_[p]) d)
    (g : I → S.B ℤ_[p] → T.B ℤ_[p])
    (r : ∀ i x, T.rational p (g i x) = f i (S.rational p x))
    (i₀ : I)
    (e : ∀ n x, ∀ᶠ i in l, T.red p n (g i x) = T.red p n (g i₀ x))
    (w : T.B ℚ_[p] →ₗ[ℚ_[p]] ℚ_[p]) (x) :
    Tendsto (fun i => w (f i x)) l (𝓝 (w (f i₀ x))) := by
  obtain ⟨n,y,hy⟩ := (h.adic p).rat_span x
  have t := k.tendsto_integral p (fun i => g i y) (g i₀ y) (fun m => e m y) w

  have hp : ((p ^ n : ℕ) : ℚ_[p]) ≠ 0 := by
    exact_mod_cast pow_ne_zero n (Fact.out : p.Prime).ne_zero
  have k (i) : ((p ^ n : ℕ) : ℚ_[p])⁻¹ * w (T.rational p (g i y)) = w (f i x) := by
    rw [r,hy,map_nsmul,map_nsmul,nsmul_eq_mul,inv_mul_cancel_left₀ hp]
  simpa only [k] using t.const_mul ((p ^ n : ℕ) : ℚ_[p])⁻¹

lemma tendsto_galTag (h : S.FiniteType) (k : T.FiniteType)
    {d : ℤ}
    (f : I → ∀ (A : Type) [CommRing A] [GalTag A], (S.B A).Hom (T.B A) d)
    (i₀ : I)
    (p : ℕ) [Fact p.Prime]
    (r : ∀ i (A : Type) [CommRing A] [GalTag A] (u : ℤ_[p] →+* A) x,
      T.extB u (f i _ x) = f i A (S.extB u x))
    (e : ∀ (A : Type) [CommRing A] [Finite A] x,
      ∀ᶠ i in l, f i A x = f i₀ A x)
    (w : T.B ℚ_[p] →ₗ[ℚ_[p]] ℚ_[p]) (x) :
    Tendsto (fun i => w (f i ℚ_[p] x)) l (𝓝 (w (f i₀ ℚ_[p] x))) := by
  refine tendsto_adic h k p (fun i => f i _) (fun i => f i _)
    (fun i => r i _ _) i₀ ?_ w x
  intro n y
  simp only [red, r]
  exact e ..

end BSD.Plate.Dia

end OAI.NumberTheory.BirchSwinnertonDyer
