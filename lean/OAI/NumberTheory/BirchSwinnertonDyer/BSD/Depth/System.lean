module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Chain
public import OAI.NumberTheory.BirchSwinnertonDyer.TopCat


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound

namespace BSD.Depth

/-- A weight system. `w` is the universe of families. -/
structure WSys.{w, v, u} (C : Type u) [Category.{v} C] (R : Type) where
  /-- The weight test. -/
  Good {I : Type w} {X Y : I → C}
      (u : I → ℝ) (r : I → R) (w : I → ℝ) (F : ∀ i, X i ⟶ Y i) : Prop

universe w v u₀

namespace WSys

variable {C : Type u₀} [Category.{v} C] {R : Type} [AddCommMonoid R] [SemilatticeSup R]
  [Preadditive C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]

/-- Laws supporting the propagation calculus. -/
class Law (S : WSys.{w} C R) : Prop where
  reindex {I J : Type w} {X Y : I → C} {u r w} {F : ∀ i, X i ⟶ Y i}
    (h : S.Good u r w F) (e : J → I) :
    S.Good (fun j => u (e j)) (fun j => r (e j)) (fun j => w (e j)) (fun j => F (e j))
  mono {I : Type w} {X Y : I → C} {u u' r w} {F : ∀ i, X i ⟶ Y i}
    (h : S.Good u r w F) (hu : Poly u' u) : S.Good u' r w F
  relax {I : Type w} {X Y : I → C} {u r r' w} {F : ∀ i, X i ⟶ Y i}
    (h : S.Good u r w F) (hr : ∀ i, r i ≤ r' i) : S.Good u r' w F
  of_le_add {I : Type w} {X Y : I → C} {u r w w'} {F : ∀ i, X i ⟶ Y i}
    (h : S.Good u r w F) {p} (hp : Poly u p) (hw : ∀ i, w i ≤ w' i + p i) :
    S.Good u r w' F
  glue {I : Type w} {X Y : I → C} {u : I → ℝ} {r : I → R}
    {w : I → ℝ} {F : ∀ i, X i ⟶ Y i} (p : I → Prop)
    (hp : S.Good (fun i : {i // p i} => u i) (fun i => r i)
      (fun i => w i) (fun i => F i))
    (hn : S.Good (fun i : {i // ¬ p i} => u i) (fun i => r i)
      (fun i => w i) (fun i => F i)) : S.Good u r w F
  zero {I : Type w} {X Y : I → C} {u r w} :
    S.Good u r w (fun i => (0 : X i ⟶ Y i))
  id {I : Type w} {X : I → C} {u} :
    S.Good u (fun _ => 0) (fun _ => 0) (fun i => 𝟙 (X i))
  add {I : Type w} {X Y : I → C} {u r w} {F G : ∀ i, X i ⟶ Y i}
    (h : S.Good u r w F) (h' : S.Good u r w G) :
    S.Good u r w (fun i => F i + G i)
  neg {I : Type w} {X Y : I → C} {u r w} {F : ∀ i, X i ⟶ Y i}
    (h : S.Good u r w F) : S.Good u r w (fun i => - F i)
  comp {I : Type w} {X Y Z : I → C} {u r r' w w'} {F : ∀ i, X i ⟶ Y i} {G : ∀ i, Y i ⟶ Z i}
    (h : S.Good u r w F) (h' : S.Good u r' w' G) :
    S.Good u (fun i => r i + r' i) (fun i => w i + w' i) (fun i => F i ≫ G i)
  chain {I : Type w} {u : I → ℝ} {n : I → ℕ} {X : ∀ i, Fin (n i+1) → C}
    {r : ∀ i, Fin (n i) → R} {w : ∀ i, Fin (n i) → ℝ}
    {F : ∀ i j, X i (src j) ⟶ X i (tgt j)}
    (hn : Poly u (fun i => n i))
    (h : S.Good (fun p : Σ i, Fin (n i) => u p.1)
      (fun p => r p.1 p.2) (fun p => w p.1 p.2) (fun p => F p.1 p.2)) :
    S.Good u (fun i => ∑ j, r i j) (fun i => ∑ j, w i j) (fun i => BSD.chain (F i))
  series {I : Type w} {X Y : I → C} {J : I → Type}
    {u w : I → ℝ} {r : I → R} {F : ∀ i, J i → (X i ⟶ Y i)} (d : ∀ i, J i → ℕ)
    (fin : ∀ i n, Finite {j // d i j ≤ n})
    (card : Moderate (fun p : I × ℕ => |u p.1| + ell p.2)
      (fun p => Nat.card {j // d p.1 j ≤ p.2}))
    (h : S.Good (fun p : Σ i, J i => |u p.1| + ell (d p.1 p.2))
      (fun p => r p.1) (fun p => w p.1 - d p.1 p.2) (fun p => F p.1 p.2)) :
    (∀ i, Summable (F i)) ∧ S.Good u r w (fun i => ∑' j, F i j)

/-- Compatibility of weights with scalar multiplication. -/
class LawLinear (𝕜 : Type*) [NormedField 𝕜] (S : WSys.{w} C R) [Linear 𝕜 C] : Prop where
  smul {I : Type w} {X Y : I → C} {u r w} {F : ∀ i, X i ⟶ Y i} (h : S.Good u r w F)
    {e : I → ℝ} (a : I → 𝕜) (ha : ∀ i, ‖a i‖ ≤ Real.exp (e i)) :
    S.Good u r (fun i => w i + e i) (fun i => a i • F i)

namespace Good

export Law (reindex mono relax of_le_add glue zero id add neg comp chain series)
export LawLinear (smul)


variable {S : WSys.{w} C R} [S.Law]
  {I : Type w} {X Y : I → C} {u : I → ℝ} {r : I → R}
  {w : I → ℝ} {F G : ∀ i, X i ⟶ Y i}

lemma of_le (h : S.Good u r w F) {w'} (hw : ∀ i, w i ≤ w' i) :
    S.Good u r w' F :=
  h.of_le_add (.const _ 0) (by simpa using hw)

lemma sub (h : S.Good u r w F) (k : S.Good u r w G) :
    S.Good u r w (fun i => F i - G i) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

lemma of_eqToHom (p : ∀ i, X i = Y i) :
    S.Good u (fun _ => 0) (fun _ => 0) (fun i => eqToHom (p i)) := by
  obtain rfl := funext p
  simpa only [eqToHom_refl] using
    (Law.id (S := S) (X := X) (u := u))

/-- Weight criterion for matrices of zeros and identities. -/
lemma of_partial_id (h : ∀ i, F i = 0 ∨
    (∃ e : X i = Y i, F i = eqToHom e) ∧ 0 ≤ r i ∧ 0 ≤ w i) :
    S.Good u r w F := by
  apply Law.glue (fun i => F i = 0)
  · have : (fun i : {i // F i = 0} => F i) = fun _ => 0 := funext fun i => i.property
    rw [this]
    exact Law.zero
  · have hp := fun i : {i // ¬ F i = 0} => (h i).resolve_left i.property
    choose e he using fun i => (hp i).1
    rw [funext he]
    exact ((of_eqToHom e).relax (fun i => (hp i).2.1)).of_le fun i => (hp i).2.2

lemma smul_const {𝕜 : Type*} [NormedField 𝕜] [Linear 𝕜 C] [LawLinear 𝕜 S]
    (h : S.Good u r w F) (a : 𝕜) : S.Good u r w (fun i => a • F i) :=
  (h.smul (e := fun _ => ‖a‖) _ (fun _ => by linarith [Real.add_one_le_exp ‖a‖])).of_le_add
    (.const _ ‖a‖) (fun _ => le_rfl)

/-- Sum families of moderate size. -/
lemma sum {J : I → Type} [∀ i, Fintype (J i)] {f : ∀ i, J i → (X i ⟶ Y i)}
    (hJ : Moderate u (fun i => Nat.card (J i)))
    (h : S.Good (fun p : Σ i, J i => u p.1) (fun p => r p.1)
      (fun p => w p.1) (fun p => f p.1 p.2)) :
    S.Good u r w (fun i => ∑ j, f i j) := by
  have he : (fun i => ∑' j, f i j) = fun i => ∑ j, f i j := funext fun _ => tsum_fintype _
  rw [← he]
  refine (Law.series (fun _ _ => 0) (by intros; infer_instance) ?_ ?_).2
  · apply ((hJ.comp (fun p : I × ℕ => p.1)).mono ?_).of_le'
    · intro p
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast Nat.card_le_card_of_injective _ Subtype.val_injective
    · exact (Poly.refl _).of_le' fun p => le_add_of_nonneg_right (ell_nonneg _)
  · simp only [Nat.cast_zero, ell_zero, add_zero, sub_zero]
    exact h.mono ((Poly.refl _).of_le' fun _ => le_rfl)

open Filter

/-- At fixed index cost and fixed auxiliary label, a sufficiently negative
weight implies an arbitrarily small arrow, uniformly within a family.
This follows even in the abstract system by summing a test sequence. -/
lemma small [IsTopCat C] {A B : C} {x : ℝ} {r : R} {f : I → (A ⟶ B)}
    (h : S.Good (fun _ => x) (fun _ => r) w f)
    {V : Set (A ⟶ B)} (hV : V ∈ nhds 0) :
    ∃ y, ∀ i, w i ≤ y → f i ∈ V := by
  by_contra! bad
  choose i hi hb using fun n : ℕ => bad (- (n:ℝ))
  have hs : Summable (fun n => f (i n)) := by
    refine (Law.series (S := S) (I := I) (F := fun _ n => f (i n)) (u := fun _ => x)
      (r := fun _ => r) (w := fun _ => 0) (fun _ n => n) ?_ ?_ ?_).1 (i 0)
    · intros; exact inferInstanceAs (Finite (Set.Iic _))
    · have hm : Moderate (fun p : I × ℕ => |x| + ell p.2) (fun p => p.2) :=
        (Poly.refl _).of_le' fun p => by
          rw [abs_of_nonneg (ell_nonneg _)]
          exact le_add_of_nonneg_left (abs_nonneg _)
      apply (hm.add (.const _ 1)).congr
      intro p
      change _ = (Nat.card (Set.Iic p.2):ℝ)
      simp
    · exact ((h.reindex (fun p : Σ _ : I, ℕ => i p.2)).mono (.const _ x)).of_le fun p => by
        simpa only [zero_sub] using hi p.2
  obtain ⟨n,hn⟩ := (hs.tendsto_atTop_zero.eventually_mem hV).exists
  exact hb n hn

end Good

end WSys

end BSD.Depth

end OAI.NumberTheory.BirchSwinnertonDyer
