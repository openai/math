module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Jet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary.Flags
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Columns.ColumnsSubspace

/-!

# Pole filtration on the horizontal constants

Criterion for a *splitting* onto the jth filtration step: at every coefficient
prime the arrow projects onto that subspace in columns coordinates.

Criterion for filtered arrows: preserve all such subspaces.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
open _root_.CategoryTheory CategoryTheory Log Columns

variable {C : Context} (P : Pool C) {U V W : Primary}

abbrev dip (C : Context) (p : Nat.Primes) : Raw C.R.A ⥤ Raw (C.R.F p) where
  obj X := X.finite p
  map f := f.finite p
  map_id := (Raw.baseChange C.R.W.aAQ ⋙ Raw.baseChange (C.R.af p)).map_id
  map_comp := (Raw.baseChange C.R.W.aAQ ⋙ Raw.baseChange (C.R.af p)).map_comp

scoped instance (C : Context) (p : Nat.Primes) : (dip C p).Additive :=
  inferInstanceAs (Raw.baseChange C.R.W.aAQ ⋙ Raw.baseChange (C.R.af p)).Additive

theorem dip_inj {X Y : Raw C.R.A} {f g : X ⟶ Y}
    (h : ∀ p, (dip C p).map f = (dip C p).map g) : f = g := by
  let p : Nat.Primes := ⟨2,Nat.prime_two⟩
  have := Raw.faithful_baseChange _ C.R.W.aAQ_injective
  have := Raw.faithful_baseChange _ (C.R.af_injective p)
  exact (Raw.baseChange C.R.W.aAQ ⋙ Raw.baseChange (C.R.af p)).map_injective (h p)

/-- Projects onto j. -/
def Retains (j : ℕ) (e : P.D V ⟶ P.D V) : Prop :=
  ∀ p, (P.jetD V p).Crop (V.flag p j) ((dip C p).map e)

/-- Filtered arrow. -/
def Follows (f : P.D U ⟶ P.D V) : Prop :=
  ∀ p j, (P.jetD U p).Carries (P.jetD V p)
    (U.flag p j) (V.flag p j) ((dip C p).map f)

lemma follows_mapD (f : U ⟶ V) : P.Follows (P.mapD f) := by
  intro p j v hv
  change (P.jetD V p).Lands _ ((P.jetD U p).col v ≫ (P.mapD f).finite p)
  rw [jetD_mapD]
  exact .col (Primary.map_mem_flag f hv)

lemma lands_incF (V : Primary) (p : Nat.Primes) :
    (P.jetD V p).Lands (V.flag p 0) ((dip C p).map (P.incF V)) := by
  intro u hu
  refine (P.jetF V p).col_ext (fun v => ?_)
  change _ ≫ (P.incF V).finite p ≫ _ = _
  rw [jetF_incF_assoc, col_row, hu v v.2, zero_smul, Limits.comp_zero]

variable {P}

lemma Follows.comp {f : P.D U ⟶ P.D V} {g : P.D V ⟶ P.D W} (a : P.Follows f) (b : P.Follows g) :
    P.Follows (f ≫ g) := fun p j => by
  rw [Functor.map_comp]
  exact (a p j).comp (b p j)

namespace Retains
variable {j : ℕ} {e : P.D V ⟶ P.D V} (h : P.Retains j e)

lemma zero (b : ∀ p, V.flag p j = ⊥) :
    P.Retains j (0 : P.D V ⟶ P.D V) :=
  fun p => by rw [Functor.map_zero]; exact .zero (b p)

lemma id (b : ∀ p, V.flag p j = ⊤) :
    P.Retains j (𝟙 (P.D V)) :=
  fun p => by rw [CategoryTheory.Functor.map_id]; exact .full (b p)

lemma fil : P.Retains 0 (P.projF V ≫ P.incF V) := by
  intro p
  rw [Functor.map_comp]
  refine ⟨fun v hv => ?_, (P.lands_incF V p).pre _⟩
  have t : _ ≫ (dip C p).map (P.incF V) = (P.jetD V p).col v :=
    P.jetF_incF V p ⟨_,hv⟩
  rw [← t,Category.assoc, ← Category.assoc ((dip C p).map _), ← Functor.map_comp,
    incF_projF,CategoryTheory.Functor.map_id,Category.id_comp]

include h

lemma later {g : P.D V ⟶ P.D V} {k} (t : P.Retains k g) (le : j ≤ k) :
    e ≫ g = e := by
  apply dip_inj
  intro p
  rw [Functor.map_comp]
  exact ((h p).lands.mono (V.flag_mono p le)).app_self (t p).left

lemma eq_id (le : V.height ≤ j) : e = 𝟙 _ := by
  apply dip_inj
  intro p
  rw [CategoryTheory.Functor.map_id]
  exact (h p).eq_id (V.flag_height p le)

lemma keep {g : P.D W ⟶ P.D W} (t : P.Retains j g) {f : P.D V ⟶ P.D W}
    (s : P.Follows f) :
    e ≫ f ≫ g = e ≫ f := by
  apply dip_inj
  intro p
  rw [Functor.map_comp,Functor.map_comp, ← Category.assoc,Functor.map_comp]
  exact ((h p).lands.thenLands (s p j)).app_self (t p).left

lemma adjust {g : P.D V ⟶ P.D V} {k} (t : P.Retains k g) (le : j ≤ k) :
    P.Retains k (g + (e - g ≫ e)) := by
  intro p
  rw [Functor.map_add,Functor.map_sub,Functor.map_comp]
  exact (h p).adjust (t p) (V.flag_mono p le)

lemma retract {i : P.D W ⟶ P.D V} {r : P.D V ⟶ P.D W}
    (a : P.Follows i) (b : P.Follows r) (s : i ≫ r = 𝟙 _) :
    P.Retains j (i ≫ e ≫ r) := by
  intro p
  rw [Functor.map_comp,Functor.map_comp]
  exact (h p).retract (a p j) (b p j)
    (by rw [← Functor.map_comp,s,CategoryTheory.Functor.map_id])

lemma pair {g : P.D U ⟶ P.D U} (t : P.Retains j g)
    {i : P.D W ⟶ P.D V} {r : P.D V ⟶ P.D W}
    {m : P.D W ⟶ P.D U} {n : P.D U ⟶ P.D W}
    (a : P.Follows i) (b : P.Follows r) (c : P.Follows m) (d : P.Follows n)
    (s : i ≫ r + m ≫ n = 𝟙 _) :
    P.Retains j (i ≫ e ≫ r + m ≫ g ≫ n) := by
  intro p
  rw [Functor.map_add,Functor.map_comp,Functor.map_comp,Functor.map_comp,Functor.map_comp]
  exact (h p).pair (t p) (a p j) (b p j) (c p j) (d p j)
    (by rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_add,s,CategoryTheory.Functor.map_id])

end Retains

variable (C)

def Painted (V : Primary) (j : ℕ) : Prop :=
  ∃ e : ∀ P : Pool C, P.D V ⟶ P.D V, Shows C e ∧ ∀ P : Pool C, P.Retains j (e P)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
