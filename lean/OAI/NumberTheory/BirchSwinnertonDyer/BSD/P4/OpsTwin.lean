module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MixPin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RawScale
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RepBy

/-!
# Two rational left inverses in a VP category

One with poles in S, one with poles in T, disjoint pointwise.
See RatRig for the lifting criterion.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory Log P2

variable {α I : Type} {R : Realization} [R.World] {b : Budget α}
variable {B : α → AxBlock ℝ I}
variable {x y z : House R b B} {X Y Z : Obj (House R b B)}
variable {S T : α → Set Nat.Primes}

local notation "ℱ" => House.rat R b B

/-- Left inverse with integral entries after multiplying by
pointwise denominators supported in the given sets.
The support of the entries themselves still lives in B. -/
def SVP (S : α → Set Nat.Primes) (f : x ⟶ y) : Prop :=
  ∃ g : (ℱ).obj y ⟶ (ℱ).obj x, (ℱ).map f ≫ g = 𝟙 _ ∧
    ∀ i, R.Den (S i) (X := y.raw i) (Y := x.raw i) (g.raw i)

def SingleLeft (S : α → Set Nat.Primes) (f : X ⟶ Y) : Prop :=
  ∀ ⦃x y⦄ (r : RepBy X x) (s : RepBy Y y), SVP S (r.send s f)

/-- On representatives: two left inverses with pointwise
coprime denominators. -/
def TwinLeft (f : X ⟶ Y) : Prop :=
  ∃ S T, SingleLeft S f ∧ SingleLeft T f ∧ ∀ i, Disjoint (S i) (T i)

lemma SVP.square {f : x ⟶ y} {x' y' : House R b B}
    {g : x' ⟶ y'} (hg : SVP S g)
    (a : x ⟶ x') (k : y ⟶ y') (sq : f ≫ k = a ≫ g) (ha : IsSplitMono a) :
    SVP S f := by
  obtain ⟨⟨⟨r,hr⟩⟩⟩ := ha
  obtain ⟨j,e,hj⟩ := hg
  refine ⟨(ℱ).map k ≫ j ≫ (ℱ).map r, ?_, fun i => ?_⟩
  · rw [← Category.assoc, ← Functor.map_comp, sq, Functor.map_comp,
      Category.assoc, ← Category.assoc ((ℱ).map g), e,
      Category.id_comp, ← Functor.map_comp, hr, CategoryTheory.Functor.map_id]
  · obtain ⟨d,hd,u,e⟩ := hj i
    refine ⟨d,hd,k.raw i ≫ u ≫ r.raw i,?_⟩
    rw [Functor.map_comp, Functor.map_comp, e, Preadditive.nsmul_comp, Preadditive.comp_nsmul]
    rfl

lemma SingleLeft.square {f : X ⟶ Y} {X' Y' : Obj (House R b B)}
    {g : X' ⟶ Y'} (hg : SingleLeft S g)
    (hx : (reps _).essImage X') (hy : (reps _).essImage Y')
    (a : X ⟶ X') (k : Y ⟶ Y') (sq : f ≫ k = a ≫ g) (ha : Mono a) :
    SingleLeft S f := by
  intro _ _ r s
  obtain ⟨_,⟨u⟩⟩ := RepBy.exists_repBy hx
  obtain ⟨_,⟨v⟩⟩ := RepBy.exists_repBy hy
  exact (hg u v).square (r.send u a) (s.send v k)
    (by rw [← RepBy.send_comp, ← RepBy.send_comp, sq]) inferInstance

lemma SVP.of_iso {f : x ⟶ y} (hf : IsIso ((ℱ).map f))
    (hs : ∀ s : Sonde R b B, s.p ∉ S s.i → IsIso (s.change.map f)) :
    SVP S f := by
  obtain ⟨⟨g,e,h⟩⟩ := hf
  refine ⟨g,e,fun i => ?_⟩
  rw [← one_smul ℕ (g.raw i)]
  refine R.den_scale _ 1 _ (f.raw i) ?_ (𝟙 _) ?_
  · intro p hp n
    have := hs (.mk i p n) hp
    have : IsIso ((Raw.baseChange (R.reduce (p.val ^ n))).map (f.raw i)) :=
      (RawOver.forget _).map_isIso ((Sonde.mk i p n : Sonde R b B).change.map f)
    rw [Nat.cast_one]; exact ⟨_, IsIso.hom_inv_id _, IsIso.inv_hom_id _⟩
  · rw [CategoryTheory.Functor.map_id]
    exact congrArg (·.raw i) h

lemma SingleLeft.of_iso {f : X ⟶ Y} (hf : IsIso ((Obj.change ℱ).map f))
    (hs : ∀ s : Sonde R b B, s.p ∉ S s.i → IsIso ((Obj.change s.change).map f)) :
    SingleLeft S f := by
  intro _ _ r s
  apply SVP.of_iso
  · rw [← RepBy.change_send]; infer_instance
  · intro t ht
    have := hs t ht
    rw [← RepBy.change_send]; infer_instance

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
