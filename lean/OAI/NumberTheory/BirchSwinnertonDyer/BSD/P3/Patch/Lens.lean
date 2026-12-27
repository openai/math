module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Change
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Push
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Exact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Layers
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Space.Upper
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.CharBound

/-!
# Precomposing on tests

A lens is an additive transformation of the test category. Precomposition
is exact on universal coefficients. Furthermore, with flat values, a short exact
sequence of lenses induces a short exact sequence of diagrams. We use this to
reduce to lenses killed by p when the original coefficients are killed by
a power of p. This file also gives the criterion for a filtration after precomposition.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch

open _root_.CategoryTheory CategoryTheory Limits Function BSD.SharedCat BSD.P2
open scoped BSD.SharedCat.Cut

variable {I : Type} [Finite I]
variable {T : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {P : Type*} [Category* P] [Preadditive P]
variable {N : Net I T}
variable {s : Type} [Fintype s]

section
variable {D : Type*} [Category* D] [Abelian D]


/-- Reduction to exponent p for extension-stable assertions. -/
theorem exponentInduction (p : ℕ) (Q : D → Prop)
    (h : ∀ X, p • 𝟙 X = 0 → Q X)
    (step : ∀ {X Y Z} {f : X ⟶ Y} {g : Y ⟶ Z}, IsSES f g →
      ∀ e : Y ⟶ X, Epi e → Q X → Q Z → Q Y)
    {k : ℕ} {X} (hX : p ^ k • 𝟙 X = 0) : Q X := by
  induction k generalizing X with
  | zero => exact h X (by simp only [pow_zero,one_smul] at hX; rw [hX,smul_zero])
  | succ k ih =>
    let m := p • 𝟙 X
    refine step (.cokernel (image.ι m)) (factorThruImage m) inferInstance (ih ?_) (h _ ?_)
    · rw [← cancel_epi (factorThruImage m), ← cancel_mono (image.ι m),
        comp_zero, zero_comp,Preadditive.comp_nsmul, Category.comp_id,
        Preadditive.nsmul_comp, image.fac]
      rwa [pow_succ,mul_smul] at hX
    · rw [← cancel_epi (cokernel.π (image.ι m)), comp_zero,
        Preadditive.comp_nsmul, Category.comp_id, ← Category.id_comp (cokernel.π _),
        ← Preadditive.nsmul_comp, ← image.fac_assoc (p • 𝟙 X),
        cokernel.condition,comp_zero]

end


variable (P) in
abbrev Lens := TestAb P ⥤+ TestAb P

namespace Lens

variable (P) in
abbrev clear : Lens P :=
  ⟨𝟭 _, inferInstanceAs ((𝟭 (TestAb P)).Additive)⟩

theorem induction (p : ℕ) {k : ℕ} (hb : CharBound P (p^k))
    (Q : Lens P → Prop) (h : ∀ E, p • 𝟙 E = 0 → Q E)
    (step : ∀ {X Y Z} {f : X ⟶ Y} {g : Y ⟶ Z}, IsSES f g →
      ∀ e : Y ⟶ X, Epi e → Q X → Q Z → Q Y)
    (E : Lens P) : Q E :=
  exponentInduction p Q h step ((hb.additive _).additive _ E)

abbrev pre (E : Lens P) : Obj P ⥤ Obj P :=
  P2.Additive.pre E.obj

abbrev view (E : Lens P) (F : Sh I T (Obj P)) : Sh I T (Obj P) :=
  (Sh.push E.pre).obj F

@[simp] theorem pre_clear : (clear P).pre = 𝟭 _ := rfl
omit [Finite I] [AddCommGroup T] [IsOrderedAddMonoid T] in
@[simp] theorem view_clear (F : Sh I T (Obj P)) : (clear P).view F = F := rfl


variable {E E' E'' : Lens P} {f : E ⟶ E'} {g : E' ⟶ E''}

abbrev preNat (f : E ⟶ E') : E.pre ⟶ E'.pre := P2.Additive.preNat f.hom

theorem preNatSES (s : IsSES f g) {X : Obj P}
    (h : ∀ {R S T} {u : R ⟶ S} {v : S ⟶ T}, IsSES u v → IsSES (X.obj.map u) (X.obj.map v)) :
    IsSES ((preNat f).app X) ((preNat g).app X) := by
  have hr (r : TestAb P) :
      IsSES ((Obj.eval r).map ((preNat f).app X)) ((Obj.eval r).map ((preNat g).app X)) :=
    h ((s.map (AdditiveFunctor.forget _ _)).app r)
  exact ⟨(exactPair_iff_eval ..).mpr fun r => (hr r).toExactPair,
    (mono_iff_eval _).mpr fun r => (hr r).mono, (epi_iff_eval _).mpr fun r => (hr r).epi⟩

abbrev viewNat (F : Sh I T (Obj P)) (f : E ⟶ E') : E.view F ⟶ E'.view F :=
  Functor.whiskerLeft F ((Functor.whiskeringRight ..).map (preNat f))

omit [Finite I] [AddCommGroup T] [IsOrderedAddMonoid T] in
theorem viewNatSES {F : Sh I T (Obj P)} (s : IsSES f g) (h : FlatValues F) :
    IsSES (viewNat F f) (viewNat F g) :=
  .of_app (fun d => .of_app (fun i =>
    preNatSES s (X := (F.obj d).obj i) (fun hx => h hx d i)))


theorem char_eval {p : ℕ} (h : p • 𝟙 E = 0) (r : TestAb P) :
    p • 𝟙 (E.obj.obj r) = 0 := by
  let F := AdditiveFunctor.forget _ _ ⋙ (evaluation (TestAb P) (TestAb P)).obj r
  change p • 𝟙 (F.obj E) = 0
  rw [← F.map_id,← F.map_nsmul,h,F.map_zero]

end Lens

open Space

omit [Finite I] in
theorem test_comp_char (F : Sh I T (Obj P)) {r : TestAb P} {p : ℕ} (h : p • 𝟙 r = 0)
    (a : Cut T) : (p : Map ((test F (Obj.eval r)).compAt a) ((test F (Obj.eval r)).compAt a)) = 0 := by
  have h' : p • 𝟙 (Obj.eval r) = 0 := by
    ext X : 2
    let e := (evaluation _ AddCommGrpCat).obj X
    change e.map (p • 𝟙 (Obj.eval r)) = e.map 0
    rw [e.map_zero,e.map_nsmul,e.map_id]
    change p • 𝟙 (X.obj.obj r) = 0
    rw [← X.obj.map_id,← X.obj.map_nsmul,h,X.obj.map_zero]
  have h'' : (p : Map (test F (Obj.eval r)) (test F (Obj.eval r))) = 0 := by
    rw [← nsmul_one]
    change p • Map.id _ = 0
    rw [← testLE_id,← testLEAdd_apply,← map_nsmul,h',map_zero]
  rw [← map_natCast ((test F _).compEnd a), h'',map_zero]


variable {F G : Sh I T (Obj P)}
variable {u : Skylight N F} {v : Skylight N G}

theorem Splice.layers [LinearOrder s] [DecidableEq s] {B : Grid I N.P s} {δ : s → T}
    (η : Splice u v B) (E : Lens P) {k : I → ℕ} (hk : B.Clears k)
    (h : ∀ r, Rows δ (N.cost k) (η.testOut k hk (Obj.eval (E.obj.obj r)))) :
    Layers (fun t => Sat.translate (δ t) ⋙ E.view F) (E.view G) := by
  let z (t : s) : Sat (E.view G) (E.view F) (N.cost k) :=
    (η.out k hk t).map ((Functor.whiskeringRight ..).obj E.pre)
  refine layers_of_column δ z (fun r y hy => ?_) h
  apply (η.patch k hk (E.obj.obj r)).injective
  exact pi_ext fun t => (hy t).trans (map_zero (testMap (z t) (Obj.eval r))).symm

theorem Splice.layers_one [DecidableEq s] (η : Splice u v (1 : Grid I N.P s))
    (E : Lens P) :
    Layers (fun _ : s => Sat.translate 0 ⋙ E.view F) (E.view G) := by
  let : LinearOrder s := IsWellOrder.linearOrder WellOrderingRel
  refine η.layers E (δ := 0) (k := 0) (by simp) (fun r => ?_)
  rw [Net.cost_zero]
  apply Rows.of_surjective
  refine fun x => ((η.patch 0 (by simp) (E.obj.obj r)).range _).mpr fun i => ?_
  exact Win.pass_trivial _ (η.patch 0 (by simp) (E.obj.obj r)).clears i rfl rfl x


omit [Fintype s] in
theorem LayersOn.of_char_one {D : Type*} [Category* D] [Abelian D] (h : CharBound D 1)
    {X : D} {L : s → D} {J : Finset s} :
    LayersOn L J X := by
  classical
  have hz (Y : D) : IsZero Y := (IsZero.iff_id_eq_zero _).mpr (by simpa using h Y)
  induction J using Finset.induction_on generalizing X with
  | empty => exact .empty (hz _)
  | insert a J hj ih =>
    exact .step hj (Finset.cons_eq_insert ..) _ _ ih
      (.kernel ((hz X).iso (hz (L a))).hom)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch
