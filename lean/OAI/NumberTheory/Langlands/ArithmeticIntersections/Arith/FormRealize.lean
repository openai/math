module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GenForm
public import OAI.NumberTheory.Langlands.TensorFunctorComposition
public import OAI.NumberTheory.Langlands.TensorTransformations
import OAI.NumberTheory.Langlands.FunctorExt
import OAI.NumberTheory.Langlands.BipSeq

/-!
# Making forms into a bundle realization

Data of a tensor functor to bundles is in essence the same as that of a
tensor functor to the generic category together with forms representing
the functor on objects, compatible by integrality. Use `Reform.induction`
to reduce to exactly the functor to bundles situation, rather than carrying
around isomorphisms.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {C : Ac} [Tensor C] {R : Arith}

/-- Form-level data for a bundle realization, given the generic tensor functor. -/
structure Reform (F : TFun C R.G) where
  form (X : C) : Form (F X)
  integral {X Y} (f : Mor X Y) : (form X).Integral (form Y) (F.map f)
  tensor (X Y : C) :
    ((form X).tensor (form Y)).reframe (F.mul X Y) = form (X ⊗ₒ Y)
  unit : R.unit.form.reframe F.unit = form (tUnit C)

theorem seq_genT_mul (F : TFun C R.B) (X Y : C) :
    (F.seq R.genT).mul X Y = R.gen.iso (F.mul X Y) :=
  IsoA.ext (Mor.aid_seq _)

theorem seq_genT_unit (F : TFun C R.B) :
    (F.seq R.genT).unit = R.gen.iso F.unit :=
  IsoA.ext (Mor.aid_seq _)

theorem seq_gen_bipIso {D : Ac} (F : AF D R.B) (X Y : D) :
    (F.seq R.gen).bipIso X Y = R.gen.iso (F.bipIso X Y) := by
  rw [AF.seq_bipIso, gen_bipIso]
  exact IsoA.trans_refl _

theorem seq_genT_bipIso (F : TFun C R.B) (X Y : C) :
    (F.seq R.genT).bipIso X Y = R.gen.iso (F.bipIso X Y) :=
  seq_gen_bipIso F.toAF X Y

namespace Reform

/-- Canonical forms of a bundle realization. -/
def of (F : TFun C R.B) : Reform (F.seq R.genT) where
  form X := R.genForm (F X)
  integral f := R.integral_gen_map (F.map f)
  tensor X Y := by
    rw [seq_genT_mul, ← R.genForm_tensor]
    exact R.reframe_gen_iso _
  unit := by
    rw [seq_genT_unit]
    exact R.reframe_gen_iso _

/-- It suffices to give a bundle realization. -/
@[elab_as_elim] theorem induction
    (F : TFun C R.G) (M : Reform F)
    {motive : ∀ F : TFun C R.G, Reform F → Prop}
    (h : ∀ G : TFun C R.B, motive _ (of G)) :
    motive F M := by
  let K : C → R.B := fun X => (M.form X).rep
  have hk (X : C) : R.genForm (K X) = M.form X := (M.form X).form_rep
  have hm {X Y} (f : Mor X Y) : ∃ g : Mor (K X) (K Y), R.gen.map g = F.map f := by
    apply (R.genForm_integral _).mp
    rw [hk, hk]
    exact M.integral f
  have ht (X Y) : ∃ e : IsoA (K X ⊗ₒ K Y) (K (X ⊗ₒ Y)), R.gen.iso e = F.mul X Y := by
    apply (R.reframe_genForm_eq_iff _).mp
    rw [R.genForm_tensor, hk, hk, hk]
    exact M.tensor ..
  have hu : ∃ e : IsoA (tUnit R.B) (K (tUnit C)), R.gen.iso e = F.unit := by
    apply (R.reframe_genForm_eq_iff _).mp
    rw [hk]
    exact M.unit
  choose k mk using @hm
  choose t et using ht
  obtain ⟨u, eu⟩ := hu
  have mt (X Y) : R.gen.map (t X Y).hom = (F.mul X Y).hom :=
    congrArg IsoA.hom (et X Y)
  have mu : R.gen.map u.hom = F.unit.hom := congrArg IsoA.hom eu
  let G : TFun C R.B :=
    { obj := K
      map := k
      map_aid X := R.faithful_gen ((mk _).trans ((F.map_aid X).trans (R.gen.map_aid (K X)).symm))
      map_seq f g := R.faithful_gen (by rw [mk, AF.map_seq, AF.map_seq, mk, mk])
      map_add f g := R.faithful_gen (by rw [mk, AF.map_add, AF.map_add, mk, mk])
      mul := t
      unit := u
      mul_nat f g := R.faithful_gen (by
        rw [AF.map_seq, AF.map_seq, gen_map_tMap, mk, mk, mk, mt, mt]
        exact F.mul_nat ..)
      braid X Y := R.faithful_gen (by
        rw [AF.map_seq, AF.map_seq, mk, mt, mt, gen_map_tBraid_hom]
        exact F.braid ..)
      assoc X Y Z := R.faithful_gen (by
        simp only [AF.map_seq, gen_map_tMap, mk, mt, AF.map_aid, gen_map_tAssoc_hom]
        exact F.assoc ..)
      lunit X := R.faithful_gen (by
        simp only [AF.map_seq, gen_map_tMap, mk, mt, mu, AF.map_aid, gen_map_tLUnit_hom]
        exact F.lunit ..)
      runit X := R.faithful_gen (by
        simp only [AF.map_seq, gen_map_tMap, mk, mt, mu, AF.map_aid, gen_map_tRUnit_hom]
        exact F.runit ..) }
  have step {F₁ F₂ : TFun C R.G} {M₁ : Reform F₁} {M₂ : Reform F₂}
      (hm : motive F₁ M₁) (he : F₁ = F₂) (hf : ∀ X, HEq (M₁.form X) (M₂.form X)) :
      motive F₂ M₂ := by
    subst he
    cases M₁; cases M₂
    have := funext fun X => eq_of_heq (hf X)
    dsimp at this
    subst this
    exact hm
  refine step (h G) ?_ (fun X => heq_of_eq (hk X))
  exact TFun.hext (fun _ => rfl)
    (fun f => heq_of_eq (mk f))
    (fun X Y => heq_of_eq ((seq_genT_mul G X Y).trans (et X Y)))
    (heq_of_eq ((seq_genT_unit G).trans eu))

theorem reframe_bipIso {F : TFun C R.G} (M : Reform F) (X Y : C) :
    (M.form (bip X Y)).reframe (F.bipIso X Y) = (M.form X).bip (M.form Y) := by
  induction F, M using Reform.induction
  rename_i G
  rw [seq_genT_bipIso]
  exact (R.reframe_gen_iso (G.bipIso X Y)).trans (R.genForm_bip ..)

end Reform
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

/-! ## Lifting tensor isos to bundles -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {C : Ac} [Tensor C] {R : Arith}

namespace Form
variable {X Y : R.G} {L : Form X} {M : Form Y}

theorem reframe_eq_iff_reframe_symm (e : IsoA X Y) :
    L.reframe e = M ↔ M.reframe e.symm = L := by
  constructor
  · rintro rfl; rw [← reframe_trans]; simp
  · rintro rfl; rw [← reframe_trans]; simp

end Form

/-- Transport forms backwards through a tensor iso. -/
def Reform.pre {F G : TFun C R.G} (P : Reform G) (i : TI F G) : Reform F where
  form X := (P.form X).reframe (i.app X).symm
  integral {X Y} f := by
    have h := ((P.form X).integral_reframe_inv (i.app X).symm).seq
      ((P.integral f).seq ((P.form Y).integral_reframe_hom (i.app Y).symm))
    change Form.Integral _ _ ((i.app X).hom ≫ₐ G.map f ≫ₐ (i.app Y).inv) at h
    rwa [← Mor.seq_assoc, ← i.natural, Mor.seq_assoc, IsoA.hom_inv, Mor.seq_aid] at h
  tensor X Y := by
    have hi : (F.mul X Y).trans (i.app (X ⊗ₒ Y)) =
        ((i.app X).tensor (i.app Y)).trans (G.mul X Y) := IsoA.ext (i.mul X Y)
    rw [Form.tensor_reframe]
    symm
    rw [Form.reframe_eq_iff_reframe_symm, IsoA.symm_symm, ← Form.reframe_trans,
      hi, ← Form.reframe_trans, ← IsoA.trans_assoc]
    change Form.reframe _ (((((i.app X).tensor (i.app Y)).symm).trans _).trans _) = _
    rw [IsoA.symm_trans_self, IsoA.refl_trans]
    exact P.tensor X Y
  unit := by
    have hu : F.unit.trans (i.app (tUnit C)) = G.unit := IsoA.ext i.unit
    symm
    rw [Form.reframe_eq_iff_reframe_symm, IsoA.symm_symm, ← Form.reframe_trans, hu]
    exact P.unit

section Additive
variable {D : Ac}

/-- Form-level additive data. We need only compatibility with biproduct. -/
structure BipForms (F : AF D R.G) where
  form (X : D) : Form (F X)
  reframe_bipIso (X Y : D) :
    (form (bip X Y)).reframe (F.bipIso X Y) = (form X).bip (form Y)

@[instance_reducible]
def BipForms.of (F : AF D R.B) : BipForms (F.seq R.gen) where
  form X := R.genForm (F X)
  reframe_bipIso X Y := by
    exact (congrArg (Form.reframe _) (seq_gen_bipIso F X Y)).trans
      ((R.reframe_gen_iso _).trans (R.genForm_bip ..))

@[instance_reducible]
def Reform.sums {F : TFun C R.G} (P : Reform F) : BipForms F.toAF where
  form := P.form
  reframe_bipIso := P.reframe_bipIso

@[instance_reducible]
def BipForms.pre {F G : AF D R.G} (P : BipForms G) (i : AI F G) : BipForms F where
  form X := (P.form X).reframe (i.app X).symm
  reframe_bipIso X Y := by
    rw [Form.bip_reframe]
    change _ = Form.reframe _ (bip.iso (i.app X) (i.app Y)).symm
    symm
    rw [Form.reframe_eq_iff_reframe_symm, IsoA.symm_symm, ← Form.reframe_trans,
      ← i.app_bip, ← Form.reframe_trans, ← IsoA.trans_assoc, IsoA.symm_trans_self,
      IsoA.refl_trans]
    exact P.reframe_bipIso X Y

theorem exists_bundle_ai (F G : AF D R.B)
    (i : AI (F.seq R.gen) (G.seq R.gen))
    (h : ∀ X, (R.genForm (F X)).reframe (i.app X) = R.genForm (G X)) :
    ∃ j : AI F G, ∀ X, R.gen.iso (j.app X) = i.app X := by
  choose j hj using fun X => (R.reframe_genForm_eq_iff _).mp (h X)
  have hm (X : D) : R.gen.map (j X).hom = (i.app X).hom := congrArg IsoA.hom (hj X)
  refine ⟨{ app := j, natural := ?_ }, hj⟩
  · intro X Y f
    apply R.faithful_gen
    rw [AF.map_seq, hm, AF.map_seq, hm]
    exact i.natural f

end Additive

/-- Lifting a generic tensor isomorphism to bundle realizations. -/
theorem exists_bundle_ti (F G : TFun C R.B)
    (i : TI (F.seq R.genT) (G.seq R.genT))
    (h : ∀ X, (R.genForm (F X)).reframe (i.app X) = R.genForm (G X)) :
    ∃ j : TI F G, ∀ X, R.gen.iso (j.app X) = i.app X := by
  obtain ⟨j, hj⟩ := exists_bundle_ai F.toAF G.toAF i.toAI h
  have hm (X : C) : R.gen.map (j.app X).hom = (i.app X).hom := congrArg IsoA.hom (hj X)
  refine ⟨{ toAI := j, mul := ?_, unit := ?_ }, hj⟩
  · intro X Y
    apply R.faithful_gen
    rw [AF.map_seq, hm, AF.map_seq, gen_map_tMap, hm, hm]
    have t := i.mul X Y
    rw [seq_genT_mul, seq_genT_mul] at t
    exact t
  · apply R.faithful_gen
    rw [AF.map_seq, hm]
    have t := i.unit
    rw [seq_genT_unit, seq_genT_unit] at t
    exact t

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
