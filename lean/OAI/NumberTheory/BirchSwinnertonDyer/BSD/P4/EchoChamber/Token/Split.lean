module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.EchoChamber.Endpoint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Eval


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.EchoChamber.Token
open P3.Vol

attribute [local irreducible] SharedCat.Adic.Hat SharedCat.Frac.functor

variable {P : Probe.{0}} [P.Saturated]

section

variable {N : Type} [Fintype N]
variable {X Y Z : Lat P} {X' Y' Z' : QForm P}
variable {a : Token N X} {b : Token N Y} {c : Token N Z}

/-- Cutting X' out of copies of X using the token idempotent. -/
structure Split (a : Token N X) (X' : QForm P) where
  valid : a.Valid
  incl : N → (X.toQ ⟶ X')
  proj : N → (X' ⟶ X.toQ)
  incl_proj (i j) : incl i ≫ proj j = (a.mat j i).toQ
  total : ∑ i, proj i ≫ incl i = 𝟙 X'

attribute [reassoc] Split.incl_proj

lemma Valid.idem (ha : a.Valid) (i j) :
    ∑ k, a.mat k j ≫ a.mat i k = a.mat i j := by
  let v : Place ℚ := .infinite default
  apply Lat.realize_injective v
  beta_reduce
  calc
    _ = a.row v j ≫ (∑ k, a.col v k ≫ a.row v k) ≫ a.col v i := by
      rw [Lat.sum_realize, Preadditive.sum_comp, Preadditive.comp_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Lat.comp_realize, Category.assoc, ha.cr_assoc, ha.cr]
    _ = _ := by rw [ha.rc, Category.id_comp, ha.cr]

lemma Valid.exists_split (ha : a.Valid) : ∃ X', Nonempty (Split a X') := by
  classical
  let m : Log.Shape := ⟨N⟩
  let p : Matrix m m (End X) := .of fun i j ↦ End.of (a.mat i j)
  have hp : p * p = p := Matrix.ext fun i j ↦ by
    rw [Matrix.mul_apply]
    exact ha.idem i j
  let e := Lat.rawFrame (.id (End X)) (Log.Raw.mk m p hp)
  refine ⟨e.obj.toQ, ⟨⟨ha, fun i ↦ (e.incl i).toQ, fun i ↦ (e.proj i).toQ, ?_, ?_⟩⟩⟩
  · intro i j
    rw [← Lat.comp_toQ, e.incl_proj]
    rfl
  · simp only [← Lat.comp_toQ, ← Lat.sum_toQ]
    exact (congrArg Lat.Hom.toQ e.total).trans Lat.id_toQ

namespace Split

variable (A : a.Split X') (B : b.Split Y') (C : c.Split Z') {f : X ⟶ Y} {g : Y ⟶ Z}

/-- Arrow on external summands. -/
def map (A : a.Split X') (B : b.Split Y') (_ : a.Tracks b f) : X' ⟶ Y' :=
  ∑ i, A.proj i ≫ f.toQ ≫ B.incl i

@[reassoc] lemma incl_map (h : a.Tracks b f) (i) :
    A.incl i ≫ A.map B h = f.toQ ≫ B.incl i := by
  unfold map
  calc
    _ = (f.toQ ≫ B.incl i) ≫ ∑ j, B.proj j ≫ B.incl j := by
      rw [Preadditive.comp_sum, Preadditive.comp_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Category.assoc, A.incl_proj_assoc, B.incl_proj_assoc]
      rw [← Category.assoc, ← Lat.comp_toQ, ← h.mat A.valid B.valid,
        Lat.comp_toQ, Category.assoc]
    _ = _ := by rw [B.total, Category.comp_id]

lemma ext_incl {f g : X' ⟶ Y'} (h : ∀ i, A.incl i ≫ f = A.incl i ≫ g) : f = g := by
  rw [← Category.id_comp f, ← Category.id_comp g, ← A.total]
  simp only [Preadditive.sum_comp, Category.assoc, h]

lemma ext_proj {f g : Y' ⟶ X'} (h : ∀ i, f ≫ A.proj i = g ≫ A.proj i) : f = g := by
  rw [← Category.comp_id f, ← Category.comp_id g, ← A.total]
  simp only [Preadditive.comp_sum, ← Category.assoc, h]

@[reassoc] lemma map_proj (h : a.Tracks b f) (i) :
    A.map B h ≫ B.proj i = A.proj i ≫ f.toQ := by
  apply A.ext_incl
  intro j
  rw [incl_map_assoc, B.incl_proj, A.incl_proj_assoc, ← Lat.comp_toQ, ← Lat.comp_toQ,
    h.mat A.valid B.valid]

/-! ## Exactness

Retract of sum of copies, written directly with legs.
-/

theorem exact_map (hf : a.Tracks b f) (hg : b.Tracks c g) (h : ExactPair f.toQ g.toQ) :
    ExactPair (A.map B hf) (B.map C hg) := by
  have hz : A.map B hf ≫ B.map C hg = 0 := by
    apply A.ext_incl
    intro j
    rw [incl_map_assoc, incl_map, h.zero_assoc, comp_zero, zero_comp]
  refine ⟨hz, ?_⟩
  rw [ShortComplex.exact_iff_kernel_ι_comp_cokernel_π_zero]
  change kernel.ι (B.map C hg) ≫ cokernel.π (A.map B hf) = 0
  -- Insert total; each summand vanishes by exactness at Y.
  rw [← Category.id_comp (cokernel.π _), ← B.total, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Category.assoc, ← Category.assoc]
  apply h.comp_eq_zero
  · rw [Category.assoc, ← B.map_proj C hg, kernel.condition_assoc, zero_comp]
  · rw [← A.incl_map_assoc B hf, cokernel.condition, comp_zero]

theorem ses_map (hf : a.Tracks b f) (hg : b.Tracks c g) (h : IsSES f.toQ g.toQ) :
    IsSES (A.map B hf) (B.map C hg) where
  toExactPair := A.exact_map B C hf hg h.toExactPair
  mono := by
    have := h.mono
    constructor
    intro _ x y hxy
    apply A.ext_proj
    intro i
    rw [← cancel_mono f.toQ]
    simpa only [Category.assoc, map_proj] using hxy =≫ B.proj i
  epi := by
    have := h.epi
    constructor
    intro _ x y hxy
    apply C.ext_incl
    intro i
    rw [← cancel_epi g.toQ]
    simpa only [incl_map_assoc] using B.incl i ≫= hxy

/-! ## Local diagram

At each place a local isomorphism X → X', with projections the
column of the token for X.
-/

open QForm

variable (v : Place ℚ)

lemma total_realize :
    ∑ i, realizeMap v (A.proj i) ≫ realizeMap v (A.incl i) = 𝟙 _ := by
  simp only [← realizeMap_comp, ← realizeMap_sum, A.total, realizeMap_id]

lemma ext_realize {T : P.RAb} {f g : T ⟶ X'.realize v}
    (h : ∀ i, f ≫ realizeMap v (A.proj i) = g ≫ realizeMap v (A.proj i)) : f = g := by
  rw [← Category.comp_id f, ← Category.comp_id g, ← A.total_realize]
  simp only [Preadditive.comp_sum, ← Category.assoc, h]

private def forward (A : a.Split X') (v : Place ℚ) :
    X.realize v ⟶ X'.realize v :=
  ∑ i, a.col v i ≫ realizeMap v (A.incl i)

@[reassoc] private lemma forward_proj (i) :
    A.forward v ≫ realizeMap v (A.proj i) = a.col v i := by
  simp only [forward, Preadditive.sum_comp, Category.assoc, ← realizeMap_comp, A.incl_proj,
    Lat.realizeMap_toQ, ← A.valid.cr]
  simp only [← Category.assoc, ← Preadditive.sum_comp, A.valid.rc, Category.id_comp]

/-- One copy of the object identified locally with the summand.
The localizations of the legs and the token formulas give inverses. -/
def iso (A : a.Split X') (v : Place ℚ) : X.realize v ≅ X'.realize v where
  hom := A.forward v
  inv := ∑ i, realizeMap v (A.proj i) ≫ a.row v i
  hom_inv_id := by
    simp only [Preadditive.comp_sum, forward_proj_assoc, A.valid.rc]
  inv_hom_id := by
    apply A.ext_realize
    intro i
    simp only [Category.id_comp, Category.assoc, forward_proj, Preadditive.sum_comp,
      A.valid.cr, ← Lat.realizeMap_toQ, ← A.incl_proj, realizeMap_comp]
    simp only [← Category.assoc, ← Preadditive.sum_comp, A.total_realize, Category.id_comp]

@[reassoc] lemma iso_proj (i) :
    (A.iso v).hom ≫ realizeMap v (A.proj i) = a.col v i :=
  A.forward_proj v i

/-- Local identification of original diagram with summand diagram. -/
theorem iso_map (hf : a.Tracks b f) :
    realizeMap v f.toQ ≫ (B.iso v).hom =
      (A.iso v).hom ≫ realizeMap v (A.map B hf) := by
  apply B.ext_realize
  intro i
  rw [Category.assoc, B.iso_proj, Category.assoc, ← realizeMap_comp,
    A.map_proj B hf, realizeMap_comp, A.iso_proj_assoc, Lat.realizeMap_toQ, hf.col]

end Split

end

/-! ## The summands at endpoints

For the endpoint W, take summand W' = eval Y (external factor).

For the endpoint eval X, take summand eval Z (tensor X, Y).
Require that the projections from eval Z to W are exactly the composites
of the summand projections eval Z → eval X with X's projections eval X → W.

These are algebraic manipulations of presentation legs. We work
in Lat and then rationalize.
-/

open Lat Log

variable {D : Type*} [Ring D] {W : Lat P} (ρ : D →+* End W)

/-- Cut at W. -/
lemma split_unit (Y : Raw D) {a : Token Y.shape W} (va : a.Valid)
    (mat : ∀ j l, a.mat l j = (ρ (Y.proj l j)).coeHom) :
    ∃ A : a.Split ((evalRaw ρ).obj Y).toQ, ∀ j, A.proj j = (evalProj ρ Y j).toQ := by
  refine ⟨⟨va, fun i ↦ (evalIncl ρ Y i).toQ, fun i ↦ (evalProj ρ Y i).toQ,
    ?_, ?_⟩, fun _ ↦ rfl⟩
  · intro i j
    rw [← comp_toQ, evalIncl_proj, mat]
  · simp only [← comp_toQ, ← sum_toQ, eval_total, id_toQ]

/-- Cut at eval X. Projection formula used later for coordinates. -/
lemma split_tensor (X Y Z : Raw D) (e : X.shape × Y.shape ≃ Z.shape)
    (tensor : ∀ i j k l, Z.proj (e (i,j)) (e (k,l)) = X.proj i k * Y.proj j l)
    {a : Token Y.shape W} {b : Token Y.shape ((evalRaw ρ).obj X)}
    (va : a.Valid) (vb : b.Valid)
    (mat : ∀ j l, a.mat l j = (ρ (Y.proj l j)).coeHom)
    (tr : ∀ i, a.Tracks b (evalIncl ρ X i)) :
    ∃ B : b.Split ((evalRaw ρ).obj Z).toQ,
      ∀ i j, B.proj j ≫ (evalProj ρ X i).toQ = (evalProj ρ Z (e (i,j))).toQ := by
  let p (j) := ∑ i, evalProj ρ Z (e (i,j)) ≫ evalIncl ρ X i
  let s (j) := ∑ i, evalProj ρ X i ≫ evalIncl ρ Z (e (i,j))

  -- Tensor idempotent is exactly the one formed in two stages.
  have entry (i j k l) :
      evalIncl ρ Z (e (i,j)) ≫ evalProj ρ Z (e (k,l)) =
      evalIncl ρ X i ≫ b.mat l j ≫ evalProj ρ X k := by
    rw [(tr i).mat_assoc va vb, evalIncl_proj, evalIncl_proj, mat, tensor, map_mul]
    rfl


  have leg (i j l) :
      evalIncl ρ Z (e (i,j)) ≫ p l = evalIncl ρ X i ≫ b.mat l j := by
    simp only [p, Preadditive.comp_sum, ← Category.assoc]
    simp_rw [entry]
    simp only [Category.assoc, ← Preadditive.comp_sum, eval_total, Category.comp_id]

  have pe (k l) : p l ≫ evalProj ρ X k = evalProj ρ Z (e (k,l)) := by
    -- Check after every inclusion of Z.
    rw [← Category.id_comp (p l ≫ _), ← Category.id_comp (evalProj ρ Z _),
      ← eval_total ρ Z]
    conv_rhs => rw [Preadditive.sum_comp]
    rw [Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    obtain ⟨⟨i,j⟩,rfl⟩ := e.surjective k'
    rw [Category.assoc, Category.assoc, entry, ← Category.assoc _ (p l), leg]
    simp only [Category.assoc]

  have sp (j l) : s j ≫ p l = b.mat l j := by
    simp only [s, Preadditive.sum_comp, Category.assoc, leg]
    simp only [← Category.assoc, ← Preadditive.sum_comp, eval_total, Category.id_comp]

  have tot : ∑ j, p j ≫ s j = 𝟙 _ := by
    rw [← eval_total ρ Z, ← Equiv.sum_comp e, Fintype.sum_prod_type_right]
    simp only [s, Preadditive.comp_sum, ← Category.assoc, pe]

  refine ⟨⟨vb, fun j ↦ (s j).toQ, fun j ↦ (p j).toQ, ?_, ?_⟩, ?_⟩
  · simp [← comp_toQ, sp]
  · simp only [← comp_toQ, ← sum_toQ, tot, id_toQ]
  · intro i j
    dsimp
    rw [← comp_toQ, pe]

end BSD.P4.EchoChamber.Token

end OAI.NumberTheory.BirchSwinnertonDyer
