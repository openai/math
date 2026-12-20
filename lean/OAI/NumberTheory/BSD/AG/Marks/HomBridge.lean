module

public import OAI.NumberTheory.BSD.AG.Marks.Dictionary
public import OAI.NumberTheory.BSD.AG.Marks.Square
public import OAI.NumberTheory.BSD.AG.Marks.Hom

/-!
# Encoding and decoding of line homomorphisms

* `encodeHom`, `decodeHom`: linear, inverse on `realized (M-L)`.
* Interpretation as matrix lines uses `realized_line` and
  `realized_eq` with the line subtraction rule. See `Marks.Dictionary`.
* Strict composition, `encodeHom_comp` and `decodeHom_mul`.
* Compatibility with `EncodePull`, e.g. substitution, resize.
* Between isomorphic lines (`stage.Rel`), the normalized (rigidified)
  iso is just `decodeHom _ _ 1`. `decodeHom_ratio` is naturality
  for these isos, even on raw inputs.

The Koszul short exact sequence is given by `ses_decodeHom`.
-/

noncomputable section
set_option autoImplicit false

-- For performance of `Module Kalg` synthesis: trying restriction of
-- scalars from ℂ first can cause large failed searches.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

public section
namespace OAI.NumberTheory.BSD.AG

open RankCircuits.EC (Geo)

variable {E : Geo} {s t : Bool} {I J : Scope}
variable {L M N : Line (stage E Kalg t J)}
variable {f g : Val (stage E Kalg t J)}
variable {a b : MarkVal}

local notation "X" => stage E Kalg t J
local notation "ii" => Kalg.I

variable {φ : Hom (stage E Kalg s I) (stage E Kalg t J)} {A : Width}

set_option backward.isDefEq.respectTransparency false in
theorem EncodePull.encodeHom_pull (h : EncodePull φ A) (m : L.vb ⟶ᵥ M.vb) :
    encodeHom (L.pull φ) (M.pull φ) (m.pull φ) = pullM A (encodeHom L M m) := by
  rw [encodeHom_apply, encodeHom_apply, ← h.encode_pull, Line.sub_pull]
  rfl

theorem encodeHom_prod {ι : Type*} [Fintype ι]
    {A B : ι → Line X} (hL : L = ∑ i, A i) (hM : M = ∑ i, B i)
    (f : ∀ i, (A i).vb ⟶ᵥ (B i).vb) (g : L.vb ⟶ᵥ M.vb)
    (heq : g.mat () () = ∏ i, (f i).mat () ()) :
    encodeHom L M g = ∏ i, encodeHom (A i) (B i) (f i) := by
  simp only [encodeHom_apply, ← encode_prod]
  rw [heq, hM, hL, Finset.sum_sub_distrib]

variable [EncodeAPI]

theorem encodeHom_in (m : L.vb ⟶ᵥ M.vb) : MarkVal.In (encodeHom L M m) J := by
  rw [encodeHom_apply]
  exact encode_in _ _

theorem encodeHom_resize (hle : J ⊆ I) (m : L.vb ⟶ᵥ M.vb) :
    encodeHom (L.pull (stage.resize E Kalg t I J)) (M.pull (stage.resize E Kalg t I J))
      (m.pull (stage.resize E Kalg t I J)) = encodeHom L M m :=
  ((EncodePull.resize E t I J).encodeHom_pull m).trans (((encodeHom_in m).mono hle).pullM_proj)

@[simp] theorem decodeHom_encodeHom (m : L.vb ⟶ᵥ M.vb) :
    decodeHom L M (encodeHom L M m) = m := by
  apply VB.Hom.mat_injective
  apply Matrix.ext
  rintro ⟨⟩ ⟨⟩
  rw [decodeHom_mat, encodeHom_apply, decode_encode (Line.section_mat m)]

theorem encodeHom_injective (L M : Line X) : Function.Injective (encodeHom L M) :=
  Function.LeftInverse.injective decodeHom_encodeHom

theorem decodeHom_eq_of_encodeHom_eq {m : L.vb ⟶ᵥ M.vb}
    (h : encodeHom L M m = a) : decodeHom L M a = m :=
  h ▸ decodeHom_encodeHom m

theorem EncodePull.decodeHom_pull (h : EncodePull φ A) (ha : a ∈ realized (M-L)) :
    decodeHom (L.pull φ) (M.pull φ) (pullM A a) = (decodeHom L M a).pull φ :=
  decodeHom_eq_of_encodeHom_eq (by rw [h.encodeHom_pull, encodeHom_decodeHom ha])

def encodeHomEquiv (L M : Line X) :
    (L.vb ⟶ᵥ M.vb) ≃ₗ[Kalg] realized (M-L) where
  toFun m := ⟨encodeHom L M m, encodeHom_mem m⟩
  invFun a := decodeHom L M a
  map_add' _ _ := Subtype.ext (map_add (encodeHom L M) _ _)
  map_smul' _ _ := Subtype.ext (map_smul (encodeHom L M) _ _)
  left_inv m := decodeHom_encodeHom m
  right_inv a := Subtype.ext (encodeHom_decodeHom a.property)

@[simp] theorem encodeHomEquiv_apply (m : L.vb ⟶ᵥ M.vb) :
    (encodeHomEquiv L M m).val = encodeHom L M m := by rfl

@[simp] theorem encodeHomEquiv_symm_apply (a : realized (M-L)) :
    (encodeHomEquiv L M).symm a = decodeHom L M a := by rfl

@[simp] theorem decodeHom_one (L : Line X) : decodeHom L L 1 = L.vb.id :=
  decodeHom_eq_of_encodeHom_eq (encodeHom_id L)

theorem decodeHom_mul (hb : b ∈ realized (N-M)) (ha : a ∈ realized (M-L)) :
    decodeHom L N (b * a) = (decodeHom M N b).comp (decodeHom L M a) :=
  decodeHom_eq_of_encodeHom_eq
    (by rw [encodeHom_comp, encodeHom_decodeHom hb, encodeHom_decodeHom ha])

theorem stage.Rel.one_mem (h : stage.Rel L M) : 1 ∈ realized (M-L) := by
  rw [← encode_ratio_unit h]
  exact encode_mem h.isSection

theorem encodeHom_decodeHom_one (h : stage.Rel L M) :
    encodeHom L M (decodeHom L M 1) = 1 :=
  encodeHom_decodeHom h.one_mem

theorem decodeHom_one_mat (h : stage.Rel L M) :
    (decodeHom L M 1).mat () () = (stage.ratio L M).val := by
  rw [decodeHom_mat]
  exact decode_eq_of_encode_eq h.isSection (encode_ratio_unit h)

theorem decodeHom_one_comp (h : stage.Rel M N) (L : Line X) (a : MarkVal) :
    (decodeHom M N 1).comp (decodeHom L M a) = decodeHom L N a := by
  apply encodeHom_injective L N
  rw [encodeHom_comp, encodeHom_decodeHom_one h, one_mul,
      encodeHom_decodeHom_project, encodeHom_decodeHom_project,
      realized_eq (h.sub (.refl L))]

theorem decodeHom_comp_one (h : stage.Rel L M) (N : Line X) (a : MarkVal) :
    (decodeHom M N a).comp (decodeHom L M 1) = decodeHom L N a := by
  apply encodeHom_injective L N
  rw [encodeHom_comp, encodeHom_decodeHom_one h, mul_one,
      encodeHom_decodeHom_project, encodeHom_decodeHom_project,
      realized_eq ((stage.Rel.refl N).sub h)]

theorem decodeHom_ratio {L' M' : Line X} (hl : stage.Rel L L') (hm : stage.Rel M M')
    (a : MarkVal) :
    (decodeHom M M' 1).comp (decodeHom L M a) =
      (decodeHom L' M' a).comp (decodeHom L L' 1) := by
  rw [decodeHom_one_comp hm, decodeHom_comp_one hl]

theorem EncodePull.decodeHom_ratio (h : EncodePull φ A)
    {L' M' : Line (stage E Kalg s I)}
    (hl : stage.Rel (L.pull φ) L') (hm : stage.Rel (M.pull φ) M')
    (ha : a ∈ realized (M-L)) :
    (decodeHom (M.pull φ) M' 1).comp ((decodeHom L M a).pull φ) =
      (decodeHom L' M' (pullM A a)).comp (decodeHom (L.pull φ) L' 1) := by
  -- term proof to avoid rw dependent casts
  exact (congrArg (fun x : (L.pull φ).vb ⟶ᵥ (M.pull φ).vb =>
      (decodeHom _ M' 1).comp x) (h.decodeHom_pull ha).symm).trans
    (AG.decodeHom_ratio hl hm _)


/-! ### Converting normalized isomorphisms -/

omit [EncodeAPI] in
theorem encodeHom_scalar (m : L.vb ⟶ᵥ M.vb) :
    encodeHom L M m = encode (M-L) m.scalar :=
  encodeHom_apply ..

omit [EncodeAPI] in
theorem decodeHom_scalar (L M : Line X) (a : MarkVal) :
    (decodeHom L M a).scalar = decode (M-L) a :=
  decodeHom_mat ..

theorem stage.Rel.iso_vb_hom (h : stage.Rel L M) :
    h.iso.vb.hom = decodeHom L M 1 := by
  apply VB.Hom.scalar_injective
  rw [Line.Iso.vb_hom_scalar, h.iso_val]
  exact (decodeHom_one_mat h).symm

theorem stage.Rel.iso_vb_inv (h : stage.Rel L M) :
    h.iso.vb.inv = decodeHom M L 1 := by
  calc
    h.iso.vb.inv = h.iso.vb.inv.comp (decodeHom M M 1) := by simp
    _ = h.iso.vb.inv.comp (h.iso.vb.hom.comp (decodeHom M L 1)) := by
      rw [h.iso_vb_hom, decodeHom_one_comp h]
    _ = _ := by rw [← VB.Hom.assoc, VB.Iso.inv_hom, VB.Hom.id_comp]

/-! ### Koszul exactness -/

theorem ses_decodeHom {L M N O : Line X}
    (hLM : a ∈ realized (M-L)) (hLN : b ∈ realized (N-L))
    (hMO : b ∈ realized (O-M)) (hNO : a ∈ realized (O-N))
    (hn : NoBase a b) :
    VB.SES ((decodeHom L M a).prod (decodeHom L N b))
      ((decodeHom M O (-b)).coprod (decodeHom N O a)) := by
  rw [map_neg]
  apply Line.ses_square
  · rw [VB.Hom.neg_comp, ← decodeHom_mul hMO hLM, ← decodeHom_mul hNO hLN,
      mul_comm b, neg_add_cancel]
  · intro R x
    rw [decodeHom_scalar, decodeHom_scalar]
    exact (noBase_iff_decode hLM hLN).mp hn x
  · intro R x
    rw [VB.Hom.neg_scalar, decodeHom_scalar, decodeHom_scalar, Val.neg_apply]
    exact ((noBase_iff_decode hNO hMO).mp hn x).symm.imp_left IsUnit.neg

/-! ### Widths -/

variable [stage.GradeAPI] {U V : Width}

theorem encodeHom_mem_sections (hL : HasWidth L U) (hM : HasWidth M V)
    (f : L.vb ⟶ᵥ M.vb) :
    encodeHom L M f ∈ sections E t (V-U) := by
  rw [← (hM.sub hL).realized_eq]
  exact encodeHom_mem f

theorem decodeHom_resize (hL : HasWidth L U) (hM : HasWidth M V)
    (hi : (V-U).In I) (a : MarkVal) :
    decodeHom (L.pull (stage.resize E Kalg t I J)) (M.pull (stage.resize E Kalg t I J)) a =
      (decodeHom L M a).pull (stage.resize E Kalg t I J) := by
  apply VB.Hom.scalar_injective
  rw [decodeHom_scalar, VB.Hom.pull_scalar, decodeHom_scalar, ← Line.sub_pull]
  exact (hM.sub hL).decode_resize hi a

end OAI.NumberTheory.BSD.AG
