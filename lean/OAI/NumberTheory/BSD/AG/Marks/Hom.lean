module

public import OAI.NumberTheory.BSD.AG.Marks.Encode
public import OAI.NumberTheory.BSD.AG.VB.Basic

/-!
# Line homomorphisms by marker values

Directly encode and decode homomorphisms between line bundles.
The resulting `Kalg`-linear bijection between `Hom` and `realized`
is especially convenient for its strict compatibility with
composition and pullback.

See also `OAI.NumberTheory.BSD.AG.Marks.HomBridge`.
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

variable {E : Geo} {t : Bool} {J : Scope}
local notation "X" => stage E Kalg t J

def encodeHom (L M : Line X) : (L.vb ⟶ᵥ M.vb) →ₗ[Kalg] MarkVal where
  toFun f := encode (M-L) (f.mat () ())
  map_add' _ _ := by rw [VB.Hom.add_mat, Matrix.add_apply, map_add]
  map_smul' _ _ := by rw [VB.Hom.smul_mat, Matrix.smul_apply, map_smul]; rfl

theorem encodeHom_apply (L M : Line X) (f : L.vb ⟶ᵥ M.vb) :
    encodeHom L M f = encode (M-L) (f.mat () ()) := by rfl

variable {L M N : Line (stage E Kalg t J)}

theorem encodeHom_mem (f : L.vb ⟶ᵥ M.vb) :
    encodeHom L M f ∈ realized (M-L) :=
  encode_mem (Line.section_mat f)

def decodeHom (L M : Line X) : MarkVal →ₗ[Kalg] (L.vb ⟶ᵥ M.vb) where
  toFun s := Line.hom (decode_section (M-L) s)
  map_add' s t := by
    apply VB.Hom.mat_injective
    rw [VB.Hom.add_mat, Line.hom_mat, Line.hom_mat, Line.hom_mat, map_add]
    exact Matrix.ext fun _ _ => rfl
  map_smul' a s := by
    apply VB.Hom.mat_injective
    rw [VB.Hom.smul_mat, Line.hom_mat, Line.hom_mat, map_smul]
    exact Matrix.ext fun _ _ => rfl

theorem decodeHom_mat (L M : Line X) (s : MarkVal) :
    (decodeHom L M s).mat () () = decode (M-L) s := by
  change (Line.hom (decode_section (M-L) s)).mat () () = _
  rw [Line.hom_mat]; rfl

theorem encodeHom_decodeHom_project (L M : Line X) (s : MarkVal) :
    encodeHom L M (decodeHom L M s) = MarkLift.project (realized (M-L)) s := by
  rw [encodeHom_apply, decodeHom_mat, encode_decode_project]

theorem encodeHom_decodeHom {s : MarkVal} (hs : s ∈ realized (M-L)) :
    encodeHom L M (decodeHom L M s) = s := by
  rw [encodeHom_apply, decodeHom_mat, encode_decode hs]

theorem range_encodeHom (L M : Line X) :
    LinearMap.range (encodeHom L M) = realized (M-L) :=
  le_antisymm (by rintro _ ⟨f,rfl⟩; exact encodeHom_mem f)
    (fun _ hs => ⟨_, encodeHom_decodeHom hs⟩)

@[simp] theorem encodeHom_id (L : Line X) :
    encodeHom L L L.vb.id = 1 := by
  rw [encodeHom_apply, VB.id_mat, Matrix.one_apply_eq,
    sub_self, encode_one]

theorem encodeHom_comp (g : M.vb ⟶ᵥ N.vb) (f : L.vb ⟶ᵥ M.vb) :
    encodeHom L N (g.comp f) = encodeHom M N g * encodeHom L M f := by
  rw [encodeHom_apply, encodeHom_apply, encodeHom_apply, ← encode_mul,
    sub_add_sub_cancel, VB.Hom.comp_mat, Matrix.mul_apply]
  change encode _ (∑ i : Unit, _) = _
  rw [Fintype.sum_unique]

end OAI.NumberTheory.BSD.AG
