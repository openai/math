module

public import OAI.NumberTheory.Langlands.BZ.Segment
public import OAI.NumberTheory.Langlands.ContinuousRingEquiv.MatrixGroupContinuousRingEquiv
public import OAI.NumberTheory.Langlands.SmRep.UnitaryBasic
import OAI.NumberTheory.Langlands.SmRep.Pull
import OAI.NumberTheory.Langlands.ParabolicMap

/-!
# Transport of classes and cuspidal data

Along a topological field isomorphism K → L we transport a representation
of GL_n(K) to one of GL_n(L), by pulling back along the inverse map.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

variable {K : Type} [NontriviallyNormedField K] {L : Type} [NontriviallyNormedField L] {n : ℕ}
variable (e : ContinuousRingEquiv K L)

/-- Transport of representations along a topological field isomorphism. -/
abbrev transportRep (π : SmRep (MGL n K)) : SmRep (MGL n L) :=
  π.pull (e.symm.mgl (n := n))

lemma Cuspidal.transport {π : SmRep (MGL n K)} (hπ : Cuspidal π) :
    Cuspidal (transportRep e π) := by
  intro a b hab ha hb l hl
  apply hπ a b hab ha hb (show π →ₗ[ℂ] ℂ from l)
  intro u hu v
  have hu' : e.mgl u ∈ (Blocks.bin a b hab).unipotent L :=
    (Blocks.bin a b hab).map_mem_unipotent e.toRingHom hu
  have hv : l (π.ρ (e.symm.mgl (e.mgl u)) v) = l v := hl _ hu' v
  rwa [ContinuousRingEquiv.mgl_symm_mgl] at hv

/-- Transport of an irreducible class. -/
@[instance_reducible]
def Irr.transport (x : Irr K) : Irr L := ofRep (transportRep e x.rep)

@[simp] lemma Irr.rank_transport (x : Irr K) : (transport e x).rank = x.rank := rfl

lemma Irr.rep_transport (x : Irr K) :
    (transport e x).rep.IsIso (transportRep e x.rep) :=
  isIso_ofRep (π := transportRep e x.rep) (x.irred.pull (e.symm.mgl (n := x.rank)).surjective)

/-- Transport of a unitary cuspidal. -/
@[instance_reducible]
def UPCusp.transport (x : UPCusp K) : UPCusp L where
  toIrr := x.toIrr.transport e
  pos := x.pos
  cuspidal := (x.toIrr.rep_transport e).bz_cuspidal_iff.mpr (x.cuspidal.transport e)
  unitary := (x.toIrr.rep_transport e).unitarizable_iff.mpr (x.unitary.pull _)

@[simp] lemma UPCusp.toIrr_transport (x : UPCusp K) :
    (transport e x).toIrr = x.toIrr.transport e := rfl

/-- Transport of a letter. -/
@[instance_reducible]
def Letter.transport (x : Letter K) : Letter L := ⟨x.base.transport e, x.exp⟩

@[simp] lemma Letter.base_transport (x : Letter K) :
    (transport e x).base = x.base.transport e := rfl

@[simp] lemma Letter.exp_transport (x : Letter K) :
    (transport e x).exp = x.exp := rfl

@[simp] lemma Letter.rank_transport (x : Letter K) :
    (transport e x).rank = x.rank := rfl

namespace Seg

/-- Transport of a segment. -/
@[instance_reducible]
def transport (s : Seg K) : Seg L := ⟨s.toLetter.transport e, s.ht⟩

@[simp] lemma toLetter_transport (s : Seg K) :
    (transport e s).toLetter = s.toLetter.transport e := rfl

@[simp] lemma base_transport (s : Seg K) :
    (transport e s).base = s.base.transport e := rfl

@[simp] lemma exp_transport (s : Seg K) : (transport e s).exp = s.exp := rfl
@[simp] lemma ht_transport (s : Seg K) : (transport e s).ht = s.ht := rfl
@[simp] lemma rank_transport (s : Seg K) : (transport e s).rank = s.rank := rfl

end Seg

section Composition

variable {M : Type} [NontriviallyNormedField M] (f : ContinuousRingEquiv L M)

lemma transportRep_refl (π : SmRep (MGL n K)) :
    transportRep (.refl K) π = π := rfl

lemma transportRep_trans (π : SmRep (MGL n K)) :
    transportRep (e.trans f) π = transportRep f (transportRep e π) := rfl

lemma Irr.transport_ofRep {π : SmRep (MGL n K)} (hπ : π.Irred) :
    transport e (ofRep π) = ofRep (transportRep e π) :=
  ofRep_congr (π := transportRep e (ofRep π).rep) ((isIso_ofRep hπ).pull _)

@[simp] lemma Irr.transport_refl (x : Irr K) : transport (.refl K) x = x := ofRep_rep x

@[simp] lemma Irr.transport_trans (x : Irr K) :
    transport (e.trans f) x = transport f (transport e x) :=
  ofRep_congr (π := transportRep f (transportRep e x.rep)) ((rep_transport e x).symm.pull _)

@[simp] lemma UPCusp.transport_refl (x : UPCusp K) : transport (.refl K) x = x :=
  ext (Irr.transport_refl x.toIrr)

@[simp] lemma UPCusp.transport_trans (x : UPCusp K) :
    transport (e.trans f) x = transport f (transport e x) :=
  ext (Irr.transport_trans e f x.toIrr)

@[simp] lemma Letter.transport_refl (x : Letter K) : transport (.refl K) x = x :=
  Letter.ext (UPCusp.transport_refl x.base) rfl

@[simp] lemma Letter.transport_trans (x : Letter K) :
    transport (e.trans f) x = transport f (transport e x) :=
  Letter.ext (UPCusp.transport_trans e f x.base) rfl

@[simp] lemma Seg.transport_refl (x : Seg K) : transport (.refl K) x = x :=
  ext (Letter.transport_refl x.toLetter) rfl

@[simp] lemma Seg.transport_trans (x : Seg K) :
    transport (e.trans f) x = transport f (transport e x) :=
  ext (Letter.transport_trans e f x.toLetter) rfl

namespace Irr

@[simp] lemma transport_symm_transport (x : Irr K) :
    transport e.symm (transport e x) = x := by
  rw [← transport_trans, ContinuousRingEquiv.self_trans_symm, transport_refl]

@[simp] lemma transport_transport_symm (x : Irr L) :
    transport e (transport e.symm x) = x := transport_symm_transport e.symm x

lemma transport_bijective : Function.Bijective (transport e) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨transport e.symm, transport_symm_transport e, transport_transport_symm e⟩

end Irr

namespace UPCusp

@[simp] lemma transport_symm_transport (x : UPCusp K) :
    transport e.symm (transport e x) = x := by
  rw [← transport_trans, ContinuousRingEquiv.self_trans_symm, transport_refl]

@[simp] lemma transport_transport_symm (x : UPCusp L) :
    transport e (transport e.symm x) = x := transport_symm_transport e.symm x

lemma transport_bijective : Function.Bijective (transport e) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨transport e.symm, transport_symm_transport e, transport_transport_symm e⟩

end UPCusp

namespace Letter

@[simp] lemma transport_symm_transport (x : Letter K) :
    transport e.symm (transport e x) = x := by
  rw [← transport_trans, ContinuousRingEquiv.self_trans_symm, transport_refl]

@[simp] lemma transport_transport_symm (x : Letter L) :
    transport e (transport e.symm x) = x := transport_symm_transport e.symm x

lemma transport_bijective : Function.Bijective (transport e) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨transport e.symm, transport_symm_transport e, transport_transport_symm e⟩

end Letter

namespace Seg

@[simp] lemma transport_symm_transport (x : Seg K) :
    transport e.symm (transport e x) = x := by
  rw [← transport_trans, ContinuousRingEquiv.self_trans_symm, transport_refl]

@[simp] lemma transport_transport_symm (x : Seg L) :
    transport e (transport e.symm x) = x := transport_symm_transport e.symm x

lemma transport_bijective : Function.Bijective (transport e) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨transport e.symm, transport_symm_transport e, transport_transport_symm e⟩

end Seg

end Composition

end OAI.NumberTheory.Langlands.BZ
