module

public import OAI.NumberTheory.Langlands.AG.QIdeal.Stamp.Regular
public import OAI.NumberTheory.Langlands.AG.QIdeal.Zeros
public import OAI.NumberTheory.Langlands.AG.QC.Sec.Zeros
public import OAI.NumberTheory.Langlands.AG.SpaceRed
public import OAI.NumberTheory.Langlands.AG.SchemeDefs
import OAI.NumberTheory.Langlands.AG.QC.DualIso
import OAI.NumberTheory.Langlands.AG.MorphismsClosed
import OAI.NumberTheory.Langlands.AG.ClosedReduced
import OAI.NumberTheory.Langlands.AG.ZerosTensor
public import OAI.NumberTheory.Langlands.AG.MorphismsDefs
public import OAI.NumberTheory.Langlands.AG.QC.Sec.TensorSec

/-! # Section ideals and uniqueness by zeros -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AG
open _root_.CategoryTheory Space QC

class SectionCartierAPI (k : Type) [CommRing k] : Prop where
  exists_stamp {X : Space k} [IsScheme X] (hx : Reduced X) (I : QIdeal X)
    (hf : I.FG) (hp : I.Principal) (hd : Dense I.good) :
    ∃ s : QIdeal.Stamp X, s.ideal = I
  regular {X : Space k} [IsScheme X] (hx : Reduced X) (s : QIdeal.Stamp X)
    (hd : Dense s.ideal.good) : s.Regular

variable {k : Type} [CommRing k] {X : Space k} {A : CommAlgCat.{0} k}

lemma QIdeal.Stamp.zeros_mem_iff (s : QIdeal.Stamp X) (x : X A) :
    s.ideal.zeros.mem x ↔ s.sec.eval x = 0 := by
  rw [QIdeal.mem_zeros]
  change LinearMap.range (s.e.appL x) = ⊥ ↔ s.e.appL x = 0
  exact LinearMap.range_eq_bot

namespace QC.Line

variable (L : Line X) (s : L.sheaf.Sec)

/-- Stamp from a section of a line. -/
def secStamp : QIdeal.Stamp X where
  L := L.dual
  e := {
    app := fun x v => happ v (s.eval x)
    app_add := fun _ _ _ => rfl
    app_smul := fun _ _ _ => rfl
    naturality := fun φ h _ => by rw [← s.naturality φ h]; exact happ_map .. }

abbrev secIdeal : QIdeal X := (L.secStamp s).ideal

lemma val_secIdeal {x : X A} (e : L.Frame x) :
    (L.secIdeal s).val x = Ideal.span {e.coeff (s.eval x)} := by
  unfold secIdeal
  rw [(L.secStamp s).val_frame e.dual, ← e.happ_vec_dual]
  rfl

lemma zeros_secIdeal : (L.secIdeal s).zeros = s.zeros := by
  rw [← s.zeros_iso (bidualIso L.bund)]
  ext A x
  exact (L.secStamp s).zeros_mem_iff x

lemma good_secIdeal : (L.secIdeal s).good = s.nonvanishing := by
  ext p
  induction p using Pt.inductionField with
  | point _ x =>
    obtain ⟨e⟩ := Frame.nonempty L x
    rw [s.point_mem_nonvanishing_frame e, QIdeal.mem_good, val_secIdeal _ _ e,
      Ideal.span_singleton_le_iff_mem]

section Compare

variable [SectionCartierAPI k] [IsScheme X]

lemma iso_of_zeros (M : Line X) (t : M.sheaf.Sec)
    (hx : Reduced X) (hd : Dense s.nonvanishing) (h : s.zeros = t.zeros) :
    ∃ e : L.sheaf ≅ M.sheaf, s.map e.hom = t := by
  have reg := SectionCartierAPI.regular hx (L.secStamp s) (show Dense (L.secIdeal s).good from
    (L.good_secIdeal s).symm ▸ hd)
  rw [← zeros_secIdeal, ← zeros_secIdeal] at h
  have hi : (M.secStamp t).ideal = (L.secStamp s).ideal :=
    le_antisymm (QIdeal.zeros_le_iff.mp h.le) (QIdeal.zeros_le_iff.mp h.ge)
  let e : L.dual.sheaf ≅ M.dual.sheaf := (reg.iso hi).symm
  let e' := dualIso L.bund.dual M.bund.dual e
  have he : (s.map (bidualIso L.bund).hom).map e'.hom = t.map (bidualIso M.bund).hom :=
    Sec.ext fun A x => LinearMap.ext fun v =>
      congrArg (·.app x v) (reg.iso_hom hi)
  refine ⟨bidualIso L.bund ≪≫ e' ≪≫ (bidualIso M.bund).symm, ?_⟩
  rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Sec.map_comp, Sec.map_comp, he,
    ← Sec.map_comp, Iso.hom_inv_id, Sec.map_id]

end Compare

lemma closedImm_secZeros : ClosedImm s.zeros.ι := by
  rw [← zeros_secIdeal]
  exact QIdeal.closedImm_zeros _

lemma zero_of_dense_zeroSet (hx : Reduced X) (hd : Dense s.zeroSet) : s = 0 := by
  obtain ⟨f, hf⟩ := (L.closedImm_secZeros s).exists_lift_of_dense hx (𝟙 X)
    (hd.mono fun x h => by rw [Set.mem_preimage, ptMap_id]; exact h)
  refine Sec.ext fun A x => ?_
  have he : (f.app x).val = x := congrArg (·.app x) hf
  rw [← he]
  exact (f.app x).property

lemma injective_tensor_right {N : QC X} (t : N.Sec)
    (hx : Reduced X) (hd : Dense t.nonvanishing) :
    Function.Injective (fun u : L.sheaf.Sec => t.tensor u) := by
  apply (injective_iff_map_eq_zero (Sec.tensorBilin _ L.sheaf t)).mpr
  intro u h
  apply L.zero_of_dense_zeroSet _ hx
  apply hd.mono
  intro p hp
  have z : p ∈ (t.tensor u).zeroSet := by
    rw [show t.tensor u = 0 from h]
    cases p with | point _ x q =>
    exact Sec.mem_zeroSet _ rfl q
  rw [Sec.zeroSet_tensor, t.zeroSet_eq] at z
  exact z.resolve_left (fun h => h hp)

end QC.Line

end OAI.NumberTheory.Langlands.AG
