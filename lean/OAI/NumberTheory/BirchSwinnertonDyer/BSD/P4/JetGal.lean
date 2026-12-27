module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.FrameJet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.FrameRules

/-!
# Galois compatibility of frame jets

Action on the de Rham jet, also on its residue matrix.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open Common Hodge Module
open scoped _root_.Matrix

variable {p : Nat.Primes}

namespace Disk

abbrev galtPlus (g : Gp p) : BDRPlus p →+* BDRPlus p :=
  MulSemiringAction.toRingHom _ _ g

abbrev galtCp (g : Gp p) : Cp p →+* Cp p :=
  MulSemiringAction.toRingHom _ _ g

abbrev θCp (p : Nat.Primes) : BDRPlus p →+* Cp p := BDRPlus.θ.toRingHom

abbrev legCp (p : Nat.Primes) (i : ℤ) : AInf p →+* Cp p :=
  (θCp p).comp (legPlus p i)

lemma legCp_apply (p : Nat.Primes) (i : ℤ) (a : AInf p) :
    legCp p i a = (AInf.leg i a).val :=
  θ_legPlus ..

end Disk

namespace MatRep

open Disk

variable {ι κ : Type} [Fintype ι] [DecidableEq ι]

/-- Frame twisted by the Galois action. -/
def galFrame (X : LocalRep p ι) (g : Gp p) (B : MIso ι ι (Mer p)) : MIso ι ι (Mer p) :=
  (X.actIso g).map (algebraMap _ (Mer p)) * B.map (Mer.gal g)

lemma eval_galFrame (X : LocalRep p ι) (g : Gp p) (B : MIso ι ι (Mer p)) (i : ℤ) :
    (X.galFrame g B).map (Mer.eval p i) =
      (X.actIso g).map (algebraMap _ (BDR p)) * (B.map (Mer.eval p i)).map (galt g) := by
  have e : (Mer.eval p i).comp (algebraMap ℤ_[p] _) = algebraMap _ _ :=
    RingHom.ext (Mer.eval_algebraMap p i)
  rw [galFrame, MIso.map_mul, MIso.map_map, e,
    MIso.map_map, MIso.map_map, Mer.eval_comp_gal]

namespace IsFrame

variable {X : LocalRep p ι} {B : MIso ι ι (Mer p)} {i j : ℤ}
  (h : X.IsFrame j B) (hi : i < j) (g : Gp p)
include h hi

lemma jet_gal (v : DR (base p) X.V) :
    X.jet i (X.galFrame g B) v = galtPlus g ∘ X.jet i B v := by
  apply jet_eq
  have e : incPlus p ∘ (galtPlus g ∘ X.jet i B v) =
      galt g ∘ (incPlus p ∘ X.jet i B v) :=
    funext fun _ => BDRPlus.algebraMap_smul g _
  rw [e, h.map_jet hi, eval_galFrame, MIso.inv_mul, ← Matrix.mulVec_mulVec]
  refine (funext ((galt g).map_mulVec _ _)).trans ?_
  have act : ((X.actIso g).map (algebraMap _ (BDR p))).val *ᵥ
      (galt g ∘ Periods.col p v.val) = Periods.col p v.val :=
    X.act_col (base p) v g
  conv_rhs => rw [← act, MIso.inv_val_mulVec]
  rfl

lemma jets_gal (b : κ → DR (base p) X.V) :
    X.jets i (X.galFrame g B) b = (X.jets i B b).map (galtPlus g) :=
  Matrix.ext_col fun _ => h.jet_gal hi g _

/-- If `T` is the transition B⁻¹ρ(g)g(B), it respects the jet isomorphism. -/
lemma mul_jets_gal {T : Matrix ι ι (AInf p)}
    (hT : T.map (Mer.of p) = B.inv * (X.galFrame g B).val)
    (b : κ → DR (base p) X.V) :
    T.map (legPlus p i) * (X.jets i B b).map (galtPlus g) = X.jets i B b := by
  rw [← h.jets_gal hi]
  have h' : X.IsFrame j (X.galFrame g B) := h.gal g
  exact Matrix.ext_col fun _ => h'.jet_transition hi hT _

/-- Residue specialization. -/
lemma mul_jets_gal_cp {T : Matrix ι ι (AInf p)}
    (hT : T.map (Mer.of p) = B.inv * (X.galFrame g B).val)
    (b : κ → DR (base p) X.V) :
    let J := (X.jets i B b).map (θCp p)
    T.map (legCp p i) * J.map (galtCp g) = J := by
  dsimp only
  have e : ((X.jets i B b).map (θCp p)).map (galtCp g) =
      ((X.jets i B b).map (galtPlus g)).map (θCp p) :=
    Matrix.ext fun _ _ => (BDRPlus.θ_smul g _).symm
  rw [e]
  rw [show T.map (legCp p i) = (T.map (legPlus p i)).map (θCp p) from rfl]
  rw [← Matrix.map_mul, h.mul_jets_gal hi g hT]

omit hi in
lemma exists_gal_transition :
    ∃ T : MIso ι ι (AInf p), T.map (Mer.of p) = B.symm * X.galFrame g B :=
  h.sameLattice (h.gal g)

end IsFrame
end MatRep
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
