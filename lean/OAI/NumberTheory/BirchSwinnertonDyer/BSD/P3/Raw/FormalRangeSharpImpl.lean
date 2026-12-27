module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.RangeSharp.Tax
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.RangeSharp.Descent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Atlas.Principal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Disc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DiscInjective
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Amplitude
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.UnramCohom

/-!
# Formal sharpness
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw

open RangeSharp
open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex
open Common SharedCat
open scoped ENNReal

variable {C : P4.Context} {S : Finset Nat.Primes}
    {K : Type} [Field K] [NumberField K] [Places K] {J : Finset ℝ}

private theorem flittle (D : Sheet C) (L : ModuleCat.{0} ℤ) [Finite L] :
    Light (Formal.incl C ⋙ Pro.const) ((D.PWC .f).obj L) :=
  ⟨_,D.finite_W L,⟨(D.pwIso L ≪≫ Pro.mapConstIso (Formal.incl C) (D.W.obj L)).symm⟩⟩

theorem Atlas.Partitions.fsurgeImpl {A : Atlas K S} (p : A.Partitions)
    (D : Sheet C) (live : (J : Set ℝ) ⊆ C.model.axes) (ne : J.Nonempty)
    (N : FRep (GalS K S)) (hN : Admissible S N.obj) (n : Nontrivial N.obj)
    (i : ℤ) (hi : i + 1 = J.card) [Fintype (SPlace K S)] (R : ℝ) :
    ∃ Q, elen Q ≠ ∞ ∧ R < (elen Q).toReal ∧
      ∃ q : (A.compactC .f D J N).homology (i+1) ⟶ (Formal.incl C ⋙ Pro.const).obj Q,
      Epi q ∧ A.alphaC .f D J N (i+1) ≫ q = 0 ∧
      (∀ w : SPlace K S, Epi (A.toCompactAtC .f D J N w i ≫ q) ∧
        A.laurentAlphaC .f D J N w.val i ≫ A.toCompactAtC .f D J N w i ≫ q = 0 ∧
        A.meroAlphaC .f D J N i ≫ homologyMap (A.locAtC .f D J N w.val) i ≫
          A.toCompactAtC .f D J N w i ≫ q = 0) ∧
      HoldsBalance (fun w : SPlace K S =>
        homologyMap (A.locAtC .f D J N w.val) i ≫ A.toCompactAtC .f D J N w i ≫ q) := by
  obtain rfl : i = highest J := by unfold highest; omega
  have := N.obj.finite_Hc A.ref hN (highest J + 1)
  refine (flittle D (N.obj.Hc A.ref (highest J + 1))).surge
    (p.toPrincipalC .f D J N (highest J) _ rfl)
    (fun w => p.toCompactAt_toPrincipalC .f D J N w _)
    (fun w => A.meroAlpha_locAtC .f D J N w.val _)
    (fun w => A.laurentAlpha_toCompactAtC .f D J N w _) ?_ R
  intro r
  obtain ⟨m,w,v,wind,h⟩ := scheme_global D (A.M N) live ne (nonempty_support hN)
  have : Nontrivial N.ab.obj := n
  obtain ⟨Q,fin,len,q,t,e,s⟩ := fsupply D w p N wind h r
  refine ⟨Q,fin,len,?_⟩
  exact springs (W:=fun i : SPlace K S => A.localSystemC .f D N i.val)
    (p.principalSystemSESC .f D N) ((A.M N).foldC .f D)
    (fun i => ((A.L N i.val).foldC .f D).narrowTo (Node.toLaur ..)) ((A.M N).foldYC .f D)
    ((A.M N).epi_projC .f D w.sun w.full)
    (fun i => (A.L N i.val).epi_projC .f D (Wheel.up w.sun (Node.toLaur ..)) w.full)
    ((A.M N).epi_projYC .f D w.sun w.full)
    t e s

theorem Atlas.fvast_anyImpl (A : Atlas K S)
    (D : Sheet C) (live : (J : Set ℝ) ⊆ C.model.axes) (ne : J.Nonempty)
    (w : Place K) (M : FRep (GalAbs w.Completion)) (n : Nontrivial M.obj)
    (i : ℤ) (hi : i + 1 = J.card) :
    Vast (Formal.incl C ⋙ Pro.const) (A.anyAlphaC .f D J w M i) := by
  obtain rfl : i = highest J := by unfold highest; omega
  let X := A.anyL w M
  obtain ⟨T,m,u,v,wind,hw,h⟩ := scheme_laur D (A.down w) X live ne
  have z := u.mono (Node.toLaur _ (A.down w))
  have : Nontrivial X.A.obj := n
  have := M.obj.finite_H_place w (highest J)
  exact (frich_laur D u ⟨_,hw⟩ X z wind h).vast
    (X.foldC .f D) (X.epi_projC .f D z.sun z.full) (flittle D (M.obj.H (highest J))) _

theorem fvast_discImpl (D : Sheet C) (live : (J : Set ℝ) ⊆ C.model.axes) (ne : J.Nonempty)
    {p : Nat.Primes} {T : Type} [Group T] [TopologicalSpace T]
    (r : Dial (discι p) T) (M : FRep T) (n : Nontrivial M.obj)
    (i : ℤ) (hi : i + 1 = J.card) :
    Vast (Formal.incl C ⋙ Pro.const)
      (((ratDisc p).station r M).alphaC (discEmb_injective ..) .f D J i) := by
  obtain rfl : i = highest J := by unfold highest; omega
  let X := (ratDisc p).station r M
  obtain ⟨S,hp,m,u,wind,z,h⟩ := scheme_local D X live ne p
  have : Nontrivial X.A.obj := n
  have := X.M.obj.finite_H_zhat (highest J)
  exact (frich_disc D u hp X z rfl wind h).vast
    (X.foldC .f D) (X.epi_projC .f D z.sun z.full) (flittle D (X.M.obj.H (highest J))) _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
