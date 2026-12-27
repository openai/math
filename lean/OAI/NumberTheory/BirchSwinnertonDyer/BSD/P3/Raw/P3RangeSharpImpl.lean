module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.RangeSharp.Tax
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.RangeSharp.Supply
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.CompactPrincipal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Disc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DiscInjective
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Amplitude
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.UnramCohom

/-!
# Actual sharpness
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

private theorem little (D : Sheet C) (L : ModuleCat.{0} ℤ) [Finite L] :
    Light Pro.const (D.PW.obj L) :=
  ⟨_,D.finite_W L,⟨Iso.refl _⟩⟩

theorem Atlas.Partitions.surgeImpl {A : Atlas K S} (p : A.Partitions)
    (D : Sheet C) (live : (J : Set ℝ) ⊆ C.model.axes) (ne : J.Nonempty)
    (N : FRep (GalS K S)) (hN : Admissible S N.obj) (n : Nontrivial N.obj)
    (i : ℤ) (hi : i + 1 = J.card) [Fintype (SPlace K S)] (R : ℝ) :
    ∃ Q, elen Q ≠ ∞ ∧ R < (elen Q).toReal ∧
      ∃ q : (A.compact D J N).homology (i+1) ⟶ Pro.const.obj Q,
      Epi q ∧ A.alpha D J N (i+1) ≫ q = 0 ∧
      (∀ w : SPlace K S, Epi (A.toCompactAt D J N w i ≫ q) ∧
        A.laurentAlpha D J N w.val i ≫ A.toCompactAt D J N w i ≫ q = 0 ∧
        A.meroAlpha D J N i ≫ homologyMap (A.locAt D J N w.val) i ≫
          A.toCompactAt D J N w i ≫ q = 0) ∧
      HoldsBalance (fun w : SPlace K S =>
        homologyMap (A.locAt D J N w.val) i ≫ A.toCompactAt D J N w i ≫ q) := by
  obtain rfl : i = highest J := by unfold highest; omega
  have := N.obj.finite_Hc A.ref hN (highest J + 1)
  refine (little D (N.obj.Hc A.ref (highest J + 1))).surge
    (p.toPrincipal D J N (highest J) _ rfl)
    (fun w => p.toCompactAt_toPrincipal D J N w _)
    (fun w => A.meroAlpha_locAt D J N w.val _)
    (fun w => A.laurentAlpha_toCompactAt D J N w _) ?_ R
  intro r
  obtain ⟨m,w,v,wind,h⟩ := scheme_global D (A.M N) live ne (nonempty_support hN)
  have : Nontrivial N.ab.obj := n
  obtain ⟨Q,fin,len,q,t,e,s⟩ := supply p D N w wind h r
  refine ⟨Q,fin,len,?_⟩
  exact springs (W:=fun i : SPlace K S => A.localSystem D N i.val)
    (p.principalSystemSES D N) ((A.M N).fold D)
    (fun i => ((A.L N i.val).fold D).narrowTo (Node.toLaur ..)) ((A.M N).foldY D)
    ((A.M N).epi_proj D w.sun w.full)
    (fun i => (A.L N i.val).epi_proj D (Wheel.up w.sun (Node.toLaur ..)) w.full)
    ((A.M N).epi_projY D w.sun w.full)
    t e s

theorem Atlas.vast_anyImpl (A : Atlas K S)
    (D : Sheet C) (live : (J : Set ℝ) ⊆ C.model.axes) (ne : J.Nonempty)
    (w : Place K) (M : FRep (GalAbs w.Completion)) (n : Nontrivial M.obj)
    (i : ℤ) (hi : i + 1 = J.card) :
    Vast Pro.const (A.anyAlpha D J w M i) := by
  obtain rfl : i = highest J := by unfold highest; omega
  let X := A.anyL w M
  obtain ⟨T,m,u,v,wind,hw,h⟩ := scheme_laur D (A.down w) X live ne
  have z := u.mono (Node.toLaur _ (A.down w))
  have : Nontrivial X.A.obj := n
  have := M.obj.finite_H_place w (highest J)
  exact (rich_laur D u ⟨_,hw⟩ X z wind h).vast
    (X.fold D) (X.epi_proj D z.sun z.full) (little D (M.obj.H (highest J))) _

theorem vast_discImpl (D : Sheet C) (live : (J : Set ℝ) ⊆ C.model.axes) (ne : J.Nonempty)
    {p : Nat.Primes} {T : Type} [Group T] [TopologicalSpace T]
    (r : Dial (discι p) T) (M : FRep T) (n : Nontrivial M.obj)
    (i : ℤ) (hi : i + 1 = J.card) :
    Vast Pro.const
      (((ratDisc p).station r M).alpha (discEmb_injective ..) D J i) := by
  obtain rfl : i = highest J := by unfold highest; omega
  let X := (ratDisc p).station r M
  obtain ⟨S,hp,m,u,wind,z,h⟩ := scheme_local D X live ne p
  have : Nontrivial X.A.obj := n
  have := X.M.obj.finite_H_zhat (highest J)
  exact (rich_disc D u hp X z rfl wind h).vast
    (X.fold D) (X.epi_proj D z.sun z.full) (little D (X.M.obj.H (highest J))) _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
