module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Transfer
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Lumina
import OAI.NumberTheory.Langlands.Cuts.CohExact
import OAI.NumberTheory.Langlands.DG.DMap.DMapExact
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay

/-!
# Mint partnering
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf

open _root_.CategoryTheory LatticeModifications Supply PIT Emission Cuisine DG Cache Filter Topology

open Stand
open scoped Ac

lemma related [MintLaw] {H J : Heart} {F : AF H.C J.C} {r} (s : F.Scales r) (hr : 0 < r) :
    ∃ (Y : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Mint J) (Z : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Mint H), Y.Good 1 ∧ Z.Good 1 ∧
    ∃ φ : Z.metal.C ⟶ Y.metal.C, φ.Shows Z.metal.price Y.metal.price r ∧
      Nonempty (Z.up ⋙ φ.h ≅ F.inRoll ⋙ Y.up) := by
  obtain ⟨Z,z⟩ := MintLaw.rich H
  obtain ⟨Y,y⟩ := MintLaw.rich J
  have pull : (⟨Y.metal, F.seq Y.lift⟩ : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Mint H).Good r :=
    { metal := y.metal
      exact := s.exact.seq y.exact
      pos := hr
      mass := fun V => (y.mass _).trans ((one_mul _).trans (s.len_mul V)) }
  obtain ⟨L,l,φ,ψ,x,w,k⟩ := z.common pull
  let j : AF Y.metal.heart L.heart :=
    Cuts.heartAF ψ.h fun _ h => ⟨w.high h.1, w.low h.2⟩
  refine ⟨⟨L,Y.lift.seq j⟩, Z, ?_, z.toGood, φ, x, k⟩
  exact
    { metal := l
      exact := y.exact.seq (Cuts.heartAF_exact ψ.exact _)
      pos := one_pos
      mass := fun V => (w.mass (Y.lift V).1).trans ((one_mul _).trans (y.mass V)) }
variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {F G : Face} {m : S.Records}
variable [Serre.Available.{0}]
variable {P : PairYears K S} {s : P.Slides} {r : ℝ}
  (h : P.Regular U r s)

lemma partners [MintLaw] [LuminaLaw] {bt n} (a : P.Both U bt n F m) :
    ∃ (Y : Gleaner P.wide U m) (Z : Gleaner P.yr U m), Partners h F Y Z := by
  obtain ⟨Y,Z,y,z,i⟩ := related (H := coeff P.yr U m) (J := coeff P.wide U m) h.scales h.1
  exact ⟨Y,Z,y,z,(LuminaLaw.glows a.wide y).draw,(LuminaLaw.glows a.yr z).draw,i⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf
