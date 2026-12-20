module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.Numerical
public import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.BertiniSpec
import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.CutTorsion
import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.CurveTorsion
import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.Geo.An.GeomTest
import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange

/-!
# Numerical triviality implies torsion on smooth projective surfaces

Over an algebraic closure of a finite field. Apply the restriction
criterion in CutTorsion using Bertini. The numerical-triviality
hypothesis here tests only on smooth projective curves; in particular
on smooth hyperplane sections for both computing the self-intersection
(as zero) and applying the criterion.
-/

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Mu
open PicCore LineBundle

section
variable [Bertini] {k : Type} [Field k] [IsAlgClosed k] [OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.FFAlg k]
  (X : SchFT k) [IsIntegral X.X] [Smooth X.π] [IsProjective X.π]
  (hd : Order.krullDim X.X = 2)

include hd

private theorem main (L : X.X.Line)
    (h : ∀ (C : SchFT k) [IsIntegral C.X] [Smooth C.π] [IsProjective C.π],
        Order.krullDim C.X = 1 → ∀ f : C ⟶ X,
        (f.hom.picMap (X.X.pic L)).degree C.π = 0) :
    IsOfFinAddOrder (X.X.pic L) := by
  have := IsProjective.isProper X.π
  have := X.π.geometricallyConnected_iff_of_algClosed.mpr inferInstance
  have hr (x) : X.π.rdim x = 2 := by
    have u := X.π.rdim_eq_dim x
    rw [X.X.topologicalKrullDim_eq, hd] at u
    exact_mod_cast u
  have test (K : X.X.Line) (hk : K.IsVeryAmple X.π) :
      K.inter X.π L = 0 ∧
      ∃ s : X.X.Raw, K.Reg s ∧ (∀ x, IsRegular (s x)) ∧
      ∃ (Y : Scheme.{0}) (i : Y ⟶ X.X), i.IsHypersurface s ∧
        IsOfFinAddOrder (Y.pic (i.lineMap L)) := by
    obtain ⟨s,g⟩ := Bertini.exists_goodCut (by rw [hd]; norm_num) hk
    obtain ⟨Y,i,hi⟩ : ∃ (Y : Scheme.{0}) (i : Y ⟶ X.X), i.IsHypersurface s :=
      ⟨_,_,g.reg.cut⟩
    have := hi.closed
    have := g.smooth hi
    have proj : IsProjective (i ≫ X.π) := .comp_isClosedImmersion _ _
    have : IsSFT (i ≫ X.π) := {}
    have con := Bertini.connected X.π hd.ge hk.isAmple g.reg g.regular hi
    have := (i ≫ X.π).geometricallyConnected_iff_of_algClosed.mp con
    have int := (i ≫ X.π).isIntegral_of_smooth
    obtain ⟨y⟩ := g.nonempty hi
    have dim : Order.krullDim Y = 1 := by
      have u := g.rdim hi y
      rw [hr] at u
      rw [← Y.topologicalKrullDim_eq, ← (i ≫ X.π).rdim_eq_dim y,
        show (i ≫ X.π).rdim y = 1 by omega, Nat.cast_one]
    have deg : (i.lineMap L).degree (i ≫ X.π) = 0 := by
      rw [← Scheme.Pic.degree_pic, ← i.picMap_pic]
      exact @h ⟨Y, i ≫ X.π⟩ int (g.smooth hi) proj dim ⟨i,rfl⟩
    refine ⟨(hi.inter_eq_degree g.reg g.regular X.π hd.le L).trans deg,
      s, g.reg, g.regular, Y, i, hi, torsion_of_degree_zero _ dim deg⟩
  obtain ⟨D,va,det⟩ := detect_torsion X.π (.of_smooth X.π hr)
  obtain ⟨d0,s,hs,reg,Y,i,hi,tor⟩ := test D va
  refine det L ?_ hs reg hi tor
  obtain ⟨n,hn⟩ := (va.isAmple.eventually_isVeryAmple_mul L X.π).exists
  have e := (test _ hn).1
  rw [mul_inter X.π hd.le, pow_inter X.π hd.le, d0, mul_zero, zero_add] at e
  exact e.ge

end

public instance numericalProof [Bertini] : Numerical where
  torsion {k} _ _ _ _ _ _ X _ _ _ hd L h := by
    rw [← X.X.pic_rep L] at h ⊢
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mp (main X hd L.rep h)

end OAI.AlgebraicGeometry.FunctionFieldBSD.Mu
