module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Forget
public import OAI.NumberTheory.Transcendence.Geo.Log.FormsSh
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Pull
public import OAI.NumberTheory.Transcendence.Geo.ModSh.IHom
public import OAI.NumberTheory.Transcendence.Geo.Scheme.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

import OAI.NumberTheory.Transcendence.Geo.Log.StrictBasis
import OAI.NumberTheory.Transcendence.Geo.QC.Push
import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion

/-!
# Lie bundle of a smooth group scheme

For an `AGp` (commutative finite type separated group scheme), the Lie
bundle is the dual of invariant differentials, i.e. dual of zero-section
pullback of relative Kähler differentials. This is the bundle whose Euler
characteristic appears in BSD.
-/

@[expose] public section
noncomputable section

open CategoryTheory _root_.AlgebraicGeometry
namespace OAI.NumberTheory.Transcendence


namespace LieBundle

variable {X S : Scheme.{0}} (f : X ⟶ S)

abbrev trivMap := PrelogSh.trivMap (.triv _) f.map𝒪

/-- Ordinary relative differential structure (trivial prelogs on both sides). -/
abbrev diffs := DiffSh.rel (trivMap f)

-- Adapted from OAI.NumberTheory.Transcendence.Geo.Log.VB, avoiding LogFam packaging
lemma vb [Smooth f] : (diffs f).omega.VB := by
  intro x
  obtain ⟨z,r,c⟩ := (f.smoothAt x).exists_chart_raw
  suffices (diffs f).omega.FreeAt x (Fin (f.rdim x)) from this.vbAt
  refine ModSh.freeAt_iff_basis.mpr
    ⟨fun i y => ((diffs f).stalk y).dx (z i y), ?_, ?_⟩
  · exact fun i => (diffs f).map_dx.regAt (X.regAt_𝒪.mpr (r i))
  · filter_upwards [c.eventually z r] with y c
    have h : ((trivMap f).stalk y).IsStrict :=
      .of_trivial _ (fun _ => IsUnit.map _ isUnit_one) (fun _ => isUnit_one)
    exact ⟨c.formal.relBasis h, c.formal.relBasis_apply h⟩

end LieBundle

namespace AGp

variable {S : Scheme.{0}} (G : AGp S)

/-- Invariant differentials `0^*Ω_{G/S}`. -/
def invBundle : ModSh S.𝒪 :=
  G.zeroHom.hom.map𝒪.pullMod (LieBundle.diffs G.alg.π).omega

variable [Smooth G.alg.π]

lemma vb_invBundle : G.invBundle.VB :=
  (G.zeroHom.hom.map𝒪.isBC_unitMod _).vb (LieBundle.vb _)

/-- Lie bundle. -/
def lieBundle : ModSh S.𝒪 :=
  G.vb_invBundle.fp.ihom S.𝒪.self

end AGp
end OAI.NumberTheory.Transcendence
