module

public import OAI.NumberTheory.Langlands.AG.FrRoot
public import OAI.NumberTheory.Langlands.AG.HigherAPI
public import OAI.NumberTheory.Langlands.AG.PushScheme
import OAI.NumberTheory.Langlands.AG.LES.DimensionShift
import OAI.NumberTheory.Langlands.AG.LES.DeltaAPI
import OAI.NumberTheory.Langlands.PushExact
import OAI.NumberTheory.Langlands.AG.QC.Abelian

/-!
# Frobenius commutes with proper push on G
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

open Space

namespace QC

variable (k : Type) [Field k]

/-- Auxiliary effacement. -/
class RootEfface : Prop where
  exists_u (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
      {X Y : Space k} [FTSep X] [FTSep Y] (f : X ⟶ Y) :
    ∃ (U : Space k) (_ : QcSepScheme U) (u : U ⟶ X),
      QcSepScheme (U.baseChange (rootTwist p)) ∧ Affine u ∧ Affine (u ≫ f) ∧
      ∀ M, Mono ((pullPushAdj u).unit.app M)

variable {k} [RootGeoAPI k] (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

private lemma limF (X : Space k) [FTSep X] :
    PreservesFiniteLimits (frobPush p X) ∧ PreservesFiniteColimits (frobPush p X) := by
  have := RootGeoAPI.fts p X
  have := (RootGeoAPI.affine p X).preservesFiniteColimits_push
  unfold frobPush
  exact ⟨inferInstance,comp_preservesFiniteColimits _ _⟩

variable {X Y : Space k} [FTSep X] [FTSep Y]
variable [HigherAPI] [RootEfface k]

/-- Frobenius compatibility via common effacement, i.e. resolution
by the same affine-chart push objects on both sides. -/
lemma rpush_frobPush (f : X ⟶ Y) (i : ℕ) :
    Nonempty (rpush f i ⋙ frobPush p Y ≅ frobPush p X ⋙ rpush f i) := by
  have := RootGeoAPI.fts p X
  have := RootGeoAPI.fts p Y
  obtain ⟨x₁,x₂⟩ := limF p X
  obtain ⟨y₁,y₂⟩ := limF p Y
  obtain ⟨U,_,u,_,hu,hf,m⟩ := RootEfface.exists_u p f
  have h := (HigherAPI.hasHigher f).isHigher
  refine (h.les.postcomp (frobPush p Y)).compare (h.les.precomp (frobPush p X))
    (pull u ⋙ push u) (pullPushAdj u).unit.app (fun g => (pullPushAdj u).unit.naturality g)
    m ?_ ?_ (frobPushComm p f).symm i
  · intro M n
    exact (frobPush p Y).map_isZero (h.vanish u hu hf _ n)
  · intro M n
    exact IsZero.of_iso (h.vanish u hu hf _ n)
      ((rpush f _).mapIso ((frobPushComm p u).symm.app ((pull u).obj M)))

end QC

namespace G

variable {k : Type} [Field k] [RootGeoAPI k] [QC.RootEfface k] [HigherAPI]
  [GBasic k] [GRootAPI k] [GPushAPI k] [GFrAPI k]
variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

include p in
/-- Frobenius commutes with proper pushforward, with supports. -/
lemma fr_push {X Y : Space k} [FTSep X] [FTSep Y] {f : X ⟶ Y}
    {s : Set X.Pt} {t : Set Y.Pt}
    (hf : Proper f) (h : Set.MapsTo (ptMap f) s t) (z : G s) :
    fr t (push f s t z) = push f s t (fr s z) := by
  induction z using K0.induction with
  | cl M hm =>
    obtain ⟨n,hn⟩ := HigherAPI.cd f
    rw [fr_cl p hm, push_cl hf h hm, push_cl hf h (fr_coh p hm),
      map_altSum _ (N := n) (fun i hi => K0.cl_of_isZero _ (hn i hi M))]
    apply altSum_congr
    intro i
    rw [fr_cl p (hm.rpush hf h i)]
    exact cl_iso _ ((QC.rpush_frobPush p f i).some.app M)
  | _ => simp only [map_zero, map_add, map_smul, *]

end G
end OAI.NumberTheory.Langlands.AG
