module

public import OAI.NumberTheory.Langlands.AG.Cap
public import OAI.NumberTheory.Langlands.AG.WPerfAbsolute
public import OAI.NumberTheory.Langlands.AG.FrRoot

/-!
# Cap product naturality through root twist
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace ChowBuild

open Space

variable {k : Type} [Field k]
variable {X Y Z S T U : Space k}

variable (k) in
class FlatRoot : Prop where
  ofPoint_flat (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p] {X : Space k}
    {A} (x : X.baseChange (rootTwist p) A) : Flat (ofPoint x) →
      Flat (ofPoint (X := X) (A := restrictAlg (rootTwist p) A) x)

variable [RootGeoAPI k] [GRootAPI k] [CapAPI k] [FlatRoot k]
variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
open WK

def torRoot {P : WPerf X} {M T : QC X} {i : ℤ} (t : P.TorSystem M i T) :
    (P.baseChange (rootTwist p)).TorSystem ((QC.baseChange (rootTwist p)).obj M) i
      ((QC.baseChange (rootTwist p)).obj T) where
  app {A} x := @WPerf.TorSystem.app _ _ _ _ _ _ _ t (restrictAlg _ A) x
  nat φ e v := t.nat (restrictMap _ φ) e v
  bij x h := t.bij _ (FlatRoot.ofPoint_flat p x h)

lemma root_cap [FTSep X] {s t u : Set X.Pt}
    (h : s ∩ t ⊆ u) (x : WK s) (z : G t) :
    G.root p u (cap h x z) =
      cap (u := ptMap (rootProjHom p X) ⁻¹' u)
        (s := ptMap (rootProjHom p X) ⁻¹' s) (t := ptMap (rootProjHom p X) ⁻¹' t)
        (fun _ hz => h hz) (root p s x) (G.root p t z) := by
  have := RootGeoAPI.fts p X
  induction x using WK.inductionOn with
  | zero => simp
  | add x y hx hy => simp [hx,hy]
  | smul a x hx => simp [hx]
  | of P hp =>
    induction z using K0.induction with
    | zero => simp
    | add z w hz hw => simp [hz,hw]
    | smul a z hz => simp [hz]
    | cl M hm =>
      obtain ⟨T,ht⟩ := tor P M
      obtain ⟨co,fin⟩ := tor_coh hp hm ht
      erw [cap_spec h hp hm T ht,root_of,G.root_cl p hm,
        cap_spec _ _ (hm.bc_root p) _ (fun i => (ht i).map (torRoot p)), map_finsum]
      · exact finsum_congr fun i => by rw [map_smul,G.root_cl p ((co i).mono h)]
      · exact fin.subset fun i hi he => hi (by
          change (-1:ℚ)^i • K0.cl _ (T i) = _; rw [K0.cl_of_isZero _ he,smul_zero])

end ChowBuild
end OAI.NumberTheory.Langlands.AG
