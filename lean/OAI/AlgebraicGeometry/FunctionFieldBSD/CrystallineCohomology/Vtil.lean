module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.PC
import OAI.AlgebraicGeometry.FunctionFieldBSD.RelativeFrobenius.Versch
import OAI.NumberTheory.Transcendence.MixedTate.AV.GeomProof
/-!
# Lift of Verschiebung

Verschiebung of the UVE kills vector and is also the map induced by
Verschiebung by functoriality.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Function

namespace OAI.NumberTheory.Transcendence.AGp.UVE

variable {k R S : Type} [CommRing k] [CommRing R] [CommRing S]
  {A : AGp (Sp k)} (U : A.UVE)
  (p : ℕ) [Fact p.Prime] (h : (p : R) = 0)

section
variable {s t : (Sp k).pt R} (e : s.map (fro p h) = t)

private lemma versch_comm (x : U.E.pt t) :
    U.p.pt s (U.E.versch p h 1 e x) = A.versch p h 1 e (U.p.pt t x) := by
  have := U.abVar.smooth
  have := U.smooth
  obtain ⟨B,_,_,_,h',y,hy⟩ := U.E.fr_lift p 1 h e x
  apply A.ff_inj R B rfl
  let φ := algebraMap R B
  let e' := fr_eq_map p 1 h h' e φ
  rw [← U.p.naturality,
      ← U.E.versch_natural p 1 h h' e e' φ rfl rfl,
      ← A.versch_natural p 1 h h' e e' φ rfl rfl,
      ← U.p.naturality, ← hy, U.p.naturality, versch_fr, versch_fr, map_nsmul]

lemma versch_i (v : Fin U.n → R) :
    U.E.versch p h 1 e (U.i _ v) = 0 := by
  have := U.smooth
  obtain ⟨G,⟨c⟩⟩ := exists_VectorCoords (Sp k) (Fin U.n)
  have := c.isVector.goodAffine.1.smooth
  obtain ⟨w,rfl⟩ := (c.pt t).surjective v
  obtain ⟨B,_,_,_,h',y,hy⟩ := G.fr_lift p 1 h e w
  let φ := algebraMap R B
  let e' := fr_eq_map p 1 h h' e φ
  apply U.E.ff_inj R B rfl
  have he : (fun i => φ (c.pt t w i)) =
      fun i => fro p h' (c.pt _ y i) := by
    funext i
    rw [← c.naturality φ rfl, ← c.naturality _ e',hy]
  rw [map_zero, ← U.E.versch_natural p 1 h h' e e' φ rfl rfl,
      U.map_i, he, ← U.map_i _ e', versch_fr, pow_one, ← map_nsmul,
      ← Nat.cast_smul_eq_nsmul B, h', zero_smul, map_zero]

end

variable {s t : k →+* R} (e : (fro p h).comp s = t)

lemma mapOver_versch :
    U.mapOver U (.versch A p h e) = .versch U.E p h e := by
  apply (U.lifts_mapOver U _).unique
  constructor
  · intro T _ i x
    rw [HomOver.versch_pt, HomOver.versch_pt]
    exact U.versch_comm ..
  · intro T _ i
    exact ⟨0, fun v => by
      rw [HomOver.versch_pt, LinearMap.zero_apply,map_zero]
      exact U.versch_i ..⟩

lemma vtil_p (x : U.E.atPt t) :
    U.vtil p h e (U.p.pt _ x) = (U.mapOver U (.versch A p h e)).here x := by
  unfold vtil
  split
  · rename_i hex
    exact hex.choose_spec x
  · rename_i bad
    exfalso
    apply bad
    let f := (U.mapOver U (.versch A p h e)).here
    have hf : (U.p.pt (Sp.pt t)).ker ≤ f.ker := by
      intro y hy
      obtain ⟨v,rfl⟩ := (U.exact _ y).mp hy
      change f (U.i _ v) = 0
      unfold f
      rw [mapOver_versch,HomOver.versch_here, versch_i]
    exact ⟨(U.p.pt _).liftOfSurjective (U.surj _) ⟨f,hf⟩, fun _ => by simp [f]⟩

lemma p_vtil (y : A.atPt t) :
    U.p.pt _ (U.vtil p h e y) = (HomOver.versch A p h e).here y := by
  obtain ⟨x,rfl⟩ := U.surj _ y
  rw [vtil_p,p_mapOver_here]

lemma vtil_fr (x : U.E.atPt s) :
    U.vtil p h e (A.mapPt (fro p h) e (U.p.pt _ x)) = p • x := by
  have := U.smooth
  rw [← Hom.pt_mapPt,vtil_p,mapOver_versch, HomOver.versch_here,
      mapPt_eq, versch_fr, pow_one]

lemma vtil_natural {s' t' : k →+* S} (h' : (p : S) = 0)
    (e' : (fro p h').comp s' = t')
    (φ : R →+* S) (hs : φ.comp s = s') (ht : φ.comp t = t') (x : A.atPt t) :
    U.vtil p h' e' (A.mapPt φ ht x) =
      U.E.mapPt φ hs (U.vtil p h e x) := by
  obtain ⟨x,rfl⟩ := U.surj _ x
  rw [← Hom.pt_mapPt, vtil_p, vtil_p, HomOver.mapPt_here _ φ ht,
      ← mapOver_bc, HomOver.versch_bc]

lemma pc_vtil (y : A.atPt t) :
    U.pc p h s (U.vtil p h e y) = 0 := by
  obtain ⟨x,rfl⟩ := U.surj _ y
  have fv : (HomOver.fr A p h e).comp (HomOver.versch A p h e) =
      p • HomOver.id A t := by
    have := U.abVar.smooth
    apply HomOver.ext
    intro T _ i a
    rw [HomOver.comp_pt, HomOver.fr_pt, HomOver.versch_pt, AddMonoidHom.comp_apply,
        mapPt_eq, fr_versch,pow_one]
    rfl
  have := U.smooth
  apply U.inj (Sp.pt t)
  rw [i_pc U p h e, vtil_p]
  conv_lhs => rhs; rw [← AddMonoidHom.comp_apply, ← HomOver.comp_here]
  rw [← mapOver_comp, fv, map_nsmul, mapOver_id,
      mapOver_versch, HomOver.versch_here, mapPt_eq, fr_versch, pow_one]
  simp

end OAI.NumberTheory.Transcendence.AGp.UVE
