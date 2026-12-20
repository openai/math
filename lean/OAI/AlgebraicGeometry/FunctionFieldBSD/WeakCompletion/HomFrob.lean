module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.HomTan
public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.Fro
public import OAI.AlgebraicGeometry.FunctionFieldBSD.RelativeFrobenius.Group

/-!
# Relative Frobenius and Verschiebung on fibres
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory DualNumber

namespace OAI.NumberTheory.Transcendence.AGp.HomOver

variable {k l R S : Type} [CommRing k] [CommRing l] [CommRing R] [CommRing S]
    {s t : k →+* R} {s' t' : k →+* S} {u v : l →+* R}
    {A : AGp (Sp k)} {B : AGp (Sp l)} {p : ℕ} [Fact p.Prime] {h : (p : R) = 0}

def fr (A : AGp (Sp k)) (p : ℕ) [Fact p.Prime] (h : (p : R) = 0)
    (e : (fro p h).comp s = t) : HomOver A s A t where
  pt i := A.mapPt _ (fro_over p i e)
  naturality i φ x := by
    rw [mapPt_mapPt,mapPt_mapPt]
    apply DFunLike.congr_fun
    exact mapPt_congr _ (fro_comp p (fro_char i h) φ)

@[simp] lemma fr_pt (e : (fro p h).comp s = t) (i : R →+* S) :
    (fr A p h e).pt i = A.mapPt _ (fro_over p i e) := rfl

lemma fro_bc (e : (fro p h).comp s = t)
    (i : R →+* S) (hs : i.comp s = s') (ht : i.comp t = t') :
    (fro p (fro_char i h)).comp s' = t' := by subst s' t'; exact fro_over p i e

lemma fr_pt' (e : (fro p h).comp s = t)
    (i : R →+* S) (hs : i.comp s = s') (ht : i.comp t = t') :
    (fr A p h e).pt' i hs ht = A.mapPt _ (fro_bc e i hs ht) := by
  subst s' t'; rfl

lemma fr_bc (e : (fro p h).comp s = t)
    (i : R →+* S) (hs : i.comp s = s') (ht : i.comp t = t') :
    (fr A p h e).bc i hs ht = fr A p (fro_char i h) (fro_bc e i hs ht) := by
  subst s' t'; rfl

lemma fr_natural (e : (fro p h).comp s = t) (e' : (fro p h).comp u = v)
    (f : HomOver A s B u) :
    (fr B p h e').comp f = (f.bc _ e e').comp (fr A p h e) := by
  apply HomOver.ext; intro S _ i x
  simp only [comp_pt,fr_pt,bc_pt,AddMonoidHom.coe_comp,Function.comp_apply]
  exact (f.pt'_natural i rfl rfl _ _ _ _ (fro_comp p h i) x).symm

lemma fro_dual (h : (p : R) = 0) :
    fro p (fro_char (algebraMap R R[ε]) h) = (thickOver (fro p h)).comp (red R) := by
  apply DualNumber.ringHom_ext
  · exact fro_comp p h _
  · rw [fro_apply,RingHom.comp_apply,show red R ε = 0 from rfl,map_zero]
    exact pow_eq_zero_of_le (Fact.out (p := p.Prime)).two_le (by simp [sq])

@[simp] lemma fr_tan (e : (fro p h).comp s = t) :
    (fr A p h e).tanPt = 0 := by
  apply LinearMap.ext; intro x
  apply Tan.ext_over
  rw [over_tan,fr_pt,LinearMap.zero_apply,Tan.over_zero]
  have w : (thickOver (fro p h)).comp s = thickOver t := by
    unfold thickOver; rw [RingHom.comp_assoc,e]
  have r := A.mapPt_mapPt _ (red_thickOver s) _ w x.over
  rw [Tan.red_over,map_zero] at r
  exact ((DFunLike.congr_fun (mapPt_congr _ (fro_dual h)) _)).trans r.symm

lemma comp_nsmul_id (f : HomOver A s B u) (n : ℕ) :
    f.comp (n • id A s) = n • f := by
  apply HomOver.ext; intros; simp

lemma nsmul_id_comp (f : HomOver A s B u) (n : ℕ) :
    (n • id B u).comp f = n • f := by
  apply HomOver.ext; intros; simp

lemma nsmul_bc (f : HomOver A s B u) (n : ℕ) (i : R →+* S) {u' : l →+* S}
    (hs : i.comp s = s') (hu : i.comp u = u') :
    (n • f).bc i hs hu = n • f.bc i hs hu := by
  subst s' u'; rfl

lemma fro_sp (e : (fro p h).comp s = t) :
    (Sp.pt s).map (Scheme.powMapChar R p h 1) = Sp.pt t :=
  (Sp.pt_map ..).trans (congrArg Sp.pt e)

/-- Verschiebung, intended for smooth groups only. -/
def versch (A : AGp (Sp k)) (p : ℕ) [Fact p.Prime] (h : (p : R) = 0)
    (e : (fro p h).comp s = t) : HomOver A t A s where
  pt i := A.versch p _ 1 (fro_sp (fro_over p i e))
  naturality _ _ _ := A.versch_natural ..

lemma versch_pt (e : (fro p h).comp s = t) (i : R →+* S) :
    (versch A p h e).pt i = A.versch p _ 1 (fro_sp (fro_over p i e)) := rfl

lemma versch_pt' (e : (fro p h).comp s = t)
    (i : R →+* S) (hs : i.comp s = s') (ht : i.comp t = t') :
    (versch A p h e).pt' i ht hs = A.versch p _ 1 (fro_sp (fro_bc e i hs ht)) := by
  subst s' t'; rfl

lemma versch_bc (e : (fro p h).comp s = t)
    (i : R →+* S) (hs : i.comp s = s') (ht : i.comp t = t') :
    (versch A p h e).bc i ht hs =
      versch A p (fro_char i h) (fro_bc e i hs ht) := by
  subst s' t'; rfl

end OAI.NumberTheory.Transcendence.AGp.HomOver
