module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canopy
import OAI.NumberTheory.BirchSwinnertonDyer.Assemble
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Frame

/-!
# Cofinality of base change of finite étale covers

Given a finite étale f:X→X' and a canopy P over X, frame the composite cover
to obtain a canopy Q over X'. Then Q base changed to X has an equivariant lift to P;
we choose an index (chosen using only the set of possible indices)
lying over a given X-point.
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray

open Plate

open Common CategoryTheory Filter
open scoped Analytic _root_.Topology

namespace Canopy

variable {k : Type} [Field k] {B : Vista k} {X X' : QP k}
variable (P : Canopy B X) {f : X ⟶ X'}

private lemma choose_congr {I : Type} {s t : I → Prop} (hs : ∃ i, s i) (ht : ∃ i, t i)
    (h : ∀ i, s i ↔ t i) : hs.choose = ht.choose := by
  obtain rfl : s = t := funext fun i => propext (h i)
  rfl

private lemma eq_near (hf : f.IsEtCover)
    {Z : Type} [TopologicalSpace Z] {x y : Z → B.pt X}
    (hx : Continuous x) (hy : Continuous y)
    (e : ∀ z, B.map f (x z) = B.map f (y z)) (z : Z) :
    ∀ᶠ z' in 𝓝 z, x z' = y z' ↔ x z = y z := by
  have hc := (hf.top B.emb).isCoveringMap
  have ee : B.map f ∘ x = B.map f ∘ y := funext e
  by_cases h : x z = y z
  · filter_upwards [(hc.isLocalHomeomorph.isLocallyInjective.isOpen_eqLocus hx hy ee).mem_nhds h]
      using fun _ h' => iff_of_true h' h
  · filter_upwards [((hc.isSeparatedMap.isClosed_eqLocus hx hy ee).isOpen_compl).mem_nhds h]
      using fun _ h' => iff_of_false h' h

variable {Z : Type} [TopologicalSpace Z]

/-- Given a frame on Z and a choice of X-point on Z, lift this X-point to P. -/
private lemma localLift (hf : f.IsEtCover) (D : QP.Framer (P.p ≫ f) B.emb)
    {x : Z → B.pt X} (hx : Continuous x) {w : Z → B.pt D.W} (hw : Continuous w)
    (e : ∀ z, B.map f (x z) = B.map D.q (w z)) :
    ∃ y : Z → B.pt P.Y, Continuous y ∧ (∀ z, P.map (y z) = x z) ∧
      ∀ (t : B.Turn) z z', t.on X (x z) = x z' → t.on D.W (w z) = w z' →
        t.on _ (y z) = y z' := by
  have good (z) : ∃ i, P.map (B.map (D.v i) (w z)) = x z := by
    obtain ⟨y,hy⟩ := P.surj (x z)
    obtain ⟨i,hi⟩ := D.hit (w z) y ((congrArg (B.map f) hy).trans (e z))
    exact ⟨i,(congrArg _ hi).trans hy⟩
  refine ⟨fun z => B.map (D.v (good z).choose) (w z),?_,fun z => (good z).choose_spec,?_⟩
  · refine continuous_iff_continuousAt.mpr fun z => ?_
    have hc (i) := ((D.v i).hom.continuous_app B.emb).comp hw
    have near (i) := eq_near hf (P.continuous.comp (hc i)) hx
      (fun z => (D.app _ i).trans (e z).symm) z
    refine (hc (good z).choose).continuousAt.congr_of_eventuallyEq ?_
    filter_upwards [eventually_all.mpr near] with z' hz'
    rw [choose_congr (good z') (good z) hz']
    rfl
  · intro t z z' ex ew
    have en : (good z).choose = (good z').choose := by
      apply choose_congr
      intro i
      rw [← (t.bijective_on X).1.eq_iff]
      change (t.on _ (P.p.hom.app _ ((D.v i).hom.app _ _)) = _ ↔ _)
      rw [t.on_map,t.on_map,ew,ex]
    dsimp only
    rw [en]
    exact (t.on_map _ _).trans (congrArg _ ew)

private lemma globalLift (hf : f.IsEtCover) {I : Type} (D : I → QP.Framer (P.p ≫ f) B.emb)
    {Y : QP k} (p : Y ⟶ X') (v : ∀ i, (D i).W ⟶ Y)
    (fac : ∀ i, v i ≫ p = (D i).q)
    (homeo : IsHomeomorph (fun w : Σ i, B.pt (D i).W => B.map (v w.1) w.2))
    {x : Z → B.pt X} (hx : Continuous x) {u : Z → B.pt Y} (hu : Continuous u)
    (e : ∀ z, B.map f (x z) = B.map p (u z)) :
    ∃ y : Z → B.pt P.Y, Continuous y ∧ (∀ z, P.map (y z) = x z) ∧
      ∀ (t : B.Turn) z z', t.on X (x z) = x z' → t.on Y (u z) = u z' →
        t.on _ (y z) = y z' := by
  let U i := u ⁻¹' Set.range (B.map (v i))
  have emb (i) : Topology.IsOpenEmbedding (B.map (v i)) :=
    homeo.isOpenEmbedding.comp (.sigmaMk (i := i))
  choose w hw using show ∀ i (z : U i), ∃ w, B.map (v i) w = u z from fun i z => z.2
  have cw (i) : Continuous (w i) :=
    (emb i).isInducing.continuous_iff.mpr ((hu.comp continuous_subtype_val).congr
      fun z => (hw i z).symm)
  have ew (i) (z : U i) : B.map f (x z) = B.map (D i).q (w i z) := by
    rw [e,← hw i z,← fac]
    rfl
  choose y cy py ty using fun i =>
    P.localLift hf (D i) (hx.comp continuous_subtype_val) (cw i) (ew i)
  have cov (z) : ∃ i, z ∈ U i := by
    obtain ⟨⟨i,w⟩,h⟩ := homeo.bijective.2 (u z)
    exact ⟨i,w,h⟩
  choose idx hz using cov
  let g z := y (idx z) ⟨z,hz z⟩
  have hg (z i) (h : z ∈ U i) : g z = y i ⟨z,h⟩ := by
    have eq : i = idx z := by
      obtain ⟨w,hw⟩ := h
      obtain ⟨w',hw'⟩ := hz z
      exact congrArg Sigma.fst (@homeo.bijective.1 ⟨i,w⟩ ⟨idx z,w'⟩ (hw.trans hw'.symm))
    subst i; rfl
  refine ⟨g,?_,fun z => py _ ⟨z,hz z⟩,?_⟩
  · have onU (i) : ContinuousOn g (U i) :=
      _root_.continuousOn_iff_continuous_domRestrict.mpr ((cy i).congr fun z => (hg z i z.2).symm)
    exact continuous_iff_continuousAt.mpr fun z =>
      (onU _).continuousAt (((emb _).isOpen_range.preimage hu).mem_nhds (hz z))
  · intro t z z' ex eu
    let i := idx z
    have h : z ∈ U i := hz z
    have hh : B.map (v i) (t.on _ (w i ⟨z,h⟩)) = u z' :=
      (t.on_map _ _).symm.trans ((congrArg _ (hw i _)).trans eu)
    have h' : z' ∈ U i := ⟨_,hh⟩
    rw [hg z i h,hg z' i h']
    exact ty i t ⟨z,h⟩ ⟨z',h'⟩ ex ((emb i).injective (hh.trans (hw i ⟨z',h'⟩).symm))

namespace Impl

lemma cofinal (hf : f.IsEtCover) :
    ∃ Q : Canopy B X', P ≤ Q.base f := by
  obtain ⟨I,_,D,hD⟩ := (P.cov.comp hf).exists_framers B.emb
  obtain ⟨Y,p,hp,v,fac,homeo⟩ := QP.assemble _ fun i => (D i).cov
  have hs : Function.Surjective (B.map p) := by
    intro x
    obtain ⟨i,w,rfl⟩ := hD x
    rw [← fac i]
    exact ⟨_,rfl⟩
  let Q : Canopy B X' := ⟨Y,p,hp,hs⟩
  obtain ⟨y,cy,py,ty⟩ := P.globalLift hf D p v fac (homeo B.emb)
    (Q.base f).continuous (Q.up f).continuous fun z => ((Q.up f).w z).symm
  refine ⟨Q,⟨⟨y,py,cy,fun t z => ?_⟩⟩⟩
  exact ty t z _ (t.on_map _ _) ((Q.up f).turn t z)

end Impl

end Canopy
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray
