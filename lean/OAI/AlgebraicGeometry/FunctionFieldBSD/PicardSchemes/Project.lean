module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.ProjectSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.RepSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.DualSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.IsogenySpec
import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Degree
import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Bertini
import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Torsion
import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Projective
import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange

/-!
# Picard varieties and projectors

* Any proper geometrically connected commutative group scheme over a
  field admits a radicial isogeny to an AV. Thus finite homs between
  such groups split up to isogeny.
* Hence over infinite fields, Pic⁰ (of a pointed smooth projective
  geometrically connected variety) is an isogeny-factor of Pic⁰ of a
  curve (cut down). In particular the same holds for AVs, each of
  which is the Pic⁰ of its dual.
* For pointed curves, we have the degree splitting of Pic⁰ out of
  Pic. And for the variety, geometrically, a fixed multiple brings
  every torsion class into Pic⁰. Thus on torsion, pullback to the
  curve splits after multiplying.
-/

noncomputable section
open CategoryTheory _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore

open AGp Preadditive

variable {k K : Type} [Field k] [Field K]
  {D A : AGp (Sp k)}
  {X : SchFT k} {x : star k ⟶ X} {P : Lines X (over D.alg)}
  {X' : SchFT K} {i : (Sp k).pt K}

section Splitting

variable [DualTheory] [IsogenyTheory]

private lemma split_av (d : D.AbVar) (a : A.AbVar)
    (f : D ⟶ A) (hf : IsFinite f.alg.hom) :
    ∃ (n : ℕ) (r : A ⟶ D), n ≠ 0 ∧ f ≫ r = n • 𝟙 D := by
  obtain ⟨B, q, j, rfl, b, surj, flat, emb⟩ := IsogenyTheory.image d f
  rw [comp_alg, SFT.comp_hom] at hf
  have iso : Isogeny q := ⟨IsFinite.of_comp _ j.alg.hom, flat, surj⟩
  obtain ⟨m, s, hm, hs⟩ := DualTheory.split b a j emb
  obtain ⟨n, r, hn, hr, -⟩ := IsogenyTheory.quasiInv iso
  refine ⟨m*n, s ≫ r, mul_ne_zero hm hn, ?_⟩
  rw [Category.assoc, ← Category.assoc j, hs, nsmul_comp, Category.id_comp,
    comp_nsmul, hr, mul_smul]

/-- Splitting of finite maps in the isogeny category. No smoothness needed. -/
public theorem split_proper
    [IsProper D.alg.π] [GeometricallyConnected D.alg.π]
    [IsProper A.alg.π] [GeometricallyConnected A.alg.π]
    (f : D ⟶ A) (hf : IsFinite f.alg.hom) :
    ∃ (n : ℕ) (r : A ⟶ D), n ≠ 0 ∧ f ≫ r = n • 𝟙 D := by
  obtain ⟨Q, q, avQ, isoQ, -⟩ := exists_av_quotient D
  obtain ⟨R, p, avR, isoR, -⟩ := exists_av_quotient A
  obtain ⟨m, e, hm, he, he'⟩ := IsogenyTheory.quasiInv isoQ
  have := isoQ.finite
  have := isoR.finite
  have : IsFinite (e.alg.hom ≫ q.alg.hom) := by
    rw [← SFT.comp_hom, ← comp_alg, he']
    exact (DualTheory.mul avQ m hm).finite
  have := IsFinite.of_comp e.alg.hom q.alg.hom
  obtain ⟨n, s, hn, hs⟩ := split_av avQ avR (e ≫ f ≫ p)
    (by simp only [comp_alg, SFT.comp_hom]; infer_instance)
  refine ⟨n*m, m • (p ≫ s ≫ e), mul_ne_zero hn hm, ?_⟩
  rw [comp_nsmul, ← Category.id_comp (f ≫ _), ← nsmul_comp, ← he,
    Category.assoc]
  have u : e ≫ f ≫ p ≫ s ≫ e = n • e := by
    simpa only [Category.assoc, nsmul_comp, Category.id_comp] using
      congrArg (· ≫ e) hs
  rw [u, comp_nsmul, he, mul_smul]

end Splitting

section curve

variable [Picard] [DualTheory] [IsogenyTheory]

/-- Splitting on fields, from the degree splitting. -/
private lemma retract_curve [Infinite k]
    [IsProjective X.π] [Smooth X.π] [GeometricallyConnected X.π]
    [IsProper D.alg.π] [GeometricallyConnected D.alg.π]
    (r : RepresentsZero X x D P) :
    ∃ (C : SchFT k) (y : star k ⟶ C) (u : C ⟶ X) (n : ℕ),
      IsProjective C.π ∧ Smooth C.π ∧ GeometricallyConnected C.π ∧
      Order.krullDim C.X = 1 ∧ y ≫ u = x ∧ n ≠ 0 ∧
      ∀ {K : Type} [Field K]
        (i : (Sp k).pt K) {C' : SchFT K} (c : SFT.Cart i.hom C' C),
        ∃ (f : D.pt i →+ C'.X.Pic) (g : C'.X.Pic →+ D.pt i),
          (∀ σ h a, f (D.map σ h a) = picAct c σ h (f a)) ∧
          (∀ σ h L, g (picAct c σ h L) = D.map σ h (g L)) ∧
          (∀ a, g (f a) = n • a) ∧
          ∀ {X' : SchFT K} (d : SFT.Cart i.hom X' X) (a : D.pt i),
            f a = (c.liftMap d u).hom.picMap (r.onPt d a) := by
  obtain ⟨C, y, u, A, Q, j, proj, smooth, conn, dim, w, proj', conn', t, cp, fin⟩ := r.exists_curve
  have := IsProjective.isProper C.π
  have := IsProjective.isProper A.alg.π
  obtain ⟨n, s, hn, hs⟩ := split_proper j fin
  refine ⟨C, y, u, n, proj, smooth, conn, dim, w, hn, ?_⟩
  intro K _ i C' c
  obtain ⟨p, hp, eqv⟩ := t.retract_degree dim c
  refine ⟨(t.onPt c).comp (j.pt i), (s.pt i).comp p, ?_, ?_, ?_, fun d => cp.onPt r t d c⟩
  · intro σ h a
    rw [AddMonoidHom.comp_apply, j.naturality, t.equiv_onPt]; rfl
  · intro σ h L
    rw [AddMonoidHom.comp_apply, eqv, s.naturality]; rfl
  · intro a
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, hp _,
      ← AddMonoidHom.comp_apply, ← comp_pt, hs, nsmul_pt]
    simp

public instance jacobianRetract : JacobianRetract where
  retract {k} _ _ A h := by
    obtain ⟨B, Q, dual⟩ := DualTheory.exists_dual h
    have := dual.right.geo
    have := dual.right.smooth
    have := dual.right.projective
    have := h.geo
    have := h.projective
    have := IsProjective.isProper A.alg.π
    obtain ⟨C, y, u, n, p, s, t, d, -, hn, sp⟩ := retract_curve dual.swap.rep
    refine ⟨C, y, n, p, s, t, d, hn, ?_⟩
    intro K _ i C' c
    obtain ⟨f, g, hf, hg, split, -⟩ := sp i c
    exact ⟨f, g, hf, hg, split⟩

end curve

private lemma torsion_range
    [IsProjective X.π] [Smooth X.π] [GeometricallyConnected X.π]
    (r : RepresentsZero X x D P)
    [IsAlgClosed K] (c : SFT.Cart i.hom X' X) :
    ∃ m : ℕ, m ≠ 0 ∧ ∀ L : X'.X.Pic, IsOfFinAddOrder L →
      m • L ∈ (r.onPt c).range := by
  have := MorphismProperty.of_isPullback (P := @IsProjective) c.pb inferInstance
  have := MorphismProperty.of_isPullback (P := @Smooth) c.pb inferInstance
  have := MorphismProperty.of_isPullback (P := @GeometricallyConnected) c.pb inferInstance
  simpa only [r.range_onPt, r.mem_range_onField] using torsion_bound X'

public instance picVar [Picard] : PicVar where
  exists_var X _ _ _ x := by
    obtain ⟨D, P, proj, conn, r⟩ := Picard.exists_rep X x
    have := IsProjective.isProper D.alg.π
    obtain ⟨A, q, av, iso, rad⟩ := exists_av_quotient D
    refine ⟨A, av, ?_⟩
    intro K _ _ i X' c
    obtain ⟨m, hm, h⟩ := torsion_range r c
    have := iso.surj
    let e := AddEquiv.ofBijective (q.pt i) (bijective_radicial q i)
    refine ⟨(r.onPt c).comp e.symm.toAddMonoidHom, m,
      (r.inj_onPt c).comp e.symm.injective, ?_, hm, ?_⟩
    · intro σ h a
      obtain ⟨b, rfl⟩ := e.surjective a
      have w : A.map σ h (e b) = e (D.map σ h b) := (q.naturality σ h b).symm
      rw [w]
      simpa using r.equiv_onPt c σ h b
    · intro L hL
      obtain ⟨a, ha⟩ := h L hL
      exact ⟨e a, by simpa using ha⟩

/-- To get an up-to-scalar projector on all torsion, precede the Pic⁰-level
projector by a fixed positive multiplication. -/
public instance picProjector [Picard] [DualTheory] [IsogenyTheory] : PicProjector where
  retract X _ _ _ x := by
    obtain ⟨D, P, proj, conn, r⟩ := Picard.exists_rep X x
    have := IsProjective.isProper D.alg.π
    obtain ⟨C, y, u, n, p, s, t, dim, w, hn, sp⟩ := retract_curve r
    refine ⟨C, y, u, p, s, t, dim, w, ?_⟩
    intro K _ _ i X' C' d c
    obtain ⟨f, g, -, eqv, split, image⟩ := sp i c
    obtain ⟨m, hm, h⟩ := torsion_range r d
    refine ⟨m • (r.onPt d).comp g, n*m, mul_ne_zero hn hm, ?_, ?_⟩
    · intro σ e L
      simp only [AddMonoidHom.smul_apply, AddMonoidHom.comp_apply, eqv,
        map_nsmul, r.equiv_onPt]
    · intro L hL
      obtain ⟨a, ha⟩ := h L hL
      rw [AddMonoidHom.smul_apply, AddMonoidHom.comp_apply, mul_smul, ← map_nsmul,
          ← map_nsmul, ← map_nsmul, ← ha, ← image, split, map_nsmul]

end OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore
