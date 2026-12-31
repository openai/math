module

public import OAI.NumberTheory.Langlands.AG.AffSpace.Affine
public import OAI.NumberTheory.Langlands.BlochKato.Sight.Secant
public import OAI.NumberTheory.Langlands.AG.EmbeddingAPI
public import OAI.NumberTheory.Langlands.AG.QC.Sec.Nonvanishing
public import OAI.NumberTheory.Langlands.AG.QC.SecModel
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Absolute
public import OAI.NumberTheory.Langlands.AG.ProjSpace.Chart
import OAI.NumberTheory.Langlands.AG.QC.AmpleLocus
import OAI.NumberTheory.Langlands.AG.Immersion
import OAI.NumberTheory.Langlands.AG.QC.Line.Frame

/-!
# Linear systems on a scheme
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Sight

open _root_.CategoryTheory AG Space QC AlgebraicGeometry.Langlands.EtaleTheory Filter

set_option autoImplicit false

variable {X Y : Space ℤ} {L : Line X} {A B : CommAlgCat.{0} ℤ}
    {x : X A} {ι : Type}

lemma frame (f : X ⟶ Y) (s : ι → L.sheaf.Sec) (g : Generates s)
    (u : L.Frame x) :
    ∃ v : (ProjSpace.O1 _ _).Frame ((ProjSpace.lift f L s g).app x),
      ∀ i, v.coeff ((ProjSpace.coord Y i).eval _) = u.coeff ((s i).eval x) := by
  let M := (ProjSpace.O1 _ _).pull (ProjSpace.lift f L s g)
  let e : M.sheaf ≅ L.sheaf := ProjSpace.liftIso f L s g
  let w : M.Frame x := u.transport e.symm
  refine ⟨⟨w.coeffL⟩,fun i => ?_⟩
  exact congrArg (fun z => u.coeff (z.eval x)) (ProjSpace.liftIso_hom_coord f L s g i)

lemma point_ext {f : X ⟶ Y} (h : VeryAmple f L) {y : X A}
    (e : f.app x = f.app y) (u : L.Frame x) (v : L.Frame y)
    (c : ∀ s : L.sheaf.Sec, u.coeff (s.eval x) = v.coeff (s.eval y)) :
    x = y := by
  obtain ⟨_,s,g⟩ := h
  apply (Space.mono_iff_injective _).mp g.immersion.mono A
  obtain ⟨u',k⟩ := frame f s g.generates u
  obtain ⟨v',j⟩ := frame f s g.generates v
  exact ProjSpace.point_ext_frame e u' v' fun i => (k i).trans ((c _).trans (j i).symm)

lemma ratios_ext {f : X ⟶ Y} (h : VeryAmple f L)
    (hx : IsChart x)
    (a b : A ⟶ B)
    (e : Y.map a (f.app x) = Y.map b (f.app x))
    (u : L.Frame x)
    (c : ∀ s : L.sheaf.Sec, a (u.coeff (s.eval x)) = b (u.coeff (s.eval x))) :
    a = b := by
  apply (Space.mono_iff_injective _).mp hx.mono B
  change X.map a x = X.map b x
  apply point_ext h (by rw [f.naturality,f.naturality,e]) (u.map a rfl) (u.map b rfl)
  intro s
  rw [← s.naturality a (y := X.map a x) rfl, ← s.naturality b (y := X.map b x) rfl,
    u.coeff_map,u.coeff_map,c]

variable {K : Type} [Field K] {f : X ⟶ spec K}
    (S : SecModel f L.sheaf)

abbrev poly (f : X ⟶ spec K) (x : X A) : aff K ⟶ A := f.app x

variable [Algebra (aff K) A]
    (he : (poly f x).hom.toRingHom = algebraMap (aff K) A)
    (u : L.Frame x)

def ratio (he : (poly f x).hom.toRingHom = algebraMap (aff K) A)
    (u : L.Frame x) : S.P →ₗ[aff K] A where
  toFun v := u.coeff ((S.sec v).eval x)
  map_add' v w := by rw [map_add,Sec.eval_add,u.coeff_add]
  map_smul' r v := by
    rw [S.smul,u.coeff_smul]
    simp only [RingHom.id_apply, Algebra.smul_def, ← he]
    rfl

lemma ratio_detect (h : VeryAmple f L) (hx : IsChart x)
    (p : PrimeSpectrum A) :
    Detect (aff K) p (ratio S he u) := by
  apply detects_of_mono
  intro B _ a b e c
  suffices (ofRingMap a : A ⟶ aff B) = ofRingMap b by
    exact congrArg (fun z => z.hom.toRingHom) this
  apply ratios_ext h hx _ _ _ u
  · intro s
    obtain ⟨v,rfl⟩ := S.sec.surjective s
    exact c v
  · rw [← he] at e
    have r := DFunLike.congr_fun e
    exact CommAlgCat.hom_ext (AlgHom.ext r)

lemma avoid (h : VeryAmple f L) (p : X.Pt) :
    ∀ᶠ v in pick (aff K) S.P, p ∈ (S.sec v).nonvanishing := by
  induction p using Pt.inductionField with
  | @point B _ _ x =>
    let := (poly f x).hom.toRingHom.toAlgebra
    obtain ⟨u⟩ := Line.Frame.nonempty L x
    have t (v) : point x ⊥ ∈ (S.sec v).nonvanishing ↔ ratio S rfl u v ≠ 0 :=
      (S.sec v).point_mem_nonvanishing_frame u ⊥
    obtain ⟨s,e⟩ := (L.generated_iff.mp h.generated) (point x ⊥)
    obtain ⟨v,rfl⟩ := S.sec.surjective s
    exact (pick_nonzero _ ⟨v,(t v).mp e⟩).mono (fun w => (t w).mpr)

lemma from_poly (g : aff K ⟶ A)
    (hg : g.hom.toRingHom = algebraMap (aff K) A)
    (z : ι → A) :
    ofPoint ((g,z) : AffSpace (spec K) ι A) =
      Spec.map (ofRingMap (MvPolynomial.aeval z).toRingHom) ≫
        AffSpace.ofSpec (aff K) ι := by
  suffices ((g,z) : AffSpace (spec K) ι A) =
      (AffSpace.ofSpec (aff K) ι).app (ofRingMap (MvPolynomial.aeval z).toRingHom) by
    exact (congrArg ofPoint this).trans (ofPoint_comp _ _).symm
  refine Prod.ext (CommAlgCat.hom_ext (AlgHom.ext fun r => ?_))
    (funext (fun i => (MvPolynomial.aeval_X _ _).symm))
  exact (DFunLike.congr_fun hg r).trans ((MvPolynomial.aeval z).commutes r).symm

def pencil (t : ι → S.P) (g : Generates (fun i => S.sec (t i))) :=
  ProjSpace.lift f L _ g

lemma chart_pencil (i : ι) (t : ι → S.P) (g : Generates (fun i => S.sec (t i)))
    (hi : ratio S he u (t i) = 1) :
    let z (j : {j // j ≠ i}) := ratio S he u (t j.val)
    ofPoint x ≫ pencil S t g =
      (Spec.map (ofRingMap (MvPolynomial.aeval z).toRingHom) ≫
        AffSpace.ofSpec (aff K) _) ≫ ProjSpace.chart _ i := by
  intro z
  erw [← from_poly (poly f x) he z,ofPoint_comp,ofPoint_comp]
  congr 1
  obtain ⟨v,k⟩ := frame f _ g u
  have r := ProjSpace.chart_app_of_frame v ((k i).trans hi)
  exact r.symm.trans (congrArg _ (Prod.ext rfl (funext (fun j => k j.val))))

end OAI.NumberTheory.Langlands.BlochKato.Sight
