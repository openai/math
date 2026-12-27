module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.PushQP
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Pin.FiniteOpen
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Frame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Hom.Curves
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TotalTopology
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Zero

/-!
# Sheet test via frame cover of a smaller open
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SheetsImpl
open Sing CategoryTheory AlgebraicGeometry
open scoped Common.Analytic

variable {k : Type} [Field k] {r : k →+* ℂ}
variable {X Y E L : QP k} {f : X ⟶ E} {e : E.space.pt r}
variable {p : Y ⟶ L} {j : L ⟶ E} {i : Y ⟶ X}

private abbrev pull (r : k →+* ℂ) (f : X ⟶ Y) :=
  bPull (f.hom.continuous_app r) ℚ

private lemma pull_comp (a : X ⟶ Y) (b : Y ⟶ L) (x) :
    pull r (a ≫ b) x = pull r a (pull r b x) :=
  (bPull_bPull (a.hom.continuous_app r) (b.hom.continuous_app r) x).symm

private lemma sc (a : X ⟶ Y) (b : Y ⟶ L) :
    (a ≫ b).hom.scheme.left = a.hom.scheme.left ≫ b.hom.scheme.left :=
  congrArg Over.Hom.left (Common.Sch.scheme_comp a.hom b.hom)

private lemma detects_cover
    [ConnectedSpace (L.space.pt r)] (d : L.Dim 1)
    (cp : p.hom.IsEtCover) (surj : Function.Surjective (p.hom.app r)) :
    Function.Injective (pull r p) := by
  have := cp.etale
  let z : L.space.pt r := Classical.ofNonempty
  let F := p.hom.app r ⁻¹' {z}
  have fin : F.Finite := (cp.top r).finite z
  have pos : F.ncard ≠ 0 := (Set.ncard_pos fin |>.mpr (surj z)).ne'
  have deg : (Y.scene r).DegreeWitness (L.scene r) (p.hom.app r) F.ncard := by
    intro x
    refine ⟨z,?_,fin,rfl,fun y _ => ?_⟩
    · exact isPreconnected_univ.subset_connectedComponent
        (Set.mem_univ x) (Set.mem_univ z)
    · rw [p.hom.D_app]
      exact p.hom.bijective_tangent y
  exact deg.bPull_injective (cp.top r).proper (p.hom.hol_app r)
    d.cdim (d.of_etale p).cdim (by exact_mod_cast pos)

/-- Given a frame over a smaller curve, the sheets still test
all of H¹, by injectivity of the two pullbacks. -/
public lemma tests
    {U V : QP k} {s : V ⟶ L} {t : U ⟶ Y} {g : U ⟶ V}
    [ConnectedSpace (V.space.pt r)] [IsOpenImmersion s.hom.scheme.left]
    [IsDominant s.hom.scheme.left]
    (d : L.Dim 1) (sq : QP.PB t g p s)
    (light : ∀ b, b ∈ Set.range (s.hom.app r) ↔ P6.Spray.Pin.Light p b)
    (D : QP.Framer g r) (surj : Function.Surjective (D.q.hom.app r)) :
    QP.TestSheets r p (D.q ≫ s) (fun n => D.v n ≫ t) where
  comm n := by rw [Category.assoc, QP.PB.comm sq, ← Category.assoc, D.fac]
  inj w _ _ eq := D.inj w (sq.ext eq ((D.app ..).trans (D.app ..).symm))
  surj w x eq := by
    obtain ⟨y,rfl,e⟩ := sq.lift x (D.q.hom.app r w) eq
    obtain ⟨n,rfl⟩ := D.hit w y e
    exact ⟨n,rfl⟩
  etale := by
    rw [sc]
    have := D.cov.etale
    infer_instance
  tangent w x eq := (light _).mp ⟨_,rfl⟩ x eq
  detects {a} ha e := by
    have z : pull r s a = 0 := by
      apply detects_cover (d.of_etale s) D.cov surj
      rw [map_zero, ← pull_comp]
      exact e
    have t := s.injective_H_one_of_dense_open r d ℚ
      (a₁ := ⟨a,ha⟩) (a₂ := 0) (by rw [map_zero]; exact Subtype.ext z)
    exact congrArg Subtype.val t

public theorem exists_testSheets
    (h : (X.scene r).Feeds (E.scene r) 0 e (f.pt r))
    (sq : QP.PB i p f j) (oj : IsOpenImmersion j.hom.scheme.left)
    (miss : e ∉ Set.range (j.pt r))
    (hp : IsFinite p.hom.scheme.left)
    (conn : PreconnectedSpace (E.space.pt r)) :
    ∃ (W : QP k) (o : W ⟶ L) (I : Type) (_ : Fintype I) (y : I → (W ⟶ Y)),
      QP.TestSheets r p o y ∧
      ∀ (a : Betti (X.space.pt r) ℚ), (Betti (X.space.pt r) ℚ).Deg 1 a →
        bPull (o.hom.continuous_app r) ℚ
          (bPull (j.hom.continuous_app r) ℚ (h.pour ℚ a)) =
        ∑ n : I, bPull ((y n).hom.continuous_app r) ℚ
          (bPull (i.hom.continuous_app r) ℚ a) := by
  cases isEmpty_or_nonempty (L.space.pt r)
  · refine ⟨L,𝟙 _,Empty,inferInstance,Empty.elim,
      ⟨fun i => i.elim,fun w => isEmptyElim w,fun w => isEmptyElim w,?_,
        fun w => isEmptyElim w,fun _ _ => Subsingleton.elim ..⟩,
      fun _ _ => Subsingleton.elim ..⟩
    change Etale (𝟙 L.space : L.space ⟶ L.space).scheme.left
    rw [Common.Sch.scheme_id, Over.id_left]
    infer_instance
  have := j.preconnected_pt_of_open r
  have : IsOpenImmersion i.hom.scheme.left :=
    MorphismProperty.of_isPullback sq.scheme.flip oj
  have dy := ((X.dim_iff_cdim r 1).mpr h.source).of_etale i
  have dl := ((E.dim_iff_cdim r 1).mpr h.target).of_etale j
  obtain ⟨V,U,s,t,g,sq',os,dom,con,et,fin,light⟩ :=
    P6.Spray.Pin.exists_finite_open (v := r) p hp dy dl ⟨inferInstance⟩
  have cov : g.IsEtCover := by constructor <;> assumption
  obtain ⟨D,surj⟩ := cov.exists_framer r
  refine ⟨D.W,_,Fin D.n,inferInstance,_,tests dl sq' light D surj,fun a ha => ?_⟩
  have pb : QP.PB (t ≫ i) g f (s ≫ j) :=
    Common.Sch.PtPullback.of (sq'.pb.paste_horiz sq.pb)
  let x := pull r (t ≫ i) a
  have tr : pull r (s ≫ j) (h.pour ℚ a) = (cov.top r).bTransfer ℚ x :=
    h.bPull_pour_et pb (by rw [sc]; infer_instance) (by
      rintro ⟨v,e⟩
      exact miss ⟨s.pt r v,e⟩) cov ha
  change pull r (D.q ≫ s) (pull r j (h.pour ℚ a)) =
    ∑ n, pull r (D.v n ≫ t) (pull r i a)
  rw [pull_comp, ← pull_comp s j, tr]
  have eq : pull r D.q ((cov.top r).bTransfer ℚ x) = ∑ n, pull r (D.v n) x := by
    refine (cov.top r).bPull_bTransfer_split _ (fun n => (D.v n).hom.continuous_app r)
      (fun w => ?_) x
    refine ⟨fun _ _ => D.app ..,(D.inj w).injOn,fun y hy => ?_⟩
    obtain ⟨n,rfl⟩ := D.hit w y hy
    exact ⟨n,trivial,rfl⟩
  rw [eq]
  simp only [x, pull_comp]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SheetsImpl
