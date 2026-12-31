module

public import OAI.NumberTheory.Langlands.AG.Todd.Rank
public import OAI.NumberTheory.Langlands.AG.ChowHomotopy
public import OAI.NumberTheory.Langlands.AG.QPFlat
public import OAI.NumberTheory.Langlands.AG.Grass
public import OAI.NumberTheory.Langlands.AG.QC.Line.Basic
import OAI.NumberTheory.Langlands.AG.Grass.Kernel
import OAI.NumberTheory.Langlands.AG.QC.Spec

/-! Affine tests splitting cotangent. -/

public section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.Todd

open Space

variable {k : Type} [Field k] {X Y Z : Space k} {n : ℕ} {B : CommAlgCat.{0} k}

private abbrev val (l : QC.Line (Spec B)) : ModuleCat.{0} B := l.sheaf.obj (𝟙 B)

private lemma at_point (Q : QC X) (a : X B) (h : Q.HasRank 1) :
    ∃ l : QC.Line (Spec B), Q.obj a = val l :=
  ⟨⟨_, h.pull (ofPoint a)⟩, congrArg Q.obj (ofPoint_id a).symm⟩

private lemma cons (l : QC.Line (Spec B)) (L : Fin n → QC.Line (Spec B)) :
    ∃ L' : Fin (n+1) → QC.Line (Spec B),
      Nonempty (((∀ i, val (L i)) × val l) ≃ₗ[B] (∀ i, val (L' i))) := by
  let m : Option (Fin n) → QC.Line (Spec B) := fun i ↦ i.elim l L
  refine ⟨fun i ↦ m (finSuccEquiv n i), ⟨?_⟩⟩
  exact ((LinearEquiv.piCongrLeft B (fun i ↦ (val (m i) : Type)) (finSuccEquiv n))
    ≪≫ₗ .piOptionEquivProd _ ≪≫ₗ .prodComm _ _ _).symm

private lemma grass {E : QC X} (a : Grass E 1 B) :
    Nonempty (E.obj ((Grass.π E 1).app a) ≃ₗ[B] (Grass.K E 1).obj a × (Grass.Q E 1).obj a) := by
  obtain ⟨p, hp⟩ := a.pt.split
  exact ⟨((LinearMap.exact_subtype_mkQ a.pt.kernel).splitInjectiveEquiv
    a.pt.kernel.mkQ_surjective ⟨p, hp⟩).val⟩

variable [ChowBM k] [Biv (Space k)] [Orientation k] [FlatBasic k]

private def Test (f : X ⟶ Y) : Prop :=
  (∃ d, BSmooth f d) ∧ Function.Injective (A.pull f)

private lemma Test.comp {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : Test f) (hg : Test g) : Test (f ≫ g) := by
  refine ⟨⟨_, hf.1.choose_spec.comp hg.1.choose_spec⟩, fun _ _ h ↦ hg.2 (hf.2 ?_)⟩
  rwa [A.pull_comp, A.pull_comp] at h

variable [AffineHomotopyAPI k]

private lemma test (X : Space k) [QP X] : ∃ (B : CommAlgCat.{0} k) (a : X B), Test (ofPoint a) := by
  obtain ⟨Y, f, d, _, ⟨B, ⟨i⟩⟩, hf, he⟩ := AffineHomotopyAPI.affine_cover X
  refine ⟨B, (i.hom ≫ f).app (𝟙 B), ?_⟩
  rw [ofPoint_app_id]
  exact ⟨⟨_, (BSmooth.iso _).comp hf⟩,
    (((BHomotopy.iso _).comp he.bhomotopy).bijective (.id _) (.id_vert _)).injective⟩

variable [ProjChowAPI k] [QPFlatAPI k]

/-- Split the bundle on an affine test with injective pull on cohomology.
Successive projectivizations followed (rank zero case) by an affine cover. -/
private lemma split [QP X] (E : QC X) (he : E.HasRank n) :
    ∃ (B : CommAlgCat.{0} k) (a : X B) (L : Fin n → QC.Line (Spec B)),
      Test (ofPoint a) ∧ Nonempty (E.obj a ≃ₗ[B] (∀ i, val (L i))) := by
  induction n generalizing X with
  | zero =>
    obtain ⟨B, a, ha⟩ := test X
    have := (he a).subsingleton
    exact ⟨B, a, Fin.elim0, ha, ⟨.ofSubsingleton ..⟩⟩
  | succ n ih =>
    have := (grass_smooth he 1).qp
    obtain ⟨B, a, L, ha, ⟨e⟩⟩ := ih (Grass.K E 1) (Grass.hasRank_K 1 he)
    obtain ⟨l, hl⟩ := at_point _ a (Grass.hasRank_Q _ _)
    obtain ⟨L', ⟨e'⟩⟩ := cons l L
    rw [← hl] at e'
    refine ⟨B, (Grass.π E 1).app a, L', ?_,
      ⟨(grass a).some ≪≫ₗ e.prodCongr (.refl ..) ≪≫ₗ e'⟩⟩
    rw [← ofPoint_comp]
    exact ha.comp ⟨⟨_, grass_smooth he 1⟩, (projLaw he).pull_injective⟩

variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
  [TargetLocal (k := k) FiniteMap]

include p in
lemma splitting (h : BSmooth (toPt X) n) :
    ∃ (B : CommAlgCat.{0} k) (x : X B) (L : Fin n → QC.Line (Spec B)),
      (∃ d, BSmooth (toPt (Spec B)) d) ∧ Function.Injective (A.pull (ofPoint x)) ∧
      IsCotangent x (∀ i, (L i).sheaf.obj (𝟙 B)) := by
  obtain ⟨_, sm, dim⟩ := (QPFlatAPI.smooth_pt _ _).mp h
  obtain ⟨B, a, ha⟩ := test X
  have := ha.1.choose_spec.qp
  obtain ⟨D, -, -, cot⟩ := fiber p (affine p sm) a
  let M := ModuleCat.of B D.Omega
  obtain ⟨C, i, L, hi, ⟨e⟩⟩ := split (QC.tilde M) (fun _ j ↦
    (cot.rank p sm dim).baseChange (QC.toTilde_isBC M j))
  have hx : Test (ofPoint (X.map i a)) := by
    erw [ofPoint_map]
    exact hi.comp ha
  refine ⟨C, X.map i a, L, ?_, hx.2, (cot.bc i (QC.toTilde_isBC M i)).equiv e⟩
  have := hx.1.choose_spec.comp h
  rw [show ofPoint (X.map i a) ≫ toPt X = toPt _ by exact Subsingleton.elim ..] at this
  exact ⟨_, this⟩

end OAI.NumberTheory.Langlands.AG.Todd
