module

public import OAI.NumberTheory.Langlands.AG.PerfectionScheme
public import OAI.NumberTheory.Langlands.AG.MorphismsFpqc

/-! # fpqc sheaf condition after perfection -/

public section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.ChartBuild

open Langlands

open Space

variable {k l : Type} [CommRing k] [CommRing l]

-- Compare the Zariski case in ZariskiBase.
lemma fpqc_bc (σ : k →+* l) (X : Space k) [FpqcSheaf X] : FpqcSheaf (X.baseChange σ) := by
  refine ⟨fun {A} S h f => ?_⟩
  let R {D} (φ : restrictAlg σ A ⟶ D) (x : X D) : Prop :=
    ∃ (B : CommAlgCat.{0} l) (ψ : A ⟶ B) (δ : restrictAlg σ B ⟶ D)
      (hp : S.mem ψ), restrictMap σ ψ ≫ δ = φ ∧ X.map δ (f.app ⟨ψ, hp⟩) = x
  have hm {D D'} (e : D ⟶ D') {φ x} : R φ x → R (φ ≫ e) (X.map e x) := by
    rintro ⟨B, ψ, δ, hp, rfl, rfl⟩
    exact ⟨B, ψ, δ ≫ e, hp, by simp, map_comp ..⟩
  have hu {B} (ψ : A ⟶ B) (x) : R (restrictMap σ ψ) x →
      ∃ hp : S.mem ψ, f.app ⟨ψ, hp⟩ = x := by
    rintro ⟨C, u, δ, hp, e, rfl⟩
    obtain ⟨v, rfl, rfl⟩ := restrictAlg_lift σ u ψ δ e
    exact ⟨S.map v hp, f.naturality v ⟨u, hp⟩⟩
  have hr {B} (ψ : A ⟶ B) (hp : S.mem ψ) : R (restrictMap σ ψ) (f.app ⟨ψ, hp⟩) :=
    ⟨B, ψ, 𝟙 _, hp, Category.comp_id _, map_id ..⟩
  obtain ⟨c, hc⟩ := h.exists_cover
  let d : FlatCover (restrictAlg σ A) :=
    ⟨c.I, fun i => restrictAlg σ (c.B i), fun i => restrictMap σ (c.f i), c.flat, c.cover⟩
  refine (FpqcSheaf.exists_point R hm ?_ ?_).elim ?_
  · intro D φ x y hx hy
    obtain ⟨B, ψ, e, rfl⟩ := restrictAlg_factor σ φ
    have hy' := hm e.inv hy
    have hx' := hm e.inv hx
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at hx' hy'
    obtain ⟨_, hx''⟩ := hu _ _ hx'
    obtain ⟨_, hy''⟩ := hu _ _ hy'
    have := congrArg (X.map e.hom) (hx''.symm.trans hy'')
    simpa only [← map_comp, Iso.inv_hom_id, map_id] using this
  · exact ⟨d, fun i _ φ => ⟨_, hm φ (hr _ (hc i))⟩⟩
  · intro x hx
    refine ⟨x, fun _ ψ hp => hx _ _ (hr ψ hp), fun y hy => ?_⟩
    change X (restrictAlg σ A) at y
    apply FpqcSheaf.eq (X := X)
    refine ⟨d, fun i _ φ => ?_⟩
    beta_reduce
    rw [map_comp, map_comp]
    exact congrArg (X.map φ) ((hy _ (hc i)).trans (hx _ _ (hr _ (hc i))).symm)

variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

lemma fpqc_Perf (X : Space k) [FpqcSheaf X] : FpqcSheaf (X.perfection p) := by
  have (n : ℕ) : FpqcSheaf (X.rootStage p n) := by
    induction n with
    | zero => assumption
    | succ n ih => exact fpqc_bc ..
  refine ⟨fun S h f => ?_⟩
  choose x hx uniq using fun n =>
    FpqcSheaf.existsUnique_glue S h (f ≫ perfection.π p X n)
  refine ⟨⟨x, ?_⟩, fun _ φ hp => RootSeq.ext (funext fun n => hx n φ hp),
    fun y hy => RootSeq.ext (funext fun n => uniq n _ (fun _ φ hp =>
      congrArg (fun z => z.val n) (hy φ hp)))⟩
  intro n
  apply uniq n
  intro _ φ hp
  rw [← Hom.naturality, hx _ φ hp]
  exact (f.app ⟨φ, hp⟩).step n

lemma pbPerf {X Y Z W : Space k} [IsPerfect p Z] {f : X ⟶ Y} (g : Z ⟶ Y.perfection p)
    {a : W ⟶ X} {b : W ⟶ Z} (sq : IsPullback a b f (g ≫ perfection.proj p Y)) :
    IsPullback (a.perfection p) (perfection.proj p W ≫ b) (f.perfection p) g :=
  (sq.perfection p).of_iso (Iso.refl _) (Iso.refl _) (asIso (perfection.proj p Z))
    (Iso.refl _) rfl rfl rfl (perfection.hom_ext p rfl)

lemma fpqc_rel {X Y : Space k} {f : X ⟶ Y} (hf : RelFpqc f)
    [FpqcSheaf (Y.perfection p)] : FpqcSheaf (X.perfection p) := by
  have sq := pb.isPullback f (𝟙 _ ≫ perfection.proj p Y)
  have := (hf.base sq).dom
  have := fpqc_Perf p (pb f (𝟙 _ ≫ perfection.proj p Y))
  have := (pbPerf p (𝟙 _) sq).flip.isIso_snd_of_isIso
  exact FpqcSheaf.of_iso (asIso ((pb.fst f (𝟙 _ ≫ perfection.proj p Y)).perfection p))

end OAI.NumberTheory.Langlands.AG.ChartBuild
