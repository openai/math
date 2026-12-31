module

public import OAI.NumberTheory.Langlands.AG.Op.Bind
public import OAI.NumberTheory.Langlands.AG.Op.Calibration

/-! # Calibrated kernels -/

@[expose] public section

noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.Op
open Space

variable {k : Type} [CommRing k] [BM (Space k)] [Biv (Space k)]
  {B L N : Space k} {j : N ⟶ B ×ₛ L}

/-- A calibrated kernel: it induces isomorphisms on operations
when adjoining an `L`-coordinate and applying this kernel.
Given `Y → X` and `Y → B`, this yields an identification

`Op(Y → X) ≃ Op(Y ×_B N → X × L)`.

We include a strong orientation hypothesis. -/
structure Calibrated (θ : Op j) (d : ℤ) : Prop extends θ.Strong d where
  iso {X X' Y P W : Space k} {f : Y ⟶ X} (hf : BRep f)
    {a : X' ⟶ X} {t : X' ⟶ L} (h : IsPullback a t (toPt _) (toPt _))
    {b : P ⟶ Y} {p : P ⟶ X'} (s : IsPullback b p f a) (i : Y ⟶ B)
    {c : W ⟶ N} {q : W ⟶ P}
    (r : IsPullback c q j (prod.lift (b ≫ i) (p ≫ t)))
    {f' : W ⟶ X'} (e : q ≫ p = f') :
    GradedIso (calibrate s (θ.base r) e) d

variable {θ : Op j} {d : ℤ}

lemma Calibrated.baseIso (H : θ.Calibrated d)
    {B' L' N' : Space k} (i : B' ⟶ B) (k₁ : L' ⟶ L) [IsIso k₁]
    {j' : N' ⟶ B' ×ₛ L'} {c : N' ⟶ N}
    (v : IsPullback c j' j (prod.map i k₁)) :
    (θ.base v).Calibrated d := by
  refine ⟨H.toStrong.base v, ?_⟩
  intro X X' Y P W f hf a t h b p s i' c' q r f' e
  have ht : IsPullback a (t ≫ k₁) (toPt _) (toPt _) := by
    have g : IsPullback (toPt _) k₁ (𝟙 _) (toPt _) :=
      .of_vert_isIso ⟨Subsingleton.elim ..⟩
    simpa using h.paste_vert g
  have w : IsPullback (c' ≫ c) q j (prod.lift (b ≫ i' ≫ i) (p ≫ t ≫ k₁)) :=
    r.paste_horiz v
  rw [base_base]
  exact H.iso hf ht s (i' ≫ i) w e



lemma Calibrated.base (H : θ.Calibrated d)
    {B' N' : Space k} (i : B' ⟶ B)
    {j' : N' ⟶ B' ×ₛ L} {c : N' ⟶ N}
    (v : IsPullback c j' j (prod.map i (𝟙 L))) :
    (θ.base v).Calibrated d :=
  H.baseIso i _ v

end OAI.NumberTheory.Langlands.AG.Op
