module

public import OAI.NumberTheory.Langlands.ED.Framed.FramedBasic
public import OAI.NumberTheory.Langlands.ED.TE.TowerMaps
public import OAI.NumberTheory.Langlands.ED.Framed.Pull
public import OAI.NumberTheory.Langlands.AG.QC.Line.Frame.FrameMul

/-! # Geometric framed products -/

@[expose] public section

noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.QC.Line.Frame

variable {k : Type} [CommRing k] {X : Space k} {A : CommAlgCat.{0} k}
  {L M L' M' : Line X} {x : X A}

lemma entry_tensor (b : L.Frame x) (c : M.Frame x)
    (d : L'.Frame x) (e : M'.Frame x)
    (f : L.sheaf ⟶ M.sheaf) (g : L'.sheaf ⟶ M'.sheaf) :
    entry (b.mul d) (c.mul e) (QC.tensorHom f g) =
      entry b c f * entry d e g := rfl

end OAI.NumberTheory.Langlands.AG.QC.Line.Frame

namespace OAI.NumberTheory.Langlands.ED.Framed

open FundamentalCurve

open AG Division LineData QC.Line.Frame

variable [Curve] [OriginData] [LineData] [Division] [Realize] [FramedLaw]
variable {k : Type} [Field k] [Algebra K0 k] {R : Type} [CommRing R] [Algebra k R]
variable {d e : Type} [Fintype d] [Fintype e]

section

variable [Laws]

lemma point_pull (p : Framed k d R) (T : Matrix e d GaussRat) :
    (p.pull T).point = (TE.change T).app p.point :=
  point_of_pull _ _ _ (fun _ => rfl)

variable {z : Framed k (d ⊕ e) R} {x : Framed k d R} {y : Framed k e R}

lemma Splits.point_fst (h : z.Splits x y) :
    (TE.restrict Sum.inl).app z.point = x.point := by
  classical
  rw [← h.pull_fst, point_pull, TE.change_fromCols_left]

lemma Splits.point_snd (h : z.Splits x y) :
    (TE.restrict Sum.inr).app z.point = y.point := by
  classical
  rw [← h.pull_snd, point_pull, TE.change_fromCols_right]

lemma Splits.eval (h : z.Splits x y) (u : d → GaussRat) (v : e → GaussRat) :
    (TE.eval (Sum.elim u v)).app z.point =
      (TE.eval u).app x.point + (TE.eval v).app y.point := by
  rw [← h.point_fst, ← h.point_snd]
  simp [Fintype.sum_sum_type]

end

omit [Curve] [OriginData] [LineData] [Division] [Realize] [FramedLaw] in
private lemma extend {α β : Type} (f : α → β) (hinj : Function.Injective f)
    {P : β → Type} (hne : ∀ t, Nonempty (P t)) (d : ∀ t, P (f t)) :
    ∃ d' : ∀ t, P t, ∀ t, d' (f t) = d t := by
  suffices ∀ t, ∃ x : P t, ∀ s (h : t = f s), h ▸ x = d s by
    choose d' h using this
    exact ⟨d', fun t => h _ t rfl⟩
  intro t
  by_cases ht : t ∈ Set.range f
  · obtain ⟨s, rfl⟩ := ht
    exact ⟨d s, fun _ h => by cases hinj h; rfl⟩
  · exact ⟨(hne t).some, fun _ h => (ht ⟨_, h.symm⟩).elim⟩

lemma exists_product_of_nonempty (x : Framed k d R) (y : Framed k e R)
    (z : TE (d ⊕ e) (overK0 k R))
    (h₁ : (TE.restrict Sum.inl).app z = x.point)
    (h₂ : (TE.restrict Sum.inr).app z = y.point)
    (hne : ∀ W, Nonempty ((L W).Frame z)) :
    ∃ p : Framed k (d ⊕ e) R, p.Splits x y := by
  obtain ⟨a, ha⟩ := h₁ ▸ x.point_matches
  obtain ⟨b, hb⟩ := h₂ ▸ y.point_matches
  let g (i : Width d × Width e) := i.1.sum i.2
  have hg : Function.Injective g := by
    intro _ _ h
    apply Prod.ext
    · exact Width.ext fun i j => congrArg (fun W => W.val (.inl i) (.inl j)) h
    · exact Width.ext fun i j => congrArg (fun W => W.val (.inr i) (.inr j)) h
  obtain ⟨c, hc⟩ := extend g hg hne fun i =>
    (((a i.1).pull _).mul ((b i.2).pull _)).transport (boxIso ..)
  obtain ⟨p, hp⟩ := FramedLaw.exists_framed k R z c
  refine ⟨p, ?_⟩
  intro W V W' V' f f'
  rw [ha, hb, hp, realize_box, hc (W, W'), hc (V, V')]
  erw [entry_conj]
  rfl

theorem productLaw_of_fresh
    (h : ∀ {A B : CommAlgCat.{0} K0} (φ : A ⟶ B) {c : B},
      Trop.FreshParam φ.hom.toRingHom c →
      ∀ {X : Space K0} (x : X A) (M : QC.Line X), Nonempty (M.Frame (X.map φ x))) :
    ProductLaw := by
  constructor
  intro k _ _ d e _ _ R S _ _ _ _ x y f c hc
  let z := (TE.sumIso d e).inv.app (x.point, y.point)
  let φ := restrictMap (algebraMap K0 k) (CommAlgCat.ofHom f)
  apply exists_product_of_nonempty _ _ ((TE (d ⊕ e)).map φ z)
  · rw [point_map]; rfl
  · rw [point_map]; rfl
  · exact fun W => h φ hc z _

end OAI.NumberTheory.Langlands.ED.Framed
