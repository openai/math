module

public import OAI.NumberTheory.Langlands.AG.ColoringBasic
public import OAI.NumberTheory.Langlands.AG.Limits

/-!
# Mapping property of colors
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG
open Space CategoryTheory
variable {k : Type} [CommRing k]
    {X Z : Space k} {f : Z ⟶ X} {α : Type}
    {A B C : CommAlgCat.{0} k}

namespace colors

variable {T U : Space k} {b : T ⟶ X} {d : U ⟶ X}

def ink (x : colors f α A) (z : Z A) (e : f.app z = (proj f α).app x) (p : PrimeSpectrum A) :=
  (read x).color (𝟙 A) z ((X.map_id _).trans e.symm) p

lemma ink_map (φ : A ⟶ B) (x : colors f α A) (z : Z A) (e e') (p : PrimeSpectrum B) :
    ink ((colors f α).map φ x) (Z.map φ z) e' p = ink x z e (primeMap φ p) := by
  unfold ink
  rw [Coloring.naturality]
  simp only [read_map]
  exact congrFun (Coloring.congr rfl ((Category.comp_id φ).trans (Category.id_comp φ).symm) rfl) _

section

variable {a : T ⟶ colors f α} (h : a ≫ proj f α = b)
include h

lemma heart (t : T A) : (proj f α).app (a.app t) = b.app t :=
  congrArg (·.app t) h

def shade : (pb f b).Pt → α :=
  Pt.lift (fun w => ink (a.app w.val.2) w.val.1 (w.2.trans (heart h _).symm)) (by
    intro A B φ w p
    change ink (a.app (T.map φ _)) (Z.map φ _) _ _ = _
    simp only [a.naturality]
    exact ink_map ..)

lemma lc_shade : IsLocallyConstant (shade h) := by
  intro s
  rw [pt_isOpen]
  intro A w
  exact (read (a.app w.val.2)).lc (𝟙 A) w.val.1
    ((X.map_id _).trans ((heart h _).trans w.2.symm)) s

lemma shade_point (z : Z A) (t : T A) (e) (p) :
    shade h (point (X := pb f b) ⟨(z, t), e⟩ p) =
      ink (a.app t) z (e.trans (heart h _).symm) p := rfl

lemma color_shade (t : T A) (φ : A ⟶ B) (z : Z B) (e e') (p) :
    (read (a.app t)).color φ z e p =
      shade h (point (X := pb f b) ⟨(z, T.map φ t), e'⟩ p) := by
  rw [shade_point]
  unfold ink
  simp only [a.naturality, read_map]
  exact congrFun (Coloring.congr rfl (Category.comp_id φ).symm rfl) _

lemma shade_ext {a' : T ⟶ colors f α} (h' : a' ≫ proj f α = b)
    (he : shade h = shade h') : a = a' := by
  ext A t
  apply read_injective
  refine Coloring.ext ((heart h t).trans (heart h' t).symm) ?_
  intro B φ z e e' p
  have ez : f.app z = b.app (T.map φ t) := by
    rw [b.naturality, ← heart h t]
    exact e.symm
  rw [color_shade h _ _ _ _ ez, he, ← color_shade]

end

/-- Pullback domains under change of test. -/
def curtain (f : Z ⟶ X) {g : U ⟶ T} (w : g ≫ b = d) : pb f d ⟶ pb f b :=
  pb.lift (pb.fst ..) (pb.snd .. ≫ g) (by rw [Category.assoc, w, pb.condition])

lemma sq_curtain (f : Z ⟶ X) {g : U ⟶ T} (w : g ≫ b = d) :
    IsPullback (curtain f w) (pb.snd f d) (pb.snd f b) g := by
  subst d
  exact IsPullback.of_right (pb.isPullback ..) rfl (pb.isPullback ..)

lemma shade_comp {g : U ⟶ T} (w : g ≫ b = d) {a : T ⟶ colors f α}
    (h : a ≫ proj f α = b) (h' : (g ≫ a) ≫ proj f α = d) (u) :
    shade h' u = shade h (ptMap (curtain f w) u) := by
  induction u
  rfl

lemma exists_shade (cf : Colorable f) (σ : (pb f b).Pt → α) (hc : IsLocallyConstant σ) :
    ∃ (a : T ⟶ colors f α) (h : a ≫ proj f α = b), shade h = σ := by
  let c {A} (t : T A) : Coloring f α A := {
    base := b.app t
    color φ z e p := σ (point (X := pb f b) ⟨(z, T.map φ t), e.symm.trans (b.naturality _ _).symm⟩ p)
    lc _ _ _ := hc.comp_continuous (continuous_point _)
    naturality φ ψ z e p := by
      erw [← point_map]
      simp only [T.map_comp]
      rfl
  }
  let a := lift cf c (by
    intro A B φ t
    refine Coloring.ext (b.naturality ..) ?_
    intro C ψ z e e' p
    unfold Coloring.map
    simp only [c, T.map_comp])
  have ha {A} (t : T A) : read (a.app t) = c t := read_write ..
  refine ⟨a, ?w, ?_⟩
  case w =>
    ext A t
    exact congrArg Coloring.base (ha _)
  funext x
  induction x with
  | point A w p =>
  obtain ⟨⟨z, t⟩, e⟩ := w
  rw [shade_point]
  unfold ink
  simp only [ha, c, T.map_id]

end OAI.NumberTheory.Langlands.AG.colors
