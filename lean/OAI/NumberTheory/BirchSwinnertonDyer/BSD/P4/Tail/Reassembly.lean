module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tail.GrExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Guard.Lift

/-!
# Reassembly of delay

On the weakened strict estimate "attains every delay < d", binary
reassembly is possible: pay a small positive guard to assemble the
maps in systems, then use subdivision on the germs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tail
open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat BSD.P3.Stars

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]
  [HasCofilteredLimitsOfSize.{v,v} C]

set_option backward.isDefEq.respectTransparency false

namespace Model

variable {X Y Z : Pro C} {M : Model X} {N : Model Y} {P : Model Z}

section

omit [Abelian C]

/-- Map of models gives a map on germs. -/
def germ (M : Model X) (N : Model Y) (u : M.sys ⟶ N.sys) : X ⟶ Y :=
  M.iso.inv ≫ Sys.run.map u ≫ N.iso.hom

lemma tracks_germ (u : M.sys ⟶ N.sys) : Tracks M N (germ M N u) u := by
  simp [Tracks, germ]

lemma tracks_iff {f : X ⟶ Y} {u : M.sys ⟶ N.sys} :
    Tracks M N f u ↔ germ M N u = f := by
  rw [germ, Iso.inv_comp_eq]; rfl

lemma Tracks.germ_eq {f : X ⟶ Y} {u : M.sys ⟶ N.sys} (h : Tracks M N f u) :
    germ M N u = f :=
  tracks_iff.mp h

end


lemma Tracks.zero (M : Model X) (N : Model Y) : Tracks M N 0 0 := by
  simp [Tracks]

/-- Compatibility of composition reflected and preserved. -/
lemma Tracks.square
    {W : Pro C} {Q : Model W}
    {a : X ⟶ Y} {b : Y ⟶ W} {c : X ⟶ Z} {d : Z ⟶ W}
    {a' : M.sys ⟶ N.sys} {b' : N.sys ⟶ Q.sys}
    {c' : M.sys ⟶ P.sys} {d' : P.sys ⟶ Q.sys}
    (ha : Tracks M N a a') (hb : Tracks N Q b b')
    (hc : Tracks M P c c') (hd : Tracks P Q d d') :
    a' ≫ b' = c' ≫ d' ↔ a ≫ b = c ≫ d := by
  refine ⟨fun h => ?_, (ha.comp hb).eq_of (hc.comp hd)⟩
  rw [← (ha.comp hb).germ_eq, ← (hc.comp hd).germ_eq, h]

lemma delay_source_iff {f : X ⟶ Y} {d : ℝ} :
    Delay M N f d ↔ Lifts (M.shift (-d)) N f := by
  rw [← delay_zero_iff, delay_shift_source_iff, zero_sub, neg_neg]

/-- Strict delay estimate. -/
def Approaches (M : Model X) (N : Model Y) (f : X ⟶ Y) (d : ℝ) : Prop :=
  ∀ a < d, Delay M N f a

lemma Approaches.zero (M : Model X) (N : Model Y) (d : ℝ) :
    Approaches M N 0 d :=
  fun a _ => Delay.zero M N a

lemma Approaches.shift {f : X ⟶ Y} {d a b : ℝ} (h : Approaches M N f d) (lt : b - a < d) :
    Delay (M.shift a) N f b :=
  delay_shift_source_iff.mpr (h _ lt)

end Model


namespace Filtered
open Model

variable {ι G : Type} [Group G] {p : Aster ι G → Prop}
  {X : Subtype p ⥤ Pro C}
  (D : Filtered X) {A B : Subtype p}

section
omit [Abelian C]

/-- Explicit choice of root. -/
def rooted (r : ι) (A : Subtype p) (h : A.val.root = r) : Model (X.obj A) where
  sys := (D.root r).obj ⟨_, A.property, h⟩
  good := D.good _ _
  iso := (D.iso r).app _

lemma rooted_eq (r : ι) (A : Subtype p) (h : A.val.root = r) :
    D.rooted r A h = D.model A := by
  subst r; rfl

lemma rooted_tracks (r : ι) (f : A ⟶ B) (h : A.val.root = r) (k : B.val.root = r) :
    Tracks (D.rooted r A h) (D.rooted r B k) (X.map f)
      ((D.root r).map (X := ⟨_, A.property, h⟩) (Y := ⟨_, B.property, k⟩)
        (homOfLE (leOfHom f))) :=
  (D.iso r).hom.naturality _

lemma lifts (f : A ⟶ B) (h : A.val.root = B.val.root) :
    Lifts (D.model A) (D.model B) (X.map f) := by
  rw [← D.rooted_eq _ _ h, ← D.rooted_eq _ _ rfl]
  exact (D.rooted_tracks _ f _ _).lifts


end

/-! Guarded lifting criterion. -/

private lemma assemble
    {X₁ X₂ X₃ X₄ : Pro C}
    {f₁₂ : X₁ ⟶ X₂} {f₁₃ : X₁ ⟶ X₃}
    {f₂₄ : X₂ ⟶ X₄} {f₃₄ : X₃ ⟶ X₄}
    (pb : IsPullback f₁₂ f₁₃ f₂₄ f₃₄)
    (M₁ : Model X₁) (M₂ : Model X₂) (M₃ : Model X₃) (M₄ : Model X₄)
    {g₁₂ : M₁.sys ⟶ M₂.sys} {g₁₃ : M₁.sys ⟶ M₃.sys}
    {g₂₄ : M₂.sys ⟶ M₄.sys} {g₃₄ : M₃.sys ⟶ M₄.sys}
    (t₁₂ : Tracks M₁ M₂ f₁₂ g₁₂) (t₁₃ : Tracks M₁ M₃ f₁₃ g₁₃)
    (t₂₄ : Tracks M₂ M₄ f₂₄ g₂₄) (t₃₄ : Tracks M₃ M₄ f₃₄ g₃₄)
    (sq : g₁₂ ≫ g₂₄ = g₁₃ ≫ g₃₄) (epi : Epi g₁₂)
    (d : ℝ) (hd : 0 ≤ d)
    (guard : Guard (trSquare hd {
      f₁₂ := g₁₂, f₁₃ := g₁₃, f₂₄ := g₂₄, f₃₄ := g₃₄, fac := sq }))

    {Y : Pro C} (N : Model Y) (a : Y ⟶ X₁)
    (b : Delay N M₂ (a ≫ f₁₂) d) (c : Delay N M₃ (a ≫ f₁₃) d) :
    Lifts N M₁ a := by
  have sep ⦃W⦄ (x : W ⟶ M₁.sys) (hb : x ≫ g₁₂ = 0) (hc : x ≫ g₁₃ = 0) : x = 0 := by
    refine M₁.good.strict.run_ext ?_
    rw [Functor.map_zero, ← cancel_mono M₁.iso.hom]
    apply pb.hom_ext
    · rw [Category.assoc, ← t₁₂.comm, ← Category.assoc, ← Functor.map_comp,
        hb, Functor.map_zero, zero_comp, zero_comp, zero_comp]
    · rw [Category.assoc, ← t₁₃.comm, ← Category.assoc, ← Functor.map_comp,
        hc, Functor.map_zero, zero_comp, zero_comp, zero_comp]
  have w := (b.lifts.tracks.square (t₂₄.shift d) c.lifts.tracks (t₃₄.shift d)).mpr (by
    rw [Category.assoc, Category.assoc, pb.w])
  obtain ⟨x, hx, kx⟩ := guard.lift (inferInstanceAs (Epi ((Sys.shift d).map g₁₂))) sep _ _ w
  refine ⟨x, tracks_iff.mpr (pb.hom_ext ?_ ?_)⟩
  · exact (((tracks_germ x).square t₁₂ b.lifts.tracks (Tracks.tr M₂ hd)).mp hx).trans
      (Category.comp_id _)
  · exact (((tracks_germ x).square t₁₃ c.lifts.tracks (Tracks.tr M₃ hd)).mp kx).trans
      (Category.comp_id _)


variable {D}

lemma Cuts.reassemble {Y : Pro C} (h : D.Cuts) (N : Model Y)
    (d : ℝ) (c : BinaryCut ι G) (w : c.Within p)
    (a : Y ⟶ X.obj (cut c w).X₁)
    (l : Approaches N (D.model (cut c w).X₂) (a ≫ X.map (cut c w).f₁₂) d)
    (r : Approaches N (D.model (cut c w).X₃) (a ≫ X.map (cut c w).f₁₃) d) :
    Approaches N (D.model (cut c w).X₁) a d := by
  intro b hb
  obtain ⟨e, he, he'⟩ := exists_between (sub_pos.mpr hb)
  apply delay_source_iff.mpr
  let s := cut c w
  let i := c.parent.root
  refine assemble (h.subdivision_run.pullback c w)
    (D.model s.X₁) (D.model s.X₂) (D.model s.X₃) (D.model s.X₄)
    (D.rooted_tracks i s.f₁₂ rfl rfl)
    (D.rooted_tracks i s.f₁₃ rfl rfl)
    (D.rooted_tracks i s.f₂₄ rfl rfl)
    (D.rooted_tracks i s.f₃₄ rfl rfl)
    (cutSquare c w.fixed (D.root i)).fac
    (cut_epi _ (h.epic i) c w.fixed)
    e he.le (h.guard i c w.fixed e he)
    (N.shift (-b)) a
    (l.shift ?_) (r.shift ?_)
  all_goals linarith


lemma Cuts.approaches_empty {Y : Pro C} (h : D.Cuts) (N : Model Y)
    (d : ℝ) (ha : A.val.mask = ∅) (a : Y ⟶ X.obj A) :
    Approaches N (D.model A) a d := by
  rw [(h.subdivision_run.empty A ha).eq_of_tgt a 0]
  exact Approaches.zero _ _ _

lemma Cuts.approaches (h : D.Cuts) (s : D.Speed) (d : ℝ) (f : A ⟶ B)
    (hd : Aster.Delay d A.val B.val) :
    Approaches (D.model A) (D.model B) (X.map f) d := by
  rcases B.val.mask.eq_empty_or_nonempty with e | e
  · exact h.approaches_empty _ _ e _
  · exact fun _ => s f d _ e hd

end Filtered


namespace Model

section LiftIso
variable {X Y : Pro C} {M : Model X} {N : Model Y}

/-- Two-sided liftability of an iso. -/
structure Both (M : Model X) (N : Model Y) (e : X ≅ Y) : Prop where
  hom : Lifts M N e.hom
  inv : Lifts N M e.inv

def Both.iso {e : X ≅ Y} (h : Both M N e) : M.sys ≅ N.sys where
  hom := h.hom.map
  inv := h.inv.map
  hom_inv_id := (h.hom.tracks.comp h.inv.tracks).eq_of (Tracks.id _) e.hom_inv_id
  inv_hom_id := (h.inv.tracks.comp h.hom.tracks).eq_of (Tracks.id _) e.inv_hom_id

lemma Both.shift {e : X ≅ Y} (h : Both M N e) (d : ℝ) :
    Both (M.shift d) (N.shift d) e :=
  ⟨h.hom.shift d, h.inv.shift d⟩

end LiftIso

variable {J : Type*} [Category* J] {X Y : J ⥤ Pro C}

/-- A model of a diagram. -/
structure Display (X : J ⥤ Pro C) where
  sys : J ⥤ Sys C
  good (j) : (sys.obj j).Good
  iso : sys ⋙ Sys.run ≅ X

def Liftable.display {M : ∀ j, Model (X.obj j)} (h : Liftable M) : Display X where
  sys := h.diagram
  good j := (M j).good
  iso := h.runIso


namespace Display

variable (M : Display X)

def atObj (j) : Model (X.obj j) where
  sys := M.sys.obj j
  good := M.good j
  iso := M.iso.app j

omit [Abelian C] in
lemma tracks {i j} (f : i ⟶ j) :
    Tracks (M.atObj i) (M.atObj j) (X.map f) (M.sys.map f) :=
  M.iso.hom.naturality f

def whisker {K : Type*} [Category* K] (F : K ⥤ J) : Display (F ⋙ X) where
  sys := F ⋙ M.sys
  good _ := M.good _
  iso := Functor.isoWhiskerLeft F M.iso

def shift (d : ℝ) : Display X where
  sys := M.sys ⋙ Sys.shift d
  good _ := (M.good _).shift d
  iso := NatIso.ofComponents (fun j => ((M.atObj j).shift d).iso)
    (fun f => ((M.tracks f).shift d).comm)

variable (N : Display Y) (e : X ≅ Y) (h : ∀ j, Both (M.atObj j) (N.atObj j) (e.app j))

include e h

/-- Lift an isomorphism to the diagrams of systems, by pointwise lifts. -/
def liftIso : M.sys ≅ N.sys :=
  NatIso.ofComponents (fun j => (h j).iso)
    fun {i j} f => ((M.tracks f).square (h j).hom.tracks
      (h i).hom.tracks (N.tracks f)).mpr (e.hom.naturality f)

lemma liftIso_tracks (j) :
    Tracks (M.atObj j) (N.atObj j) (e.hom.app j) ((M.liftIso N e h).hom.app j) :=
  (h j).hom.tracks

end Display
end Model

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tail
