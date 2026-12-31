module

public import OAI.NumberTheory.Langlands.AG.ChowBuild.Tower
public import OAI.NumberTheory.Langlands.AG.ChowBuild.QDim
public import OAI.NumberTheory.Langlands.AG.SmoothDefs

import OAI.NumberTheory.Langlands.AG.Smooth

/-!
# Relative flat and smooth classes
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace ChowBuild

open Space

variable {k : Type} [Field k]
variable {X Y Z S T U : Space k}


/-- Quality of an ordinary model of a flat map. -/
structure Quality (smooth : Bool) (f : Y ⟶ X) (d : ℕ) : Prop where
  flat : Flat f
  dim : FibersPureDim f d
  smooth_if : smooth = true → Smooth f

variable {smooth : Bool} {f : Y ⟶ X} {d : ℕ}

lemma Quality.base {u : T ⟶ X} {v : U ⟶ Y} {g : U ⟶ T}
    (h : Quality smooth f d) (sq : IsPullback v g f u) : Quality smooth g d :=
  ⟨h.flat.base sq,h.dim.base sq,fun b => (h.smooth_if b).base sq⟩

lemma Quality.comp [QP X] [QP Y] [QP Z] {g : Z ⟶ Y} {e}
    (hg : Quality smooth g e) (hf : Quality smooth f d) :
    Quality smooth (g ≫ f) (e+d) :=
  ⟨hg.flat.comp hf.flat,fibers_comp hg.flat hg.dim hf.dim,
   fun b => (hg.smooth_if b).comp (hf.smooth_if b)⟩

/-- Locally modeled, on approximation towers. -/
def Staged (smooth : Bool) (f : Y ⟶ X) (d : ℕ) : Prop :=
  ∀ ⦃T U : Space k⦄ (t : Tower T) ⦃u : T ⟶ X⦄ ⦃v : U ⟶ Y⦄ ⦃g : U ⟶ T⦄,
    IsPullback v g f u → ∃ s : t.Stage g, Quality smooth s.g d

lemma Staged.get (h : Staged smooth f d) (t : Tower X) :
    ∃ s : t.Stage f, Quality smooth s.g d :=
  h t (.id_horiz f)

lemma Staged.of_smooth (h : Staged true f d) : Staged smooth f d := by
  intro _ _ t _ _ _ sq
  obtain ⟨s,w⟩ := h t sq
  exact ⟨s,w.flat,w.dim, fun _ => w.smooth_if rfl⟩

lemma Staged.base (h : Staged smooth f d)
    {u : T ⟶ X} {v : U ⟶ Y} {g : U ⟶ T} (sq : IsPullback v g f u) :
    Staged smooth g d := fun _ _ t _ _ _ p => h t (p.paste_horiz sq)

variable [ChowField k] [TowerAPI k] [Refinement k]

omit [TowerAPI k] in
/-- Refine a model along a factorization. -/
lemma Quality.factor [QP X] [QP Y] [QP Z]
    (hf : Quality smooth f d)
    {u : T ⟶ X} {v : U ⟶ Y} {g : U ⟶ T} (sq : IsPullback v g f u)
    {a : T ⟶ Z} {b : Z ⟶ X} (e : a ≫ b = u) :
    ∃ (W : Space k) (_ : QP W) (p : U ⟶ W) (c : W ⟶ Y) (r : W ⟶ Z),
      IsPullback p g r a ∧ IsPullback c r f b ∧ p ≫ c = v ∧ Quality smooth r d := by
  subst u
  obtain ⟨_,_,_,t⟩ := obtain_pb f b
  obtain ⟨_,l,w⟩ := t.exists_lift v (g ≫ a) (by rw [Category.assoc,sq.w])
  exact ⟨_,Refinement.pullback t,_,_,_,.of_right (by rwa [l]) w t,t,l,hf.base t⟩

lemma Quality.makeStage [QP X] [QP Y]
    (hf : Quality smooth f d) (t : Tower T)
    {u : T ⟶ X} {v : U ⟶ Y} {g : U ⟶ T} (sq : IsPullback v g f u) :
    ∃ (s : t.Stage g) (a : _ ⟶ X) (b : s.obj ⟶ Y),
      IsPullback b s.g f a ∧ t.proj s.i ≫ a = u ∧ s.q ≫ b = v ∧ Quality smooth s.g d := by
  obtain ⟨i,a,e⟩ := TowerAPI.factor t u
  obtain ⟨W,hW,p,b,r,l,w,s,h⟩ := hf.factor sq e
  exact ⟨⟨i,W,r,p,l⟩,a,b,w,e,s,h⟩

lemma staged_iff [QP X] :
    Staged smooth f d ↔ QP Y ∧ Quality smooth f d := by
  constructor
  · intro h
    obtain ⟨t⟩ := TowerAPI.qp X
    obtain ⟨s,w⟩ := h.get t
    exact ⟨Refinement.pullback s.sq,w.base s.sq⟩
  · rintro ⟨_,w⟩ _ _ t _ _ _ sq
    obtain ⟨s,_,_,-,-,-,h⟩ := w.makeStage t sq
    exact ⟨s,h⟩

variable {g : Z ⟶ Y} {e : ℕ}

/-- Jointly model a composable pair over one stage. -/
lemma Staged.pair (hg : Staged smooth g e) (hf : Staged smooth f d)
    (t : Tower X) :
    ∃ (s : t.Stage f) (W : Space k) (_ : QP W) (r : W ⟶ s.obj)
      (p : Z ⟶ W), IsPullback p g r s.q ∧
      Quality smooth s.g d ∧ Quality smooth r e := by
  obtain ⟨s,w⟩ := hf.get t
  obtain ⟨t'⟩ := TowerAPI.stage s
  obtain ⟨u,h⟩ := hg.get t'
  obtain ⟨v,k,_,l⟩ := TowerAPI.lift s (t'.proj u.i)
  obtain ⟨W,hW,p,_,r,m,-,-,q⟩ := h.factor u.sq l
  exact ⟨v,W,hW,r,p,m,w.base k.sq,q⟩

lemma Staged.comp (hg : Staged smooth g e) (hf : Staged smooth f d) :
    Staged smooth (g ≫ f) (e+d) := by
  intro T U t a b c sq
  obtain ⟨_,_,_,s⟩ := obtain_pb f a
  obtain ⟨_,l,m⟩ := s.exists_lift (b ≫ g) c (by rw [Category.assoc,sq.w])
  have r := IsPullback.of_bot (by rwa [m]) l.symm s
  obtain ⟨u,W,hW,r',p,w,hy,hz⟩ := (hg.base r).pair (hf.base s) t
  exact ⟨⟨u.i,W,r' ≫ u.g,p,m ▸ w.paste_vert u.sq⟩,hz.comp hy⟩

end ChowBuild
end OAI.NumberTheory.Langlands.AG
