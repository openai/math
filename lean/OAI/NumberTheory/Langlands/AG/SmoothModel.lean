module

public import OAI.NumberTheory.Langlands.AG.QPFlat
public import OAI.NumberTheory.Langlands.AG.ChowModel
public import OAI.NumberTheory.Langlands.AG.PerfectionScheme

/-!
# Smooth models
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

open Space

variable {k : Type} [Field k] (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

/-- A smooth model of dimension d. -/
def SmoothModel (X : Space k) (d : ℕ) : Prop :=
  Zariski X ∧ ∃ (Y : Space k) (_ : QP Y), Smooth (toPt Y) ∧ PureDim Y d ∧
    ∃ m : Y.perfection p ⟶ X, PerfectEquiv p m

variable {X Y : Space k} {d e : ℕ} {f : X ⟶ Y}

lemma Smooth.smoothModel [QP X] (h : Smooth (toPt X)) (hd : PureDim X d) :
    SmoothModel p X d :=
  ⟨inferInstance,X,inferInstance,h,hd,_,.proj p _⟩

variable {p}

lemma PerfectEquiv.smoothModel_iff [Zariski X] [Zariski Y] (h : PerfectEquiv p f) :
    SmoothModel p X d ↔ SmoothModel p Y d := by
  constructor
  · rintro ⟨-,S,_,hs,hd,m,hm⟩
    exact ⟨inferInstance,S,inferInstance,hs,hd,_,hm.comp h⟩
  · rintro ⟨-,S,_,hs,hd,m,hm⟩
    obtain ⟨g,rfl⟩ := (h.hom _).2 m
    exact ⟨inferInstance,S,inferInstance,hs,hd,g,hm.of_comp_right h⟩

lemma SmoothModel.perfection (h : SmoothModel p X d) :
    SmoothModel p (X.perfection p) d :=
  letI := h.1
  (PerfectEquiv.proj p X).smoothModel_iff.mpr h

lemma SmoothModel.good [BM (Space k)] [ChowModelAPI k] (h : SmoothModel p X d) :
    Good X := by
  obtain ⟨hx,S,_,-,-,m,e⟩ := h
  exact (ChowModelAPI.good_iff p X).mpr ⟨hx,S,inferInstance,m,e⟩

variable [ChowBM k] [Biv (Space k)] [Orientation k]

variable (k) in
/-- Smooth morphisms preserve existence of smooth models. More explicitly,
over a perfection we can even descend to a smooth morphism over a high stage.
Similarly for flat. -/
class SmoothModelAPI : Prop where
  source {p : ℕ} [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
      {X Y : Space k} {d e : ℕ} {f : X ⟶ Y} :
    BSmooth f e → SmoothModel p Y d → SmoothModel p X (d + e)
  descend {p : ℕ} [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
      {X Y : Space k} [QP Y] {d : ℕ} {f : X ⟶ Y.perfection p} (h : BFlat f d) :
    ∃ (n : ℕ) (_ : QP (Y.rootStage p n)) (Z : Space k) (_ : QP Z)
      (a : X ⟶ Z) (g : Z ⟶ Y.rootStage p n),
      IsPullback a f g (perfection.π p Y n) ∧ BFlat g d ∧
      (BSmooth f d → BSmooth g d)

lemma BSmooth.smoothModel [SmoothModelAPI k] (hf : BSmooth f e)
    (hy : SmoothModel p Y d) : SmoothModel p X (d + e) :=
  SmoothModelAPI.source hf hy

variable (p)

lemma BSmooth.smoothModel_pt [QPFlatAPI k] (hf : BSmooth (toPt X) d) :
    SmoothModel p X d := by
  obtain ⟨_,hs,hd⟩ := (QPFlatAPI.smooth_pt ..).mp hf
  exact hs.smoothModel p hd

end OAI.NumberTheory.Langlands.AG
