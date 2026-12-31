module

public import OAI.NumberTheory.Langlands.AG.Orientation
public import OAI.NumberTheory.Langlands.AG.Strong

/-!
# Flat pull and smooth orientation API

Abstract properties valid also over large spaces.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

variable (k : Type) [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]

/-- Formal flat API (before the smooth duality theorem). -/
class FlatBasic : Prop where
  smooth_flat {X Y : Space k} {f : X ⟶ Y} {d : ℕ} : BSmooth f d → BFlat f d
  flat_rep {X Y : Space k} {f : X ⟶ Y} {d : ℕ} : BFlat f d → BRep f

  smooth_iso {X Y : Space k} (f : X ⟶ Y) [IsIso f] : BSmooth f 0
  smooth_open {X Y : Space k} {f : X ⟶ Y} : OpenImm f → BSmooth f 0

  smooth_comp {X Y Z : Space k} {f : X ⟶ Y} {g : Y ⟶ Z} {d e : ℕ} :
    BSmooth f d → BSmooth g e → BSmooth (f ≫ g) (d+e)
  smooth_base {X Y T U : Space k} {f : X ⟶ Y} {u : T ⟶ Y}
      {v : U ⟶ X} {p : U ⟶ T} {d : ℕ} :
    BSmooth f d → IsPullback v p f u → BSmooth p d

  flat_comp {X Y Z : Space k} {f : X ⟶ Y} {g : Y ⟶ Z} {d e : ℕ} :
    BFlat f d → BFlat g e → BFlat (f ≫ g) (d+e)
  flat_base {X Y T U : Space k} {f : X ⟶ Y} {u : T ⟶ Y}
      {v : U ⟶ X} {p : U ⟶ T} {d : ℕ} :
    BFlat f d → IsPullback v p f u → BFlat p d

  flatOp_degree {X Y : Space k} {f : X ⟶ Y} {d : ℕ} :
    BFlat f d → (flatOp f).HasDegree (-d)
  flatOp_id (X : Space k) : flatOp (𝟙 X) = Op.unit X
  flatOp_thenAs {X Y Z : Space k} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} {d e : ℕ}
      (hg : BFlat g e) (hf : BFlat f d) (w : f ≫ g = h) :
    (flatOp g).thenAs (flatOp f) w = flatOp h
  flatOp_base {X Y T U : Space k} {f : X ⟶ Y} {u : T ⟶ Y}
      {v : U ⟶ X} {p : U ⟶ T} {d : ℕ}
      (hf : BFlat f d) (s : IsPullback v p f u) :
    (flatOp f).base s = flatOp p

/-- Formal flat API and smooth duality. -/
class FlatAPI : Prop extends FlatBasic k where
  strong {X Y : Space k} {f : X ⟶ Y} {d : ℕ} :
    BSmooth f d → (flatOp f).Strong (-d)

export FlatBasic (flatOp_id flatOp_thenAs flatOp_base)

variable {k} {X Y Z T U : Space k} {f : X ⟶ Y} {g : Y ⟶ Z}
  {u : T ⟶ Y} {v : U ⟶ X} {p : U ⟶ T} {d e : ℕ}

section

variable [FlatBasic k]

lemma BSmooth.flat (hf : BSmooth f d) : BFlat f d := FlatBasic.smooth_flat hf

lemma BFlat.rep (hf : BFlat f d) : BRep f := FlatBasic.flat_rep hf

lemma BSmooth.rep (hf : BSmooth f d) : BRep f := hf.flat.rep

lemma BSmooth.iso (f : X ⟶ Y) [IsIso f] : BSmooth f 0 := FlatBasic.smooth_iso f

lemma OpenImm.bsmooth (hf : OpenImm f) : BSmooth f 0 := FlatBasic.smooth_open hf

lemma BSmooth.comp (hf : BSmooth f d) (hg : BSmooth g e) :
    BSmooth (f ≫ g) (d+e) := FlatBasic.smooth_comp hf hg

lemma BSmooth.base (hf : BSmooth f d) (s : IsPullback v p f u) :
    BSmooth p d := FlatBasic.smooth_base hf s

lemma BFlat.comp (hf : BFlat f d) (hg : BFlat g e) :
    BFlat (f ≫ g) (d+e) := FlatBasic.flat_comp hf hg

lemma BFlat.base (hf : BFlat f d) (s : IsPullback v p f u) :
    BFlat p d := FlatBasic.flat_base hf s

lemma BFlat.degree (hf : BFlat f d) : (flatOp f).HasDegree (-d) :=
  FlatBasic.flatOp_degree hf

lemma flatOp_act [Good T] (hf : BFlat f d) (s : IsPullback v p f u) :
    (flatOp f).act s = (flatOp p).eval := by
  rw [← Op.base_eval, flatOp_base hf s]

lemma flatOp_iso (f : X ⟶ Y) [IsIso f] : flatOp f = (BEquiv.iso f).op := by
  have s : IsPullback f f (𝟙 Y) (𝟙 Y) := by
    refine .mk' rfl (fun _ _ _ e _ => (cancel_mono _).mp e) ?_
    intro W a b e
    exact ⟨a ≫ inv f, by simp, by simpa using e⟩
  rw [← flatOp_base ((BSmooth.iso _).flat) s, flatOp_id]
  exact (BEquiv.iso _).op_base s

end

lemma BSmooth.strong [FlatAPI k] (hf : BSmooth f d) :
    (flatOp f).Strong (-d) := FlatAPI.strong hf

end OAI.NumberTheory.Langlands.AG
