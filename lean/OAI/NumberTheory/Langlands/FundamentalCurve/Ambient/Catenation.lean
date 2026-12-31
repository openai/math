module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Compare
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.ViewGeometry

/-!
Transfer of calibration traces across dense bridges.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ambient

open CategoryTheory
open Sites

open Display
variable {k l m : Type} [CommRing k] [CommRing l] [CommRing m]
variable {e : Retag k m} {d : Retag l m}
variable {D D' : Display k} {E E' : Display l} {B B' : Display m}

abbrev traceComp (s : TraceIso D E) (t : TraceIso E B) : TraceIso D B where
  patch := s.patch.trans t.patch
  eqn := s.eqn.trans t.eqn
  patch_eqn _ := by simp [s.patch_eqn,t.patch_eqn]
  mul _ _ := by simp [s.mul,t.mul]
  positive _ _ := (t.positive ..).trans (s.positive ..)

def Square (i : View e D B) (i' : View e D' B')
    (p : DisplayMap D D') (q : DisplayMap B B') : Prop :=
  ∀ X, i'.data (p.obj X) = q.data (i.obj X)

variable {i : View e D B} {i' : View e D' B'} {j : View d E B} {j' : View d E' B'}
variable {p : DisplayMap D D'} {q : DisplayMap B B'} {r : DisplayMap E E'}

lemma Square.patch (h : Square i i' p q) (I : B'.Patch) :
    (I.view i').restrict p = (I.restrict q).view i :=
  Patch.ext (fun X => by
    change I.on ⟨_,i'.data (p.obj X)⟩ = I.on ⟨_,q.data (i.obj X)⟩
    rw [h X])

lemma Square.eqn (h : Square i i' p q) (I : B'.Eqn) :
    (I.view i').restrict p = (I.restrict q).view i :=
  Eqn.ext (fun X => by
    change I.on ⟨_,i'.data (p.obj X)⟩ = I.on ⟨_,q.data (i.obj X)⟩
    rw [h X])

variable [IsSite D] [IsSite D'] [IsSite E] [IsSite E'] [IsSite B] [IsSite B']

/-- Dense views induce comparisons for calibration. -/
abbrev overView (i : View e D B) [IsDenseView i] : TraceIso B D where
  patch := Patch.viewIso i
  eqn := Eqn.viewIso i
  patch_eqn _ := rfl
  mul _ _ := rfl
  positive I m := by
    have h := Frac.view_isInvertible i (m.frac m.patch) (I.frac m.patch)
    rw [Frac.view_frac,Frac.view_frac] at h
    exact h

/-- Comparison across a bridge. -/
abbrev across (i : View e D B) (j : View d E B) [IsDenseView i] [IsDenseView j] :=
  traceComp (overView i).symm (overView j)

variable [IsDenseView i] [IsDenseView i'] [IsDenseView j] [IsDenseView j']

lemma across_patch (U : B.Patch) : (across i j).patch (U.view i) = U.view j :=
  congrArg (Patch.viewIso j) ((Patch.viewIso i).symm_apply_apply U)

lemma across_eqn (I : B.Eqn) : (across i j).eqn (I.view i) = I.view j :=
  congrArg (Eqn.viewIso j) ((Eqn.viewIso i).symm_apply_apply I)

lemma across_patch_square (h : Square i i' p q) (g : Square j j' r q) (U : D'.Patch) :
    (across i j).patch (U.restrict p) = ((across i' j').patch U).restrict r := by
  obtain ⟨U,rfl⟩ := (Patch.view_bijective i').2 U
  rw [h.patch,across_patch,across_patch,g.patch]

lemma across_eqn_square (h : Square i i' p q) (g : Square j j' r q) (I : D'.Eqn) :
    (across i j).eqn (I.restrict p) = ((across i' j').eqn I).restrict r := by
  obtain ⟨I,rfl⟩ := (Eqn.view_bijective i').2 I
  rw [h.eqn,across_eqn,across_eqn,g.eqn]

end OAI.NumberTheory.Langlands.FundamentalCurve.Ambient
