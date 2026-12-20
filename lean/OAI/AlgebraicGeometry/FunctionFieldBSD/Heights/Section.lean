module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.NeronTateHeight
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.SecEval
public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.BiAPI

/-! Reformulation via section API. -/

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

variable {B : Base} {A D : AGp (Sp B.K)} {P : A.Bi D}

public lemma isHeight_iff_sections (h : A.ratPt →+ D.ratPt →+ ℚ) :
    IsHeight B A D P h ↔
      ∀ {G H : AGp B.X}, G.Good → H.Good →
        ∀ (a : AGp.Cart B.η.hom A G) (d : AGp.Cart B.η.hom D H)
          (L : G.Bi H), L.base a d = P → (G.prod H).zeroHom.hom.picMap L = 0 →
        ∀ (s : Sec G (𝟙 _)) (t : Sec H (𝟙 _)),
          h (secEval a s) (secEval d t) = B.absDeg (L.eval s t) := by
  constructor
  · intro hf G H hg hi a d L hb hz s t
    exact hf _ _ hg hi a d L hb hz _ _ (Sec.tup s t).hom (Sec.tup s t).over
      ((secEval_eq ..).mp (secEval_tup ..))
  · intro hf G H hg hi a d L hb hz x y z h1 h2
    obtain ⟨s,t,e⟩ : ∃ s t, Sec.tup s t = (⟨z,h1⟩ : Sec (G.prod H) (𝟙 _)) :=
      ⟨_,_,Sec.tup_fst_snd _⟩
    have hxy := (secEval_eq (a.prod d) ⟨z,h1⟩ (AGp.pairPt x y)).mpr h2
    rw [← e, secEval_tup] at hxy
    have hx := congrArg ((A.fst D).pt _) hxy
    have hy := congrArg ((A.snd D).pt _) hxy
    rw [AGp.fst_pairPt, AGp.fst_pairPt] at hx
    rw [AGp.snd_pairPt, AGp.snd_pairPt] at hy
    rw [← hx, ← hy, hf hg hi a d L hb hz, AGp.Bi.eval, e]

end OAI.AlgebraicGeometry.FunctionFieldBSD
