module

public import OAI.NumberTheory.Langlands.BlochKato.TP.DC.End

public import OAI.NumberTheory.Langlands.BlochKato.TP.DC.MV
public import OAI.NumberTheory.Langlands.BlochKato.TP.DC.Prod
public import OAI.NumberTheory.Langlands.BlochKato.TP.DC.Diagram

/-!
# Mayer–Vietoris square as a short exact sequence
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.DC

variable {R : Type} [Ring R] {A B C D A' B' C' D' : DC R}

lemma Hom.prodMap_quasi {f : A ⟶d A'} {g : B ⟶d B'} (hf : f.Quasi) (hg : g.Quasi) :
    (f.prodMap g).Quasi := by
  intro i
  have e : (A'.prodH B' i) ∘ (f.prodMap g).H i =
      (Prod.map (f.H i) (g.H i)) ∘ (A.prodH B i) :=
    funext (f.prodMap_H g i)
  apply ((A'.prodH B' i).bijective.of_comp_iff' _).mp
  rw [e]
  exact ((hf i).prodMap (hg i)).comp (A.prodH B i).bijective

variable {p : A ⟶d B} {q : A ⟶d C} {s : B ⟶d D} {t : C ⟶d D}

lemma MV.prod_ses (h : MV p q s t) : SES (p.prod q).f (s.coprod (-t)).f where
  inj _ _ e := h.ext (congrArg Prod.fst e) (congrArg Prod.snd e)
  ex x := by
    constructor
    · intro e
      simp [← sub_eq_add_neg,sub_eq_zero] at e
      obtain ⟨y,hp,hq⟩ := h.glue e
      exact ⟨y,Prod.ext hp hq⟩
    · rintro ⟨y,rfl⟩
      simp [h.comm]
  surj x := by
    obtain ⟨u,v,rfl⟩ := h.split x
    exact ⟨(u,-v),by simp⟩

lemma MV.prod_short (h : MV p q s t) : Short (p.prod q) (s.coprod (-t)) :=
  .ofSES h.prod_ses

lemma MV.quasi_left {p' : A' ⟶d B'} {q' : A' ⟶d C'} {s' : B' ⟶d D'} {t' : C' ⟶d D'}
    (h : MV p q s t) (h' : MV p' q' s' t')
    (i : A ⟶d A') (j : B ⟶d B') (k : C ⟶d C') (l : D ⟶d D')
    (hp : ∀ x, j.f (p.f x) = p'.f (i.f x))
    (hq : ∀ x, k.f (q.f x) = q'.f (i.f x))
    (hs : ∀ x, l.f (s.f x) = s'.f (j.f x))
    (ht : ∀ x, l.f (t.f x) = t'.f (k.f x))
    (hj : j.Quasi) (hk : k.Quasi) (hl : l.Quasi) :
    i.Quasi :=
  h.prod_short.compare_quasi_left h'.prod_short i (j.prodMap k) l
    (by simp [hp,hq]) (by simp [hs,ht]) (Hom.prodMap_quasi hj hk) hl

end OAI.NumberTheory.Langlands.BlochKato.TP.DC
