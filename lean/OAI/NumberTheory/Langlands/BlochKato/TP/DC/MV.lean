module

public import OAI.NumberTheory.Langlands.BlochKato.TP.DCBasic

/-!
# A strict Mayer–Vietoris square

Maps out, then maps in. Gluing termwise uniquely, both into the bottom and
out from the top (pushout and pullback).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.DC

variable {R : Type} [Ring R] {A B C D : DC R}

/-- An exact square. -/
structure MV (p : A ⟶d B) (q : A ⟶d C) (s : B ⟶d D) (t : C ⟶d D) : Prop where
  inj {a} : p.f a = 0 → q.f a = 0 → a = 0
  comm (a) : s.f (p.f a) = t.f (q.f a)
  glue {b c} : s.f b = t.f c → ∃ a, p.f a = b ∧ q.f a = c
  split (d) : ∃ b c, s.f b + t.f c = d

namespace MV

variable {p : A ⟶d B} {q : A ⟶d C} {s : B ⟶d D} {t : C ⟶d D}

lemma ext (h : MV p q s t) {a a'} (hp : p.f a = p.f a') (hq : q.f a = q.f a') :
    a = a' := by
  rw [← sub_eq_zero]
  apply h.inj
  · rwa [map_sub, sub_eq_zero]
  · rwa [map_sub, sub_eq_zero]

lemma flip (h : MV p q s t) : MV q p t s where
  inj hq hp := h.inj hp hq
  comm a := (h.comm a).symm
  glue e := by simpa only [and_comm] using h.glue e.symm
  split d := by
    obtain ⟨b,c,e⟩ := h.split d
    exact ⟨c,b,(add_comm ..).trans e⟩

variable {A' B' C' D' A'' B'' C'' D'' : DC R}
  {p' : A' ⟶d B'} {q' : A' ⟶d C'} {s' : B' ⟶d D'} {t' : C' ⟶d D'}
  {p'' : A'' ⟶d B''} {q'' : A'' ⟶d C''} {s'' : B'' ⟶d D''} {t'' : C'' ⟶d D''}

/-- Transport along bijective verticals. -/
lemma of_bijective (h : MV p q s t)
    {i : A ⟶d A'} {j : B ⟶d B'} {k : C ⟶d C'} {l : D ⟶d D'}
    (hi : Function.Bijective i.f) (hj : Function.Bijective j.f)
    (hk : Function.Bijective k.f) (hl : Function.Bijective l.f)
    (hp : ∀ x, p'.f (i.f x) = j.f (p.f x)) (hq : ∀ x, q'.f (i.f x) = k.f (q.f x))
    (hs : ∀ x, s'.f (j.f x) = l.f (s.f x)) (ht : ∀ x, t'.f (k.f x) = l.f (t.f x)) :
    MV p' q' s' t' where
  inj {a} := by
    obtain ⟨a,rfl⟩ := hi.2 a
    rw [hp,hq]
    intro hpa hqa
    rw [h.inj (hj.1 (hpa.trans (map_zero _).symm)) (hk.1 (hqa.trans (map_zero _).symm)),
      map_zero]
  comm x := by
    obtain ⟨x,rfl⟩ := hi.2 x
    rw [hp,hq,hs,ht,h.comm]
  glue {b c} := by
    obtain ⟨b,rfl⟩ := hj.2 b
    obtain ⟨c,rfl⟩ := hk.2 c
    rw [hs,ht]
    intro e
    obtain ⟨a,rfl,rfl⟩ := h.glue (hl.1 e)
    exact ⟨_,hp a,hq a⟩
  split d := by
    obtain ⟨d,rfl⟩ := hl.2 d
    obtain ⟨b,c,rfl⟩ := h.split d
    exact ⟨j.f b,k.f c,by rw [hs,ht,map_add]⟩

/-- Transport exact squares through short exact sequences. -/
lemma quotient (h : MV p q s t) (h' : MV p' q' s' t')
    {i : A ⟶d A'} {j : B ⟶d B'} {k : C ⟶d C'} {l : D ⟶d D'}
    {i' : A' ⟶d A''} {j' : B' ⟶d B''} {k' : C' ⟶d C''} {l' : D' ⟶d D''}
    (hi : SES i.f i'.f) (hj : SES j.f j'.f)
    (hk : SES k.f k'.f) (hl : SES l.f l'.f)
    (hp : ∀ x, p'.f (i.f x) = j.f (p.f x)) (hq : ∀ x, q'.f (i.f x) = k.f (q.f x))
    (hs : ∀ x, s'.f (j.f x) = l.f (s.f x)) (ht : ∀ x, t'.f (k.f x) = l.f (t.f x))
    (hp' : ∀ x, p''.f (i'.f x) = j'.f (p'.f x)) (hq' : ∀ x, q''.f (i'.f x) = k'.f (q'.f x))
    (hs' : ∀ x, s''.f (j'.f x) = l'.f (s'.f x)) (ht' : ∀ x, t''.f (k'.f x) = l'.f (t'.f x)) :
    MV p'' q'' s'' t'' where
  inj {a} := by
    obtain ⟨a,rfl⟩ := hi.surj a
    rw [hp',hq',hj.ex,hk.ex,hi.ex]
    rintro ⟨b,hb⟩ ⟨c,hc⟩
    have e : s.f b = t.f c := hl.inj (by rw [← hs, ← ht,hb,hc,h'.comm])
    obtain ⟨x,rfl,rfl⟩ := h.glue e
    exact ⟨x,h'.ext ((hp x).trans hb) ((hq x).trans hc)⟩
  comm x := by
    obtain ⟨x,rfl⟩ := hi.surj x
    rw [hp',hq',hs',ht',h'.comm]
  glue {b c} := by
    obtain ⟨b,rfl⟩ := hj.surj b
    obtain ⟨c,rfl⟩ := hk.surj c
    rw [hs',ht',← sub_eq_zero,← map_sub,hl.ex]
    rintro ⟨d,hd⟩
    obtain ⟨x,y,rfl⟩ := h.split d
    rw [map_add,← hs,← ht] at hd
    have e : s'.f (b - j.f x) = t'.f (c + k.f y) := by
      rw [map_sub,map_add,sub_eq_iff_eq_add',add_comm (t'.f c), ← add_assoc,hd]
      simp
    obtain ⟨z,u,v⟩ := h'.glue e
    exact ⟨i'.f z,by rw [hp',u,map_sub,hj.zero,sub_zero],by rw [hq',v,map_add,hk.zero,add_zero]⟩
  split d := by
    obtain ⟨d,rfl⟩ := hl.surj d
    obtain ⟨b,c,rfl⟩ := h'.split d
    exact ⟨j'.f b,k'.f c,by rw [hs',ht',map_add]⟩

end MV

end OAI.NumberTheory.Langlands.BlochKato.TP.DC
