module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Cx.Fiber

/-! # Binary Mayer-Vietoris squares -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

/-- Pullback with one surjective arrow. -/
structure SplitSq {X A B D : Type*}
    (a : X → A) (b : X → B) (c : A → D) (d : B → D) : Prop where
  square (x) : c (a x) = d (b x)
  sep {x y} : a x = a y → b x = b y → x = y
  glue (x y) : c x = d y → ∃ z, a z = x ∧ b z = y
  surj : Function.Surjective c

lemma SplitSq.transfer {X A B D X' A' B' D' : Type*}
    {a : X → A} {b : X → B} {c : A → D} {d : B → D}
    {a' : X' → A'} {b' : X' → B'} {c' : A' → D'} {d' : B' → D'}
    (h : SplitSq a b c d)
    {u : X → X'} {v : A → A'} {w : B → B'} {t : D → D'}
    (ka : ∀ x, a' (u x) = v (a x)) (kb : ∀ x, b' (u x) = w (b x))
    (kc : ∀ x, c' (v x) = t (c x)) (kd : ∀ x, d' (w x) = t (d x))
    (hu : Function.Bijective u) (hv : Function.Bijective v)
    (hw : Function.Bijective w) (ht : Function.Bijective t) :
    SplitSq a' b' c' d' where
  square x := by
    obtain ⟨x,rfl⟩ := hu.2 x
    rw [ka,kb,kc,kd,h.square]
  sep {x y} ha hb := by
    obtain ⟨x,rfl⟩ := hu.2 x
    obtain ⟨y,rfl⟩ := hu.2 y
    rw [ka,ka] at ha
    rw [kb,kb] at hb
    exact congrArg u (h.sep (hv.1 ha) (hw.1 hb))
  glue x y e := by
    obtain ⟨x,rfl⟩ := hv.2 x
    obtain ⟨y,rfl⟩ := hw.2 y
    rw [kc,kd] at e
    obtain ⟨z,rfl,rfl⟩ := h.glue _ _ (ht.1 e)
    exact ⟨_,ka z,kb z⟩
  surj x := by
    obtain ⟨x,rfl⟩ := ht.2 x
    obtain ⟨x,rfl⟩ := h.surj x
    exact ⟨_,kc x⟩

namespace Cx

variable {X A B D : Cx}

def Split (a : X.Hom A) (b : X.Hom B) (c : A.Hom D) (d : B.Hom D) : Prop :=
  ∀ i, SplitSq (a.f i) (b.f i) (c.f i) (d.f i)

def Hom.kerCx (b : X.Hom B) : Cx where
  X i := .of (b.f i).ker
  d i := ((X.d i).domRestrict (b.f i).ker).codRestrict (b.f _).ker (by
    intro x; change b.f _ (X.d _ x.val) = 0
    rw [← b.comm,show b.f _ _ = 0 from x.2,map_zero])
  d_d _ _ := Subtype.ext (X.d_d ..)

def Hom.kerIncl (b : X.Hom B) : b.kerCx.Hom X where
  f _ := AddSubgroup.subtype _
  comm _ _ := rfl

variable {a : X.Hom A} {b : X.Hom B} {c : A.Hom D} {d : B.Hom D}

lemma Split.ses_left (h : Split a b c d) : SES b.kerIncl b := by
  intro i
  refine ⟨Subtype.val_injective, fun y =>
    ⟨fun hy => ⟨⟨y,hy⟩,rfl⟩, by rintro ⟨x,rfl⟩; exact x.2⟩, fun y => ?_⟩
  obtain ⟨z,e⟩ := (h i).surj (d.f i y)
  obtain ⟨x,_,f⟩ := (h i).glue _ _ e
  exact ⟨x,f⟩

lemma Split.ses_right (h : Split a b c d) : SES (a.comp b.kerIncl) c := by
  intro i
  refine ⟨?_,?_,(h i).surj⟩
  · intro x y ha
    exact Subtype.ext ((h i).sep ha ((show _ = (0 : B.X i) from x.2).trans (Eq.symm y.2)))
  · intro x
    constructor
    · intro hx
      obtain ⟨y,r,s⟩ := (h i).glue x 0 (hx.trans (map_zero _).symm)
      exact ⟨⟨y,s⟩,r⟩
    · rintro ⟨y,rfl⟩
      change c.f i (a.f i y.val) = 0
      rw [(h i).square,show b.f _ _ = 0 from y.2,map_zero]

lemma Split.qi (h : Split a b c d) {X' A' B' D' : Cx}
    {a' : X'.Hom A'} {b' : X'.Hom B'} {c' : A'.Hom D'} {d' : B'.Hom D'}
    (h' : Split a' b' c' d')
    {u : X.Hom X'} {v : A.Hom A'} {w : B.Hom B'} {t : D.Hom D'}
    (ka : ∀ i x, a'.f i (u.f i x) = v.f i (a.f i x))
    (kb : ∀ i x, b'.f i (u.f i x) = w.f i (b.f i x))
    (kc : ∀ i x, c'.f i (v.f i x) = t.f i (c.f i x))
    (hv : v.QI) (hw : w.QI) (ht : t.QI) : u.QI := by
  let k : b.kerCx.Hom b'.kerCx := {
    f i := ((u.f i).domRestrict (b.f i).ker).codRestrict (b'.f i).ker (by
      intro x; change b'.f _ (u.f _ x.val) = 0
      rw [kb,show b.f _ _ = 0 from x.2,map_zero])
    comm _ _ := Subtype.ext (u.comm ..) }
  have hk : k.QI := h.ses_right.qi_left h'.ses_right (fun _ _ => ka ..) kc hv ht
  exact h.ses_left.qi_middle h'.ses_left (fun _ _ => rfl) kb hk hw

end Cx
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
