module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.LES

/-! # Binary Mayer–Vietoris squares -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Cx

open Function

variable {A B C D A' B' C' D' : Cx}

@[instance_reducible]
def prod (A B : Cx) : Cx where
  X i := .of (A.X i × B.X i)
  d i := (A.d i).prodMap (B.d i)
  d_d _ _ := Prod.ext (A.d_d ..) (B.d_d ..)

namespace Hom

def prod (a : A.Hom B) (b : A.Hom C) : A.Hom (B.prod C) where
  f i := (a.f i).prod (b.f i)
  comm _ _ := Prod.ext (a.comm ..) (b.comm ..)

def prodMap (a : A.Hom A') (b : B.Hom B') : (A.prod B).Hom (A'.prod B') where
  f i := (a.f i).prodMap (b.f i)
  comm _ _ := Prod.ext (a.comm ..) (b.comm ..)

def diff (f : B.Hom D) (g : C.Hom D) : (B.prod C).Hom D where
  f i := (f.f i).comp (AddMonoidHom.fst _ _) - (g.f i).comp (AddMonoidHom.snd _ _)
  comm i x := by
    rw [AddMonoidHom.sub_apply, map_sub, AddMonoidHom.comp_apply,
      AddMonoidHom.comp_apply, f.comm, g.comm]
    rfl

end Hom

namespace prod

def fst : (A.prod B).Hom A where
  f _ := AddMonoidHom.fst _ _
  comm _ _ := rfl

def snd : (A.prod B).Hom B where
  f _ := AddMonoidHom.snd _ _
  comm _ _ := rfl

def proj (i) : (A.prod B).H i →+ A.H i × B.H i :=
  (fst.H i).prod (snd.H i)

lemma bijective (i) : Bijective (proj (A := A) (B := B) i) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x
    induction x using Cx.induction with
    | cls x hx =>
      intro h
      have h₁ := congrArg Prod.fst h
      have h₂ := congrArg Prod.snd h
      cases i
      · obtain rfl : x = 0 := Prod.ext (A.eq_zero_of_cls h₁) (B.eq_zero_of_cls h₂)
        exact cls_zero _
      · obtain ⟨u,hu⟩ := A.exact_of_cls h₁
        obtain ⟨v,hv⟩ := B.exact_of_cls h₂
        exact ((A.prod B).cls_congr (Prod.ext hu.symm hv.symm)).trans
          ((A.prod B).cls_d (u,v))
  · rintro ⟨x,y⟩
    induction x using Cx.induction with
    | cls x hx =>
      induction y using Cx.induction with
      | cls y hy =>
        exact ⟨(A.prod B).cls (x,y) (Prod.ext hx hy),rfl⟩

lemma proj_prod (a : A.Hom B) (b : A.Hom C) (i x) :
    proj i ((a.prod b).H i x) = (a.H i x, b.H i x) := by
  induction x using Cx.induction
  rfl

lemma proj_diff (f : B.Hom D) (g : C.Hom D) (i x) :
    (f.diff g).H i x = f.H i (proj i x).1 - g.H i (proj i x).2 := by
  induction x using Cx.induction with
  | cls x hx =>
    exact D.cls_sub _ _ (f.cocycle (congrArg Prod.fst hx)) (g.cocycle (congrArg Prod.snd hx))

end prod

/-- Termwise exact Mayer–Vietoris square. -/
def MV (a : A.Hom B) (b : A.Hom C) (f : B.Hom D) (g : C.Hom D) : Prop :=
  SES (a.prod b) (f.diff g)

namespace MV

variable {a : A.Hom B} {b : A.Hom C} {f : B.Hom D} {g : C.Hom D}
variable (s : MV a b f g)
include s

lemma ses : SES (a.prod b) (f.diff g) := s

def δ (i) : D.H i →+ A.H (i+1) := s.ses.δ i

lemma injective {x y} (h : a.H 0 x = a.H 0 y) (k : b.H 0 x = b.H 0 y) : x = y :=
  s.ses.injective ((prod.bijective 0).1 (by rw [prod.proj_prod,prod.proj_prod,h,k]))

lemma exact_middle (i y z) :
    f.H i y = g.H i z ↔ ∃ x, a.H i x = y ∧ b.H i x = z := by
  obtain ⟨w,e⟩ := (prod.bijective i).2 (y,z)
  have h := s.ses.exact_middle i w
  rw [prod.proj_diff,e,sub_eq_zero] at h
  rw [h]
  apply exists_congr
  intro x
  rw [← (prod.bijective i).1.eq_iff,prod.proj_prod,e,Prod.mk.injEq]

lemma exact_right (i x) :
    s.δ i x = 0 ↔ ∃ y z, f.H i y - g.H i z = x := by
  rw [δ,s.ses.exact_right i x]
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨_,_,(prod.proj_diff ..).symm⟩
  · rintro ⟨y,z,rfl⟩
    obtain ⟨w,h⟩ := (prod.bijective i).2 (y,z)
    exact ⟨w,by rw [prod.proj_diff,h]⟩

lemma exact_left (i x) :
    a.H (i+1) x = 0 ∧ b.H (i+1) x = 0 ↔ ∃ y, s.δ i y = x := by
  have h := s.ses.exact_left i x
  rw [← (prod.bijective _).1.eq_iff, map_zero, prod.proj_prod] at h
  rw [← Prod.mk.injEq]
  exact h

lemma naturality {a' : A'.Hom B'} {b' : A'.Hom C'} {f' : B'.Hom D'} {g' : C'.Hom D'}
    (s' : MV a' b' f' g')
    (p : A.Hom A') (q : B.Hom B') (r : C.Hom C') (t : D.Hom D')
    (ha : ∀ i x, a'.f i (p.f i x) = q.f i (a.f i x))
    (hb : ∀ i x, b'.f i (p.f i x) = r.f i (b.f i x))
    (hf : ∀ i x, f'.f i (q.f i x) = t.f i (f.f i x))
    (hg : ∀ i x, g'.f i (r.f i x) = t.f i (g.f i x))
    (i x) :
    s'.δ i (t.H i x) = p.H _ (s.δ i x) :=
  s.ses.naturality s'.ses p (q.prodMap r) t
    (fun _ _ => Prod.ext (ha ..) (hb ..))
    (fun i y => by
      change f'.f i (q.f i y.1) - g'.f i (r.f i y.2) = t.f i (f.f i y.1 - g.f i y.2)
      rw [hf,hg,map_sub])
    x

end MV
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Cx
