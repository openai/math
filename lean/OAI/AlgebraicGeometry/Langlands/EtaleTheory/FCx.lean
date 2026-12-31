module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.FinFil.Filtered
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.LinCx
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Cx.Gap

/-! # Filtered complexes -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

structure FCx (K : Type) [Field K] where
  X : GMod K
  flag (i) : FinFil K (X i)
  d (i) : X i →ₗ[K] X (i+1)
  d_d (i) (x : X i) : d _ (d i x) = 0
  d_flag (i) : (flag i).Maps (flag (i+1)) (d i)

namespace FCx

variable {K : Type} [Field K] (A B C : FCx K)

attribute [simp] d_d

def cx : Cx where
  X i := .of (A.X i)
  d i := (A.d i).toAddMonoidHom
  d_d := A.d_d

def fil (p : ℕ) : Cx where
  X i := .of ((A.flag i).F p)
  d i := (LinearMap.codRestrict _
    (A.d i ∘ₗ ((A.flag i).F p).subtype) (fun x => A.d_flag i x.2)).toAddMonoidHom
  d_d i x := Subtype.ext (A.d_d i x.val)

def incl (p) : (A.fil p).Hom A.cx where
  f i := ((A.flag i).F p).subtype.toAddMonoidHom
  comm _ _ := rfl

structure Hom where
  f (i) : A.X i →ₗ[K] B.X i
  flag (i) : (A.flag i).Maps (B.flag i) (f i)
  comm (i) (x : A.X i) : B.d i (f i x) = f _ (A.d i x)

structure Step where
  h (i) : A.X (i+1) →ₗ[K] B.X i
  flag (i) : (A.flag (i+1)).Maps (B.flag i) (h i)

def id : A.Hom A where
  f _ := LinearMap.id
  flag _ := fun _ _ h => h
  comm _ _ := rfl

variable {A B C}

def Step.prev (h : A.Step B) : (i : ℕ) → A.X i →ₗ[K] B.X i
  | 0 => 0
  | i+1 => B.d i ∘ₗ h.h i

def Hom.comp (g : B.Hom C) (f : A.Hom B) : A.Hom C where
  f i := g.f i ∘ₗ f.f i
  flag i := fun _ _ h => g.flag i (f.flag i h)
  comm _ _ := (g.comm ..).trans (congrArg _ (f.comm ..))

lemma Hom.eq {f g : A.Hom B} (h : ∀ i x, f.f i x = g.f i x) : f = g := by
  have : f.f = g.f := by ext; exact h _ _
  cases f; cases g; cases this; rfl

def Step.Between (h : A.Step B) (f g : A.Hom B) : Prop :=
  ∀ i x, h.prev i x + h.h i (A.d i x) = f.f i x - g.f i x

def Hom.cx (f : A.Hom B) : A.cx.Hom B.cx where
  f i := (f.f i).toAddMonoidHom
  comm := f.comm

def Hom.fil (f : A.Hom B) (p) : (A.fil p).Hom (B.fil p) where
  f i := (LinearMap.codRestrict _
    (f.f i ∘ₗ ((A.flag i).F p).subtype) (fun x => f.flag i x.2)).toAddMonoidHom
  comm i x := Subtype.ext (f.comm i x.val)

def Hom.Good (f : A.Hom B) : Prop :=
  ∀ p, (f.fil p).QI

def Hom.HE (f : A.Hom B) : Prop :=
  ∃ (g : B.Hom A) (u : A.Step A) (v : B.Step B),
    u.Between A.id (g.comp f) ∧ v.Between B.id (f.comp g)

lemma Step.Between.fil {f g : A.Hom B} {h : A.Step B} (k : h.Between f g) (p i) :
    (f.fil p).H i = (g.fil p).H i := by
  ext x
  induction x using Cx.induction with
  | cls x hx =>
    have hd : A.d i x.val = 0 := congrArg Subtype.val hx
    have hy := k i x.val
    rw [hd, map_zero, add_zero] at hy
    rw [Cx.Hom.H_cls, Cx.Hom.H_cls, ← sub_eq_zero, ← Cx.cls_sub]
    cases i with
    | zero =>
      exact ((B.fil p).cls_congr (Subtype.ext hy.symm)).trans (B.fil p).cls_zero
    | succ i =>
      apply Eq.trans _ ((B.fil p).cls_d (i := i) ⟨h.h i x.val, h.flag i x.2⟩)
      exact (B.fil p).cls_congr (Subtype.ext hy.symm)

lemma Hom.HE.good {f : A.Hom B} (k : f.HE) : f.Good := by
  obtain ⟨g, _, _, l, r⟩ := k
  intro p i
  have L := l.fil p i
  have R := r.fil p i
  change (A.fil p).id.H i = ((g.fil p).comp (f.fil p)).H i at L
  change (B.fil p).id.H i = ((f.fil p).comp (g.fil p)).H i at R
  rw [Cx.Hom.id_H, Cx.Hom.comp_H] at L R
  have li : Function.LeftInverse _ ((f.fil p).H i) :=
    show Function.LeftInverse ((g.fil p).H i) _ from DFunLike.congr_fun L.symm
  exact ⟨li.injective, fun x => ⟨_, DFunLike.congr_fun R.symm x⟩⟩

lemma Hom.Good.comp {f : A.Hom B} {g : B.Hom C}
    (kg : g.Good) (kf : f.Good) : (g.comp f).Good := by
  intro p
  have h : (g.comp f).fil p = (g.fil p).comp (f.fil p) := rfl
  rw [h]
  exact (kg p).comp (kf p)

lemma incl_zero (A : FCx K) : (A.incl 0).QI :=
  Cx.Hom.qi_of_bijective _ fun i => ⟨Subtype.val_injective,
    fun x => ⟨⟨x, (A.flag i).all x⟩, rfl⟩⟩

lemma Hom.Good.cx {f : A.Hom B} (k : f.Good) : f.cx.QI := by
  apply A.incl_zero.of_comp'
  have h : f.cx.comp (A.incl 0) = (B.incl 0).comp (f.fil 0) := rfl
  rw [h]
  exact B.incl_zero.comp (k 0)

end FCx
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
