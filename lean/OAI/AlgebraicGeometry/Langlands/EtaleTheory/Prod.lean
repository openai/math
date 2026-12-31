module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Adic.Image
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Tower.Exact
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.ShPi
import Mathlib.LinearAlgebra.TensorProduct.Prod

/-! # Binary products and split diagrams -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open Function

variable {ℓ : ℕ}

namespace Tower

/-- A binary biproduct. -/
def SumOf {T U V : Tower ℓ} (p : T.Hom U) (q : T.Hom V) : Prop :=
  ∀ n, Bijective (fun x => (p.app n x, q.app n x))

variable {T U V : Tower ℓ} {p : T.Hom U} {q : T.Hom V} [Fact ℓ.Prime]

lemma SumOf.lim (s : SumOf p q) :
    Bijective (fun x => (p.lim x, q.lim x)) := by
  constructor
  · intro x y h
    injection h with e f
    exact Tower.lim.ext' (fun n => (s n).1 (Prod.ext
      (congrArg (fun a => a.val n) e) (congrArg (fun a => a.val n) f)))
  · rintro ⟨x,y⟩
    have this (n) : ∃ z, p.app n z = x.val n ∧ q.app n z = y.val n :=
      (s n).2 (x.val n,y.val n) |>.imp (fun _ h => Prod.mk.inj h)
    choose z a b using this
    refine ⟨⟨z,?_⟩, Prod.ext (Tower.lim.ext' a) (Tower.lim.ext' b)⟩
    intro n
    apply (s n).1
    dsimp
    rw [← p.comm,← q.comm,a,a,b,b,x.compat,y.compat]

open scoped TensorProduct

lemma SumOf.Q (s : SumOf p q) :
    Bijective (fun x => (p.Q x, q.Q x)) := by
  let e := LinearEquiv.ofBijective (p.lim.prod q.lim) s.lim
  let i : T.Q ≃ₗ[ℚ_[ℓ]] U.Q × V.Q :=
    (LinearEquiv.baseChange _ ℚ_[ℓ] _ _ e).trans (TensorProduct.prodRight ..)
  have a : p.Q.prod q.Q = i.toLinearMap := by
    apply Q_ext
    intro x
    rw [LinearMap.prod_apply,Function.prod,Hom.Q_of,Hom.Q_of]
    change (_,_) = TensorProduct.prodRight ℤ_[ℓ] ℚ_[ℓ] _ _ _
      ((e.toLinearMap.baseChange ℚ_[ℓ]) (1 ⊗ₜ x))
    rw [LinearMap.baseChange_tmul,TensorProduct.prodRight_tmul]
    rfl
  change Bijective (p.Q.prod q.Q)
  rw [a]
  exact i.bijective

omit [Fact ℓ.Prime] in
lemma sumOf_split (a : U.Hom T) (b : V.Hom T)
    (pa : p.comp a = U.id) (pb : p.comp b = 0)
    (qa : q.comp a = 0) (qb : q.comp b = V.id)
    (e : a.comp p + b.comp q = T.id) :
    SumOf p q := by
  intro n
  refine bijective_iff_has_inverse.mpr ⟨fun z => a.app n z.1 + b.app n z.2,
    fun x => congrArg (fun j => j.app n x) e, ?_⟩
  rintro ⟨x,y⟩
  simp only [map_add]
  change ((p.comp a).app n _ + (p.comp b).app n _, (q.comp a).app n _ + (q.comp b).app n _) = _
  rw [pa,pb,qa,qb]
  simp

end Tower

namespace Adic

open CategoryTheory

variable {S : Site} {X Y : Spc} (A B C : Adic ℓ S X)

@[instance_reducible]
def prod : Adic ℓ S X where
  obj n := (A.obj n).prod (B.obj n)
  step n := ((A.step n).comp (Sh.fst ..)).pair ((B.step n).comp (Sh.snd ..))
  killed n p x := Prod.ext (A.killed n p x.1) (B.killed n p x.2)

def fst : (A.prod B).Hom A where
  app _ := Sh.fst ..
  comm _ := rfl

def snd : (A.prod B).Hom B where
  app _ := Sh.snd ..
  comm _ := rfl

variable {A B C}

def Hom.pair (f : C.Hom A) (g : C.Hom B) : C.Hom (A.prod B) where
  app n := (f.app n).pair (g.app n)
  comm n := by
    ext p x
    exact Prod.ext (f.comm_pt n p x) (g.comm_pt n p x)

variable (A B)

def inl : A.Hom (A.prod B) := A.id.pair 0
def inr : B.Hom (A.prod B) := Hom.pair 0 B.id

lemma prod_ses : SES (A.inl B) (A.snd B) :=
  fun _ _ => ⟨fun _ _ e => congrArg Prod.fst e,
    fun x => ⟨fun e => ⟨x.1,Prod.ext rfl e.symm⟩,by rintro ⟨_,rfl⟩; rfl⟩,
    fun x => ⟨(0,x),rfl⟩⟩

variable {A B}

def SumOf (p : C.Hom A) (q : C.Hom B) :=
  ∃ a b, p.comp a = A.id ∧ p.comp b = 0 ∧ q.comp a = 0 ∧ q.comp b = B.id ∧
    a.comp p + b.comp q = C.id

lemma prod_sumOf (A B : Adic ℓ S X) : SumOf (A.fst B) (A.snd B) := by
  refine ⟨A.inl B,A.inr B,rfl,rfl,rfl,rfl,?_⟩
  ext n p x
  exact Prod.ext (add_zero x.1) (zero_add x.2)

namespace SumOf

variable {p : C.Hom A} {q : C.Hom B} (s : SumOf p q)
include s

lemma pt (r) : Tower.SumOf (p.pt r) (q.pt r) := by
  obtain ⟨a,b,pa,pb,qa,qb,e⟩ := s
  refine Tower.sumOf_split (a.pt r) (b.pt r) ?_ ?_ ?_ ?_ ?_
  · exact congrArg (fun f => f.pt r) pa
  · exact congrArg (fun f => f.pt r) pb
  · exact congrArg (fun f => f.pt r) qa
  · exact congrArg (fun f => f.pt r) qb
  · exact congrArg (fun f => f.pt r) e

lemma pull (u : Y ⟶ X) : SumOf (p.pull u) (q.pull u) := by
  obtain ⟨a,b,pa,pb,qa,qb,e⟩ := s
  exact ⟨a.pull u,b.pull u,
    congrArg (fun f => f.pull u) pa, congrArg (fun f => f.pull u) pb,
    congrArg (fun f => f.pull u) qa, congrArg (fun f => f.pull u) qb,
    congrArg (fun f => f.pull u) e⟩
lemma H (i) : Tower.SumOf (p.H i) (q.H i) := by
  obtain ⟨a,b,pa,pb,qa,qb,e⟩ := s
  refine Tower.sumOf_split (a.H i) (b.H i) ?_ ?_ ?_ ?_ ?_ <;>
    simp only [← Hom.comp_H, pa,pb,qa,qb,id_H,Hom.zero_H,← Hom.add_H,e]

lemma image (u : X ⟶ Y) (i) : SumOf (p.image u i) (q.image u i) := by
  obtain ⟨a,b,pa,pb,qa,qb,e⟩ := s
  refine ⟨a.image u i,b.image u i, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [← Hom.comp_image, pa,pb,qa,qb,id_image,Hom.zero_image,← Hom.add_image,e]

lemma bijective : (p.pair q).Bijective :=
  fun n r => s.pt r n

end SumOf
end Adic

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
