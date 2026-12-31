module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.Solid

/-! Solid coefficients closed under positive bicomplex totalization. -/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period

open CategoryTheory

structure Pipe (X : Spc) where
  B {U : Spc} : (U ⟶ X) → Bix
  r {U V : Spc} (u : U ⟶ X) (f : V ⟶ U) : (B u).Hom (B (f ≫ u))
  id {U : Spc} (u : U ⟶ X) (i j : ℕ) (x) : ((r u (𝟙 U)).col i).f j x = x
  comp {U V W : Spc} (u : U ⟶ X) (f : V ⟶ U) (g : W ⟶ V)
    (i j : ℕ) (x) :
    ((r (f ≫ u) g).col i).f j (((r u f).col i).f j x) =
      ((r u (g ≫ f)).col i).f j x

namespace Pipe

variable {S : Site} {X U V : Spc} (p : Pipe X)

@[instance_reducible]
def col (i : ℕ) : Coeff X where
  val u := (p.B u).col i
  r u f := (p.r u f).col i
  laws.r_id u := p.id u i
  laws.r_r u f g := p.comp u f g i

def d (i) : (p.col i).Hom (p.col (i+1)) where
  app u := (p.B u).d i
  natural u f j x := ((p.r u f).comm i j x).symm

@[instance_reducible]
def total : Coeff X where
  val u := (p.B u).total
  r u f := (p.r u f).total
  laws.r_id u _ x := funext fun a => p.id u _ _ (x a)
  laws.r_r u f g _ x := funext fun a => p.comp u f g _ _ (x a)

def proj (n : ℕ) (a : Finset.antidiagonal n) :
    (p.total.term n).Hom ((p.col a.val.1).term a.val.2) where
  app _ := Pi.evalAddMonoidHom _ a
  natural _ _ _ := rfl

variable {u : U ⟶ X} {v : V ⟶ X}

def res (f : V ⟶ U) (e : f ≫ u = v) : (p.B u).Hom (p.B v) where
  col i := (p.col i).res f e
  comm i j x := by subst v; exact (p.r u f).comm i j x

lemma total_res (f : V ⟶ U) (e : f ≫ u = v) :
    p.total.res f e = (p.res f e).total := by subst v; rfl

variable (q : S.Pt X)

@[instance_reducible]
def stalk : Bix where
  col i := (p.col i).stalk S q.x
  d i := (p.d i).stalk S q.x
  d_d i j x := by
    obtain ⟨M,x,rfl⟩ := ((p.col i).colim S q.x j).rep x
    rw [Coeff.Hom.stalk_germ, Coeff.Hom.stalk_germ]
    erw [(p.B _).d_d, map_zero]

def germ (M : S.Nhd q.x) : (p.B M.u).Hom (p.stalk q) where
  col i := (p.col i).germ M
  comm i := (p.d i).stalk_germ _

def spec : (p.stalk q).Hom (p.B q.x) where
  col i := specMap (p.col i) q
  comm i j x := (spec_natural _ (p.d i) q j x).symm

lemma solid_total (h : ∀ i, Solid S (p.col i)) : Solid S p.total where
  disc n := Psh.Discontinuous.of_pi (fun _ => (h _).disc _) (p.proj n)
    (fun _ _ _ => Function.bijective_id)
  qi q := by
    refine spec_qi_of _ q (fun M => (p.germ q M).total) ?_ (p.spec q).total ?_
      ((p.spec q).total_qi (fun i => (h i).qi q))
    · have e : @Eq (Cx.Transitions (fun M : S.Nhd q.x => p.total.val M.u))
          (p.total.germTransitions S q.x)
          (fun f => (p.res f.map f.over).total) :=
        funext fun _ => funext fun _ => funext fun _ => p.total_res ..
      rw [e]
      exact CColim.total _ _ (fun i => (p.col i).colim S q.x)
    · intro M n x
      rw [total_res]
      exact funext fun a => spec_germ (p.col _) q M _ (x a)

end Pipe
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period
