module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.Pocket

/-! # Kernels for compact coefficients -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.AbSh

variable {S : Site} {T : Site} {A : AbSh S} {A' : AbSh S} {B : AbSh T} {B' : AbSh T}


@[implicit_reducible]
def Arrow.betweenKer (u : A.Arrow B) (v : A'.Arrow B') (f : A.Hom A') (g : B.Hom B')
    (h : v.comp f.arrow = g.arrow.comp u) :
    f.kernel.Arrow g.kernel :=
  u.restrict f.kernel_open g.kernel_open (by
    intro p x hx
    classical
    let s := Pi.single (M := fun q => A.stalk q) (u.base p) x
    have hs : f.arrow.d0 s = 0 := by
      funext q
      change f.app q (s q) = 0
      by_cases he : q = u.base p
      · subst q; simpa only [s,Pi.single_eq_same,AddMonoidHom.mem_ker] using hx
      · unfold s; rw [Pi.single_eq_of_ne he, map_zero]
    have e : (g.arrow.comp u).d0 s = 0 := by rw [← h, comp_d0, hs, map_zero]
    exact (show g.app p (u.app p x) = 0 by
      rw [← (Pi.single_eq_same (M := fun q => A.stalk q) (u.base p) x)]
      exact congrFun e p))

lemma Arrow.betweenKer_square
    (u : A.Arrow B) (v : A'.Arrow B') (f : A.Hom A') (g : B.Hom B') (h) :
    u.comp f.kernelι.arrow = g.kernelι.arrow.comp (u.betweenKer v f g h) :=
  Arrow.ext ((Geom.id_comp _).trans (Geom.comp_id _).symm) (fun _ => .refl _)


lemma Arrow.ext_d0 {u v : A.Arrow B} (hb : u.base = v.base) (h : u.d0 = v.d0) :
    u = v := by
  classical
  rcases u with ⟨b,u,_⟩
  rcases v with ⟨c,v,_⟩
  obtain rfl : b = c := hb
  have : u = v := funext fun p => AddMonoidHom.ext fun x => by
    rw [← Pi.single_eq_same (M := fun q => A.stalk q) (b p) x]
    exact congrFun (DFunLike.congr_fun h _) p
  cases this; rfl

lemma Arrow.cancel_postHom (f : B.Hom B') (hf : ∀ p, Function.Injective (f.app p))
    {u v : A.Arrow B} (h : f.arrow.comp u = f.arrow.comp v) :
    u = v := by
  refine ext_d0 ?_ (AddMonoidHom.ext fun x => f.d0_injective hf (congrArg (·.d0 x) h))
  exact (Geom.comp_id u.base).symm.trans
    ((congrArg Arrow.base h).trans (Geom.comp_id _))

end OAI.NumberTheory.Transcendence.AbSh

open OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Sel.Pocket

variable {S : Site} {T : Bool → Site} {A : Pocket S T} {B : Pocket S T}

@[implicit_reducible]
def Hom.kernel (f : A.Hom B) : Pocket S T where
  U := f.U.kernel
  L v := (f.L v).kernel
  res v := (A.res v).betweenKer _ _ _ (f.res v)

def Hom.kernelι (f : A.Hom B) : f.kernel.Hom A where
  U := f.U.kernelι
  L v := (f.L v).kernelι
  res v := (A.res v).betweenKer_square _ _ _ (f.res v)

end OAI.AlgebraicGeometry.FunctionFieldBSD.Sel.Pocket
