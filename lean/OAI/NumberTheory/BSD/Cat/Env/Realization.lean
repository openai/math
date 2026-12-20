module

public import OAI.NumberTheory.BSD.Cat.Env.Over
public import OAI.NumberTheory.BSD.C03.Maps
public import OAI.NumberTheory.BSD.C09.Chart.Defs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.Envelope

open ShaFiniteness Stage Obj

structure Realization (A : AC) {P : Palette A.G} (D : Chart P) where
  obj : P.Expr → A.C.Obj
  link (x : P.Expr) : A.η.Link (obj x) (P.obj x)
  free (x : P.Expr) : TF (obj x)
  degree (x : P.Expr) : A.degree (obj x) = (D.d x).d ⊤
  deg' (x : P.Expr) (U : (P.obj x).Cut) :
    (⟨_, _, link x, free x⟩ : A.Bundle).deg U = (D.d x).extd U
  integral_iff' (x y : P.Expr) (f : P.obj x ⟶ₒ P.obj y) :
    (⟨_, _, link x, free x⟩ : A.Bundle).Integral
      ⟨_, _, link y, free y⟩ f ↔ D.Integral x y f

namespace Realization

variable {A : AC} {P : Palette A.G} {D : Chart P}
variable (R : Realization A D) (x y : P.Expr)

@[implicit_reducible] def bundle (x : P.Expr) : A.Bundle :=
  ⟨R.obj x, P.obj x, R.link x, R.free x⟩

theorem rank : (R.bundle x).rank = (P.obj x).vol := rfl

theorem mass : (R.bundle x).mass = (D.d x).d ⊤ := R.degree x

theorem deg (U : (P.obj x).Cut) :
    (R.bundle x).deg U = (D.d x).extd U :=
  R.deg' x U

theorem good_iff (U : (P.obj x).Cut) :
    (R.bundle x).Good U ↔ (D.d x).reg U := by
  rw [← AC.Bundle.deg_ne_bot, R.deg, Degree.extd_ne_bot]

theorem price {U : (P.obj x).Cut} (h : (D.d x).reg U) :
    (R.bundle x).price U = (D.d x).d U := by
  apply WithBot.coe_eq_coe.mp
  rw [← AC.Bundle.deg_eq _ ((R.good_iff x U).mpr h), R.deg, (D.d x).extd_eq h]

theorem integral_iff (f : P.obj x ⟶ₒ P.obj y) :
    (R.bundle x).Integral (R.bundle y) f ↔ D.Integral x y f :=
  R.integral_iff' x y f

def map {x y : P.Expr} {f : P.obj x ⟶ₒ P.obj y} (hf : D.Integral x y f) :
    R.bundle x ⟶ᵦ R.bundle y :=
  ((R.integral_iff x y f).mpr hf).lift

@[simp] theorem map_fiber {x y : P.Expr} {f : P.obj x ⟶ₒ P.obj y} (hf : D.Integral x y f) :
    (R.map hf).fiber = f :=
  rfl

def Generates : Prop := AC.Generates R.bundle

end Realization
end OAI.NumberTheory.BSD.Envelope
