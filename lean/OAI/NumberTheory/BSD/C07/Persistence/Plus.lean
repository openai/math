module

public import OAI.NumberTheory.BSD.Cat.Neutral.Basic
public import OAI.NumberTheory.BSD.Cat.Mat.KLin
public import OAI.NumberTheory.BSD.C07.Persistence.Map
public import OAI.NumberTheory.BSD.C03.Strong.Amp
public import OAI.NumberTheory.BSD.C03.Place.Cylinder
public import OAI.NumberTheory.BSD.Central.Arith.Ext
public import OAI.NumberTheory.BSD.C04.Packet.Relabel
public import OAI.NumberTheory.BSD.Cat.PairCut

/-!
# Maps of arithmetic systems with optional spectator

For persistence of calibrated systems we consider strong extensions where on
slots we can also tensor on the right with a neutral spectator. Thus
slot-objects transfer under one functor, horizontal objects and probes
under another, compatible generically via mixed pairing.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.ArithSys

open ShaFiniteness Stage RankCircuits.EC

/-- Strong extension, optionally followed by right tensor with a neutral. -/
@[ext] structure Plus (S T : ArithSys) where
  base : S.Ext T
  opt : Option T.A.N.Obj

variable {S T : ArithSys}

@[implicit_reducible]
def Ext.plus (e : S.Ext T) : S.Plus T := ⟨e, none⟩

@[implicit_reducible]
def Ext.plusAmp (e : S.Ext T) (N : T.A.N.Obj) : S.Plus T := ⟨e, some N⟩

namespace Plus

@[implicit_reducible]
def F : S.Plus T → AC.Map S.A T.A
  | ⟨e, none⟩ => e.F.toMap
  | ⟨e, some N⟩ => (T.A.nb N).tensRight.comp e.F.toMap

def factor : S.Plus T → ℝ
  | ⟨_, none⟩ => 1
  | ⟨_, some N⟩ => N.vol

variable (f : S.Plus T)

theorem scales : f.F.G.Scales f.factor := by
  rcases f with ⟨e, _ | N⟩
  · exact e.F.G.scales_one
  · have := (T.A.nb N).tensRight_scales.comp e.F.G.scales_one
    rw [mul_one, AC.rank_nb] at this
    exact this

theorem factor_nonneg : 0 ≤ f.factor := f.scales.nonneg

theorem scaling : f.F.G.Scaling := f.scales.scaling

theorem scales_one (h : f.factor = 1) : f.F.G.Scales 1 :=
  h ▸ f.scales

theorem degree : f.F.Degree f.factor 0 := by
  rcases f with ⟨e, _ | N⟩
  · exact e.F.toMap.degree
  · constructor
    intro X
    have := (T.A.nb N).tensRight_degree.degree_obj (e.F.C.obj X)
    rw [AC.rank_nb, AC.mass_nb, e.F.toMap.degree_obj, zero_mul] at this
    rw [zero_mul]
    exact this

theorem linear : f.F.Linear S.k T.k := by
  rcases f with ⟨e, _ | N⟩
  · exact e.linear
  · have l : (T.A.nb N).tensRight.Linear T.k T.k :=
      ⟨T.k.C.tensRight_linear _, T.k.G.tensRight_linear _⟩
    exact l.comp e.linear

theorem linearG : f.F.G.Linear S.k.G.toScalars T.k.G.toScalars := f.linear.G

theorem linearC : f.F.C.Linear S.k.C.toScalars T.k.C.toScalars := f.linear.C

theorem placeLink {v : S.A.Place} {w : T.A.Place}
    (h : f.base.F.toMap.PlaceLink v w) : f.F.PlaceLink v w := by
  rcases f with ⟨e, _ | N⟩
  · exact h
  · exact (w.placeLink_tensRight _).comp h

theorem rat (p) : f.F.PlaceLink (S.rat p) (T.rat p) :=
  f.placeLink (f.base.rat p)

theorem place (p) : f.F.PlaceLink (S.place p) (T.place p) :=
  f.rat _

theorem spot {K : Amb} [NumberField K] {p} (v : Spot K p) :
    f.F.PlaceLink (S.spot v) (T.spot v) :=
  f.placeLink (f.base.spot v)

@[implicit_reducible]
def map (E : Geo) : (S.goodEnv E).Map (T.goodEnv E) where
  F := f.F
  place p := f.place p.val

/-- Pairing: first factor slot-like, second spectator-like. -/
def pairing : (f : S.Plus T) → f.F.G.Pairing f.F.G f.base.F.G
  | ⟨e, none⟩ => e.F.G.pairing
  | ⟨e, some N⟩ =>
      (AddFun.Pairing.tensRight (T.A.nb N).fiber).comp e.F.G.pairing

end Plus

namespace Ext

variable (e : S.Ext T) (N : T.A.N.Obj)

theorem F_plus : e.plus.F = e.F.toMap := rfl
theorem F_plusAmp :
    (e.plusAmp N).F = (T.A.nb N).tensRight.comp e.F.toMap := rfl

@[simp] theorem base_plus : e.plus.base = e := rfl
@[simp] theorem base_plusAmp : (e.plusAmp N).base = e := rfl
@[simp] theorem factor_plus : e.plus.factor = 1 := rfl
@[simp] theorem factor_plusAmp : (e.plusAmp N).factor = N.vol := rfl

theorem pairing_plus : e.plus.pairing = e.F.G.pairing := rfl
theorem pairing_plusAmp :
    (e.plusAmp N).pairing =
      (AddFun.Pairing.tensRight (T.A.nb N).fiber).comp e.F.G.pairing := rfl

end Ext
end OAI.NumberTheory.BSD.ArithSys
