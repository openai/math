module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Sap.Drop
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Perch.Listed
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Cart
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Voucher

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium
open _root_.CategoryTheory LatticeModifications Supply PIT Emission Cuisine Stereo DG Cache

namespace Sap
variable {M : Type}
variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {I : Type} {L : Theme I} {x : Years K L} {U : UFrame I}
  {F G : Face} {m : L.Records} {h : Perch x U F G m}

abbrev peelDrops (op : Nick M h.X h.X) (D : Stand.Gleaner x U m) (p : h.tX.Packet)
    (W : Qty → Prop) := Drops (h.run ⋙ h.j.h) (fun n => natH (op.cash n))
    D.metal (Stand.see h.ex U F m D p) (fun v => W v.grain.width)

def Yields (c c' : Trolley h M) (op op' : Nick M h.X h.X) : Prop :=
  ∃ (R : Base (h.run ⋙ h.j.h) op.src.h (fun v => v.grain.width))
    (R' : Base (h.run ⋙ h.j.h) op'.src.h (fun v => v.grain.width))
    (b : Twist (h.run ⋙ h.j.h) op.src.h op'.src.h),
  ∀ D : Stand.Gleaner x U m, D.Good 1 → ∀ (p : h.tX.Packet) (W : Qty → Prop),
    (∀ v : h.seed, W v.grain.width → c.HotX v p) →
    (∀ v : h.seed, W v.grain.width → c'.HotX v p) →
    ∃ (d : peelDrops op D p W) (d' : peelDrops op' D p W),
      Carries R b (fun n => natH (op.cash n)) d' ∧
      Carries R' b.symm (fun n => natH (op'.cash n)) d

def Qualified {t : Twin} {h : Perch x U t.fx t.fy m}
    [GeneralizedBooleanAlgebra M] (c : Trolley h M) (op : Nick M h.X h.X) : Prop :=
  ∃ p s σ r Ω l q, ∃ a : h.Hull M,
    c = h.cart σ r Ω l ∧ h.Listed p s σ r ∧ h.Moon l ∧ c.HotY q ∧
    Nonempty (c.Voucher a) ∧ Nonempty (op.pre h.j ≅ a.T q)

end Sap

class SapLaw : Prop where
  yields
    {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I : Type} {L : Theme I} {x : Years K L} {U : UFrame I}
    {t : Twin} {m : L.Records} {h : Perch x U t.fx t.fy m}
    {M : Type} [GeneralizedBooleanAlgebra M]
    {c c' : Trolley h M} {op op' : Nick M h.X h.X} :
    Sap.Qualified c op → Sap.Qualified c' op' → Sap.Yields c c' op op'

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium
