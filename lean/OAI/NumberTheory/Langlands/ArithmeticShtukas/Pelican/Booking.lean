module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Trolley
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Room.Perch
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Panel
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Crate

/-!
# A booking for two slots

Names a trolley each year (plain and pin). Fixed fees in each slot,
given as ticker coordinates; and a crate for positive comparisons
in X. The seed in Y is a word in the second allocation (joint
layout), which we also view as a word in the main layout.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican

open _root_.CategoryTheory DG LatticeModifications Supply PIT Cuisine Emission Shuttle Galley Podium

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
    {a o : Room K r} {e : Link a o} {M : Type}


structure Terms (M : Type) (a : Room K r) where
  lx : Qty → Prop
  ly : Qty → Prop
  recipe : Recipe a.U (a.raw.lamp a.recd) M

abbrev Terms.trolley (t : Terms M a) (F G : Face) (Ω : M) (v : Aglet a.I) :
    Cache.Trolley (a.perch F G) M :=
  ⟨t.lx,t.ly,t.recipe,Ω,v⟩

set_option backward.isDefEq.respectTransparency.types false in
structure Booking (M : Type) (e : Link a o) (x y : Panel) where
  Ω : M
  left : Terms M a
  right : Terms M o
  moon : a.bow.Y y.F (joint r)
  crate : Crate x.F
  xstop : Unit ⊕ x.F → ℚ
  ystop : Unit ⊕ y.F → ℚ

namespace Booking

variable {x y : Panel} (b : Booking M e x y)

abbrev main : a.bow.Y y.F (big r) := b.moon.enlarge Layout.sub₂

abbrev one :=
  b.left.trolley x.F y.F b.Ω ⟨b.moon.w, b.moon.width⟩

abbrev two :=
  b.right.trolley x.F y.F b.Ω ⟨b.moon.w ∘ e.b.base, b.moon.width⟩

end Booking
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican

