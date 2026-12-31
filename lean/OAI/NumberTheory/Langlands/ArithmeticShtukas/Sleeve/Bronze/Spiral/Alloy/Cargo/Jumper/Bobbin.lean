module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Bronze.Spiral.Alloy.Cargo.Jumper
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Bronze.Spiral.Alloy.Tinsel
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Auric.Inertial.Pontoon.PontoonDeck

/-! # Activating the cutting credential on a tape -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve

open LatticeModifications Emission Reservoir _root_.CategoryTheory
open scoped Water CloudYears
variable [WaterLaw] {K : Ac.{0}} [Tensor K] {ι : Type} {S : Theme ι}
  {A : ι → Cloud} [∀ i, QLinear (A i).C] {U : UFrame ι}

open UpperHalfPlane (I)
open Sweep Cache Mountain
variable [MintLaw] [DG.RoofLaw] [Probe.PricingAPI]
variable {M : Type} [GeneralizedBooleanAlgebra M] [U.CI]
variable {b : Bronze K S A U M}

namespace Bronze.Spiral

namespace Alloy

open Supply PIT DG Probe

variable {a : b.Spiral} {p : b.Socket} (r : a.Alloy p) (w : Width)

namespace Cargo

open Kerf Spindle
variable [Shuttle.TicketLaw]
variable {r w} {c : r.Cargo w} (j : c.Jumper a.t) (v : b.X.V)
  (post : b.X.Post a.s v)

namespace Jumper

abbrev bobbin : CY (r.pull w v post j.f).reel where
  C := (p.X.davit w).Act
  i := (p.X.davit w).enter
  V := (inlay (p := p) w).seed (root w v)
  seed := Iso.refl _
  Γ := r.DX.Γ w a.t
  L := c.pontoon.lower
  spot := j.e.pin (root w v) (r.hot w v post)
  window := c.pontoon.hatch
  fuse := j.fuse

omit [WaterLaw] [MintLaw] [RoofLaw] [PricingAPI] [Shuttle.TicketLaw] in
private lemma waive {C D : Type} [Category.{0} C] [Category.{0} D] (F : C ⥤ D)
    {v : C} {x y : D} {f : x ⟶ F.obj v} {g : F.obj v ⟶ y} {l : x ⟶ y}
    (h : f ≫ g = l) : l = f ≫ F.map (𝟙 v) ≫ g := by
  rw [F.map_id, Category.id_comp, h]

lemma valid : (j.bobbin v post).Valid where
  include_exact := ((p.X.davit w).view I).exact
  full_i := ⟨fun f => ⟨f, rfl⟩⟩
  faithful_i := ⟨fun h => h⟩
  exact_Γ := (r.DX.rx w a.t).probe.exact
  exact_L := c.pontoon.lower_exact
  opens m n f := ⟨c.k.move f, c.k.secure f, c.launch.edge m n f⟩
  rent := waive (r.op w a.t).src.h (j.paid rfl (root w v) post.1 (r.hot w v post))
