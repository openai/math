module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Bronze.Spiral.Alloy.Cargo.Trestle
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.TrestleBound
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Bronze.Spiral.Alloy.TrestleCrate
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Trolley.Friendly.Likeness.Alike
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Sweet.Gaiety

/-!
# Read the operation as effective cargo

Uniformity: one activation for every neighbor of the requested tick.
-/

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
variable {r w} (c : r.Cargo w)

variable (u : ℚ)

abbrev Link :=
  c.leg u ≅ (p.X.davit w).enter ⋙ (r.op w u).src.h

set_option backward.isDefEq.respectTransparency.types false in
structure Jumper where
  f : r.friend w u
  e : r.Piece w u f
  fuse : c.Link u
  paid (tick : u = a.t) (v : (b.h w).seed)
      (post : v.grain.width = b.o.X.width (-a.s)) (hot : (r.cart w).HotX v (r.packet w u)) :
    fuse.hom.app ((inlay (p := p) w).seed v) ≫ (f.lease v hot).iso.hom =
      c.pontoon.lower.map (e.pin v hot).hom ≫ (c.pontoon.hatch (f.cord v hot)).hom

omit [WaterLaw] [MintLaw] [RoofLaw] [PricingAPI] in
private lemma target_eq {C D : Type} [Category.{0} C] [Category.{0} D]
    {F G H : C ⥤ D} (e : G = H) (i : F ≅ G) :
    ∃ j : F ≅ H, ∀ x (a : H.obj x = G.obj x),
      j.hom.app x ≫ eqToHom a = i.hom.app x := by
  subst e
  exact ⟨i, fun x _ => Category.comp_id _⟩

lemma jumper [Shuttle.TicketLaw] [FundingAPI] : Nonempty (c.Jumper u) := by
  obtain ⟨f⟩ := r.amity w u
  obtain ⟨e⟩ := r.piece w u f
  obtain ⟨B, inside, mark⟩ := r.crate w u
  let k := (p.X.ship.flotilla w).bay.skin
  let : Stable ((b.h w).X.full (visor (p := p) w)) :=
    inferInstanceAs (Stable k.carrier)
  have x := p.X.pos.slice I
  have y := p.Y.pos.slice I
  obtain ⟨i, h⟩ := (c.boost e).alike (P := (p.X.davit w).P I)
    (ticket (p := p) (a := a) w) x k.stable ((p.X.ship.sweet w).dc x)
    (by rw [strict]; exact (p.X.davit w).view I) ((p.Y.ship.sweet w).dc y)
    (c.bound u) ((r.earns w).2.boundedS x y ((b.h w).tX.gen.obj (r.packet w u))).1 (c.lift u)
    (fun _ _ _ _ => (p.Y.ship.sweet w).noNeg _ _) B inside
  obtain ⟨j, t⟩ := target_eq
    (H := (p.X.davit w).enter ⋙ (r.op w u).src.h) (by rw [strict]; rfl) i
  refine ⟨⟨f, e, j, fun tick v post hot => ?_⟩⟩
  let z := (inlay (p := p) w).seed v
  have eq : j.hom.app z = i.hom.app z := (Category.comp_id _).symm.trans (t z rfl)
  erw [eq]
  exact h v (by rw [post]; exact mark tick)
