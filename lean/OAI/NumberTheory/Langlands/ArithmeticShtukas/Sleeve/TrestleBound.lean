module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Bronze.Spiral.Alloy.Cargo.Trestle
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Auric.Inertial.Pontoon.PontoonDeck
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Auric.Inertial.Antenna.Receivers

/-! # Cabin boundedness -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve

section

open _root_.CategoryTheory

variable {C D E : TriCat.{0}} {P : Price C} {Q : Price D} {R : Price E} {F : C ⥤ D}

private lemma unwrap {G : D ⥤ E} (d : Q.Display R G) (k : P.MapBounded R (F ⋙ G)) :
    P.MapBounded Q F := by
  obtain ⟨⟨e, s⟩, ⟨m, h⟩⟩ := k
  refine ⟨⟨e, fun _ _ v => d.ge_iff.mp (s.ge v),
    fun _ _ v => d.low_iff.mp (s.low v)⟩, m, fun v => ?_⟩
  exact (d.mass _).symm.trans_le (h v)

private lemma half (h : P.TExact (-1/2) Q.toCuts (-1/2) F) :
    P.Sends Q F 2 := by
  constructor
  · intro t v lo
    exact (Q.high_ge (h.high_n ⌊t⌋ (lo (by linarith [Int.floor_le t])))).weaken
      (by linarith [Int.lt_floor_add_one t])
  · intro t v hi
    exact Q.low_mono (h.low_n ⌈t+1⌉
      (P.low_mono hi (by linarith [Int.le_ceil (t+1)]))) (by linarith [Int.ceil_lt_add_one (t+1)])

end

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

lemma bound [FundingAPI] (u : ℚ) :
    ((p.X.davit w).P I).MapBounded (b.Y.corePrice w) (c.leg u) := by
  refine Price.MapBounded.trans (Q := c.pontoon.dvt.Q) (F := r.DX.Γ w u)
    ?_ (Price.MapBounded.trans ?_ (c.pontoon.dvt.view I).mapBounded)
  · obtain ⟨k, -, h⟩ := (r.DX.taps u).bounded w
    apply unwrap (DMap.shows_one.mp (cmp_shows _ _ _))
    refine Price.MapBounded.of_iso ?_ (r.DX.rx w u).compare.symm
    exact ((p.X.davit w).view I).mapBounded.trans ⟨r.DX.paid w u I, k, h⟩
  · exact ⟨⟨_, half (Db.tExact c.pontoon.cabin.exact c.pontoon.fed.sent)⟩, c.pontoon.bounded⟩

lemma lift (u : ℚ) :
    ∃ J : Enh ((b.h w).X.full (visor (p := p) w)) (b.h w).Y, J.h = c.leg u := by
  refine ⟨((p.Y.ship.flotilla w).bay.skin.strict.enh.comp
    c.pontoon.cabin.rep).comp (r.DX.rx w u).probe.rep, ?_⟩
  erw [DGCat.Obj.comp_h, DGCat.Obj.comp_h, Strict.enh_h,
    (p.Y.ship.flotilla w).bay.skin.strict_h]
  rfl
