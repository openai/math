module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Tour.Flight
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Bay.Rocket

/-! # Exhibits at the final sample -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open _root_.CategoryTheory DG
open scoped Ac


open _root_.Filter LatticeModifications Supply Rush Place Emission

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {f : Face}

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Backdrop} [QLinear B.N] {g : Foundry B S}
variable {m : Actual B p} {t : Timbral m} {hp : m.Polished} {s : g.Shop}

set_option backward.isDefEq.lazyProjDelta false

namespace Tyrol

open Alps Alps.Rise Teller Wall Lab Venue

variable {M : Model t hp s l y} {T : Rail M f} {n : ℕ}
variable {R : Roster} {D : Wall.Shape R} {Q : Counter D f}
variable {μ : Mist l y t} {x : Channel l y U V}
variable {S₀ : Theme I} {K : Ac.{0}} [Tensor K]
variable {b : Years K S₀} {i : S₀.Pad U}

open Travel Travel.Plot

variable {w : Bool → Wing hp s f x b i} {d : Bronze M f x b i}

namespace Tour

variable {q : Series hp s x Q} {a : Q.dir.desk.Script}
variable (o : Tour T n μ w d q a) {c k : Cabin}

open Wedge Peak

abbrev roost (M : Model t hp s l y) (f : Face) (x : Channel l y U V)
    (c : Cabin) (j : J) :=
  M.stop f (x.isle j) frame c (crown t f (x.isle j) c)

open scoped Classical in
abbrev card (z : f → ℂ) (c : Cabin) (j : J) (α : (stop (x.isle j) c).Reads) :=
  snapBadge ((roost M f x c j).v α) ((roost M f x c j).gen α) z
    (if h : o.Good j then h.bay.royal μ c α a else 0)

variable {z : f → ℂ} {κ : ℝ} (bg : (Budget.mk n a z κ).Good)

include bg
variable {j : J} {o}


lemma Good.royal (h : o.Good j) : h.bay.Royal μ T (Budget.mk n a z κ) :=
  ⟨bg,h.safe,o.post.expedition⟩


omit bg in
lemma Good.card (κ : ℝ) (h : o.Good j) (c : Cabin) :
    o.card z c j = h.bay.tab μ (Budget.mk n a z κ) c (baseCamp f)
      (crown t f (x.isle j) c) := by
  funext α
  unfold Tour.card
  rw [dite_eq_left h]

variable (o)
lemma card_capped (c : Cabin) :
    ∀ᶠ j in V.f, ∀ α, (o.card z c j α).Capped κ := by
  filter_upwards [o.good] with j h
  rw [h.card κ]
  exact (h.royal bg).capped (h.safe.crown_peak o.post.main c).toPort

variable [StripeLaw] [RoofLaw] [MarkerLaw] [OfficeLaw] [BookLaw]

lemma gallery (c : Cabin) :
    ∃ (A : J → Ac.{0}) (v : ∀ j, (stop (x.isle j) c).Reads → Sight (A j)),
      ∀ᶠ j in V.f, Angles (x.isle j) c (v j) ∧ Exhibit κ (v j) (o.card z c j) := by
  have showGood j (h : o.Good j) :
      ∃ (A : Ac.{0}) (v : (stop (x.isle j) c).Reads → Sight A),
        Angles (x.isle j) c v ∧ Exhibit κ v (o.card z c j) := by
    rw [h.card κ]
    exact (h.royal bg).shown (h.safe.crown_peak o.post.main c).toPort
  have showAll j :
      ∃ (A : Ac.{0}) (v : (stop (x.isle j) c).Reads → Sight A), o.Good j →
        Angles (x.isle j) c v ∧ Exhibit κ v (o.card z c j) := by
    by_cases h : o.Good j
    · obtain ⟨A,v,w⟩ := showGood j h
      exact ⟨A,v,fun _ => w⟩
    · obtain ⟨_,a⟩ := o.good.exists
      obtain ⟨A,v,_⟩ := showGood _ a
      exact ⟨A,v,fun k => (h k).elim⟩
  choose A v w using showAll
  exact ⟨A,v,o.good.mono w⟩

variable [Price.InitialAPI] [SealLaw] [Theme.GrowLaw] [BUP.Law]

lemma card_below (c : Cabin) (r : Ruler) :
    ∀ᶠ j in V.f,
      Badge.Below κ (o.card z c j (r.full (stop (x.isle j) c)))
        (o.card z c j (r.thick (stop (x.isle j) c))) := by
  filter_upwards [o.good] with j h
  rw [h.card κ]
  exact (h.royal bg).rocket o.post.main c r

end Tour
end Tyrol
end OAI.NumberTheory.Langlands.ArithmeticShtukas
