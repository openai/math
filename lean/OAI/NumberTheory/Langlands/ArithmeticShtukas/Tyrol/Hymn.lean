module

public import OAI.NumberTheory.Langlands.Credit

/-!
# The epic wage criterion

At the summit of the Rush, we require the prescribed wage function
to be found via both exits to agree on the echoed Actual station.
This definition is the only payment input required at endpoint for
the steady journeys in D.
-/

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
variable {z : Island l y} {Y : Bay M Q z} {μ : Mist l y t} {c k : Cabin}

abbrev goal (hp : m.Polished) (s : g.Shop) (f : Face) (z : Island l y) (e : Bool) :=
  (film hp s l).terminal (depot B) f f (z.T e) z.W

abbrev latch := fun (f : Face) (i : Index) =>
  ({(⟨tempo,f,0⟩ : Card frame).ticket i} : Tray)

/-- The terminal D button. -/
abbrev crown (t : Timbral m) (f : Face) (z : Island l y) (c : Cabin) :=
  ((stop z c).patch t).button (latch f)

/-- The terminal Actual button: records of the pad. -/
abbrev pad (m : Actual B p) (f : Face) (z : Island l y) (e : Bool) :=
  let A : ((m.script S).theme Index).Patch := fun _ => m.ask (z.T e)
  A.button (latch f)

abbrev leaf (m : Actual B p) (f : Face) (z : Island l y) (c : Cabin) (e : Bool) :=
  (stop z c).leafPage (pad m f z e)

abbrev studio (hp : m.Polished) (s : g.Shop) (f : Face) (z : Island l y) (c : Cabin) (e : Bool) :=
  (stop z c).theater hp s frame f (leaf m f z c e)

abbrev echo (hp : m.Polished) (s : g.Shop) (f : Face) (z : Island l y) (c : Cabin) (e : Bool) :
    (goal hp s f z e).C ⟶ (studio hp s f z c e).C :=
  (stop z c).echo hp s frame f (pad m f z e)


abbrev epic (M : Model t hp s l y) (f : Face) (z : Island l y) (c : Cabin) (e : Bool) (τ) :=
  M.epic frame (stop z c) f (crown t f z c) e τ (leaf m f z c e)

abbrev Wages (hp : m.Polished) (s : g.Shop) (Q : Counter D f) (z : Island l y) (e : Bool) :=
  Q.dir.desk.Script → (goal hp s f z e).C.Obj → ℂ

abbrev light (S : FieldSetup F) (f : Face) :=
  f.light (fun _ => S.clock.totalDim)

namespace Bay

abbrev royal (Y : Bay M Q z) (μ : Mist l y t) (c : Cabin) :=
  Y.credit μ c (baseCamp f) (crown t f z c)

/-- Both pullbacks of one witness from the studio. -/
def Hymn (Y : Bay M Q z) (μ : Mist l y t) (e : Bool) (w : Wages hp s Q z e) : Prop :=
  ∀ c, ∃ L : Stall Q (studio hp s f z c e), L.Certified (light S f) ∧
    ∀ a, Q.dir.Eligible a →
      (echo hp s f z c e).collect 1 (L.wage a) = w a ∧
      ∀ τ, (epic M f z c e τ).collect 1 (L.wage a) =
        Y.royal μ c ((stop z c).ep e τ) a

namespace Safe
variable (h : Y.Safe μ T n) (mt : mainTempo.Valid)

omit [Wires.ExtensionKit] [Serre.Available] [Brew] [Blend] [GenericKit] [VelocityKit] in
private lemma latch_eq (f : Face) : latch f = (baseCamp f).tray :=
  funext fun _ => (Finset.image_singleton _ _).symm

include h mt

lemma crown_peak (c : Cabin) :
    (stop z c).TallPort μ f (baseCamp f) (crown t f z c) (peak z) := by
  rw [crown,latch_eq]
  exact h.at_peak h.oxygen mt c


lemma leaf_clear (c : Cabin) (e : Bool) :
    (stop z c).Clear μ f (baseCamp f) (crown t f z c) (peak z) e (leaf m f z c e) := by
  rw [leaf,pad,crown,latch_eq]
  exact h.clears h.oxygen mt c e

lemma pad_tight (c : Cabin) (e : Bool) :
    ((stop z c).side m e).Tight (baseCamp f) (pad m f z e) := by
  rw [pad,latch_eq]
  exact (h.crown_peak mt c).snow.circle h.oxygen e

end Safe
end Bay
end Tyrol
end OAI.NumberTheory.Langlands.ArithmeticShtukas
