module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Ember.Catch
public import OAI.NumberTheory.Langlands.LatticeModifications.EmberDrape

/-! Matching jacket boundaries on EP. -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise

noncomputable section

namespace Ember

open Timbral DayRights

open Filter
open scoped _root_.Topology Ac
open LatticeModifications Place Supply

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {m : Actual B p} {t : Timbral m} {x : Rise l y I}
variable {f : Face} {d : Deck U} {r : x.Forms t} {e : Bool} {n : x.Pages m}


open Flares Yard
open Lander Dust
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop} {H : Fleet B.rates p}

/- PARAMETERS -/
variable (R : t.DayRights s l y H)
variable {w : I → ℝ} (W : Covers x d w)
variable (h : x.Status t f d r) (k : x.PageOK m e d n)

variable (P : Tug m) (o : x.Orbit)

abbrev braidD (s : g.Shop) (r : x.Forms t) (T : I → Tray) :=
  ∀ i, (t.costume s (x.host i)).Jacket (r i) (T i)
abbrev braidA (n : x.Pages m) (T : I → Tray) :=
  ∀ i : x.Rows, (m.costume R.mood.polished s).Jacket (n i) (T i.1)

variable {T : I → Tray}

def linedD (e : Bool) (o : x.Orbit) (D : braidD s r T) (i) (hi : Bool) (z) :=
  wash x.cabin (W.height i) t R.amber.valid _ (x.turns e o i)
    (spool m x.cabin ((g.costumer.ambient (T i)).v z))
    ((D i).lining (W.height i) hi z)

def linedA (A : braidA R n T) (i) (hi : Bool) (z) :=
  load m x.cabin (W.height i)
    (spool m x.cabin ((g.costumer.ambient (T i)).v z))
    (fun j => (A ⟨i,j⟩).lining (W.height i) hi z)

include e in
private lemma same_cost (i : I) {X X' : B.N.op} (eqx : X = X')
    {v v' u u'}
    (k₀ : HEq v v') (k₁ : ∀ j : x.cabin.J, HEq (u j) (u' j)) :
    dist
      (wash x.cabin (W.height i) t R.amber.valid _ (x.turns e o i) (spool m x.cabin X) v)
      (load m x.cabin (W.height i) (spool m x.cabin X) u) =
    dist
      (wash x.cabin (W.height i) t R.amber.valid _ (x.turns e o i) (spool m x.cabin X') v')
      (load m x.cabin (W.height i) (spool m x.cabin X') u') := by
  subst X'
  rw [eq_of_heq k₀, show u = u' from funext fun j => eq_of_heq (k₁ j)]

variable [JacketKit]

lemma fit_cost (D : braidD s r d.tray) (A : braidA R n d.tray)
    (i : I) {Y} (fit : Y ⊆ (d.tray i).kit.tokens) :
    let c := (d.tray i).cell Y
    (dist (linedD R W e o D i false (deg Y)) (linedA R W A i false (deg Y)) =
      dist ((negative R W h e o i).col c) ((positive R W h k P.packs i).col c)) ∧
    (dist (linedD R W e o D i true (deg Y)) (linedA R W A i true (deg Y)) =
      dist (negativeTop R W h e o i c) (positiveTop R W h k i c)) := by
  have eq := Costumer.ambient_deg R.mood.ready.on (h.valid.tray_names i) fit
  have vd := (t.issuer (x.host i)).lining s (r i) (W.height i) (h.tray i) (D i) fit
  have ua := fun j => (m.issuer R.mood.polished).lining s (n ⟨i,j⟩) (W.height i)
    ((k.tray ⟨i,j⟩).trans (h.toArea.tray _).symm) (A ⟨i,j⟩) fit
  exact ⟨same_cost R W o i eq vd.1 (fun j => (ua j).1),
    same_cost R W o i eq vd.2 (fun j => (ua j).2)⟩

include P h k in
theorem boundaries [SprintKit] {Y : I → Tokens} {μ : I → Marker}
    (good : ∀ᶠ i in U.f, Tagged f r Y μ i)
    (heat : Heat R U r n w Y μ)
    (D : braidD s r T) (A : braidA R n T) (tray : T = d.tray) (hi : Bool) :
    Tendsto (fun i =>
      dist (linedD R W e o D i hi (deg (Y i)))
           (linedA R W A i hi (deg (Y i)))
        * w i / denom r μ i) U.f (𝓝 0) := by
  subst T
  have fit : ∀ᶠ i in U.f, Y i ⊆ (d.tray i).kit.tokens := by
    filter_upwards [good] with i g
    rw [← h.tray]; exact g.choose_spec.valid
  cases hi
  · refine squeeze_zero' (.of_forall fun i =>
      div_nonneg (mul_nonneg dist_nonneg (W.pos i).le) (denom_pos ..).le)
      ?_ (overlap R W h k P.packs o good)
    filter_upwards [fit] with i fi
    rw [(fit_cost R W h k P o D A i fi).1]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right dist_nonneg) (W.pos i).le)
        (denom_pos ..).le
  · refine (ignite R W h k P o good heat).congr' ?_
    filter_upwards [fit] with i fi
    rw [(fit_cost R W h k P o D A i fi).2]

end Ember
end
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise
