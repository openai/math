module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Seal
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Dies
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Charter
import OAI.NumberTheory.Langlands.LatticeModifications.SunDial
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.StencilCone

/-! Checking the static ink criteria for a well-backed vault -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Florin

open LatticeModifications PIT Supply Cart Wall Filter
open scoped Ac

/-- Bare issuer at an observation with mint policy. -/
structure Minted {B : Bench} {R : Graded B.N Grade}
    (x : Smith (B := B) R) (b : ButtonPass R) : Prop where
  valued (r) : 0 ≤ r → B.rank (x.aux r) = r
  coins (A) : A.Plain → B.rank (x.coin A).carrier = 1 ∧ b A (x.coin A)

lemma Minted.costume {K : Ac.{0}} [Tensor K] {E : Costumer K} {T : Script}
    {x : Costume E T} {a : T.Record} (on : E.On) (h : x.Staffed) :
    Minted (x.issuer a) (x.mint a) where
  valued r hr := (h.rank (E.aux r)).trans (on.aux hr)
  coins _ ha := ⟨(h.rank _).trans (on.rotor _).rank, x.issuer_mint a _ on ha⟩

variable {I : Type} {M : Machine I} {f : Face}
variable {F : Type} [Field F] [NumberField F] (S : FieldSetup F)
variable (x : ∀ i, Smith (M.R i)) (b : ∀ i, ButtonPass (M.R i))
variable (mx : ∀ i, Minted (x i) (b i))

include mx

theorem silverWell {P : Playbill M Idle f} {d}
    (polished : ∃ n, P.Polished f.cone n) (c : Clutch P d)
    (head : P.edict.head = bareHead f)
    (face : P.edict.st.F = f)
    (roles : P.edict.roles = fun _ => Design.roles)
    (pay : ∀ w, f.Sunray w →
      (Nickel.forge (w.height (dims S)) w (fun i _ => b i)).Bright w.path P.edict)
    (safe : ∀ i A v, A ⊆ (P.edict.st.K i).tokens → b i A v →
      P.edict.guard.accepts i (Forge.toCar i v))
    (u : I → Print) :
    (⟨fun i => (design S f).ink (x i), u, d⟩ : Vault (design S f).pattern M).Well P
      f.cone (f.window f) where
  polished := polished
  funds := {
    valued := Eventually.of_forall fun i => (mx i).valued
    paid := by
      refine ⟨fun _ i _ => b i, fun a => ⟨?_, Eventually.of_forall ?_⟩⟩
      · have h := pay _ (f.sun_rays a)
        rw [f.degrees_eq] at h
        exact h
      · intro i cost A chip
        obtain ⟨r, mk⟩ := (mx i).coins A chip.plain
        exact ⟨r, safe i A _ chip.legal mk, mk⟩
  }
  stencil := by
    unfold Edict.stencil
    rw [head]
    refine Lab.Stencil.ext rfl (funext fun a => ?_)
    change f.pack ((1:ℚ) • f.rays a) = f.pack (f.rays a)
    rw [one_smul]
  enters := by
    rw [f.window_route, f.route_self]
    change Lab.Route.Enters _ _ P.edict.head.cone
    rw [head]
    exact .of_maps (fun _ h => h)
  clutch := c
  face := face
  roles := roles
  covers := f.window_covers

open Teller Colors

theorem goldWell {R : Roster} {K : Wall.Shape R} (Q : Counter K f)
    {P : Playbill M Q.Yaw Q.ι} {d}
    (polished : ∃ n, P.Polished Q.footing.cone n) (c : Clutch P d)
    (head : P.edict.head = Q.ledger.heading)
    (face : P.edict.st.F = f)
    (roles : P.edict.roles = fun _ => Design.roles)
    (ok : Q.Healthy)
    {sp : Sparkler M Q.Yaw}
    (pay : sp.Empowers P.edict (f.light (dims S)))
    (u : I → Print) :
    (⟨colored Q x sp, u, d⟩ : Vault (colors S Q) M).Well P
      Q.footing.cone Q.footing.stencil where
  polished := polished
  funds := {
    valued := Eventually.of_forall fun i => (mx i).valued
    paid := by
      refine ⟨fun a i k A v => v = sp.splice (fee Q a) k i A, fun a => ?_⟩
      have h : P.edict.head.live (width Q a) (fee Q a) := by
        rw [head]
        exact ok.open_footing a.val a.property
      exact ⟨pay.bright h le_rfl, Eventually.of_forall fun _ _ _ chip =>
        pay.valid _ _ _ chip.plain chip.legal⟩ }
  stencil := by
    unfold Edict.stencil
    rw [head]
    refine Lab.Stencil.ext Q.ledger.label_zero (funext fun a => ?_)
    change Q.ledger.label ((1:ℚ) • width Q a) ((1:ℚ) • fee Q a) = a.val
    rw [one_smul, one_smul]
    exact Ledger.label_self ..
  enters := by
    change Lab.Route.Enters _ _ P.edict.head.cone
    rw [head]
    exact .of_maps (fun _ h => ok.tube_footing (Q.full_footing.stencil.enters.maps h))
  clutch := c
  face := face
  roles := roles
  covers := Q.full_footing.stencil.covers

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Florin

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open LatticeModifications Place Supply PIT
open scoped Ac
open Filter Cart Wall

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {D ι : Type}
variable {r : x.Forms t} {hp : m.Polished} {n : x.Pages m}
  {R : Roster} {K : Wall.Shape R} {Q : Counter K f}
  {Flt : Fleet B.rates p} {d : Deck U}

open Florin

namespace Arena

variable (c : t.DayRights s l y Flt) (a : Arena x t s U f D ι)
include c

lemma mintedD (i) : Minted (a.mintsD i) (x.dButtons t s i (a.r i)) :=
  .costume c.mood.charter.ready.on
    ((t.charter (x.host i) c.mood.charter).staffed (t.issuer _))

variable {a} in
lemma Trail.mintedEP (k : a.Trail) (i) :
    Minted (k.mintsEP i) (x.epButtons s a.hp i (k.n i)) :=
  .costume c.mood.charter.ready.on (c.mood.charter.staffed (m.issuer a.hp))

end Arena

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
