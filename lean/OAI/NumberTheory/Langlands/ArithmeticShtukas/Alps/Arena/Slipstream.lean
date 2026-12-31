module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.StillNorth
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Greve
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkBase
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Loan

/-!
# Greve becomes an annual test

Pull out through each of the two endpoint winds. For each it suffices
to have selected a page. Upgrade to annual uniform readiness (no
extra trim to worry about on the D word).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena

open scoped Ac
open Filter _root_.Topology LatticeModifications Place Supply PIT

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {B : Backdrop} [QLinear B.N] {p : Nat.Primes} {m : Actual B p}
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape} {g : Foundry B S}
variable {t : Timbral m} {s : g.Shop}
variable {I : Type} {U : UFrame I} {f : Face} {D ι : Type} {x : Rise l y I}
variable {a : Arena x t s U f D ι}

variable {e : Bool} {n : x.Pages m}

def Hushed (h : a.seen e n) {Y} (g : Pulse a.engine Y) :=
  ∀ (o : x.Orbit) z X d, Mark a.old.st z X d → Fits a.old.st X d Y →
    ∀ ε > 0, ∀ᶠ i in U.f, a.EpicCool h o i ε (X i) (d i) (g i)

namespace Greve

open Front
variable {P : Dew a.engine}

/-- Weather vane (annual spin and test). -/
abbrev Vane (x : Rise l y I) := (x.cabin.J → (chart p).Spin) × Tokens × Marker

def Low (a : Arena x t s U f D ι) (j : ℕ) (i : I) (Y) (w : Vane x) :=
  (TestWord a.old.st.F (a.old.st.K i) (radius j) w.2.1 w.2.2 ∧
    Margin a.old.st.F (micro j) w.2.1) ∧
  Disjoint w.2.1 Y ∧ (a.old.st.K i).Before Y w.2.2.word

def front [U.CI] (v : a.Greve P) (h : a.seen e n) : Front a.old.st P where
  clears j i {Y} u := ∀ w, Low a j i Y w →
    a.EpicCool h (fun _ => w.1) i (micro j) w.2.1 w.2.2 u
  gust {y Y m g} ty d j := by
    refine Sluggish.capture (U := U)
      (R := fun q i w => a.EpicCool h (fun _ => w.1) i (micro j) w.2.1 w.2.2 (g q i))
      (E := fun q i => Low a j i (Y q i)) d ?_
    intro k tk ok x low
    exact v _ _ h (fun b i => (x b i).1) _ _ _ (radius_pos j) (micro_pos j) (micro_pos j)
      _ (Y ∘ k) (m ∘ k) (fun i => g (k i)) (fun b i => (x b i).2.1) (fun b i => (x b i).2.2) (ty.comp tk)
      (fun b => (ok b).1) (fun b => (ok b).2) (fun b => (low b).mono fun _ => And.left)
      (fun b => ⟨(low b).mono fun _ d => d.2.1, (low b).mono fun _ d => d.2.2⟩)

theorem hushed [U.CI] (v : a.Greve P) (h : a.seen e n) {Y} {g : Pulse a.engine Y}
    (ok : ∀ j, ∀ᶠ i in U.f, (v.front h).clears j i (g i)) :
    Hushed h g := by
  intro o z X d mx fits ε he
  obtain ⟨R,δ,hδ,ev⟩ := mx.test
  obtain ⟨j,r,m⟩ := tune R _ (lt_min hδ he)
  obtain ⟨wd,se⟩ := le_min_iff.mp m
  filter_upwards [ok j,ev,fits.disj,fits.before] with i k ⟨t,b⟩ di be
  have margin : Margin a.old.st.F (micro j) (X i) := fun s w => by
    obtain ⟨l,k,b⟩ := b s w
    exact ⟨l,k,wd.trans b⟩
  have good : a.EpicCool h o i (micro j) (X i) (d i) (g i) :=
    k (o i,X i,d i) ⟨⟨t.mono r,margin⟩,di,be⟩
  obtain ⟨f,u,t,w⟩ := good
  exact ⟨f,u,t,w.trans se⟩

end Greve

variable [AddCommGroup D]

/-- Release criterion for the blank-fee ballot. -/
def Glee (a : Arena x t s U f D ι) (β : a.Ballot) :=
  ∀ fee Y (g : Pulse a.engine Y), FreePulse a.old.st fee Y →
    a.paper.guard.OK U (Pulse.shot g) →
    Vacant a.old.st a.office.lamp (Pulse.coin g a.office.toViewer) →
    (∀ e, ∃ n, ∃ h : a.seen e n, Hushed h g) →
      (a.edict β).toOrders.Pulses U fee g

theorem Glee.forecast [U.CI] {P : Dew a.engine} {β : a.Ballot} (k : a.Glee β)
    (pages : ∀ e, ∃ n, a.seen e n) (v : a.Greve P)
    (u : Front.Polar a.old.st P a.office.toViewer) :
    ∃ f : Front a.old.st P, f.Success (a.edict β) := by
  obtain ⟨_,e⟩ := pages false
  obtain ⟨_,d⟩ := pages true
  refine ⟨u.front.join ((v.front e).join (v.front d)),?_⟩
  intro fee Y g blank guard ok
  apply k _ _ g blank guard (u.vacant fun j => (ok j).mono fun _ h => h.1)
  intro b
  cases b
  · exact ⟨_,e,v.hushed e fun j => (ok j).mono fun _ h => h.2.1⟩
  · exact ⟨_,d,v.hushed d fun j => (ok j).mono fun _ h => h.2.2⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena
