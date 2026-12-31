module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Trail.Zephyr
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.EmberDraft

/-! Breeze and mild actual insertion imply low Epic blockage. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open Filter LatticeModifications Place Supply PIT
open scoped Ac _root_.Topology

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {r : x.Forms t} {j : x.Season}
variable {D ι : Type}
variable {a : Arena x t s U f D ι}

open Sparks Flue
namespace Arena
variable {A : I → Tokens} {μ : I → Marker}

namespace Trail
variable {k : a.Trail}


variable {Y : I → Tokens} {g : Pulse a.engine Y} {ν : I → Marker}
variable {R ε : ℝ} {b : k.Lantern Y}

abbrev Check (a : Arena x t s U f D ι) (R) (A : I → Tokens) (μ : I → Marker) :=
  ∀ᶠ i in U.f, TestWord a.old.st.F (a.old.st.K i) R (A i) (μ i)

abbrev Sleet (k : a.Trail) (i : I) (A Y : Tokens) :=
  (k.shore i).mist (a.j.level i) (deg A) (deg (A ∪ Y))

lemma cheap_sleet (s : k.Safety A μ) (t : k.Safety (fun i => A i ∪ Y i) μ) :
    (a.dTariff μ).Cheap (fun i => k.Sleet i (A i) (Y i)) :=
  (t.hi.le.cost.add (t.lo.ge.cost.add t.hi.ge.cost)).add
    (s.hi.ge.cost.add (t.lo.le.cost.add t.hi.le.cost))

abbrev shadow (b : k.Lantern Y) (A : I → Tokens) (i) (j)
    (e : deg (A i) + deg (Y i) = deg (A i ∪ Y i)) :=
  (k.shore i).shadow (a.j.level i) (k.clock i) e (loadAsh b i) j

abbrev Coinage (k : a.Trail) (Y : I → Tokens) := Coins k.engine (fun v => Y v.1)

abbrev Pledges (b : k.Lantern Y) (c : k.Coinage Y) :=
  ∀ᶠ i in k.edict.st.U.f, Exposes (c i) (b i).ray

abbrev Tender (c : k.Coinage Y) (R ε : ℝ) :=
  ∀ᶠ i in k.edict.st.U.f, Mild k.edict.st k.office.lamp i R ε (c i)

variable [VelocityKit.{0}] {c : k.Coinage Y}

private lemma low (m : a.Ground) (w : Aboard k.edict.st k.office.lamp)
    (s : k.Safety A μ) (p : Check a R A μ) (f : Fits a.old.st A μ Y)
    (l : Pledges b c) (v : Tender c R ε) :
    ∀ᶠ i in U.f, ∀ᶠ j in x.cabin.V.f, ∀ e,
      (a.dTariff μ).fee i (shadow b A i j e) ≤ ε := by
  apply (U.eventually_bind (T := fun _ => x.cabin.V)
    (P := fun u => ∀ e, (a.dTariff μ).fee u.1 (shadow b A u.1 u.2 e) ≤ ε)).mp
  have r := m.fits k f
  filter_upwards [k.rows p,r.disj,r.before,s.echo,l,v]
    with u p d before ⟨t,q⟩ l v e
  rw [← m.kit k u] at p
  rw [Bill.fee,← t,← q]
  refine le_trans ?_ (v (A u.1) (μ u.1) p d before)
  apply div_le_div_of_nonneg_right _ ((k.aTariff μ).works u).le
  exact dusk_put (M := k.engine) (i := u) e (k.office.lamp u)
    ((k.shore u.1).A.socket (a.j.level u.1)).fit (w.full u).toGood.wr l

lemma Breezy.cool (h : k.Breezy g ν b)
    (m : a.Ground) (ice : a.Permafrost) (w : Aboard k.edict.st k.office.lamp)
    (y : a.old.st.Subzero Y ν) (p : Check a R A μ) (f : Fits a.old.st A μ Y)
    (pos : 0 < ε) (l : Pledges b c) (v : Tender c R (ε/2)) :
    ∀ᶠ i in U.f, a.EpicCool k.seen k.spin i ε (A i) (μ i) (g i) := by
  obtain ⟨_,_,h⟩ := h
  have a₀ : a.old.st.Subzero A μ := ⟨R,p⟩
  have s := k.safety m ice a₀
  have t := k.safety m ice (chill_union a₀ y f)
  filter_upwards [low m w s p f l v, h, f.disj, cheap_sleet s t _ (half_pos pos)]
    with i low h d z
  let e := (deg_union d).symm
  exact h.rows e (low.mono fun _ low => by rw [div_mul_eq_mul_div]; exact low e)
    (by rw [div_mul_eq_mul_div]; exact z) (div_pos ((a.dTariff μ).pos i) ((a.dTariff μ).works i))

end Trail
end Arena
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
