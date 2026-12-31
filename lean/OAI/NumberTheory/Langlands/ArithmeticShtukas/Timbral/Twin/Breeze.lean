module

public import OAI.NumberTheory.Langlands.Sill
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Twin.Turbine
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Greve
import OAI.NumberTheory.Langlands.Cloud.CloudScalar
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Porch

/-! Annual print: a micro coal testing Epic vacancy. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Twin

open CategoryTheory.Langlands
open scoped Ac
open LatticeModifications Place Display Yard Gyro PIT

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} [QLinear B.N] {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {m : Actual B p} {t : Timbral m} {g : Foundry B S}
variable {s : g.Shop} {x : Host l y} (q : t.Twin s x) (w : Height)

open Filter

variable (W : ℝ) {u h v : Grade}

lemma coping_hi (v) : q.coping w true v = q.fleet.rootHiD w v := by
  erw [Yard.Fleet.rootHiD,Yard.Fleet.priceD,Yard.Fleet.markD,
    Yard.Fleet.cameoD,Coat.cameo_pull]
  rfl

lemma coping_lo (v) : q.coping w false v = q.fleet.rootLoD w v := by
  erw [Yard.Fleet.rootLoD,Yard.Fleet.priceD,Yard.Fleet.markD,
    Yard.Fleet.cameoD,Coat.cameo_pull]
  rfl

lemma whisk : (q.E.socket w).Whisk (q.solar w W) :=
  letI := (epLens m x.2).qLinear
  fun X Y => (epLens m x.2).A.scalar_wr_eval w W X Y

lemma block_blot (e : u+h=v) (f : q.Oar h) :
    q.blockage w W u (q.reach w f) = q.fleet.blot w (q.solar w W) e f := by
  subst v
  unfold blockage
  dsimp only
  rw [← gap_eq_bill,sup_assoc,coping_lo,coping_hi,coping_hi]
  rfl

abbrev Entry (h) := Coin q.D.B (q.gearD.v h)

structure Breeze (clock : q.fleet.Hand w) (d : q.Entry h) (loss : ℝ)
    (a : q.fleet.Ash h) : Prop where
  good (i) : (a i).Good q.A.B.rank
  rain : Sparks.AtMost q.fleet.U (fun i => (q.A.socket w).drought (a i) ⊤)
    (gap (q.fleet.rootHiA w h) (q.fleet.rootHiD w h) + loss)
  rows {u v : Grade} (e : u+h=v) {ε α} :
    (∀ᶠ i in q.fleet.U.f, α * q.fleet.shadow w clock e a i ≤ ε/2) →
    α * q.fleet.mist w u v ≤ ε/2 → 0 < α → q.CanRow w W α ε u d

variable [ActionRealization.{0}] [RotorKit.{0,0}]

theorem breeze (supply : Spigot.Supply m.A.op.W.rank)
    {clock} (l : q.fleet.SetTo w clock (q.solar w W))
    {d : q.Entry h} {f : q.Oar h} {loss}
    (r : q.CD.Rep (Car.mk (d ≫ₐ q.D.B.F.map (tLUnit _).inv)) f)
    (ok : (q.ink w).ok f.arr)
    (ch : q.kiln.Charge w q.z (Gyro.ceiling (q.D.eye w) q.CD h) (wax f) loss) :
    ∃ a, q.Breeze w W clock d loss a := by
  obtain ⟨T,E,R,b,ann,c,g,t⟩ := ch
  have e : q.kiln.washed w q.z (Gyro.ceiling (q.D.eye w) q.CD h) = q.fleet.rootHiD w h :=
    q.coping_hi w h
  rw [e] at ann
  obtain ⟨a,k⟩ := q.drive w supply (h := h) (T := T) (E := E) (R := R)
    (f := b) ann
  refine ⟨a,k.good,k.rain,?_⟩
  intro u v e ε α low fog pos
  refine ⟨f,r,ok,?_⟩
  have ht := q.fleet.blot_gloom w (R := R) (F := E ⊗ₒ R)
    (q.whisk w W) e r ok (g := b.nozzle) g
  have t : (q.eye w).map c = q.reach w f := t
  have ht := ht t
  refine le_trans (mul_le_mul_of_nonneg_left
    ((q.block_blot w W e _).trans ht).le pos.le) ?_
  refine (mul_le_mul_of_nonneg_left
    (k.gloom l e (low.mono fun _ h => (le_div_iff₀' pos).mpr h)) pos.le).trans ?_
  rw [mul_add,mul_div_cancel₀ _ pos.ne']
  exact (add_le_add le_rfl fog).trans (add_halves ε).le

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Twin
