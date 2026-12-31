module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sunday
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Flyer
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Actual.Toast
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Parcel
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Charter
import OAI.NumberTheory.Langlands.LatticeModifications.Place.Kernel

/-!
# One flight at an epoch
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
open Filter
open scoped _root_.Topology Ac
open LatticeModifications LatticeModifications.Place Display
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {m : Actual B p} (t : Timbral m)

open Supply
variable [VelocityKit.{0}]
open Lander Costume
variable [QLinear B.N] {g : Foundry B S} (s : g.Shop) {H : Fleet B.rates p}
variable {I : Type} (U : UFrame I) (f : Face)

namespace DayRights

open CategoryTheory.Langlands

variable {t s} (h : t.DayRights s l y H)
variable (x : I → Host l y) (w : I → ℝ) (r : (t.theme x).Records)
variable (z : Vesper.Ends (Host.env x)) (v : I → Venue l y)

abbrev e (w : I → ℝ) (i) := Cloud.normalize (w i)
abbrev job (i) := (x i).1.a
abbrev stop (i) := (x i).2
abbrev pin (i) : (x i).Ends := fun _ => z i
abbrev wv : Host.Venues x := fun j => v j.1
abbrev ad : Host.Posts x := fun j => z j.1

/-- A reserved spool of view representatives. -/
structure Fueling where
  reel (i) : t.Vault (job x i) (stop x i) (e w i)
  ready (i) : (reel i).Ready
  engine (i) : t.Machine h.mood.polished _ _ _ (reel i)
  letters (i) (A : Badges) : Mail h.mood.polished (stop x i) (e w i)
    (g.lib.v (shade (r i) A))
  vista (i A) : (engine i).View _
    ((t.fromSocket _ _ _).palet.comap ((t.issuer (x i)).send s (r i) A) ⊥)
    (letters i A)
  washed (i A) :
    (t.post h.amber.valid _ _ (pin x z i)).wash.s.sp ((t.issuer (x i)).note s (r i) A (e w i)) =
      t.reach _ (job x i) _ _ (letters i A)


lemma fuel (fl : t.Flights h.amber.valid h.mood.polished) :
    Nonempty (h.Fueling x w r z) := by
  choose d rd M k using fun i => fl (job x i) (stop x i) (pin x z i) (e w i)
  choose q view wash using fun i A => k i _ ((t.issuer (x i)).send s (r i) A)
  exact ⟨⟨d,rd,M,q,view,wash⟩⟩

abbrev land := Host.floors x (wv x v)

abbrev fill (m : Actual B p) := m.fill (land x v) (fun j => (r j.1).tray)

variable {h x w r z}

@[instance_reducible]
def jet (k : h.Fueling x w r z) :
    Cruise h.mood.plate (t.castYear s x) (t.winViews s x w) r y where
  J i := (stop x i).J
  W i := (stop x i).V
  target := land x v
  width j := w j.1
  plan j := (fill x r v m j).plan
  scale j := (fill x r v m j).scale
  view := k.letters

lemma docked (k : h.Fueling x w r z) (i) : (jet v k).Docked i :=
  ⟨_, k.ready i, k.engine i, fun _ _ => k.vista _ _⟩


variable (h x w r z)

abbrev yearsCut (i) (a : Sigils) :=
  (t.here (x i)).coin (e w i).property g a (genRed _ ((r i).plan a).val)

abbrev endsCut (i) (a : Sigils) (j : (stop x i).J) :=
  m.coin (e w i).property g a (genRed _ ((fill x r v m ⟨i,j⟩).plan a))

open Showroom

def fare (i) (a : Sigils) :=
  dist ((t.post h.amber.valid (job x i) (stop x i) (pin x z i)).wash.s.sp
      (yearsCut (g := g) x w r i a))
    (sendSub m.A (stop x i).V (e w i)
      ((t.here (x i)).emb.op (g.lib.v a)) (endsCut x w r v i a))

variable {h x w r z}

abbrev splitMail (k : h.Fueling x w r z) (A : Badges) :
    Target x (fun i => e w i) m (fun i => g.lib.v (shade (r i) A)) :=
  fun j => split _ _ _ (k.letters j.1 A) j.2

abbrev bill : (A : Badges) →
    Target x (fun i => e w i) m (fun i => g.lib.v (shade (r i) A)) :=
  fun A j => endsCut x w r v j.1 (shade (r j.1) A) j.2


lemma row_lim (k : h.Fueling x w r z) (i) (A : Badges)
    (hr : (r i).Sound) (sub : A ⊆ (r i).tray.badges) :
    Tendsto (fun j => (jet v k).distErr A ⟨i,j⟩) (stop x i).V.f
      (𝓝 (h.fare x w r z v i (shade (r i) A))) := by
  have a : yearsCut (g := g) x w r i (shade (r i) A) =
      (t.issuer (x i)).note s (r i) A (e w i) :=
    ((t.issuer (x i)).note_coin (t.charter _ h.mood.charter) hr sub (e w i).property).symm
  rw [fare, a, k.washed]
  refine ((t.hub_lim x (splitMail k A) (bill (g := g) v A) i)).congr (fun j => ?_)
  have sound : (fill x r v m ⟨i,j⟩).Sound := autofill_sound _ hr.names
  have b : bill (g := g) (x := x) (w := w) (r := r) v A ⟨i,j⟩ =
      (m.issuer h.mood.polished).note s (fill x r v m ⟨i,j⟩) A (e w i) :=
    ((m.issuer h.mood.polished).note_coin h.mood.charter sound sub (e w i).property).symm
  exact (congrArg _ b).trans
    (arrive_dist _ _ _ (k.letters i A)
      ((m.issuer h.mood.polished).send s (fill x r v m ⟨i,j⟩) A) j).symm

end DayRights
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral

