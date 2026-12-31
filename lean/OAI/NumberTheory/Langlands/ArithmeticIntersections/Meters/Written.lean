module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Ink
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Echo
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Tone

/-!
# Small-description condition on clips
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Measurements Epoch

variable [VerticalSystem]
variable {X Y : ℕ → Type} [∀ s, Finite (X s)] [∀ s, Finite (Y s)]

def Written (p : ℕ) [Fact p.Prime] (x : (a : Ear p) → a.r.Clip X) : Prop :=
  ∀ s, Ink p s fun a => x a s

namespace Written

variable {p : ℕ} [Fact p.Prime]

lemma pull {x : (a : Ear p) → a.r.Clip X} (h : Written p x)
    (f : ∀ s, Y s ≃ X s) :
    Written p fun a => Epoch.pull f (x a) :=
  fun s => (h s).pull (f s)

lemma both {x : (a : Ear p) → a.r.Clip X} {y : (a : Ear p) → a.r.Clip Y}
    (h : Written p x) (k : Written p y) :
    Written p fun a => bothClip (x a) (y a) :=
  fun s => ((h s).pull Prod.fst).sup ((k s).pull Prod.snd)

variable {I : Type} [Finite I]

lemma family {Z : I → ℕ → Type} [∀ i s, Finite (Z i s)]
    {x : ∀ i, (a : Ear p) → a.r.Clip (Z i)}
    (h : ∀ i, Written p (x i)) :
    Written p fun a => Epoch.family fun i => x i a :=
  fun s => Ink.join (fun i => (h i s).pull (fun w : (∀ i, Z i s) => w i))

lemma echo (I : Type) [Finite I]
    {x : (a : Ear p) → a.r.Clip X} (h : Written p x) :
    Written p fun a => Epoch.echo I (x a) :=
  family fun _ => h

lemma wind (P : Spool)
    {x : (a : Ear p) → a.r.Clip X} (h : Written p x) :
    Written p fun a => Epoch.wind P (x a) :=
  fun s => Ink.join (fun i => (h s).pull (fun w : (P.index s → X s) => w i))

lemma heat (t : ℝ) : Written p fun a => a.r.heat (X := X) t :=
  fun _ => Ink.heat t

lemma oven (S : Shelf I) (t : I → ℝ) :
    Written p fun a => a.r.oven S t :=
  (family fun d => heat (t d)).pull (Shelf.Plot.std S).see

lemma belt (B : Belt I) (A : Lab finiteKit)
    {x : I → (a : Ear p) → a.r.Clip (fun _ => A)}
    (h : ∀ i, Written p (x i)) :
    Written p fun a => Epoch.belt B A fun i => x i a :=
  (family fun d => (h d).wind (B.spool d)).pull (B.plot A).see

variable [TestAPI]

lemma physical (x : Reading) (σ m h) :
    Written p fun a => a.r.physical a.e x σ m h := by
  intro s
  exact (Ink.heat m).sup (Ink.test (fun e => x.radio (e.ang _)) (fun _ => x.radio_valid _)
    (isDepth_peak (σ s) x.a x.b m h))

lemma cube (x : Story.Cube) (m h) :
    Written p fun a => a.r.cube a.e x m h :=
  fun s => (Ink.heat m).sup (Ink.test (fun e => x.radio (e.ang _)) (fun _ => x.radio_valid _)
    (isDepth_peak (rise s) x.a x.b m h))

lemma tone (x : Story.Cube) {J} (m h) (d : Drawer J) :
    Written p fun a => a.r.tone a.e x m h d := by unfold Epoch.tone; exact cube _ _ _

end Written
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
