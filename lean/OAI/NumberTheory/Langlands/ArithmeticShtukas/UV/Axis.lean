module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Navigation
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Shutter
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Looking

/-!
# Navigation per axis
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.UV

open LatticeModifications

open PIT Cuisine Tide Supply Emission Projector Anchor Origin
open scoped Ac

variable [Serre.Available.{0}] {K : Ac.{0}} [Tensor K] {I J : Type}
variable {T : Theme I} {T' : Theme J}
variable {x : Years K T} {y : Years K T'}
variable {U : UFrame I} {V : UFrame J} {b : U.Branch V}
variable {k : Calendar x b y}
variable {m : T.Records} {n : T'.Records}
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape} {o : Origin l a}
variable {D : Face} {B : Bay D}

structure Axis (k : Calendar x b y) (o : Origin l a) (B : Bay D)
    (r : Fleet l U (x.viewer m).lamp) (r' : Fleet l V (y.viewer n).lamp) : Prop where
  plug : (k.harbor D m n).Plugged
  nav : Navigation plug
  issue (f) : o.Valid f → Issue plug B.Wide (r f) (r' f)

namespace Axis

variable {r : Fleet l U (x.viewer m).lamp} {r' : Fleet l V (y.viewer n).lamp}
variable (h : Axis k o B r r')

include h

theorem tiled (t : Tiled o n B r') : Tiled o m B r := by
  intro q A _ _ _ w sa
  let u : (k.harbor D m n).Band := ⟨_, fun _ => id, h.plug.whole⟩
  obtain ⟨A',⟨s⟩⟩ := exists_shadow u h.nav.spans A
  have ha : Admits (x.harbor U D m) q A := ⟨_,_,_,sa⟩
  obtain ⟨_,_,_,sa'⟩ := h.nav.admits s ha
  exact (rim s h.plug (h.nav.holds ha)).split
    (fun f i => h.nav.sees (h.issue f i) s ha w _) (t w sa')

theorem sees {E} {u : (k.harbor E m n).Band} {A A' q} (s : Shadow u A A')
    (ha : Admits (x.harbor U D m) q A) (w : B.Wide q) (g : (k.harbor E m n).Plugged) (f) (i : o.Valid f) :
    (rim s g (h.nav.holds ha)).sees (cut r q A f) (cut r' q A' f) := by
  rw [← rim_shutter D _ _ h.plug]
  exact h.nav.sees (h.issue f i) _ ha w _

end Axis

end OAI.NumberTheory.Langlands.ArithmeticShtukas.UV
