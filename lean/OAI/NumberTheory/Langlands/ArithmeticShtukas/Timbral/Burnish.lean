module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.CrateTender
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Twin.Aboard
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Postage
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.Glove

/-!
# Guarded sparks
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral

open scoped Ac
open LatticeModifications LatticeModifications.Place Coat Display Yard Cloud

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {B : Backdrop} [QLinear B.N] {p : Nat.Primes} {m : Actual B p}

section

open Mitten

variable (t : Timbral m) (v : t.Valid)
variable (a : Band (chart p)) (c : Cabin) {X : (t.root a c).armor.B.N}

abbrev Guarded (w : ℝ) (x : Spigot X) :=
  Guard (Y := X) (t.back a) (v.valid _) w x

lemma guarded_ok (w : ℝ) {x : Spigot X} (h : t.Guarded v a c w x) :
    (t.medium v a c w).ok ((t.root a c).armor.B.F.map x.val) := by
  intro z
  obtain ⟨ys,⟨f,g,_⟩,_⟩ := h (.id c.V) z
  have k := g.rel.print
  change (t.post v a c z).wash.s.Print w _ at k
  erw [← boat_ep_eq] at k
  exact k

end

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape} {g : Foundry B S}
variable {t : Timbral m} {s : g.Shop} {x : Host l y}

namespace Twin

variable (r : t.Twin s x) (w : Height)

variable {U : r.N} (d : Spigot U) (i : ∀ j, Spigot (r.each U j))

abbrev Guarded :=
  t.Guarded r.valid x.1.a x.2 w d

abbrev Glints :=
  Mitten.Matches (Y := U) (t.post r.valid x.1.a x.2 r.z) w d i

lemma sparks (g : r.Guarded w d) (m : r.Glints w d i) :
    r.fleet.Sparks w U d i := by
  have h := t.guarded_ok r.valid _ _ _ g
  obtain ⟨f,M,e⟩ := m
  let s := fun j => r.A.B.F.map (f j)
  refine ⟨f, funext e, _, ?_, r.fleet.seesA w d.carrier (U ⊗ₒ d.carrier) s⟩
  exact ⟨h, (t.sp_eq_rise_iff r.valid _ _ r.z w h s).mpr M⟩

end Twin
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
