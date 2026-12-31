module

public import OAI.NumberTheory.Langlands.Equip
public import OAI.NumberTheory.Langlands.PlacesDefs

/-!
# Uniform residue

Arithmetic uniform-label hypothesis for a sensor query witness.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.SensorSample

open _root_.NumberField

variable {A B F : Type} [Field F] [NumberField F]

/-- Integral observable uniform modulo a prime power. -/
def UniformMod (y : A → 𝓞 F) (w : FinPlace F) (m : ℕ) : Prop :=
  Equip fun a => Ideal.Quotient.mk (w.asIdeal ^ m) (y a)

lemma UniformMod.comp {y : A → 𝓞 F} {w : FinPlace F} {m : ℕ}
    (hy : UniformMod y w m) {f : B → A} (hf : Equip f) :
    UniformMod (y ∘ f) w m :=
  (show Equip ((fun a => Ideal.Quotient.mk (w.asIdeal ^ m) (y a)) ∘ f) from Equip.comp hy hf)

lemma UniformMod.add {y : A → 𝓞 F} {w : FinPlace F} {m : ℕ}
    (hy : UniformMod y w m) (z : B → 𝓞 F) :
    UniformMod (fun p : A × B => y p.1 + z p.2) w m := by
  unfold UniformMod at *
  simp_rw [map_add]
  let e := Equiv.prodCongrLeft fun b =>
    Equiv.addRight (Ideal.Quotient.mk (w.asIdeal ^ m) (z b))
  exact Equip.prod_fst.comp ((Equip.equiv e).comp (hy.prodMap (Equip.equiv (Equiv.refl B))))

lemma UniformMod.add' (z : A → 𝓞 F) {y : B → 𝓞 F} {w : FinPlace F} {m : ℕ}
    (hy : UniformMod y w m) :
    UniformMod (fun p : A × B => z p.1 + y p.2) w m := by
  rw [show (fun p : A × B => z p.1 + y p.2) =
    (fun p => y p.1 + z p.2) ∘ Equiv.prodComm A B from funext fun _ => add_comm ..]
  exact (hy.add z).comp (Equip.equiv _)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.SensorSample
