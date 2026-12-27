module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx.Gen
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx.Ramp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx.Plan
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx.Access

/-!
# Transfer for boxes

Uniform price at the tariff supplied by the angular packet theorem.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx

open Row Model P2
open BSD.P2.Count (Scale)
open scoped NumberField

/-- The criterion works at this uniform tariff. -/
def Covers (t : Model.Tariff) : Prop :=
  ∀ {F : Level} {m : Menu Tick} {σ : Scale} {s : Finset (FPlace F)} (_ : s.Nonempty)
    {X : m.rig (𝓞 F)} {x : Trail σ s X} {y : Wagon s X.shape} (_ : Fit x y)
    {D : Model.Shade F} {c : Count.Coords σ} {B : FreqBox} {P : ℕ+ → Ramp B}
    {M : Radix σ}
    (_ : Sharpens P) (_ : DeepBox s B M) (_ : BoxTape D c P M y)
    {H : ℝ} (_ : Generators D.K H),
    Gen x (t.price D H B c.volume M.width)

theorem exists_covers : ∃ t, Covers t := by
    obtain ⟨t,h⟩ := Packet.angular
    refine ⟨t,?_⟩
    intro F m σ s _ X x y fit D c B P M sharp deep tape H gen
    rw [gen_families]
    exact ⟨y,fit,Pass.box h sharp deep tape gen⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx
