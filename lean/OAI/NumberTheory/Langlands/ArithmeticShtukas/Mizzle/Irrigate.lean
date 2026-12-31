module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle.Water
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle.Onyx
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle.Bread

/-!
# Paying on basins
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle

open LatticeModifications Sweep

open Cache DG CategoryTheory Mountain Filter _root_.Topology
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
 {X : Dial}
 {V : Set (Offset S.n F)}

private lemma sluice
    (Y : Dial) (v : X.C.Obj) {q : Y.C.Obj → ℂ} (charge : DialCharge Y q)
    {r : Puddle S → Ripple} (c : ℚ)
    (water : ∀ a ∈ Set.Ioc 0 1,
      ∃ s : ℝ, ∃ g : Puddle S → Set (Nick (Puddle S) X.C Y.C),
        Cistern (Thick V) g ∧ ∀ m, Thick V m → ∀ t ∈ g m,
          r m a (c*a) (((liters m)⁻¹ * s) • q (t.tgt.ob v))) :
    Consistent V r := by
  apply consistent_of_dealt charge c
  filter_upwards [Ioc_mem_nhdsGT (show (0:ℚ) < 1 from zero_lt_one)] with a ha
  obtain ⟨s,g,⟨f,mem,cuts⟩,ok⟩ := water a ha
  have cut := cuts.map (vert Y.C v).h
  exact ⟨s,fun m => (f m).tgt.ob v,fun m pm =>
    ⟨ok m pm _ (mem m pm),fun p => cut.drops pm p⟩⟩

theorem water : WaterAPI where
  Xpool h v w charge := by
    obtain ⟨c,t⟩ := h
    apply sluice _ v charge c
    intro a ha
    obtain ⟨s,r⟩ := (t a ha).rate
    exact ⟨s,_,(t a ha).T,fun m pm _ mem => ⟨ha.1,_,mem,congrArg (· • _) (r m pm)⟩⟩
  Ypool h v w charge := by
    obtain ⟨c,t⟩ := h
    apply sluice _ v charge c
    intro a ha
    obtain ⟨s,r⟩ := (t a ha).rate
    exact ⟨s,_,(t a ha).S,fun m pm _ mem => ⟨ha.1,_,mem,congrArg (· • _) (r m pm)⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle
