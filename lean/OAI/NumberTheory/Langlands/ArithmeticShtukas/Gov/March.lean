module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Parade
public import OAI.NumberTheory.Langlands.EmissionGather
public import OAI.NumberTheory.Langlands.LatticeModifications.Travel.Assembly.ByName.SamplePalette

/-!
# Namewise readback assembly
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I M : Type} {J : M → Type} {U : UFrame I} {X : UFrame M}
    {V : ∀ k, UFrame (J k)} {f : (X.bind V).Reindex U}

open Supply Emission

variable {W : Type} {L : Ac.{0}} [Tensor L]

variable {H : Gov g W L} {q : Fuel} {d : District g W I} {e : ∀ k, District g W (J k)}

variable [Serre.Available.{0}] {D : Depot L}

namespace Gov

open Travel

variable {n : ℕ} {x : Palette g.clock U} {y : ∀ k, Palette g.clock (V k)}

def read (f : (X.bind V).Reindex U) (x : Palette g.clock U) (y : ∀ k, Palette g.clock (V k)) :=
  ∀ᶠ k in X.f, readback (f.piece k) x.toRamp (y k).toRamp

abbrev march (H : Gov g W L) (d : District g W I) (e : ∀ k, District g W (J k))
    (n : ℕ) (f : (X.bind V).Reindex U) :=
  Theme.assembly f ⊤ (fun _ => ⊤) (H.bureau.farm U d n)
    (fun k => H.bureau.farm (V k) (e k) n) (read f)


omit [Serre.Available] in
lemma march_connected : (H.march d e n f).Connected :=
  Assembly.ByName.connected (slot := n) (P := d.color U) (P' := fun k => (e k).color (V k))
    (W := fun k x y => x ∘ f.piece k = y) ⟨.rfl, .of_forall (fun _ _ => .rfl), .rfl⟩

end Gov
end OAI.NumberTheory.Langlands.ArithmeticShtukas
