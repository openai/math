module
public import OAI.NumberTheory.Beal.ProbeCalculus.Validity
public import OAI.NumberTheory.Beal.Asymptotic.Iteration

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Filter

variable {ι κ : Type} (u : Ultrafilter ι) {v : Ultrafilter κ}

abbrev Series.pack (L : ι → Series v) : Series (tensor u v) :=
  ⟨fun z => (L z.1).lab z.2⟩

variable {L : ι → Series v}
variable {X : ι → κ → Type}

theorem valid_pack {u : Ultrafilter ι}
    [∀ i j, Finite (X i j)] [∀ i j, AddCommGroup (X i j)]
    {b : ∀ i j, Body ((L i).lab j) (X i j)}
    (h : ∀ᶠ i in u, Valid (L i) (b i)) :
    Valid (Series.pack u L) (fun z => b z.1 z.2) := by
  intro ε hε
  exact (h.mono fun _ hi => hi ε hε : ∀ᶠ i in u, ∀ᶠ j in v, Good (b i j) ε)

end OAI.NumberTheory.Beal.ProbeCalculus
