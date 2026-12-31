module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Lens
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Draws

/-!
# Closure under stage-linear maps
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

open Pebble
variable {E : Point} {A F : Type} [AddCommGroup A] [Module E.R A]
  [AddCommGroup F] [Module E.R F]
variable {ι : Type*}

theorem Draw.close_mem {a : Submodule E.R A} {b : Submodule E.R F}
    {f : A → F} (hf : Draw a b f) {x : A} (hx : x ∈ a)
    {M : Submodule E.R A} {N : Submodule E.R F}
    (step : ∀ y ∈ a, y ∈ M → f y ∈ N) (h : x ∈ E.close M) :
    f x ∈ E.close N := by
  have l : M.comap a.subtype ≤ N.comap (b.subtype.comp hf.lin) :=
    fun y m => step y.val y.property m
  have c := E.close_mono l
  rw [E.close_comap,E.close_comap] at c
  exact c (show (⟨x,hx⟩ : a) ∈ _ from h)

abbrev inks (W : ι → Pebble E A) := fun i => (W i).sub

variable {W : ι → Pebble E A} {W' : ι → Pebble E F} {f : A → F}

theorem Draws.lens (hf : Draws (inks W) (inks W') f)
    (dir : Directed (· ≤ ·) (inks W)) {i} {x} (hx : x ∈ (W i).sub)
    {P} (h : x ∈ (Lens.ofP W P).den) : f x ∈ (Lens.ofP W' P).den := by
  let N := (Lens.ofP W' P).raw
  have step (y) (hy : y ∈ (Lens.ofP W P).raw) :
      (∃ j, y ∈ (W j).sub) ∧ f y ∈ N := by
    refine Submodule.iSup_induction _
      (motive := fun y => (∃ j, y ∈ (W j).sub) ∧ f y ∈ N) hy ?_ ?_ ?_
    · rintro ⟨j,hj⟩ y m
      exact ⟨⟨j, m⟩, (le_iSup (fun k : Subtype P => (W' k.1).sub) ⟨j,hj⟩)
        ((hf j).mem m)⟩
    · exact ⟨⟨i,zero_mem _⟩, by rw [(hf i).zero]; exact zero_mem _⟩
    · rintro x y ⟨⟨j,m⟩,p⟩ ⟨⟨k,n⟩,q⟩
      obtain ⟨l,b,c⟩ := dir j k
      rw [(hf l).add (b m) (c n)]
      exact ⟨⟨l, add_mem (b m) (c n)⟩, add_mem p q⟩
  exact (hf i).close_mem hx (fun y _ m => (step y m).2) h

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
