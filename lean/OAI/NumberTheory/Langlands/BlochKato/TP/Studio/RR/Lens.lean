module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Negative

/-!
Quotient by a generated denominator.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR


open Pebble

variable {E : Point} {A : Type} [AddCommGroup A] [Module E.R A]
  {B : Type} [AddCommGroup B] [Module E.R B]

theorem send_eq_bot [Clear E B] (f : A →ₗ[E.R] B) (x : Pebble E A) :
    send f x = ⊥ ↔ x.sub ≤ f.ker := by
  rw [← le_bot_iff, ← sub_le, sub_send, Submodule.map_le_iff_le_comap]
  rfl

/-- A raw denominator. -/
structure Lens (E : Point) (A : Type) [AddCommGroup A] [Module E.R A] where
  raw : Submodule E.R A

namespace Lens

variable {M N : Lens E A}

def den (M : Lens E A) := E.close M.raw
abbrev Q (M : Lens E A) := A ⧸ M.den

instance (M : Lens E A) : Clear E (A ⧸ M.den) := clear_quot _ (E.close_close _)

def proj (M : Lens E A) : A →ₗ[E.R] M.Q := M.den.mkQ

theorem ker (M : Lens E A) : M.proj.ker = M.den := Submodule.ker_mkQ _

theorem dead (M : Lens E A) {x : Pebble E A} (h : x.sub ≤ M.den) : send M.proj x = ⊥ := by
  rwa [send_eq_bot,ker]

def lift (M : Lens E A) (f : A →ₗ[E.R] B) (h : M.den ≤ f.ker) : M.Q →ₗ[E.R] B :=
  M.den.liftQ f h

theorem lift_ap (M : Lens E A) (f : A →ₗ[E.R] B) (h : M.den ≤ f.ker) (a) :
    M.lift f h (M.proj a) = f a := rfl

def further (h : M.den ≤ N.den) : M.Q →ₗ[E.R] N.Q :=
  M.lift N.proj (by rwa [ker])

theorem further_ap (h : M.den ≤ N.den) (a) : further h (M.proj a) = N.proj a := rfl

theorem further_comp (h : M.den ≤ N.den) : (further h).comp M.proj = N.proj :=
  LinearMap.ext fun a => further_ap h a

theorem send_further (h : M.den ≤ N.den) (x : Pebble E A) :
    send (further h) (send M.proj x) = send N.proj x := by rw [← send_comp,further_comp]

variable {ι : Type*}

def ofP (u : ι → Pebble E A) (P : ι → Prop) : Lens E A :=
  ⟨gen fun i : Subtype P => u i.1⟩

variable {u : ι → Pebble E A} {P : ι → Prop}

theorem mem {i} (h : P i) : (u i).sub ≤ (ofP u P).den :=
  (le_gen (fun j : Subtype P => u j.1) ⟨i,h⟩).trans (E.le_close _)

theorem dead_of {i} (h : P i) : send (ofP u P).proj (u i) = ⊥ := dead _ (mem h)

theorem minimal {V : Submodule E.R A} (hc : E.close V = V)
    (h : ∀ i, P i → (u i).sub ≤ V) : (ofP u P).den ≤ V :=
  (E.close_mono (gen_le (fun j : Subtype P => u j.1) (fun j => h j.1 j.2))).trans hc.le

theorem below (h : ∀ i, P i → send M.proj (u i) = ⊥) : (ofP u P).den ≤ M.den :=
  minimal (E.close_close _) (fun i hi => by rw [← ker, ← send_eq_bot]; exact h i hi)

theorem mono {R} (h : ∀ i, P i → R i) : (ofP u P).den ≤ (ofP u R).den :=
  below (fun i hi => dead_of (h i hi))

theorem negative [Clear E A] [Clear E B] {v : ι → Pebble E B}
    (ne : ∃ i, P i) :
    Negative u v (ofP u P).proj.ker (ofP v P).proj.ker := by
  obtain ⟨i,w⟩ := ne
  let : Nonempty (Subtype P) := ⟨i,w⟩
  rw [ker,ker]
  exact (negative_gen (s := fun j : Subtype P => u j.1)
    (t := fun j => v j.1) (fun _ => Match.atom _)).close

end Lens
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
