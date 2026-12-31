module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Send
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Times

/-!
# Scalar profile transport
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Studio

open Filter MPoly MvPolynomial

variable {μ : Type}

structure Light (u : Ultrafilter ℕ) (F : GField) (p : Pin) (α : ℕ → K) : Prop where
  desc : ∀ᶠ n in u, α n ∈ F.subfield
  cap_le (ε : ℝ) : 0 < ε → ∀ᶠ n in u, ∀ x : PinPoint, x.abv (α n) ≤ cap n p ε x

def wick (u : Ultrafilter ℕ) : (ℕ → K) →+* Raw μ u where
  toFun α := ↑(fun n => (C (α n) : Poly μ))
  map_zero' := Germ.coe_eq.mpr <| Eventually.of_forall fun _ => map_zero _
  map_one' := Germ.coe_eq.mpr <| Eventually.of_forall fun _ => map_one _
  map_add' _ _ := Germ.coe_eq.mpr <| Eventually.of_forall fun _ => map_add _ _ _
  map_mul' _ _ := Germ.coe_eq.mpr <| Eventually.of_forall fun _ => map_mul _ _ _

variable {u : Ultrafilter ℕ} {F : GField} {p : Pin} {α : ℕ → K}

lemma wick_eq : (wick u α : Raw μ u) = ↑(fun n => (C (α n) : Poly μ)) := rfl

lemma wick_rect : (wick u α : Raw μ u) ∈ rect u 0 1 := by
  classical
  refine mem_rect.mpr (Eventually.of_forall ?_)
  intro n e he i
  change e ∈ (C _).support at he
  have : e = 0 := by
    rw [mem_support_iff, coeff_C] at he
    split at he <;> grind
  simp [this, Nat.factorial_pos]

def shine (u : Ultrafilter ℕ) (α : ℕ → K) : Raw μ u →+ Raw μ u :=
  AddMonoidHom.mulLeft (wick u α)

lemma shine_rect (l h : μ → ℝ) : Sends (shine u α) (rect u l h) (rect u l h) := by
  intro z
  induction z using Germ.inductionOn with | _ z =>
  intro hz
  exact mem_rect (f := fun n => C (α n) * z n) |>.mpr
    ((mem_rect.mp hz).mono fun _ hz => hz.C_mul _)

lemma shine_sprig (a : μ → ℝ) (i x t) :
    Sends (shine u α) (sprig u a i x t) (sprig u a i x t) := by
  cases x
  · exact shine_rect ..
  · exact fun _ hz => jet_mul_left hz _

lemma Light.over (h : Light u F p α) : (wick u α : Raw μ u) ∈ over u F :=
  mem_over.mpr (h.desc.mono fun _ hn => overAt_C hn)

lemma Light.bound (h : Light u F p α) : (wick u α : Raw μ u) ∈ bound u p :=
  mem_bound'.mpr fun _ _ he => (h.cap_le _ he).mono fun _ hn => boundAt_monomial hn 0

variable [Finite μ]

lemma Light.sendBook (hp : Light u F p α) (q : Pin) (l h : μ → ℝ) :
    Sends (shine u α) (book u F q l h) (book u F (p+q) l h) :=
  fun _ hz => mem_book.mpr ⟨over_mul hp.over (book_over hz),
    bound_mul hp.bound wick_rect (book_bound hz), shine_rect _ _ (book_rect hz)⟩

lemma Light.sendLit (hp : Light u F p α) (q : Pin) (a : μ → ℝ) (d : Dial μ) (t) :
    Sends (shine u α) (d.lit u F q a t) (d.lit u F (p+q) a t) := by
  obtain ⟨L,hd⟩ := (d.eventually_over).exists
  refine sends_lit (fun b _ => ?_) (fun _ _ _ _ => shine_sprig ..) hd t
  rw [add_sub_assoc]
  exact hp.sendBook ..

end Studio
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
