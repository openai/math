module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Postage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.InsertAvail
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WAtom.Macro
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOpSingle

/-!
# Short-edge transport operations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short
open P2 Common SharedCat BSD.Bound Filter

variable {α β I : Type} {u : α → ℝ}

abbrev post (w : Wrd Unit) (x : I) := w.reaxis (fun _ => x)

def Ends.key (o : Ends I) (E : Edge u) (i : α) : WKey I :=
  .edge o.x o.y ⟨E.s i,E.nonneg i⟩

/-- A transport operation with small fee. -/
structure Courier (w : α → Wrd Unit) (o : Ends I) (E : Edge u) where
  green : E.Green
  p : Ctrl u Pole
  nonneg : 0 ≤ p
  apart (i) : P2.apart (p i) Pole.H
  fly (i) : WOp (post (w i) o.x) (post (w i) o.y)
  single (i) : (fly i).Single (o.key E i)
  avail (i) : (fly i).Avail
  cost (i) : (fly i).cost = LegTwist.unary o.x (p i)
  mat (i ℓ g) : (fly i).mat ℓ g = (w i).coeff.act ℓ (g o.y / g o.x)

variable {w z : α → Wrd Unit} {o : Ends I} {E : Edge u}

namespace Courier

def Light (C : Courier w o E) : Prop := mass C.p ≤ E.ε


def comp (C : Courier w o E) (r : β → α) : Courier (w ∘ r) o (E.comp r) :=
  ⟨fun _ => C.green _,sub r C.p, fun _ => C.nonneg _, fun _ => C.apart _,
    fun i => C.fly (r i), fun _ => C.single _, fun _ => C.avail _,
    fun _ => C.cost _, fun _ => C.mat _⟩

lemma Light.comp {C : Courier w o E} (h : C.Light) (r : β → α) :
    (C.comp r).Light := fun _ => h _

def tensor (C : Courier w o E) (D : Courier z o E) :
    Courier (fun i => w i * z i) o E where
  green := C.green
  p := C.p + D.p
  nonneg := add_nonneg C.nonneg D.nonneg
  apart i := by
    rw [Pole.apart_def]; intro x
    rcases C.apart i x with h|h
    · simpa [h] using D.apart i x
    · exact .inr h
  fly i := (C.fly i).tensor (D.fly i)
  single i := (C.single i).tensor (D.single i)
  avail i := (C.avail i).tensor (D.avail i)
  cost i := by simp [WOp.cost_tensor,C.cost,D.cost]
  mat i ℓ g := by rw [WOp.mat_tensor,C.mat,D.mat]; rfl

lemma betti (C : Courier w o E) (i : α) (ℓ : Nat.Primes) (g : I → GQ)
    (h : gaussChar (g o.x / g o.y) = 1) (s t : Cut ℝ) :
    (WAtom.bettiOut (post (w i) o.y) o.y t).mat ℓ (g o.y) * (C.fly i).mat ℓ g =
      (WAtom.bettiOut (post (w i) o.x) o.x s).mat ℓ (g o.x) := by
  have h' : gaussChar (g o.y / g o.x) = 1 := by
    rw [← inv_div, map_inv,h, inv_one]
  rw [C.mat,WAtom.bettiOut_mat,WAtom.bettiOut_mat,
    WW.coeff_act_reaxis, WW.coeff_act_reaxis]
  erw [← map_mul ((WW.coeff (w i)).act ℓ)]
  rw [ArchSector.ofRep_div, ArchSector.reflect, ite_eq_left h', one_mul]

end Courier

/-- Arbitrarily little of the ε-budget. -/
def CanSend (u : α → ℝ) (sign : α → Bool) (w : α → Wrd Unit) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ᶠ ε in tiny u, ∀ E : Edge u, E.ε = ε → E.Faces green sign →
    ∀ {I : Type} (o : Ends I), ∃ C : Courier w o E, ∀ i, mass (C.p i) ≤ t * ε i

namespace CanSend
variable {sign : α → Bool}

lemma light (h : CanSend u sign w) (o : Ends I) :
    ∀ᶠ ε in tiny u, ∀ E : Edge u, E.ε = ε → E.Faces green sign →
      ∃ C : Courier w o E, C.Light := by
  filter_upwards [h _ zero_lt_one]
  rintro ε h E rfl hf
  obtain ⟨C,hC⟩ := h E rfl hf o
  exact ⟨C, fun i => (hC i).trans (one_mul _).le⟩

lemma mul (h : CanSend u sign w) (k : CanSend u sign z) :
    CanSend u sign (fun i => w i * z i) := by
  intro t ht
  filter_upwards [h _ (half_pos ht),k _ (half_pos ht)] with ε h k E hE hf I o
  obtain ⟨C,hC⟩ := h E hE hf o
  obtain ⟨D,hD⟩ := k E hE hf o
  refine ⟨C.tensor D, fun i => ?_⟩
  change mass (C.p i + D.p i) ≤ _
  rw [map_add]; linarith only [hC i,hD i]

end CanSend
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short
