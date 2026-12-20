module
public import OAI.NumberTheory.BSD.C02.Contact.Ticket
public import OAI.NumberTheory.HeckeWeil.Prism.Kit.Left
public import OAI.NumberTheory.HeckeWeil.Prism.Ghz
import OAI.NumberTheory.HeckeWeil.Prism.Sale.Soft
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Soft

/-!
# Some Bell moves for estimates on tickets

* `relay`: moving one coordinate, via a GHZ pair cost
* `atom_le`: center-local column map
* Left action by an invertible rational matrix
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Contact

open HeckeWeil Prism T
open scoped Classical

open Real

variable {P : Price Site cold}

lemma ghz_pair (a b : Site) {I : Type} [Fintype I] [Nonempty I]
    (h : ({a,b} : Finset Site).Nonempty) :
    sale P (ghz ℚ h (fun _ : I => 0)) = (dist a b * log (Fintype.card I) : ℝ) := by
  rw [ghz_Fin, width_pair, ExtendedRiemannHypothesis.soft_const, WithBot.coe_zero, zero_add, costEmb_coe]

lemma relay_sale {F G : Feat ℚ} (a b : Site)
    {I : Type} [Fintype I] [Nonempty I]
    (e : F.X ≃ G.X) (msg : F.X → I)
    (read : ∀ ⦃i j⦄, F.v.rel a i j → msg i = msg j)
    (send : ∀ ⦃c i j⦄, F.v.rel c i j → (c = b → msg i = msg j) → G.v.rel c (e i) (e j))
    (s : ∀ i, F.s i = G.s (e i))
    (val : ∀ i, F.val i = G.val (e i)) :
    sale P G ≤ sale P F + (dist a b * log (Fintype.card I) : ℝ) := by
  rw [← ghz_pair a b (P := P) (by simp)]
  refine sale_stamp P _ e msg _ ?_ ?_ val (by simp [s])
  · intro x j h
    obtain ⟨y,hy,rfl⟩ := h a (by simp)
    exact read hy
  · exact fun _ _ _ h k => send h fun hc => k (by simp [hc])

variable {M : Type} [CommRing M] [Algebra ℚ M]

lemma relay {F G : Feat M} (a b : Site)
    {I : Type} [Fintype I] [Nonempty I]
    (e : F.X ≃ G.X) (msg : F.X → I)
    (read : ∀ ⦃i j⦄, F.v.rel a i j → msg i = msg j)
    (send : ∀ ⦃c i j⦄, F.v.rel c i j → (c = b → msg i = msg j) → G.v.rel c (e i) (e j))
    (s : ∀ i, F.s i = G.s (e i))
    (val : ∀ i, F.val i = G.val (e i)) :
    bell P G ≤ bell P F * Bell.cash (dist a b * log (Fintype.card I)) := by
  apply Bell.le_def.mpr
  intro L
  rw [Bell.eval_cash, Bell.eval_bell, Bell.eval_bell]
  exact relay_sale a b (G := L.onF G) (F := L.onF F)
    (Equiv.prodCongr (Equiv.refl _) e) (fun i => msg i.2)
    (fun _ _ h => read h.2) (fun _ _ _ h k => ⟨h.1, send h.2 k⟩)
    (fun i => congrArg (L.s i.1 + ·) (s _)) (fun i => congrArg (L.val i.1) (val _))

lemma abv_le (x : ℚ) : cold.abv x ≤ 1 := by
  change (@ite ℝ (x = 0) (Classical.propDecidable _) 0 1) ≤ 1
  split <;> simp

variable {A : Slot}

lemma atom_le {F G : Packet ℚ A} [Finite F.X] (a : Site)
    (span : F.Spans)
    (read : ∀ ⦃i j⦄, F.v.rel a i j → i = j)
    (send : ∀ ⦃c i j⦄, (c = a → i = j) → G.v.rel c i j)
    (s : ∀ i j, G.s j ≤ F.s i) :
    bell P G ≤ bell P F := by
  cases isEmpty_or_nonempty G.X
  · exact Bell.empty_le isEmptyElim
  let := Fintype.ofFinite F.X
  choose c hc using fun j : G.X => (Submodule.mem_span_range_iff_exists_fun ℚ).mp
    ((span.ge) (Submodule.mem_top : G.val j ∈ (⊤ : Submodule ℚ (A → ℚ))))
  refine Bell.gate_zero a (Equiv.punitProd _) (Equiv.punitProd _) (fun i j => c j i)
    (fun _ _ _ _ _ _ _ _ h => send h) (fun _ _ _ _ h => read h) (fun _ _ => Set.toFinite _)
    ?_ (fun _ _ _ _ _ => (s ..).trans (le_add_of_nonneg_right (shade_nonneg (abv_le _))))
  intro _ j
  rw [finsum_eq_sum_of_fintype]
  exact (hc j).symm

namespace Ticket

variable {R : Room} (m : Matrix A A ℚ) (h : Function.Surjective m.mulVec)

def left (x : Ticket R A) (m : Matrix A A ℚ) (h : Function.Surjective m.mulVec) : Ticket R A :=
  ⟨x.tone.left m, x.rep.left m, x.lot.left h, by rw [Bell.bell_left, bell_rep]⟩

lemma left_of (F : Packet ℚ A) (f : F.Lot cold R.h) :
    (of R A F f).left m h = of R A (F.left m) (f.left h) :=
  Ticket.ext (Bell.bell_left ..).symm

lemma left_shift (x : Ticket R A) (s : ℝ) :
    (x.shift s).left m h = (x.left m h).shift s :=
  Ticket.ext (Bell.left_cash ..)

lemma blend_left (x y : Ticket R A) :
    (x.left m h).blend (y.left m h) = x.blend y := by
  cases x using Ticket.cases
  cases y using Ticket.cases
  rw [left_of, left_of, blend_of, blend_of]
  obtain ⟨_,hn⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp h
  exact Feature.blend_left _ (mul_eq_one_comm.mp hn) (fun _ _ => abv_le _) (fun _ _ => abv_le _)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) _ _ _

end Ticket
end OAI.NumberTheory.BSD.C02.Contact
