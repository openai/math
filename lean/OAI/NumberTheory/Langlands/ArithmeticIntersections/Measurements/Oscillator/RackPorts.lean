module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Rack.RackLaws
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Iso

/-!
# Reconfiguring the ports of a rack
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator

open OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {s : Scale} {L : Type}

variable {I J : Type} [Finite I] [Finite J]

def isoPiReindex (e : I ≃ J) (A : J → Bundle s) :
    Iso (.pi A) (.pi (A ∘ e)) where
  slot := Equiv.sigmaCongrLeft (β := fun j => (A j).Slot) e
  wire _ _ := .refl _
  grade _ := rfl
  time _ := rfl
  row k := (Equiv.piCongrLeft (fun j => (A j).Row k) e).symm
  reads _ _ _ := rfl
  score k x := by
    rw [Bundle.score_pi, Bundle.score_pi]
    exact finsum_comp_equiv e (f := fun j => (A j).score k (x j))

def isoPiSum (A : I ⊕ J → Bundle s) :
    Iso (.pi A) (.pi (A ∘ .inl) ⊗ᵦ .pi (A ∘ .inr)) where
  slot := (Equiv.sumSigmaDistrib (fun j => (A j).Slot)).symm
  wire _ := Sum.rec (fun _ => .refl _) (fun _ => .refl _)
  grade := Sum.rec (fun _ => rfl) (fun _ => rfl)
  time := Sum.rec (fun _ => rfl) (fun _ => rfl)
  row k := Equiv.sumPiEquivProdPi (fun j => (A j).Row k)
  reads _ _ := Sum.rec (fun _ => rfl) (fun _ => rfl)
  score k x := by
    simp only [Bundle.score_pair, Bundle.score_pi]
    exact (finsum_sum_type (fun j => (A j).score k (x j))).symm

def isoPiEmpty [IsEmpty I] (A : I → Bundle s) : Iso (.pi A) .one where
  slot := Equiv.equivOfIsEmpty _ _
  wire _ := fun i => Empty.elim i
  grade := fun i => Empty.elim i
  time := fun i => Empty.elim i
  row _ := .ofUnique _ _
  reads _ _ := fun i => Empty.elim i
  score _ _ := by
    rw [Bundle.score_one, Bundle.score_pi]
    exact (finsum_eq_zero_of_forall_eq_zero isEmptyElim).symm

private theorem rack_sum {M : Type*} [CommMonoid M] (f : I ⊕ J → M) :
    ∏ᶠ j, f j = (∏ᶠ i, f (.inl i)) * ∏ᶠ j, f (.inr j) := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  simp only [finprod_eq_prod_of_fintype, Fintype.prod_sum_type]

namespace Rack
variable {R S : Rack s p L}

theorem Same.ports (h : R.Same S) :
    ∃ (a : Iso R.src S.src) (b : Iso R.dst S.dst), ∀ l i y x,
      R.val l i y x = S.val l i (b.row i y) (a.row i x) := by
  cases S with | mk d g =>
  obtain ⟨e, he⟩ := h.symm
  change d.I ≃ R.I at e
  have hg : g = R.cell ∘ e := funext he
  subst g
  refine ⟨isoPiReindex e (fun j => (R.cell j).src), isoPiReindex e
    (fun j => (R.cell j).dst), fun l i y x => ?_⟩
  exact (finprod_comp_equiv e (f := fun j => (R.cell j).val l i (y j) (x j))).symm

theorem join_ports (R S : Rack s p L) :
    ∃ (a : Iso (R.join S).src (R.src ⊗ᵦ S.src)) (b : Iso (R.join S).dst (R.dst ⊗ᵦ S.dst)),
      ∀ l i y x,
      (R.join S).val l i y x =
        R.val l i (b.row i y).1 (a.row i x).1 * S.val l i (b.row i y).2 (a.row i x).2 := by
  let T : Rack s p L := ⟨.pack (R.I ⊕ S.I), Sum.elim R.cell S.cell⟩
  have h : T.Same (R.join S) := ⟨R.span S, fun j => (cell_join R S j).symm⟩
  obtain ⟨a, b, hab⟩ := h.symm.ports
  refine ⟨a.trans (isoPiSum (fun i : R.I ⊕ S.I => (T.cell i).src)),
    b.trans (isoPiSum (fun i : R.I ⊕ S.I => (T.cell i).dst)), fun l i y x => ?_⟩
  rw [hab]
  exact rack_sum (fun j : R.I ⊕ S.I => (T.cell j).val l i (b.row i y j) (a.row i x j))

def src_nil : Iso (nil : Rack s p L).src .one :=
  isoPiEmpty _

def dst_nil : Iso (nil : Rack s p L).dst .one :=
  isoPiEmpty _

end Rack

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator
