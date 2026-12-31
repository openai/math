module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHSum

/-!
# Reindexing hyperfinite sums

For an index set varying along the sequence, as occurs e.g. for seam tile
indices, reindex the sum on naturals to apply estimate lemmas stated with
fixed type. A nonemptiness requirement on the whole type at *every*
sequence index (not the summation set) is natural for internal families.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
public section
noncomputable section

section
variable {I : Type*} [Nonempty I]

@[expose] def enumFin (s : Finset I) (n : ℕ) : I :=
  if h : n < s.card then s.equivFin.symm ⟨n, h⟩ else Classical.ofNonempty

theorem enumFin_mem {s : Finset I} {n : ℕ} (hn : n ∈ Finset.range s.card) :
    enumFin s n ∈ s := /-impl-/ by
  rw [enumFin, dite_eq_left (Finset.mem_range.mp hn)]
  exact Subtype.property _

theorem sum_enumFin {E : Type*} [AddCommMonoid E] (s : Finset I) (f : I → E) :
    ∑ i ∈ s, f i = ∑ n ∈ Finset.range s.card, f (enumFin s n) := /-impl-/ by
  rw [← Fin.sum_univ_eq_sum_range (fun n => f (enumFin s n)), ← s.sum_attach]
  exact Fintype.sum_equiv s.equivFin _ _ fun i => by
    simp [enumFin]

end

variable {I : ℋ Type*} [∀ [Cur], Nonempty I] {s : ℋ (Finset I)}

variable {E : ℋ Type*} [∀ [Cur], SeminormedAddCommGroup E] {f : ℋ (I → E)}

namespace Gauge.Dom
variable {G : Gauge}

theorem dhsum {w : ℋ (I → ℝ)}
    (h : ∀ i : ℋ I, Ev (i ∈ s) → G.Dom (f i) (w i)) :
    G.Dom (∑ i ∈ s, f i) (∑ i ∈ s, |w i|) := /-impl-/ by
  conv => lhs; ext; rw [sum_enumFin]
  conv => rhs; ext; rw [sum_enumFin]
  exact hsum (fun n hn => h _ (hn.mono enumFin_mem))

theorem dhsum_card {w : ℋ ℝ}
    (h : ∀ i : ℋ I, Ev (i ∈ s) → G.Dom (f i) w) :
    G.Dom (∑ i ∈ s, f i) (s.card * w) := /-impl-/ by
  apply (dhsum (w := fun _ => w) h).mono
  evt []
  rw [Finset.sum_const, nsmul_eq_mul, abs_mul, abs_mul, abs_abs]

end Gauge.Dom

namespace Scale

variable {K : Scale} {a b : ℝ}

theorem Bd.dhsum (hs : K.Bd a (s.card : ℋ ℝ))
    (h : ∀ i : ℋ I, Ev (i ∈ s) → K.Bd b (f i)) :
    K.Bd (a + b) (∑ i ∈ s, f i) := /-impl-/ by
  exact of_dom_bd (.dhsum_card fun i hi => (h i hi).dom) (hs.mul (K.pow_mag b).bd)

theorem Negl.dhsum (hs : K.Modt (s.card : ℋ ℝ))
    (h : ∀ i : ℋ I, Ev (i ∈ s) → K.Negl (f i)) :
    K.Negl (∑ i ∈ s, f i) := /-impl-/ by
  obtain ⟨a, hs⟩ := hs
  intro b
  exact (hs.dhsum fun i hi => h i hi (b - a)).mono (add_sub_cancel ..).le

end Scale

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
