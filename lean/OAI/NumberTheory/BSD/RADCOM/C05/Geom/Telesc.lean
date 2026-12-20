module
public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.Chain

/-! Telescoping in arbitrary additive groups. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.FChain

variable {L V : Type*} [AddCommGroup V]

theorem telesc_add_of_real
    {I : Type*} {s : Finset I} {lo hi : I → L} {a b : L}
    (h : ∀ f : L → ℝ, ∑ i ∈ s, (f (hi i) - f (lo i)) = f b - f a)
    (g : L → V) :
    ∑ i ∈ s, (g (hi i) - g (lo i)) = g b - g a := by
  classical
  have hm : a ::ₘ s.val.map hi = b ::ₘ s.val.map lo := by
    apply Multiset.ext.mpr
    intro x
    rw [Multiset.count_cons, Multiset.count_cons, Multiset.count_map, Multiset.count_map]
    specialize h (fun y => if x = y then 1 else 0)
    rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole, sub_eq_sub_iff_add_eq_add] at h
    apply_fun (Nat.cast : ℕ → ℝ)
    · push_cast
      exact h.trans (add_comm ..)
    · exact Nat.cast_injective
  have hg := congrArg (fun m => (m.map g).sum) hm
  simp only [Multiset.map_cons, Multiset.map_map, Multiset.sum_cons] at hg
  rw [Finset.sum_sub_distrib, sub_eq_sub_iff_add_eq_add]
  exact (add_comm ..).trans hg

variable [PartialOrder L] [BoundedOrder L]

theorem telesc_add (c : FChain L) (f : L → V) :
    ∑ i, (f (c.hi i) - f (c.lo i)) = f ⊤ - f ⊥ :=
  telesc_add_of_real c.telesc f

theorem Refine.telesc_add {c d : FChain L} (r : Refine c d) (j : c.ι) (f : L → V) :
    ∑ i with r.parent i = j, (f (d.hi i) - f (d.lo i)) = f (c.hi j) - f (c.lo j) :=
  telesc_add_of_real (r.telesc j) f

end OAI.NumberTheory.BSD.RADCOM.FChain
