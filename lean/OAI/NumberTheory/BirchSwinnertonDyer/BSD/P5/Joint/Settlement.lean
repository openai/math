module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint.Admission
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint.Basket.Accurate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DResults

/-! Joint calibration on a slot. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory P3 P3.Vol

open Delta P4 P4.Invariant Basket
open scoped TensorProduct

attribute [-simp] End.one_def End.mul_def

variable {Y : Primary} {p : Nat.Primes} {s : Setting}
variable {N : Mask} {J : Type*} [Ring J]

variable {I : Type} [Fintype I] [DecidableEq I]

open Common

open Stock
attribute [local instance] purse

namespace Slot

lemma link_move {u : Slot s} (h : u.Moves) (x) (hx : x ∈ s.B.model.axes)
    (h' : x ∉ Set.range s.B.axis)
    (r : J →+* End s.Y.obj) (g : Module.Basis I ℚ_[s.p] s.V) :
    ∃ (Z : s.SA) (e : u.X ≅ Z) (n : Needle s.p (s.report.obj Z) I),
      Linked n (moving e (u.rep r)) (table r g) ∧ n.Local (s.B.model.spread {x}) := by
  obtain ⟨Z,psi,w,e,c,ep,ew⟩ := h x hx h'
  obtain ⟨n,hn,np,nw⟩ := c g
  have m (x) : ((moving e (u.rep r)) x).coeHom =
      e.inv ≫ (u.rep r x).coeHom ≫ e.hom := rfl
  refine ⟨Z,e,n,linked r g _ _ ?_ (fun a => ?_),hn⟩
  · rw [m,rep_F,F₀,End.coeHom_coeEnd,ep,e.inv_hom_id_assoc]
    exact np
  · rw [m,rep_lit,actor,End.coeHom_coeEnd,ew,e.inv_hom_id_assoc]
    exact nw _

end Slot

private lemma extended {r : J →+* End Y.obj} {D : Type*} [Ring D] [Algebra ℚ D] [Algebra ℂ D]
    (f : Arena p r →ₐ[ℚ] D) (b) (j : N.roots) :
    mark f.toRingHom b j = extend f (mark (root (A := Arena p r)).toRingHom b j) :=
  (Stock.natural _ _ _ (extend_root f) _ _).symm

namespace Tallies

variable [Algebra ℚ_[s.p] ℂ] {r : J →+* End s.Y.obj} {b : ℂ ⊗[ℤ] J}
variable {E : Euler Nat.Primes}

/-- Reduction to accuracy on all channels. -/
lemma of_accurate (h : Tallies s.Y s.p r b E) (t : N.Fits s.Y s.p)
    {u : Slot s} {d : Datum s.B} {g : Module.Basis I ℚ_[s.p] s.V}
    (a : Accurate d (u.rep r) (table r g)) (j : N.roots) :
    u.score d r N b j = 2 * d.degree * (E s.p).roots.count j.val := by
  rw [Slot.reading,h.count g t,
    extended (view d (u.rep r)),Stock.card,extended (proofprint (table r g))]
  exact a.rank (h.data g) (mark_idem _ t h.idem _)

lemma units (h : Tallies s.Y s.p r b E) (t : N.Fits s.Y s.p) (u : Slot s) (j : N.roots) :
    u.score (Datum.trivial s.B) r N b j = 2 * (Datum.trivial s.B).degree * (E s.p).roots.count j.val :=
  have ⟨_,l⟩ := u.link r (Module.finBasis ℚ_[s.p] s.V)
  h.of_accurate t (via_units l) j

lemma variance (h : Tallies s.Y s.p r b E) (t : N.Fits s.Y s.p)
    {u : Slot s} (m : u.Moves) (d : Datum s.B) (j : N.roots) :
    u.score d r N b j = 2 * d.degree * (E s.p).roots.count j.val := by
  let T := s.B.model.axes \ Set.range s.B.axis
  have : Uncountable T := ⟨fun h => s.B.model.not_countable_axes
    (Set.Countable.of_sdiff h (Set.countable_range _))⟩
  let g := Module.finBasis ℚ_[s.p] s.V
  refine h.of_accurate t (via_pairs d (h.data g) (fun x : T => s.B.model.spread {x.val}) ?_
    (fun x => Slot.link_move m x x.prop.1 x.prop.2 r g)) j
  intro x y ne
  exact s.B.model.spread_disjoint
    (Set.singleton_subset_iff.mpr x.prop.1) (Set.singleton_subset_iff.mpr y.prop.1)
    (Set.disjoint_singleton.mpr (Subtype.val_injective.ne ne))

lemma scale (h : Tallies s.Y s.p r b E) (t : N.Fits s.Y s.p)
    {u : Slot s} (m : u.Moves) (d : Datum s.B) (j : N.roots) :
    u.score d r N b j = 2 * d.degree * (E s.p).roots.count j.val := by
  by_cases c : b = 1
  · subst b
    rw [Slot.minimal]
    exact h.minimal.variance t m d j
  by_cases c : d = Datum.trivial s.B
  · subst d
    exact h.units t u j
  · exact h.variance t m d j

end Tallies
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint
