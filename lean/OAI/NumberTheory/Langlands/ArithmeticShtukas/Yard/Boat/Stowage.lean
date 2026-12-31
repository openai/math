module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Boat

/-!
# Support-preserving ferry fractions
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard

open scoped Ac
open LatticeModifications Coat Cloud

variable [Wires.ExtensionKit.{0, 0}]

namespace Boat

variable (q : Boat) (w : Height)

open Filter

/-- With bank support, every endpoint eye arrow is a right fraction
of supported actual through families. -/
structure Stowage : Prop where
  support (X Y) (r : q.I → q.a.S.Region) (f : q.Fam X Y) :
    (∀ᶠ i in q.U.f, q.A.B.s.Supports (r i) (f i)) →
    (q.E.eye w).store.Supports (q.U.cls r) (q.rise w X Y f)
  frac (X Y) (r : q.I → q.a.S.Region) (bank : q.d.S.Bank (q.U.cls r))
    (α : q.HE w X Y) :
    (q.E.eye w).store.Supports (q.U.cls r) α →
    ∃ n : q.Fam X Y, ∃ d : q.Fam Y Y,
      (q.rise w Y Y d).IsIso ∧ α ≫ₐ q.rise w Y Y d = q.rise w X Y n ∧
      ∀ᶠ i in q.U.f, q.A.B.s.Supports (r i) (n i) ∧ q.A.B.s.Supports (r i) (d i)

/-- To control supports, suffice equivariance and unsupported fractions:
after clearing, move all supports into the bank while fixing the arrow. -/
theorem stowage_of
    (move : ∀ X Y (m : q.I → q.a.S.Move) (f : q.Fam X Y),
      q.rise w X Y (fun i => q.A.B.s.move (m i) (f i)) =
      (q.E.eye w).store.move (q.U.cls m) (q.rise w X Y f))
    (clear : ∀ X Y (α : q.HE w X Y), ∃ n : q.Fam X Y, ∃ d : q.Fam Y Y,
      (q.rise w Y Y d).IsIso ∧ α ≫ₐ q.rise w Y Y d = q.rise w X Y n) :
    q.Stowage w := by
  constructor
  · intro X Y r f h m n e
    obtain ⟨m, rfl⟩ := q.U.cls_surjective m
    obtain ⟨n, rfl⟩ := q.U.cls_surjective n
    rw [← move, ← move]
    exact (q.ferry w).congr X Y
      ((h.and ((q.U.store_agree _ _ _ _).mp e)).mono fun _ hi =>
        congrArg _ (hi.1 hi.2))
  · intro X Y r bank α h
    obtain ⟨n, d, iso, e⟩ := clear X Y α
    obtain ⟨t, tiny, sub, st⟩ := h.shrink
    obtain ⟨m, fix, all, -⟩ := bank.fresh tiny
    obtain ⟨m, rfl⟩ := q.U.cls_surjective m
    refine ⟨fun i => q.A.B.s.move (m i) (n i), fun i => q.A.B.s.move (m i) (d i), ?_, ?_, ?_⟩
    · rw [move]
      obtain ⟨g, hg, hg'⟩ := iso
      exact ⟨(q.E.eye w).store.move _ g, by erw [← Stored.move_seq, hg, Stored.move_aid],
        by erw [← Stored.move_seq, hg', Stored.move_aid]⟩
    · erw [move, move, ← e, Stored.move_seq, st.fix fix]
    · have ha : ∀ᶠ i in q.U.f, q.a.S.act (m i) ⊤ ≤ r i :=
        (q.U.cls_le _ _).mp (all.trans (sup_le sub le_rfl))
      exact ha.mono fun _ hi => ⟨(q.A.B.s.supports_move ..).mono hi,
        (q.A.B.s.supports_move ..).mono hi⟩

end Boat
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
