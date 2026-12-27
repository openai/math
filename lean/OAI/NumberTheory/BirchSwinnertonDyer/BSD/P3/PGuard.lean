module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.WindowActions

/-! # Restriction convention on marker operators for windows at p

We restrict rewrites to
* p-integral centers (initial bands);
* global p-units (any bands).

An invalid center in either case is replaced with 1. For intervals outside the
aperture we set the operation to zero (for all centers).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Marker
open P2
open scoped Classical

variable (p : Nat.Primes) {R S : Type*} [Ring R] [Ring S]

structure PRepl (u : Ori) (a : Qbar) (I : NonemptyInterval ℝ) : Prop where
  le_span : I ≤ u.span
  int : PInt p a
  good : I.fst = 0 ∨ PUnitAt p a

variable {p} {u : Ori} {a : Qbar} {I : NonemptyInterval ℝ}

lemma PRepl.tay (u d) (ha : PInt p a) : PRepl p u a (u.head d) :=
  ⟨u.head_le _, ha, .inl rfl⟩

lemma PRepl.of_unit (hi : I ≤ u.span) (ha : PUnitAt p a) : PRepl p u a I :=
  ⟨hi,ha.int,.inr ha⟩

lemma PRepl.one (hi : I ≤ u.span) : PRepl p u 1 I :=
  .of_unit hi punit_one

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.PUnitAt.ne_zero (ha : PUnitAt p a) : a ≠ 0 := by
  rintro rfl
  let w : PhasePlace p := Phase.place (Quotient.mk _ 1)
  simpa using ha w

lemma PRepl.ne (ha : PRepl p u a I) : I.fst = 0 ∨ a ≠ 0 :=
  ha.good.imp_right fun h => h.ne_zero


def pCenter (p : Nat.Primes) (a : Qbar) : Qbar :=
  if PInt p a then a else 1

lemma pCenter_apply (ha : PInt p a) : pCenter p a = a := _root_.ite_eq_left ha

@[simp] lemma pCenter_one : pCenter p 1 = 1 := pCenter_apply pint_one
@[simp] lemma pCenter_zero : pCenter p 0 = 0 := pCenter_apply pint_zero

lemma pCenter_int (p a) : PInt p (pCenter p a) := by unfold pCenter; split <;> simp [*]


namespace Ops

variable (p) (O : Ops Qbar R)

structure PGuarded : Prop where
  repl_zero {u : Ori} {I : _} (h : ¬ I ≤ u.span) (a : Qbar) : O.repl u a I = 0
  repl_fallback {u : Ori} {I : _} {a : _} (h : I ≤ u.span) (ha : ¬PRepl p u a I) :
    O.repl u a I = O.repl u 1 I

def pGuard : Ops Qbar R where
  proj := O.proj
  repl u a I := if I ≤ u.span then O.repl u (if PRepl p u a I then a else 1) I else 0

lemma pGuarded : (O.pGuard p).PGuarded p where
  repl_zero h _ := _root_.ite_eq_right h
  repl_fallback h ha := by simp [pGuard,h,ha]

@[simp] lemma pGuard_proj : (O.pGuard p).proj = O.proj := rfl

variable {p}

lemma pGuard_repl (ha : PRepl p u a I) :
    (O.pGuard p).repl u a I = O.repl u a I := by
  simp [pGuard,ha.le_span,ha]

lemma pGuard_repl_exists (hi : I ≤ u.span) (a : Qbar) :
    ∃ b, PRepl p u b I ∧ (O.pGuard p).repl u a I = O.repl u b I := by
  by_cases h : PRepl p u a I
  · exact ⟨_,h,O.pGuard_repl h⟩


  · rw [(O.pGuarded p).repl_fallback hi h]
    exact ⟨_,.one hi,O.pGuard_repl (.one hi)⟩

lemma pGuard_repl' (hi : I ≤ u.span) (ha : I.fst = 0 ∨ PUnitAt p a) :
    (O.pGuard p).repl u a I = O.repl u (pCenter p a) I ∧
      (I.fst = 0 ∨ pCenter p a ≠ 0) := by
  by_cases h : PInt p a
  · have ha : PRepl p u a I := ⟨hi,h,ha⟩
    rw [pCenter_apply h]
    exact ⟨O.pGuard_repl ha,ha.ne⟩
  rw [(O.pGuarded p).repl_fallback hi (fun e => h e.int),pCenter,_root_.ite_eq_right h]
  exact ⟨O.pGuard_repl (.one hi),.inr one_ne_zero⟩

lemma pGuard_tay (ha : PInt p a) (u d) :
    (O.pGuard p).tay u a d = O.tay u a d :=
  O.pGuard_repl (.tay _ _ ha)

lemma pGuard_tay' (p u a d) :
    (O.pGuard p).tay u a d = O.tay u (pCenter p a) d :=
  (O.pGuard_repl' (u.head_le d) (.inl rfl)).1


variable {O}

lemma Laws.pGuard (H : O.Laws (· ≠ 0)) (p) : (O.pGuard p).Laws (PUnitAt p) where
  proj_eq u I := by simpa [O.pGuard_tay pint_zero] using H.proj_eq u I
  proj_span := H.proj_span
  proj_flip := H.proj_flip
  tay_zero u d := by simpa [O.pGuard_tay pint_zero] using H.tay_zero u d
  tay_absorb _ _ _ _ h := by simp only [pGuard_tay']; apply H.tay_absorb _ _ h
  proj_repl hi ha := by
    rw [(O.pGuard_repl' hi ha).1]
    exact H.proj_repl hi (O.pGuard_repl' hi ha).2
  repl_proj hi ha := by
    rw [(O.pGuard_repl' hi ha).1]
    exact H.repl_proj hi (O.pGuard_repl' hi ha).2
  repl_tay hi ha := by
    rw [(O.pGuard_repl' hi ha).1,pGuard_tay']
    exact H.repl_tay hi (O.pGuard_repl' hi ha).2
  tay_repl hi ha := by
    rw [(O.pGuard_repl' hi ha).1,pGuard_tay']
    exact H.tay_repl hi (O.pGuard_repl' hi ha).2
  repl_flip {u c I} hi ha := by
    rw [O.pGuard_repl (.of_unit hi ha),
      O.pGuard_repl (u := u.flip) (.of_unit ((u.flipI_le _).mpr hi) ha.inv)]
    exact H.repl_flip hi ha.ne_zero
  tay_absorb' _ _ _ _ h := by simp only [pGuard_tay']; apply H.tay_absorb' _ _ h
  repl_comm h _ _ _ _ := by
    simp only [Ops.pGuard]
    split_ifs
    all_goals first | exact H.repl_comm h .. | exact Commute.zero_left _ | exact Commute.zero_right _

lemma PGuarded.map (h : O.PGuarded p) (φ : R →+* S) : (O.map φ).PGuarded p where
  repl_zero hi a := by simp [Ops.map,h.repl_zero hi]
  repl_fallback hi ha := congrArg φ (h.repl_fallback hi ha)

lemma PGuarded.repl_induction (h : O.PGuarded p) (u : Ori) (P : R → Prop)
    (zero : P 0) (valid : ∀ a I, PRepl p u a I → P (O.repl u a I))
    (a I) : P (O.repl u a I) := by
  by_cases hi : I ≤ u.span
  · by_cases h' : PRepl p u a I
    · exact valid _ _ h'
    · rw [h.repl_fallback hi h']
      exact valid _ _ (.one hi)
  · rw [h.repl_zero hi]
    exact zero


section

variable {K : Type*} [Zero K] [Inv K] {U : K → Prop} {O : Ops K R}

lemma Laws.of_injective (φ : R →+* S) (hi : Function.Injective φ)
    (h : (O.map φ).Laws U) : O.Laws U where
  proj_eq u I := hi (by rw [map_sub]; exact h.proj_eq ..)
  proj_span u := hi (by rw [map_one]; exact h.proj_span u)
  proj_flip u I := hi (h.proj_flip ..)
  tay_zero u d := hi (h.tay_zero ..)
  tay_absorb _ _ _ _ hd := hi (by rw [map_mul]; exact h.tay_absorb _ _ hd)
  proj_repl hd hc := hi (by rw [map_mul]; exact h.proj_repl hd hc)
  repl_proj hd hc := hi (by rw [map_mul]; exact h.repl_proj hd hc)
  repl_tay hd hc := hi (by rw [map_mul]; exact h.repl_tay hd hc)
  tay_repl hd hc := hi (by rw [map_mul]; exact h.tay_repl hd hc)
  repl_flip hd hc := hi (h.repl_flip hd hc)
  tay_absorb' _ _ _ _ hd := hi (by rw [map_mul]; exact h.tay_absorb' _ _ hd)
  repl_comm hn _ _ _ _ := hi (by rw [map_mul,map_mul]; exact h.repl_comm hn ..)

end

lemma PGuarded.of_injective (φ : R →+* S) (hi : Function.Injective φ)
    (h : (O.map φ).PGuarded p) : O.PGuarded p where
  repl_zero hd _ := hi (by rw [map_zero]; exact h.repl_zero hd _)
  repl_fallback hd hc := hi (h.repl_fallback hd hc)

variable (B : Subring R)

/-- Restrict `pGuard` to a subring. -/
lemma exists_pGuard_sub (h : O.Laws (· ≠ 0))
    (hb : ∀ u a I, PRepl p u a I → O.repl u a I ∈ B) :
    ∃ O' : Ops Qbar B, O'.map B.subtype = O.pGuard p ∧
      O'.Laws (PUnitAt p) ∧ O'.PGuarded p := by
  have hpl u a I : (O.pGuard p).repl u a I ∈ B := by
    refine (O.pGuarded p).repl_induction u (· ∈ B) B.zero_mem (fun _ _ ha => ?_) a I
    rw [O.pGuard_repl ha]
    exact hb _ _ _ ha
  have hpr u I : (O.pGuard p).proj u I ∈ B := by
    rw [(h.pGuard p).proj_eq]
    exact B.sub_mem (hpl ..) (hpl ..)
  let O' : Ops Qbar B := ⟨fun u I => ⟨_,hpr u I⟩,fun u a I => ⟨_,hpl u a I⟩⟩
  exact ⟨O',rfl,
    Laws.of_injective B.subtype Subtype.val_injective (h.pGuard p),
    PGuarded.of_injective B.subtype Subtype.val_injective (O.pGuarded p)⟩

end Ops
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Marker
