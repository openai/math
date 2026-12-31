module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Valley
import Mathlib.Tactic.Linarith

/-!
# A split-projection relation

Lattice expressions can be calculated separately on two blocks. We will then
freeze one rectangle axis at a slot, represented by a *coordinate block*
conveniently chosen as another rectangle. Thus calculations with spectators
are stationarily in a single lattice; commute cuts and quotient operations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

variable {L : Type*}

section
variable [Lattice L] [OrderBot L]

/-- Split projection along denominator b onto block a; z between x and x⊔b.
Thus z projects to x, and conversely x has the strong lift property x≤z.
Geometrically, z a direct sum with a-block coordinate exactly x. -/
structure Shows (b a z x : L) : Prop where
  disj : Disjoint a b
  inside : x ≤ a
  lift : x ≤ z
  bound : z ≤ x ⊔ b

variable {a b z x w y : L}

theorem Shows.self (d : Disjoint a b) (h : x ≤ a) : Shows b a x x :=
  ⟨d, h, le_rfl, le_sup_left⟩

theorem Shows.top (d : Disjoint a b) : Shows b a (a ⊔ b) a :=
  ⟨d,le_rfl,le_sup_left,le_rfl⟩

theorem Shows.dead (d : Disjoint a b) (h : z ≤ b) : Shows b a z ⊥ :=
  ⟨d,bot_le,bot_le,h.trans le_sup_right⟩

theorem Shows.add_den (h : Shows b a z x) : Shows b a (z ⊔ b) x :=
  ⟨h.disj,h.inside,h.lift.trans le_sup_left,sup_le h.bound le_sup_right⟩

theorem Shows.den (h : Shows b a z x) : z ⊔ b = x ⊔ b :=
  le_antisymm h.add_den.bound (sup_le_sup h.lift le_rfl)

theorem Shows.sup (h : Shows b a z x) (k : Shows b a w y) :
    Shows b a (z ⊔ w) (x ⊔ y) :=
  ⟨h.disj, sup_le h.inside k.inside, sup_le_sup h.lift k.lift,
    sup_le (h.bound.trans (sup_le_sup le_sup_left le_rfl))
      (k.bound.trans (sup_le_sup le_sup_right le_rfl))⟩

variable [IsModularLattice L]

theorem Shows.proj_le (h : Shows b a z x) (hy : y ≤ z ⊔ b) (iy : y ≤ a) : y ≤ x := by
  rw [h.den] at hy
  have t := le_inf hy iy
  rw [sup_inf_assoc_of_le _ h.inside, h.disj.symm.eq_bot, sup_bot_eq] at t
  exact t

theorem Shows.le_iff (h : Shows b a z x) (k : Shows b a w y) :
    z ≤ w ⊔ b ↔ x ≤ y :=
  ⟨fun t => k.proj_le (h.lift.trans t) h.inside,
   fun t => h.bound.trans (sup_le_sup (t.trans k.lift) le_rfl)⟩

/-- To project an arbitrary subspace under z mod b. -/
private theorem Shows.proj_back (h : Shows b a z x) (hy : y ≤ z) :
    y ≤ ((y ⊔ b) ⊓ a) ⊔ b := by
  rw [inf_sup_assoc_of_le _ le_sup_right]
  exact le_inf le_sup_left ((hy.trans h.bound).trans (sup_le_sup h.inside le_rfl))

theorem Shows.inf (h : Shows b a z x) (k : Shows b a w y) :
    Shows b a (z ⊓ w) (x ⊓ y) := by
  refine ⟨h.disj, inf_le_left.trans h.inside, inf_le_inf h.lift k.lift, ?_⟩
  refine (h.proj_back inf_le_left).trans (sup_le_sup (le_inf ?_ ?_) le_rfl)
  · exact h.proj_le (inf_le_left.trans (sup_le_sup inf_le_left le_rfl)) inf_le_right
  · exact k.proj_le (inf_le_left.trans (sup_le_sup inf_le_right le_rfl)) inf_le_right

theorem Shows.split (h : Shows b a z x) : x ⊔ (z ⊓ b) = z := by
  rw [inf_comm z, ← sup_inf_assoc_of_le _ h.lift, inf_eq_right.mpr h.bound]

theorem Shows.read (h : Shows b a z x) : z ⊓ a = x :=
  le_antisymm (h.proj_le (inf_le_left.trans le_sup_left) inf_le_right)
    (le_inf h.lift h.inside)

theorem Shows.pair (h : Shows b a z x) (k : Shows a b z y) :
    z = x ⊔ y := by rw [← k.read, h.split]

theorem Term.shows {ι : Type*} (p : Term ι) {u v : ι → L}
    (h : ∀ i ∈ p.vars, Shows b a (u i) (v i)) :
    Shows b a (p.eval u) (p.eval v) :=
  p.related (fun _ _ _ _ => Shows.sup) (fun _ _ _ _ => Shows.inf) h

end

section
variable [ConditionallyCompleteLattice L] [OrderBot L]

variable {a b z x w y : L}

theorem Shows.meet [IsModularLattice L] {ι : Sort*} [Nonempty ι] {u v : ι → L}
    (h : ∀ i, Shows b a (u i) (v i)) : Shows b a (iInf u) (iInf v) := by
  let i := Classical.arbitrary ι
  refine ⟨(h i).disj, (meet_le _ _).trans (h i).inside,
    le_ciInf fun j => (meet_le _ _).trans (h j).lift, ?_⟩
  refine ((h i).proj_back (meet_le _ _)).trans (sup_le_sup ?_ le_rfl)
  exact le_ciInf fun j =>
    (h j).proj_le (inf_le_left.trans (sup_le_sup (meet_le _ _) le_rfl)) inf_le_right

variable [Ranked L] [Valley L]

theorem rk_of_disjoint (d : Disjoint x y) :
    rk (x ⊔ y) = rk x + rk y := by
  have e := rk_sup_add_rk_inf x y
  rwa [d.eq_bot, Valley.zero, add_zero] at e

theorem Shows.pair_rk (h : Shows b a z x) (k : Shows a b z y) :
    rk z = rk x + rk y := by
  rw [h.pair k]
  exact rk_of_disjoint (h.disj.mono h.inside k.inside)

theorem Shows.gap_den (h : Shows b a z x) (k : Shows b a w y) :
    gap z (w ⊔ b) = gap x y := by
  rw [gap_eq, gap_eq, ← sup_assoc, (h.sup k).den, k.den,
    rk_of_disjoint (h.disj.mono_left (h.sup k).inside),
    rk_of_disjoint (h.disj.mono_left k.inside), add_sub_add_right_eq_sub]

theorem Shows.fee (h : Shows b a z x) :
    gap z b = rk x := by
  rw [gap_eq, h.den, rk_of_disjoint (h.disj.mono_left h.inside), add_sub_cancel_right]

omit [Valley L] in
theorem Term.eval_den {ι : Type*} (p : Term ι) {u : ι → L}
    (d : Disjoint b x) (hx : ∀ i ∈ p.vars, u i ≤ x) :
    p.eval (fun i => u i ⊔ b) = p.eval u ⊔ b := by
  have h : Shows b x (p.eval (fun i => u i ⊔ b)) (p.eval u) :=
    p.shows fun i hi => (Shows.self d.symm (hx i hi)).add_den
  rw [← h.den]
  exact (sup_eq_left.mpr ((p.const b).symm.trans_le (p.mono fun _ _ => le_sup_right))).symm

/-- Stability of evaluations after quotient detection. -/
theorem Term.compare {ι : Type*} (p : Term ι) {u v : ι → L} {c : ι → ℝ}
    (d : Disjoint b x) (e : Disjoint b y)
    (hx : ∀ i ∈ p.vars, u i ≤ x)
    (hy : ∀ i ∈ p.vars, v i ≤ y)
    (h : ∀ i ∈ p.vars, gap (u i) (v i ⊔ b) ≤ c i) :
    rk (p.eval u) ≤ rk (p.eval v) + p.charge c := by
  let u' i := u i ⊔ b
  let v' i := v i ⊔ b
  have cmp : gap (p.eval u') (p.eval v') ≤ p.charge c := by
    refine p.lip_gap fun i hi => ?_
    dsimp [u', v']
    rw [gap_eq, sup_assoc, sup_eq_right.mpr (show b ≤ v i ⊔ b from le_sup_right), ← gap_eq]
    exact h i hi
  unfold u' v' at cmp
  rw [p.eval_den d hx, p.eval_den e hy, gap] at cmp
  have e' := rk_mono (inf_le_right (a := p.eval u ⊔ b) (b := p.eval v ⊔ b))
  rw [rk_of_disjoint (d.symm.mono_left (p.le hx))] at cmp
  rw [rk_of_disjoint (e.symm.mono_left (p.le hy))] at e'
  linarith

end

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
