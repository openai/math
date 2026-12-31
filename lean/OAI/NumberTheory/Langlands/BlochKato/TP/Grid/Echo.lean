module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Kernel

/-!
# Unary assembly and uniqueness at the stage
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Grid

open Function Studio
open scoped ENNReal

/-! ### Interpolation of observations at the stage -/

section

variable {P S : Type} [AddCommGroup P] [AddCommGroup S] [Lattice P] [PartialOrder S] [Turn S]
variable [IsOrderedAddMonoid P] [IsOrderedAddMonoid S]

namespace Model.OK

variable {s : Space P S} {E : Point} {M : Model s E} (ok : M.OK)
variable {x : ℕ} {d : Twist P S} {g : Finset P}
include ok

/-- Joint detection kernel. -/
theorem sat_many (hd : s.Null d) (hg : Apart g) {z : M.V} (hz : z ∈ M.W d)
    (hz' : ∀ m ∈ g, z ∈ M.ker x m d) :
    z ∈ M.W (d - mark x (whole g)) := by
  classical
  induction g using Finset.induction_on with
  | empty => simpa [whole]
  | @insert m g hn ih =>
    have hm := Finset.mem_insert_self m g
    have ha : Off (whole g) m := by
      simpa [Apart.sub_whole hm, Finset.erase_insert hn] using hg.rest hm
    have hw : whole (insert m g) = whole g + m := by simp [whole, hn, add_comm]
    rw [hw, map_add, ← sub_sub]
    apply ok.sat hd.sub_mark ha.right
    · exact ih (hg.mono (Finset.subset_insert ..))
        (fun p hp ↦ hz' p (Finset.mem_insert_of_mem hp))
    · exact M.ker_mono (.cut ha) (hz' m hm)

theorem detect_many (hd : s.High d) (hg : s.Critical x d g)
    {z : M.V} (hz : z ∈ M.W d) (hz' : ∀ m ∈ g, z ∈ M.ker x m d) : z = 0 := by
  apply ok.detect hd hg.1.whole_nonneg (x := x) _ hz
  · exact le_ker hd.1 hg.1.whole_nonneg (ok.sat_many hd.1 hg.1 hz hz')
  · rw [Space.pole_whole, hg.2]

/-- Interpolate any data in the individual images at subcritical price. -/
theorem interpolate (hd : s.High d) (hg : Apart g) (hprice : s.price g ≤ s.bed.w d x)
    (z : P → M.V) (hz : ∀ m ∈ g, z m ∈ M.ker x m d ⊔ M.W d) :
    ∃ w ∈ M.W d, ∀ m ∈ g, w - z m ∈ M.ker x m d := by
  classical
  have hcut : s.High (d - mark x (whole g)) := hd.cut (by rwa [Space.pole_whole])
  have h (m) (hm : m ∈ g) : ∃ w ∈ M.W (d - mark x (whole g - m)), w - z m ∈ M.ker x m d := by
    have hz' : z m ∈ M.ker x m d ⊔ M.W (d - mark x (whole g - m)) := by
      apply (sup_le le_sup_left _ : M.ker x m d ⊔ M.W d ≤ _) (hz m hm)
      exact ok.split hd.1 (hg.rest hm) (by rwa [sub_sub, ← map_add, sub_add_cancel])
    obtain ⟨v, hv, w, hw, he⟩ := Submodule.mem_sup.mp hz'
    refine ⟨w, hw, ?_⟩
    simpa [← he] using (M.ker x m d).neg_mem hv
  choose! w hw hk using h
  refine ⟨∑ m ∈ g, w m, Submodule.sum_mem _ (fun m hm ↦
    ok.cut_mono hd.1 (hg.rest hm).left (hw m hm)), fun m hm ↦ ?_⟩

  rw [← Finset.sum_erase_add _ _ hm, add_sub_assoc]
  refine Submodule.add_mem _ (Submodule.sum_mem _ ?_) (hk m hm)
  intro p hp
  rw [Finset.mem_erase] at hp
  exact le_ker hd.1 (hg.nonneg _ hm)
    (ok.cut_compare hd.1 (hg.le_rest hm hp.2 hp.1.symm) (hw p hp.2))

end Model.OK

end

/-! ### Unary assembly and uniqueness at the stage -/

section

namespace Card

variable {I P V : Type} [AddCommGroup V]

theorem pick_zero (C : Card I P) (m : P) : C.pick m (0 : V) 0 = 0 := by
  unfold pick
  cases C.src m <;> rfl

theorem pick_add (C : Card I P) (m : P) (z z' : I → V) :
    C.pick m 0 (z + z') = C.pick m 0 z + C.pick m 0 z' := by
  unfold pick
  cases C.src m
  · exact (zero_add _).symm
  · rfl

theorem pick_smul {R : Type} [Ring R] [Module R V] (C : Card I P)
    (m : P) (r : R) (z : I → V) :
    C.pick m 0 (r • z) = r • C.pick m 0 z := by
  unfold pick
  cases C.src m
  · exact (smul_zero _).symm
  · rfl

end Card

namespace Model

variable {P S : Type} [AddCommGroup P] [AddCommGroup S] [Lattice P]
variable {s : Space P S} {E : Point} {M : Model s E} {I : Type}
variable {x : ℕ} {d : I → Twist P S} {e : Twist P S} {C : Card I P}
variable {z z' : I → M.V} {w w' : M.V}

theorem Echo.add (h : M.Echo x e C z w) (h' : M.Echo x e C z' w') :
    M.Echo x e C (z + z') (w + w') := by
  intro m hm
  rw [Card.pick_add, add_sub_add_comm]
  exact Submodule.add_mem _ (h m hm) (h' m hm)

theorem Echo.smul (h : M.Echo x e C z w) (r : E.R) :
    M.Echo x e C (r • z) (r • w) := by
  intro m hm
  rw [Card.pick_smul, ← smul_sub]
  exact Submodule.smul_mem _ r (h m hm)

theorem echo_zero : M.Echo x e C 0 0 := by
  intro m _
  rw [Card.pick_zero, sub_self]
  exact Submodule.zero_mem _

variable [PartialOrder S] [Turn S] [IsOrderedAddMonoid P] [IsOrderedAddMonoid S]

omit [IsOrderedAddMonoid P] [IsOrderedAddMonoid S] [Lattice P] [Turn S] [PartialOrder S] in
private theorem picked (hd : ∀ i, s.Null (d i)) (he : s.Null e)
    (hz : ∀ i, z i ∈ M.W (d i)) (m : P) :
    s.Null (C.pick m e d) ∧ C.pick m 0 z ∈ M.W (C.pick m e d) := by
  unfold Card.pick
  cases C.src m with
  | none => exact ⟨he, Submodule.zero_mem _⟩
  | some i => exact ⟨hd i, hz i⟩

omit [IsOrderedAddMonoid S] in
theorem Read.echo (h : M.Read x d e C z w) (he : s.Null e)
    (hv : s.Valid x d e C) :
    M.Echo x e C z w :=
  fun m hm ↦ le_ker_of he.add_mark (blend_agree (hv.2 m hm).2) (h m hm)

namespace OK

variable (ok : M.OK)
include ok

theorem read (hd : ∀ i, s.Null (d i)) (he : s.Null e)
    (hv : s.Valid x d e C) (hz : ∀ i, z i ∈ M.W (d i)) (hw : w ∈ M.W e)
    (h : M.Echo x e C z w) : M.Read x d e C z w := by
  intro m hm
  obtain ⟨hp, hz'⟩ := picked (C := C) hd he hz m
  refine ok.sat he.add_mark (hv.1.1.nonneg m hm) (Submodule.sub_mem _ ?_ ?_) ?_
  · exact ok.mono he he.add_mark le_blend_left hw
  · exact ok.mono hp he.add_mark (le_blend_right (hv.2 m hm).1) hz'
  · exact M.ker_mono (blend_agree (hv.2 m hm).2).symm (h m hm)

theorem echo_exists (hd : ∀ i, s.Null (d i)) (he : s.High e)
    (hv : s.Valid x d e C) (hz : ∀ i, z i ∈ M.W (d i)) :
    ∃ w ∈ M.W e, M.Echo x e C z w := by
  refine ok.interpolate he hv.1.1 hv.1.2.le _ ?_
  intro m hm
  obtain ⟨hp, hz'⟩ := picked (C := C) hd he.1 hz m
  obtain ⟨hpar, ha⟩ := hv.2 m hm
  exact ok.reach hp hpar ha he.1
    (he.cut ((ok.space.price_le hv.1.1 hm).trans hv.1.2.le)) hz'

theorem echo_unique (he : s.High e) (hc : s.Critical x e C.marks)
    (hw : w ∈ M.W e) (hw' : w' ∈ M.W e)
    (h : M.Echo x e C z w) (h' : M.Echo x e C z w') : w = w' := by
  refine sub_eq_zero.mp (ok.detect_many he hc (Submodule.sub_mem _ hw hw') ?_)
  intro m hm
  simpa only [sub_sub_sub_cancel_right] using Submodule.sub_mem _ (h m hm) (h' m hm)

theorem read_exists (hd : ∀ i, s.Null (d i)) (he : s.High e)
    (hv : s.Valid x d e C) (hz : ∀ i, z i ∈ M.W (d i)) :
    ∃ w ∈ M.W e, M.Read x d e C z w := by
  obtain ⟨w, hw, h⟩ := ok.echo_exists hd he hv hz
  exact ⟨w, hw, ok.read hd he.1 hv hz hw h⟩

end OK
end Model

end

end OAI.NumberTheory.Langlands.BlochKato.TP.Grid
