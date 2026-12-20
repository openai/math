module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Quotient.Basic
public import OAI.NumberTheory.BSD.RADCOM.Rank.FMeet

/-!
# Coindependence relative to a base cut
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Cones.Reed
open Sheet Arr

variable {C : Sheet} {ι : Type*}

/-- Each of a family of quotients receives surjectively from the intersection
of the other kernels with a fixed base cut. Takes the kernels as arguments.
Does not assume the cuts are on the object; users check this if needed. -/
@[expose] def Sep (X : C.Ob) (b : C.Cut) (s : Finset ι) (u : ι → C.Cut) : Prop :=
  ∀ i ∈ s, ∃ t, t ≤ b ∧ (∀ j ∈ s, i ≠ j → t ≤ u j) ∧ X.full ≤ u i ⊔ t

variable {X Y : C.Ob} {a b : C.Cut} {s s' : Finset ι} {u v : ι → C.Cut} {f : C.Arr}

theorem Sep.mono (h : Sep X a s u) (hab : a ≤ b) (hs : s' ⊆ s)
    (e : ∀ i ∈ s', u i ≤ v i) : Sep X b s' v := by
  intro i hi
  obtain ⟨t,x,y,z⟩ := h i (hs hi)
  exact ⟨t, x.trans hab, fun j hj ne => (y j (hs hj) ne).trans (e j hj),
    z.trans (sup_le_sup_right (e i hi) _)⟩

theorem push_fill (ty : f :ₒ X ⟶ Y) {a' b'} (h : X.full ≤ a ⊔ b)
    (la : f.map a ≤ a') (lb : f.map b ≤ b') (hi : Y.full ≤ a' ⊔ f.im) :
    Y.full ≤ a' ⊔ b' := by
  have l := f.map_mono h
  rw [map_full ty.src, map_sup] at l
  exact hi.trans (sup_le le_sup_left (l.trans (sup_le_sup la lb)))

theorem Sep.push (h : Sep X a s u) (ty : f :ₒ X ⟶ Y)
    (hbase : f.map a ≤ b)
    (e : ∀ i ∈ s, f.map (u i) ≤ v i)
    (fill : ∀ i ∈ s, Y.full ≤ v i ⊔ f.im) :
    Sep Y b s v := by
  intro i hi
  obtain ⟨t,x,y,z⟩ := h i hi
  exact ⟨f.map t, (f.map_mono x).trans hbase,
    fun j hj ne => (f.map_mono (y j hj ne)).trans (e j hj),
    push_fill ty z (e i hi) le_rfl (fill i hi)⟩

theorem Sep.pull (h : Sep Y b s v) (ty : f :ₒ X ⟶ Y) (hb : b ≤ Y.full) {k}
    (kb : k ≤ b) (kv : ∀ i ∈ s, k ≤ v i) (fill : Y.full ≤ f.im ⊔ k) :
    Sep X (f.comap b) s (fun i => f.comap (v i)) := by
  intro i hi
  obtain ⟨t,x,y,z⟩ := h i hi
  let r := (t ⊔ k) ⊓ f.im
  have rb : r ≤ b := inf_le_left.trans (sup_le x kb)
  have l : t ≤ r ⊔ k := by
    unfold r
    rw [inf_sup_assoc_of_le _ le_sup_right]
    exact le_inf le_sup_left (x.trans (hb.trans fill))
  have m : Y.full ≤ v i ⊔ r :=
    z.trans (sup_le le_sup_left (l.trans (sup_le le_sup_right ((kv i hi).trans le_sup_left))))
  refine ⟨f.comap r, f.comap_mono rb, fun j hj ne => f.comap_mono
    (inf_le_left.trans (sup_le (y j hj ne) (kv j hj))), ?_⟩
  rw [← comap_sup (show r ≤ f.im from inf_le_right), ← ty.src, ← comap_full ty.tgt]
  exact f.comap_mono m

theorem Sep.codim (h : Sep X a s u) (ha : a ≤ X.full) (hu : ∀ i ∈ s, u i ≤ X.full)
    (q : C.Charge) :
    q.codim X (fmeet a s u) = q.codim X a + ∑ i ∈ s, q.codim X (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hs := Finset.subset_insert i s
    have add := ih (h.mono le_rfl hs fun _ _ => le_rfl) (fun j hj => hu j (hs hj))
    have full : u i ⊔ fmeet a s u = X.full := by
      obtain ⟨t,x,y,z⟩ := h i (Finset.mem_insert_self ..)
      have sm := le_fmeet x fun j hj => y j (hs hj) (by rintro rfl; exact hi hj)
      exact le_antisymm (sup_le (hu i (Finset.mem_insert_self ..)) ((fmeet_le_self ..).trans ha))
        (z.trans (sup_le_sup le_rfl sm))
    have v := q.val (u i) (fmeet a s u)
    rw [full] at v
    rw [Finset.sum_insert hi, fmeet_insert, add_left_comm, ← add]
    unfold Charge.codim Charge.obj
    linarith only [v]

end OAI.NumberTheory.BSD.RADCOM.Cones.Reed
