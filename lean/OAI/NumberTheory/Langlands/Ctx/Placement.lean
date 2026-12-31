module

public import OAI.NumberTheory.Langlands.Port.Apart
public import OAI.NumberTheory.Langlands.Ctx.PositionLaws
public import OAI.NumberTheory.Langlands.Ctx.ShapeBasic
public import OAI.NumberTheory.Langlands.Ctx.ShapeSplit
public import OAI.NumberTheory.Langlands.TensorMeasured

/-!
# Disjoint placements
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Ctx

variable {α : Type*} {T X Y : Ctx α}

namespace Emb

theorem exists_rest (e : Emb X T) :
    ∃ (R : Ctx α) (r : Emb R T), e.Disjoint r ∧
      ∀ (Y : Ctx α) (f : Emb Y T), e.Disjoint f → f.Sub r := by
  obtain ⟨R,g,h⟩ := e.split
  refine ⟨R,(inr X R).trans g.emb,?_,?_⟩
  · intro i j
    rw [← h i]
    exact g.equiv.injective.ne Sum.inl_ne_inr
  · intro Y f d i
    obtain ⟨j,hj⟩ := g.equiv.surjective (f i)
    rcases j with j|j
    · exact (d j i ((h j).symm.trans hj)).elim
    · exact ⟨j,hj⟩

variable {A : Ac} [Tensor A] (L : α → A)

theorem Disjoint.apart {e : Emb X T} {f : Emb Y T} (d : e.Disjoint f) :
    (e.port L).Apart (f.port L) := by
  refine ⟨(e.join f d).port L, ?_, ?_⟩
  · rw [← port_inl, ← port_trans]
    congr 1
  · rw [← port_inr, ← port_trans]
    congr 1

theorem Sub.through {e : Emb X T} {f : Emb Y T} (h : e.Sub f) :
    (e.port L).Through (f.port L) :=
  ⟨(e.factor f h).port L, by rw [← port_trans, factor_trans]⟩

theorem port_action (e : Emb X T) (g : Iso T Y) :
    (e.port L).trans (Port.ofIso (g.coh L)) = (e.trans g.emb).port L := by
  rw [← Iso.port_emb, port_trans]

end Emb

variable {I : Type*} {Z : I → Ctx α}

def Spaced (e : ∀ i, Emb (Z i) T) : Prop :=
  ∀ i j, i ≠ j → (e i).Disjoint (e j)

namespace Spaced

/-- Lift a relocation to an isomorphism on the whole object.
If the new slots lie within the union of the old slots, we can fix the outside. -/
theorem extend {e f : ∀ i, Emb (Z i) T}
    (he : Spaced e) (hf : Spaced f) (cover : ∀ i a, ∃ j b, e j b = f i a) :
    ∃ g : Iso T T, (∀ i, (e i).trans g.emb = f i) ∧
      ∀ a, (∀ i j, a ≠ e i j) → g a = a := by
  have move (a : T.pos) :
      ∃ b : T.pos, T.lab b = T.lab a ∧ (∀ i j, e i j = a → b = f i j) ∧
        (∀ i j, b = f i j → e i j = a) ∧
        ((∀ i j, a ≠ e i j) → b = a) := by
    by_cases h : ∀ i j, a ≠ e i j
    · refine ⟨_,rfl,(fun i j ha => (h i j ha.symm).elim), ?_, fun _ => rfl⟩
      rintro i j rfl
      obtain ⟨k,l,w⟩ := cover i j
      exact (h k l w.symm).elim
    push Not at h
    obtain ⟨i,j,rfl⟩ := h
    refine ⟨f i j, (f i).lab j |>.trans ((e i).lab j).symm, ?_, ?_,
      fun h => (h i j rfl).elim⟩
    · intro k l ha
      have : k = i := by_contra fun ne => he k i ne l j ha
      subst k; rw [(e i).injective ha]
    · intro k l ha
      have : k = i := by_contra fun ne => hf k i ne l j ha.symm
      subst k; rw [(f i).injective ha]
  choose g lab u v h using move
  have inj : Function.Injective g := by
    intro a b h'
    by_cases k : ∀ i j, g a ≠ f i j
    · rw [← h a (fun i j z => k i j (u _ i j z.symm)),
          ← h b (fun i j z => k i j (h'.trans (u _ i j z.symm))), h']
    push Not at k
    obtain ⟨i,j,z⟩ := k
    exact (v _ i j z).symm.trans (v _ i j (h'.symm.trans z))
  exact ⟨⟨Equiv.ofBijective g ⟨inj, Finite.surjective_of_injective inj⟩,lab⟩,
    fun i => Emb.ext fun j => u _ _ _ rfl,h⟩

variable {A : Ac} [Tensor A] [Abel A] [Measured A] [TensorMeasured A]

theorem assemble [Finite I] (Z : I → Ctx α) (L : α → A) (pos : ∀ i, 0 < len A ((Z i).eval L)) :
    ∃ (T : Ctx α), 0 < len A (T.eval L) ∧ ∃ e : ∀ i, Emb (Z i) T, Spaced e := by
  classical
  let := Fintype.ofFinite I
  have aux (s : Finset I) :
      ∃ (T : Ctx α), 0 < len A (T.eval L) ∧
        ∃ e : ∀ i ∈ s, Emb (Z i) T, ∀ i j (h) (g), i ≠ j → (e i h).Disjoint (e j g) := by
    induction s using Finset.induction with
    | empty =>
      refine ⟨.one,by simp [eval_one],(fun i h => False.elim (by simp at h)),by simp⟩
    | insert i s hi ih =>
      obtain ⟨T,p,e,d⟩ := ih
      refine ⟨(Z i).pair T,by rw [eval_pair, len_tObj]; exact mul_pos (pos _) p,fun j h =>
        if k : j ≠ i then (e j (by simpa [k] using h)).trans (.inr ..)
        else (not_not.mp k).symm ▸ (Emb.inl (Z i) T), ?_⟩
      intro j k _ _ ne
      dsimp only
      split_ifs with a b b

      · exact (d j k _ _ ne).trans _
      · cases not_not.mp b; exact fun _ _ => Sum.inr_ne_inl
      · cases not_not.mp a; exact fun _ _ => Sum.inl_ne_inr
      · exact False.elim (ne ((not_not.mp a).trans (not_not.mp b).symm))
  obtain ⟨T,p,e,d⟩ := aux Finset.univ
  exact ⟨T,p,fun i => e i (Finset.mem_univ i),fun i j => d i j _ _⟩

end Spaced
end OAI.NumberTheory.Langlands.Ctx
