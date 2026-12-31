module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Palm
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Ribbon
public import OAI.NumberTheory.Langlands.BlochKato.TP.DC.Diagram
import OAI.NumberTheory.Langlands.BlochKato.TP.Cell.Rows
import OAI.NumberTheory.Langlands.BlochKato.TP.DC.End

/-!
# Cubical scenes and projection criteria
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

noncomputable section
open DC Function Finset

variable {R : Type} [Ring R]

variable {U V : Type} [Preorder U] [Preorder V]

structure Cube (U : Type) [Preorder U] (I : Finset ℕ) where
  area (s) : s ⊆ I → U
  anti {s t} (hs : s ⊆ I) (ht : t ⊆ I) : s ⊆ t → area t ht ≤ area s hs

variable {I : Finset ℕ}

abbrev Cube.scene (P : Cube U I) : Strip U ℕ where
  live s := s ⊆ I
  mid _ h _ p := p.trans h
  area := P.area
  anti := P.anti

abbrev Cube.map (P : Cube U I) (u : U → V) (m : Monotone u) : Cube V I where
  area s hs := u (P.area s hs)
  anti hs ht h := m (P.anti hs ht h)

abbrev Fan.cube (D : Fan) (I) : Cube Area I where
  area s _ := (D.prune (I \ s)).area
  anti hs ht h := Fan.area_mono ((D.ins I).anti hs ht h)


theorem Cube.arrow {P Q : Cube U I} (e : ∀ s h, Q.area s h ≤ P.area s h) :
    P.scene.Arrow Q.scene :=
  ⟨fun h ↦ h, fun h _ _ ↦ h, fun h ↦ e _ h⟩

namespace Sys

abbrev co (X : Sys R U) (S : Strip U ℕ) : DC R := (X.cell S).total

def High (X : Sys R U) (S : Strip U ℕ) (k : ℤ) : Prop :=
  ∀ i : ℤ, i < k → (X.co S).Van i

/-- Cohomology concentrated in top degree. -/
abbrev Sharp (X : Sys R U) (P : Cube U I) : Prop := X.High P.scene I.card

theorem arr_total_quasi (X : Sys R U) {S T : Strip U ℕ}
    (a : S.Arrow T) (b : T.Arrow S) : (X.arr a).total.Quasi := by
  apply Hom.quasi_of_bijective
  refine bijective_iff_has_inverse.mpr ⟨(X.arr b).total.f, ?_, ?_⟩ <;>
    intro x <;> funext s h <;> simp

theorem High.of_through {X : Sys R U} {S T : Strip U ℕ} {k : ℤ}
    (h : X.High T k) {f : X.co S ⟶d X.co T} (p : f.Through (k-1)) :
    X.High S k :=
  fun i hi ↦ ⟨fun _ _ ↦ p.inj i (by omega) ((h i hi).allEq _ _)⟩

theorem High.of {X : Sys R U} {S T : Strip U ℕ} {k : ℤ}
    (h : X.High T k) (l : ∀ s, S.live s ↔ T.live s)
    (e : ∀ s hs ht, S.area s hs ≤ T.area s ht ∧ T.area s ht ≤ S.area s hs) :
    X.High S k :=
  let a : S.Arrow T :=
    ⟨fun ht ↦ (l _).2 ht, fun hs _ _ ↦ (l _).1 hs, fun ht ↦ (e _ _ ht).2⟩
  let b : T.Arrow S :=
    ⟨fun hs ↦ (l _).1 hs, fun ht _ _ ↦ (l _).2 ht, fun hs ↦ (e _ hs _).1⟩
  h.of_through ((X.arr_total_quasi a b).through _)

theorem High.dead (X : Sys R U) {S : Strip U ℕ} (h : ∀ s, ¬S.live s)
    (k : ℤ) : X.High S k := by
  intro i _
  apply van_of
  intro x
  funext s hs
  exact absurd hs.down (h s)

theorem High.through {X : Sys R U} {S T : Strip U ℕ} {k : ℤ}
    (h : X.High S (k+1)) (h' : X.High T k) (f : X.co S ⟶d X.co T) :
    f.Through k where
  inj i hi := fun _ _ _ ↦ (h i (by omega)).allEq _ _
  surj i hi := fun _ ↦ ⟨0, (h' i hi).allEq _ _⟩

theorem High.mono {X : Sys R U} {S : Strip U ℕ} {k j} (h : X.High S k)
    (le : j ≤ k) : X.High S j := fun i hi ↦ h i (hi.trans_le le)


end Sys

/-- Row fixing outer face `σ`, varying over `J`. -/
abbrev Strip.row (S : Strip U ℕ) (σ : Finset ℕ) (J : Set ℕ) : Strip U ℕ where
  live s := S.live (σ ∪ s) ∧ ↑s ⊆ J
  area s h := S.area (σ ∪ s) h.1
  mid hs ht h k := ⟨S.mid hs.1 ht.1
      (union_subset_union_right h) (union_subset_union_right k),
    fun _ i ↦ ht.2 (k i)⟩
  anti hs ht h := S.anti hs.1 ht.1 (union_subset_union_right h)

theorem Strip.Arrow.row {S T : Strip U ℕ} (a : S.Arrow T) (σ J) :
    (S.row σ J).Arrow (T.row σ J) where
  sub ht := ⟨a.sub ht.1, ht.2⟩
  down hs ht h := ⟨a.down hs.1 ht.1 (union_subset_union_right h), hs.2⟩
  le ht := a.le ht.1

namespace Sys

theorem through_row (X : Sys R U) {S T : Strip U ℕ} (a : S.Arrow T)
    (k : ℤ) (J : Set ℕ)
    (h : ∀ σ : Finset ℕ, ↑σ ⊆ Jᶜ →
      (X.arr (a.row σ J)).total.Through (k - σ.card)) :
    (X.arr a).total.Through k := by
  apply Cell.Hom.total_through_of_row _ J
  intro σ hσ
  have e : (X.arr a).row σ J = X.arr (a.row σ J) := by
    apply Cell.Hom.ext_app
    intro s hs ht
    rw [Cell.Hom.row_app]
    apply DC.Hom.ext
    rw [arr_app, arr_app]
  rw [e]
  exact h σ hσ


/-- Projection criterion: every nonpure row contributes only in high degrees. -/
theorem through_projection (X : Sys R U) {S T : Strip U ℕ} (a : S.Arrow T)
    (I : Finset ℕ)
    (pure : ∀ s, T.live s ↔ S.live s ∧ s ⊆ I)
    (same : ∀ s hs ht, S.area s hs ≤ T.area s ht)
    (high : ∀ σ : Finset ℕ, ↑σ ⊆ (I : Set ℕ)ᶜ → σ.Nonempty →
      X.High (S.row σ I) I.card) :
    (X.arr a).total.Through I.card := by
  apply X.through_row _ _ I
  intro σ hσ
  rcases σ.eq_empty_or_nonempty with rfl|hne
  · apply Hom.Quasi.through
    apply X.arr_total_quasi
    have l (s) (h : (S.row ∅ I).live s) : (T.row ∅ I).live s :=
      ⟨(pure _).2 ⟨h.1, by rw [empty_union]; exact h.2⟩, h.2⟩
    exact ⟨l _, fun ht _ _ ↦ (a.row ∅ I).sub ht, fun hs ↦ same _ hs.1 _⟩
  · apply High.through
    · apply (high σ hσ hne).mono
      have := hne.card_pos
      omega
    · apply High.dead
      intro s hs
      obtain ⟨i,hi⟩ := hne
      exact hσ hi (((pure _).1 hs.1).2 (mem_union_left _ hi))

end Sys

variable {S : Strip U ℕ} {J : Set ℕ}

structure Strip.On (S : Strip U ℕ) (J : Set ℕ) : Prop where
  live (s) : S.live s ↔ Live J s


theorem Live.union {σ s : Finset ℕ} (h : Live J σ) (sub : (s : Set ℕ) ⊆ J) :
    Live J (σ ∪ (s : Finset ℕ)) :=
  ⟨h.1.mono subset_union_left, by rw [coe_union]; exact Set.union_subset h.2 sub⟩

abbrev Strip.On.cube (go : S.On J) (i : ↑I ⊆ J)
    (σ) (l : Live J σ) : Cube U I where
  area s hs := S.area (σ ∪ s)
    ((go.live _).2 (l.union (fun _ j ↦ i (hs j))))
  anti _ _ h := S.anti _ _ (union_subset_union_right h)


theorem Sys.through_live (X : Sys R U) {T : Strip U ℕ}
    (a : S.Arrow T) (go : S.On J) (i : ↑I ⊆ J) (t : T.On I)
    (same : ∀ s hs ht, S.area s hs ≤ T.area s ht)
    (high : ∀ σ : Finset ℕ, ∀ l : Live J σ, Disjoint σ I →
      X.Sharp (go.cube i σ l)) :
    (X.arr a).total.Through I.card := by
  apply X.through_projection _ _ _ same
  · intro σ hσ hne
    by_cases l : Live J σ
    · have d : Disjoint σ I := disjoint_left.mpr fun _ j ↦ hσ j
      apply (high σ l d).of
      · exact fun _ ↦ ⟨fun h ↦ h.2, fun h ↦
          ⟨(go.live _).2 (l.union (fun _ j ↦ i (h j))), h⟩⟩
      · exact fun _ _ _ ↦ ⟨le_rfl,le_rfl⟩
    · apply High.dead
      intro s h
      exact l ⟨hne,fun _ j ↦ ((go.live _).1 h.1).2 (mem_union_left _ j)⟩
  · intro s
    rw [t.live, go.live]
    exact ⟨fun h ↦ ⟨⟨h.1,h.2.trans i⟩, h.2⟩, fun h ↦ ⟨h.1.1,h.2⟩⟩

theorem Plan.defined (P : Plan J) : P.scene.On J := ⟨fun _ ↦ .rfl⟩

abbrev Plan.cube (P : Plan J) (i : ↑I ⊆ J) (σ) (l : Live J σ) : Cube Area I :=
  P.defined.cube i σ l

theorem Sys.restrict_through (X : Sys R Area)
    {P : Plan J} {Q : Plan I} (a : P.Arrow Q)
    (same : ∀ s hs ht, P.area s hs ≤ Q.area s ht)
    (high : ∀ σ : Finset ℕ, ∀ l : Live J σ, Disjoint σ I →
      X.Sharp (P.cube a.sub σ l)) :
    (X.restrict a).Through I.card :=
  X.through_live a.scene P.defined a.sub Q.defined same high

/-! ## Gluing -/

namespace Sys

private theorem van_pi {ι : Type} {K : ι → DC R} {i}
    (h : ∀ n, (K n).Van i) : (pi K).Van i := by
  apply (van_iff _ _).2
  intro x p d
  choose y hy using fun n ↦ (van_iff _ _).1 (h n) (x n)
    (congrFun p n) (congrFun d n)
  exact ⟨y,funext hy⟩

theorem Sharp.ribbon {X : Sys R Area} (xs : X.Sheaf)
    {A : Cube Area I} (B C : ℕ → Cube Area I)
    (r : ∀ s h, Ribbon (A.area s h)
      (fun n ↦ (B n).area s h) (fun n ↦ (C n).area s h))
    (surj : ∀ s h n, Surjective (X.res ((r s h).right n)))
    (b : ∀ n, X.Sharp (B n)) (c : ∀ n, X.Sharp (C n)) :
    X.Sharp A := by
  let part (n) : A.scene.Arrow (B n).scene := Cube.arrow (fun s h ↦ (r s h).part n)
  let left (n) : (B n).scene.Arrow (C n).scene := Cube.arrow (fun s h ↦ (r s h).left n)
  let right (n) : (B (n+1)).scene.Arrow (C n).scene :=
    Cube.arrow (fun s h ↦ (r s h).right n)
  let M n := X.co (B n).scene
  let N n := X.co (C n).scene
  let f : X.co A.scene ⟶d pi M := piLift fun n ↦ (X.arr (part n)).total
  let g : pi M ⟶d pi N := piLift fun n ↦
    (X.arr (left n)).total.comp (eval M n) -
    (X.arr (right n)).total.comp (eval M (n+1))
  have ef (x) (n s h) : f.f x n s h = (r s h.down).parts X (x s h) n :=
    X.arr_total _ _ _ _
  have eg (y) (n s h) : g.f y n s h =
      (r s h.down).diff X (fun i ↦ y i s h) n := by
    change (X.arr (left n)).total.f _ _ _ -
      (X.arr (right n)).total.f _ _ _ = _
    rw [arr_total, arr_total]
    rfl
  suffices e : Short f g from fun i hi ↦
    e.van_left i (van_pi fun n ↦ c n _ (by omega)) (van_pi fun n ↦ b n i hi)
  apply Short.ofSES
  refine ⟨?_,?_,?_⟩
  · intro x x' h
    funext s hs
    apply (r s hs.down).injective xs
    funext n
    rw [← ef, ← ef, h]
  · intro y
    constructor
    · intro h
      have d (s) (hs : PLift (s ⊆ I)) :
          (r s hs.down).diff X (fun i ↦ y i s hs) = 0 := by
        funext n
        rw [← eg, h]
        rfl
      choose x hx using fun s hs ↦ ((r s hs.down).exact xs _).1 (d s hs)
      refine ⟨x,?_⟩
      funext n s hs
      rw [ef, hx]
    · rintro ⟨x,rfl⟩
      funext n s hs
      rw [eg, show (fun i ↦ f.f x i s hs) = _ from funext fun i ↦ ef x i s hs,
        ((r s hs.down).exact xs _).2 ⟨x s hs,rfl⟩]
      rfl
  · intro z
    choose y hy using fun s (hs : PLift (s ⊆ I)) ↦
      (r s hs.down).surjective (surj s hs.down) (fun n ↦ z n s hs)
    refine ⟨fun n s hs ↦ y s hs n, ?_⟩
    funext n s hs
    rw [eg, hy]

theorem Sharp.pair {X : Sys R Area} (xs : X.Sheaf)
    {A B C D : Cube Area I}
    (sup : ∀ s h, B.area s h ⊔ C.area s h = A.area s h)
    (inf : ∀ s h, B.area s h ⊓ C.area s h = D.area s h)
    (right : ∀ s h, D.area s h ≤ C.area s h)
    (surj : ∀ s h, Surjective (X.res (right s h)))
    (b : X.Sharp B) (c : X.Sharp C) (d : X.Sharp D) :
    X.Sharp A := by
  have r (s) (h) : Ribbon (A.area s h)
      (fun n ↦ (Ribbon.once B C n).area s h)
      (fun n ↦ (Ribbon.once D C n).area s h) := by
    have e (P : Cube Area I) : (fun n ↦ (Ribbon.once P C n).area s h) =
        Ribbon.once (P.area s h) (C.area s h) := by
      funext n
      cases n <;> rfl
    rw [e,e, ← sup, ← inf]
    exact Ribbon.pair le_sup_left le_sup_right le_rfl inf_le_left inf_le_right le_rfl
  refine Sharp.ribbon xs _ _ r ?_ (fun | 0 => b | _+1 => c) (fun | 0 => d | _+1 => c)
  intro s h n
  cases n with
  | zero => exact surj s h
  | succ => exact (X.bijective_res le_rfl le_rfl).2


end Sys
end
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
