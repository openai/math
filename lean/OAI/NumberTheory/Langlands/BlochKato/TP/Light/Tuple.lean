module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Write

/-!
# Light: joint refinements

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Light


variable {R : Type} [Ring R] {A : Type} [AddCommGroup A] [Module R A]
  {W D T : Submodule R A} {J : Type} {I : J → Type} {X : ∀ j, I j → Submodule R A}

/-- Kernel of tuple restriction. -/
def entry (D : Submodule R A) (X : ∀ j, I j → Submodule R A) (h : ∀ j, I j) :=
  D ⊔ ⨆ j, X j (h j)

/-- Splitting by each window, preserving each other window's single kernels. -/
structure Grid (W D : Submodule R A) (X : ∀ j, I j → Submodule R A) : Prop where
  base : D ≤ W
  lower (j i) : D ≤ X j i
  upper (j i) : X j i ≤ W
  detects (j) : W ⊓ ⨅ i, X j i ≤ D
  full (j) : Epic W (X j)
  inside (j k i) : Epic (X k i) (X j)

lemma base_entry (h) : D ≤ entry D X h := le_sup_left
lemma le_entry (h) (j) : X j (h j) ≤ entry D X h := (le_iSup (fun j => X j (h j)) j).trans le_sup_right

namespace Grid
variable (g : Grid W D X) {x : A}
include g

lemma entry_le (h) : entry D X h ≤ W :=
  sup_le g.base (iSup_le (fun j => g.upper j _))

lemma apart (j) {i k} (n : k ≠ i) : W ≤ X j i ⊔ X j k :=
  (g.full j i).trans (sup_le_sup le_rfl (rest_other n))


omit g in
private lemma rest_mono' (h : T ≤ W) (j i) :
    rest T (X j) i ≤ rest W (X j) i :=
  rest_mono h le_rfl i

/-- Any output for one tooth dies in all other kernels, uniquely mod D;
so it preserves membership in every single kernel. -/
private lemma saved (j i k a) (hx : x ∈ X k a)
    {z} (hz : z ∈ rest W (X j) i) (t : z - x ∈ X j i) :
    z ∈ X k a := by
  obtain ⟨y,hy,e⟩ := (g.inside j k a).single i hx
  have r := (rest W (X j) i).sub_mem hz (rest_mono' (g.upper k a) j i hy)
  have n : z - y ∈ D := by
    refine g.detects j ⟨r.1,(Submodule.mem_iInf _).mpr (fun b => ?_)⟩
    by_cases m : b = i
    · subst b
      simpa using (X j i).sub_mem t e
    · exact rest_other m r
  simpa using (X k a).add_mem (g.lower k a n) hy.1

lemma epic [Finite J] : Epic W (entry D X) := by
  classical
  let := Fintype.ofFinite J
  intro h x hx
  have aux (s : Finset J) : ∃ z ∈ W, x - z ∈ entry D X h ∧
      ∀ j ∈ s, ∀ a, a ≠ h j → z ∈ X j a := by
    induction s using Finset.induction_on with
    | empty => exact ⟨x,hx,by simp, by simp⟩
    | @insert j s _ ih =>
      obtain ⟨z,hz,k,l⟩ := ih
      obtain ⟨y,r,t⟩ := (g.full j).single (h j) hz
      refine ⟨y,r.1, ?_,fun k m a ne => ?_⟩
      · simpa using (entry D X h).sub_mem k (le_entry h j t)
      · rcases Finset.mem_insert.mp m with rfl|m
        · exact rest_other ne r
        exact g.saved j (h j) k a (l k m a ne) r t
  obtain ⟨z,hz,k,l⟩ := aux Finset.univ
  refine Submodule.mem_sup.mpr
    ⟨x-z,k,z,⟨hz,(Submodule.mem_iInf _).mpr ?_⟩,sub_add_cancel ..⟩
  refine fun f => (Submodule.mem_iInf _).mpr (fun n => ?_)
  obtain ⟨j,t⟩ : ∃ j, f j ≠ h j := by
    by_contra! e
    exact n (funext e)
  exact le_entry f j (l j (Finset.mem_univ j) _ t)

variable [Finite J] [∀ j, Finite (I j)]

lemma refineTuple (hx : x ∈ W) (d : D ≤ T) (w : T ≤ W)
    (e : ∀ j, Epic T (X j)) (n : x ∉ T) :
    ∃ h, x ∉ T ⊔ entry D X h := by
  classical
  let := Fintype.ofFinite J
  have aux (s : Finset J) : ∃ U, T ≤ U ∧ U ≤ W ∧ (∀ j, Epic U (X j)) ∧ x ∉ U ∧
      ∀ j ∈ s, ∃ i, X j i ≤ U := by
    induction s using Finset.induction_on with
    | empty => exact ⟨T,le_rfl,w,e,n, by simp⟩
    | @insert j s _ ih =>
      obtain ⟨U,t,u,p,q,l⟩ := ih
      obtain ⟨i,z⟩ : ∃ i, x ∉ X j i ⊔ U := by
        by_contra! z
        apply q
        have r : W ⊓ ⨅ i, (X j i ⊔ U) ≤ U := by
          rw [(p j).inter u]
          exact sup_le ((g.detects j).trans (d.trans t)) le_rfl
        exact r ⟨hx,(Submodule.mem_iInf _).mpr z⟩
      refine ⟨X j i ⊔ U,t.trans le_sup_right,sup_le (g.upper j i) u,
        fun k => (g.inside k j i).sup (p k),z,fun k m => ?_⟩
      rcases Finset.mem_insert.mp m with rfl|m
      · exact ⟨i,le_sup_left⟩
      obtain ⟨a,t⟩ := l k m
      exact ⟨a,t.trans le_sup_right⟩
  obtain ⟨U,t,_,_,n,l⟩ := aux Finset.univ
  choose h i using fun j => l j (Finset.mem_univ j)
  exact ⟨h,fun m => n (sup_le t (sup_le (d.trans t) (iSup_le i)) m)⟩

lemma detect (hx : x ∈ W) (k : ∀ h, x ∈ entry D X h) : x ∈ D := by
  by_contra n
  obtain ⟨h,u⟩ := g.refineTuple hx le_rfl g.base (fun j => Epic.of_le (g.lower j)) n
  exact u (Submodule.mem_sup_right (k h))

lemma incident (hx : x ∈ W) (j i) (k : ∀ h : ∀ j, I j, h j = i → x ∈ entry D X h) :
    x ∈ X j i := by
  by_contra n
  obtain ⟨h,u⟩ := g.refineTuple hx (g.lower j i) (g.upper j i) (fun s => g.inside s j i) n
  apply u
  by_cases m : h j = i
  · exact Submodule.mem_sup_right (k h m)
  exact sup_le_sup le_rfl (le_entry h j) (g.apart j m hx)

end Grid
end OAI.NumberTheory.Langlands.BlochKato.TP.Light
