module

public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Tactic.Abel

/-!
# Light: patching

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Light


variable {R : Type} [Ring R] {A : Type} [AddCommGroup A] [Module R A]
  {W U V T : Submodule R A} {I : Type} {K L : I → Submodule R A}

/-- Meet within `W`, omitting index i. -/
def rest (W : Submodule R A) (K : I → Submodule R A) (i : I) :=
  W ⊓ ⨅ j, ⨅ (_ : j ≠ i), K j

/-- One-tooth interpolation from inputs in W to output space U. -/
def Writes (W U : Submodule R A) (K : I → Submodule R A) : Prop :=
  ∀ i, W ≤ K i ⊔ rest U K i

abbrev Epic (W : Submodule R A) (K : I → Submodule R A) : Prop :=
  Writes W W K

lemma le_rest {i} (h : T ≤ W) (k : ∀ j, j ≠ i → T ≤ K j) : T ≤ rest W K i :=
  le_inf h (le_iInf fun j => le_iInf (k j))

lemma rest_le (i) : rest W K i ≤ W := inf_le_left

lemma rest_other {i j : I} (n : j ≠ i) : rest W K i ≤ K j :=
  inf_le_right.trans (iInf₂_le j n)

lemma rest_mono (h : U ≤ V) (k : K ≤ L) (i) : rest U K i ≤ rest V L i :=
  le_rest ((rest_le i).trans h) (fun j n => (rest_other n).trans (k j))

lemma Writes.mono (h : Writes W U K) (t : T ≤ W) (v : U ≤ V) (k : K ≤ L) :
    Writes T V L :=
  fun i => (t.trans (h i)).trans (sup_le_sup (k i) (rest_mono v k i))

lemma Writes.weaken (h : Writes W U K) (k : K ≤ L) : Writes W U L :=
  h.mono le_rfl le_rfl k

lemma Epic.of_le (h : ∀ i, W ≤ K i) : Epic W K :=
  fun i => (h i).trans le_sup_left

lemma Epic.bot : Epic ⊥ K := Epic.of_le (fun _ => bot_le)

lemma Epic.sup (h : Epic W K) (u : Epic U K) : Epic (W ⊔ U) K :=
  fun i => sup_le (h.mono le_rfl le_sup_left le_rfl i) (u.mono le_rfl le_sup_right le_rfl i)

lemma Epic.iSup {J : Sort*} {T : J → Submodule R A} (h : ∀ j, Epic (T j) K) :
    Epic (⨆ j, T j) K :=
  fun i => iSup_le fun j => (h j).mono le_rfl (le_iSup T j) le_rfl i

/-- Cancel a charge paid separately per tooth. -/
lemma Writes.cancel (h : Writes W U K) (t : ∀ i, T ≤ W ⊔ K i) : Writes T U K :=
  fun i => (t i).trans (sup_le (h i) le_sup_left)

lemma Writes.single (h : Writes W U K) (i : I) {x : A} (hx : x ∈ W) :
    ∃ y ∈ rest U K i, y - x ∈ K i := by
  obtain ⟨z,hz,y,hy,rfl⟩ := Submodule.mem_sup.mp (h i hx)
  refine ⟨y,hy,?_⟩
  rw [show y - (z+y) = -z by abel]
  exact (K i).neg_mem hz


variable [Finite I]

lemma Writes.patch (h : Writes W U K) (x : I → A) (hx : ∀ i, x i ∈ W) :
    ∃ y ∈ U, ∀ i, y - x i ∈ K i := by
  classical
  let := Fintype.ofFinite I
  choose z hz hn using fun i => h.single i (hx i)
  refine ⟨∑ i, z i, U.sum_mem (fun i _ => rest_le i (hz i)),fun i => ?_⟩
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),add_sub_assoc]
  exact (K i).add_mem ((K i).sum_mem fun j m =>
    rest_other (Finset.ne_of_mem_erase m).symm (hz j)) (hn i)

/-- Exactness of adding T on the target side. -/
lemma Epic.inter (h : Epic T K) (t : T ≤ W) :
    W ⊓ ⨅ i, (K i ⊔ T) = (W ⊓ ⨅ i, K i) ⊔ T := by
  refine le_antisymm ?_ (le_inf (sup_le inf_le_left t) (le_iInf fun i =>
    sup_le_sup (inf_le_right.trans (iInf_le K i)) le_rfl))
  rintro x ⟨xw,xk⟩
  choose z hz y hy he using fun i =>
    Submodule.mem_sup.mp ((Submodule.mem_iInf _).mp xk i)
  obtain ⟨u,hu,v⟩ := h.patch y hy
  refine Submodule.mem_sup.mpr ⟨x-u, ⟨W.sub_mem xw (t hu), (Submodule.mem_iInf _).mpr ?_⟩,
    u,hu,sub_add_cancel ..⟩
  intro i
  rw [← he i, show z i + y i - u = z i - (u - y i) by abel]
  exact (K i).sub_mem (hz i) (v i)

end OAI.NumberTheory.Langlands.BlochKato.TP.Light
