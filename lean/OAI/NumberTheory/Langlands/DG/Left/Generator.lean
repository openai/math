module

public import OAI.NumberTheory.Langlands.DG.Vec.Cone
public import OAI.NumberTheory.Langlands.DG.Vec.Scalar
public import OAI.NumberTheory.Langlands.DG.Vec.Prods
public import OAI.NumberTheory.Langlands.DG.Arity.Change
public import OAI.NumberTheory.Langlands.DG.Arity.Generators
public import OAI.NumberTheory.Langlands.DG.DiagZero
import OAI.NumberTheory.Langlands.DG.Sample.Weak

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Left

open _root_.CategoryTheory Limits Vec Arity

variable {K : Shape}


/-- Reflections for evaluation on modules. -/
theorem reflect (i : K.Obj) (X : vec.Obj) : (vert vec i).HasReflection X := by
  obtain ⟨_,_,w⟩ := Sample.weak i X
  exact w.hasReflection (vert_prod i)

/-- The evaluation at i is represented by Y, with the given element. -/
def Represents (i : K.Obj) (Y : Diag K vec) (x : (Y.ob i).H 0) : Prop :=
  ∀ Z, Function.Bijective (fun f : Y ⟶ Z => H 0 (atV f i) x)

theorem represents_iff (i : K.Obj) (Y : Diag K vec) (u : S 0 ⟶ Y.ob i) :
    Represents i Y (probe 0 _ u) ↔ (vert vec i).Reflects (Y := Y) u := by
  refine forall_congr' (fun Z => ?_)
  have e : (fun f : Y ⟶ Z => H 0 (atV f i) (probe 0 _ u)) =
      probe 0 (Z.ob i) ∘ (fun f : Y ⟶ Z => u ≫ atV f i) :=
    funext (fun _ => (probe_comp ..).symm)
  rw [e]
  exact (probe_bijective ..).of_comp_iff' _

theorem reps (i : K.Obj) : ∃ Y x, Represents i Y x := by
  obtain ⟨Y,u,h⟩ := reflect i (S 0)
  exact ⟨_,_,(represents_iff i Y u).mpr h⟩

theorem scalar_detect (Y : vec.Obj) (h : Orth (S 0) Y) : IsZero Y := by
  apply Vec.isZero
  intro n
  obtain ⟨s,e,_⟩ := S_shift 0 n (-n) (by omega)
  rw [← e,(s.tri_iso.some.homFromEquiv (Z := Y)).subsingleton_congr]
  exact (orth_left _ _).mp h _

variable {i : K.Obj} {Y : Diag K vec} {x : (Y.ob i).H 0}

theorem Represents.arrow (h : Represents i Y x) : ∃ u : S 0 ⟶ Y.ob i,
    probe 0 _ u = x ∧ (vert vec i).Reflects (Y := Y) u := by
  obtain ⟨u,rfl⟩ := (probe_bijective ..).surjective x
  exact ⟨u,rfl,(represents_iff ..).mp h⟩

theorem Represents.compact (h : Represents i Y x) : FinSupp Y := by
  obtain ⟨_,_,r⟩ := h.arrow
  exact (Vec.compact 0).reflect r (vert_sum i)

theorem Represents.orth (h : Represents i Y x) (Z : Diag K vec) :
    Orth Y Z ↔ IsZero (Z.ob i) := by
  obtain ⟨u,_,r⟩ := h.arrow
  exact (reflection_orth _ r Z).trans ⟨scalar_detect _,Orth.of_right⟩

theorem compactGen (G : K.Obj → Diag K vec) (h : ∀ i, ∃ x, Represents i (G i) x) :
    CompactGen G := by
  choose x r using h
  exact ⟨fun i => (r i).compact, fun Z k =>
    Diag.isZero_of_ob (fun i => ((r i).orth Z).mp (k i))⟩

end Left
end OAI.NumberTheory.Langlands.DG
