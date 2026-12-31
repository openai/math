module

public import OAI.NumberTheory.Langlands.AG.Dormant.Clock

/-! # Dense-eventual germs on a clock -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.AG.Dormant
open Space _root_.CategoryTheory

variable {k : Type} [Field k]

universe v
variable {C : Clock k} {i j l : C.I}

/-- Along every arrow one reaches a stage after which the property holds. -/
def Often (i : C.I) (p : ∀ j, Tick i j → Prop) :=
  ∀ j (u : Tick i j), Next j fun l v =>
    ∀ m (w : Tick l m), p m (u.follow (v.follow w))

namespace Often
variable {p q : ∀ j, Tick i j → Prop}

lemma always (f : ∀ j u, p j u) : Often i p := fun _ _ => .now (fun _ _ => f ..)

lemma mono (h : Often i p) (f : ∀ j u, p j u → q j u) : Often i q :=
  fun _ _ => (h _ _).map fun _ _ g _ _ => f _ _ (g ..)

lemma both (h : Often i p) (h' : Often i q) : Often i (fun j u => p j u ∧ q j u) :=
  fun j u => (h j u).then fun l v g =>
    (h' l (u.follow v)).map fun _ w g' _ x => ⟨g _ (w.follow x),g' _ x⟩

lemma next (h : Often i p) : Next i p :=
  (h i (.refl i)).map fun _ _ g => g _ (.refl _)
end Often

section
variable (V : C.I → Type v) [∀ i, AddCommGroup (V i)] [∀ i, Module ℚ (V i)]

abbrev Assign (i : C.I) := ∀ j, Tick i j → V j

def thinGerm (i : C.I) : Submodule ℚ (Assign V i) where
  carrier := {s | Often i (fun j u => s j u = 0)}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    exact Often.always fun _ _ => rfl
  add_mem' a b := by
    simp only [Set.mem_ofPred_eq] at a b ⊢
    exact (Often.both a b).mono fun _ _ h => add_eq_zero_iff_eq_neg.mpr (by rw [h.1,h.2,neg_zero])
  smul_mem' q _ a := by
    simp only [Set.mem_ofPred_eq] at a ⊢
    exact Often.mono a fun _ _ h => smul_eq_zero_of_right q h

abbrev Germ (i : C.I) := Assign V i ⧸ thinGerm V i

def germ (i : C.I) : Assign V i →ₗ[ℚ] Germ V i := (thinGerm V i).mkQ

variable {V}
lemma germ_zero {s : Assign V i} : germ V i s = 0 ↔ Often i (fun j u => s j u = 0) :=
  Submodule.Quotient.mk_eq_zero _

lemma germ_eq {s t : Assign V i} (h : Often i (fun j u => s j u = t j u)) :
    germ V i s = germ V i t := by
  rw [← sub_eq_zero,← map_sub,germ_zero]
  exact h.mono fun _ _ e => sub_eq_zero.mpr e

end

def occluded (i : C.I) : Submodule ℚ i.atAge.V where
  carrier := {x | Often i (fun _ u => u.push x = 0)}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    exact Often.always fun _ _ => map_zero _
  add_mem' a b := by
    simp only [Set.mem_ofPred_eq] at a b ⊢
    exact (Often.both a b).mono fun _ _ h => by rw [map_add,h.1,h.2,zero_add]
  smul_mem' q _ a := by
    simp only [Set.mem_ofPred_eq] at a ⊢
    exact Often.mono a fun _ _ h => by rw [map_smul,h,smul_zero]

abbrev Visible (i : C.I) := i.atAge.V ⧸ occluded i


def see (i : C.I) : i.atAge.V →ₗ[ℚ] Visible i := (occluded i).mkQ

lemma see_zero {x} : see i x = 0 ↔ Often i (fun _ u => u.push x = 0) :=
  Submodule.Quotient.mk_eq_zero _

lemma see_eq {x y} (h : ∀ j (u : Tick i j),
    Next j (fun _ v => v.push (u.push x) = v.push (u.push y))) :
    see i x = see i y := by
  rw [← sub_eq_zero,← map_sub,see_zero]
  exact fun j u => (h j u).map fun _ _ e _ w => by
    dsimp only
    rw [map_sub,sub_eq_zero]
    exact congrArg w.push e

def sendGerm (V : C.I → Type v) [∀ i, AddCommGroup (V i)] [∀ i, Module ℚ (V i)]
    (f : ∀ i, i.atAge.V →ₗ[ℚ] V i) (i : C.I) : i.atAge.V →ₗ[ℚ] Germ V i :=
  (germ V i).comp (LinearMap.pi fun _ => LinearMap.pi fun u => (f _).comp u.push)

abbrev Ghost (i : C.I) := Germ Visible i
abbrev haunt (i : C.I) := sendGerm Visible see i

lemma haunt_zero {x} (e : haunt i x = 0) : Next i (fun _ u => u.push x = 0) :=
  (germ_zero.mp e).next.then fun _ _ h => (see_zero.mp h).next

end OAI.NumberTheory.Langlands.AG.Dormant
