module

public import OAI.NumberTheory.Langlands.PPDefs
public import OAI.NumberTheory.Langlands.BiproDefs
public import Mathlib.Data.Finset.Lattice.Fold
import OAI.NumberTheory.Langlands.PP.CutsBasic

/-!
# Predicate products on biproducts

We use `BiproData` in order to apply this also to concrete array categories with
various coordinate systems.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac
variable {C : Ac} {ι : Type*}

theorem PP.map_finset_sum_le (S : PP C) {A B : C}
    {s : Finset ι} {f : ι → Mor A B} {p : S.pred A} {q : S.pred B}
    (h : ∀ i ∈ s, S.map (f i) p ≤ q) :
    S.map (∑ i ∈ s, f i) p ≤ q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (S.map_add_le ..).trans (sup_le (h i (by simp)) (ih fun j hj => h j (by simp [hj])))

theorem RawPP.Model.mem_fin_inf {S : RawPP C} (M : S.Model) {A : C} (s : Finset ι)
    (p : ι → S.pred A) (x : M.El A) :
    M.mem (s.inf p) x ↔ ∀ i ∈ s, M.mem (p i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mem_top]
  | insert i s _ ih => simp [mem_inf, ih]

variable [Fintype ι] {X Y : ι → C}


/-- Cartesian product block. -/
def RawPP.block (S : RawPP C) (P : BiproData X) (p : ∀ i, S.pred (X i)) : S.pred P.obj :=
  Finset.univ.inf fun i => S.pre (P.proj i) (p i)

@[simp] theorem RawPP.Model.mem_block {S : RawPP C} (M : S.Model)
    (P : BiproData X) (p : ∀ i, S.pred (X i)) (x : M.El P.obj) :
    M.mem (S.block P p) x ↔ ∀ i, M.mem (p i) (M.act (P.proj i) x) := by
  simp [block, mem_fin_inf, mem_pre]

namespace PP

variable (S : PP C) (P : BiproData X) (p : ∀ i, S.pred (X i))

theorem le_block {q} : q ≤ S.block P p ↔ ∀ i, S.map (P.proj i) q ≤ p i := by
  simp [RawPP.block, S.map_le_iff]

theorem map_proj_block_le (i) : S.map (P.proj i) (S.block P p) ≤ p i :=
  (S.le_block P p).mp le_rfl i

theorem map_incl_le_block (i) : S.map (P.incl i) (p i) ≤ S.block P p := by
  rw [le_block]
  intro j
  rw [← map_seq]
  obtain rfl | h := eq_or_ne i j
  · rw [P.diag, map_aid]
  · simp [P.off h]

@[simp] theorem map_proj_block (i) : S.map (P.proj i) (S.block P p) = p i := by
  refine le_antisymm (S.map_proj_block_le P p i) ?_
  simpa [← S.map_seq, P.diag] using S.map_mono (P.proj i) (S.map_incl_le_block P p i)


theorem block_le {q} : S.block P p ≤ q ↔ ∀ i, S.map (P.incl i) (p i) ≤ q := by
  refine ⟨fun h i => (S.map_incl_le_block ..).trans h, fun h => ?_⟩
  rw [← S.map_aid (S.block P p), ← P.total]
  apply S.map_finset_sum_le
  intro i _
  rw [map_seq, map_proj_block]
  exact h i

@[simp] theorem pre_incl_block (i) : S.pre (P.incl i) (S.block P p) = p i := by
  refine le_antisymm ?_ (S.map_le_iff.mp (S.map_incl_le_block P p i))
  simpa [← S.pre_seq, P.diag] using S.pre_mono (P.incl i) (S.map_le_iff.mp (S.map_proj_block_le P p i))

@[simp] theorem block_le_block (q) :
    S.block P p ≤ S.block P q ↔ ∀ i, p i ≤ q i := by simp [le_block]

@[simp] theorem block_bot : S.block P (fun _ => ⊥) = ⊥ :=
  bot_unique (by rw [block_le]; simp)

@[simp] theorem block_top : S.block P (fun _ => ⊤) = ⊤ :=
  top_unique (by rw [le_block]; simp)

theorem block_sup (q) :
    S.block P (fun i => p i ⊔ q i) = S.block P p ⊔ S.block P q :=
  eq_of_forall_ge_iff fun _ => by simp [block_le, S.map_le_iff, forall_and]

theorem block_inf (q) :
    S.block P (fun i => p i ⊓ q i) = S.block P p ⊓ S.block P q :=
  eq_of_forall_le_iff fun _ => by simp [le_block, forall_and]


theorem pre_block (Q : BiproData Y) (q : ∀ i, S.pred (Y i))
    (f : Mor P.obj Q.obj) (g : ∀ i, Mor (X i) (Y i))
    (h : ∀ i, f ≫ₐ Q.proj i = P.proj i ≫ₐ g i) :
    S.pre f (S.block Q q) = S.block P (fun i => S.pre (g i) (q i)) :=
  eq_of_forall_le_iff fun _ => by
    simp only [← S.map_le_iff, le_block, ← S.map_seq, h]

theorem map_block (Q : BiproData Y) (f : Mor P.obj Q.obj) (g : ∀ i, Mor (X i) (Y i))
    (h : ∀ i, f ≫ₐ Q.proj i = P.proj i ≫ₐ g i) :
    S.map f (S.block P p) = S.block Q (fun i => S.map (g i) (p i)) := by
  have h' (i) : P.incl i ≫ₐ f = g i ≫ₐ Q.incl i := by
    refine Q.ext_in fun j => ?_
    rw [Mor.seq_assoc, Mor.seq_assoc, h, ← Mor.seq_assoc]
    obtain rfl | e := eq_or_ne i j
    · simp [P.diag, Q.diag]
    · simp only [P.off e, Q.off e, Mor.zero_seq, Mor.seq_zero]
  apply eq_of_forall_ge_iff; intro _
  simp only [S.map_le_iff, block_le, ← S.pre_seq, h']


/-- Cartesian products are additive for any invariant additive on grading by a split
coordinate (grading that is itself split on predicates by a wire map). -/
theorem block_additive {G : Type*} [AddCommMonoid G]
    (v : ∀ {x}, S.pred x → G) (bot : ∀ {x}, v (⊥ : S.pred x) = 0)
    (grade : ∀ {x y} (f : Mor x y) (g : Mor y x), g ≫ₐ f = aid y →
      ∀ r, S.map g (S.map f r) ≤ r → v r = v (r ⊓ S.pre f ⊥) + v (S.map f r)) :
    v (S.block P p) = ∑ i, v (p i) := by
  classical
  suffices ∀ s : Finset ι,
      v (S.block P (fun i => if i ∈ s then p i else ⊥)) = ∑ i ∈ s, v (p i) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [bot]
  | insert i s hi ih =>
    rw [grade (P.proj i) (P.incl i) (P.diag i), map_proj_block, Finset.sum_insert hi,
      add_comm, ite_eq_left (Finset.mem_insert_self ..), ← ih]
    · congr 2
      apply eq_of_forall_le_iff
      intro _
      rw [le_inf_iff, le_block, le_block, ← map_le_iff]
      constructor
      · rintro ⟨h, h'⟩ j
        obtain rfl | e := eq_or_ne j i
        · rwa [ite_eq_right hi]
        · simpa [e] using h j

      · intro h
        refine ⟨fun j => (h j).trans ?_, by simpa [hi] using h i⟩
        obtain rfl | e := eq_or_ne j i
        · simp [hi]
        · simp [e]
    · rw [map_proj_block]
      exact S.map_incl_le_block P (fun j => if j ∈ insert i s then p j else ⊥) i

end PP
end OAI.NumberTheory.Langlands
