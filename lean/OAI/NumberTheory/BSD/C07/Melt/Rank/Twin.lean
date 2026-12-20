module

public import OAI.NumberTheory.BSD.C07.Melt.Rank.Rig
public import OAI.NumberTheory.BSD.C07.Pair.Plus.View
public import OAI.NumberTheory.BSD.FParts

/-!
# Pair trial geometry

There are two rigs; each selects one vertical width axis,
one horizontal width axis and a probe pair. To read the trial, we
will first form a coupled system on both verticals and both horizontals,
then append both probes. Here we line up the scopes for those
operations, and verify the corresponding view arithmetic.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 2

namespace OAI.NumberTheory.BSD.C07.Rank
open Trial

variable {α : Type*}

/-- Reference order is false then true. -/
@[reducible] def vec (x y : α) : Bool → α
  | false => x
  | true => y

@[simp] lemma vec_false (x y : α) : vec x y false = x := rfl
@[simp] lemma vec_true (x y : α) : vec x y true = y := rfl

lemma vec_injective {x y : α} (h : x ≠ y) : Function.Injective (vec x y) := by
  rintro (_ | _) (_ | _) <;> simp [h, Ne.symm h]

lemma vec_pos {x y : ℚ} (hx : 0 < x) (hy : 0 < y) : ∀ b, 0 < vec x y b := by
  rintro (_ | _) <;> assumption

/-- Reversible Bool pairing, by the active coordinate. -/
@[reducible] def lead : Bool → α → α → Bool → α
  | false => vec
  | true => fun x y => vec y x

@[simp] lemma lead_here (b) (x y : α) : lead b x y b = x := by cases b <;> rfl

@[simp] lemma lead_there (b) (x y : α) : lead b x y (!b) = y := by cases b <;> rfl

lemma lead_pos (b) {x y : ℚ} (hx : 0 < x) (hy : 0 < y) : ∀ j, 0 < lead b x y j := by
  cases b
  · exact vec_pos hx hy
  · exact vec_pos hy hx

lemma lead_update (b) (x y u : α) :
    Function.update (lead b x y) b u = lead b u y := by
  funext j
  cases b <;> cases j <;> rfl

structure Twin (r s : Rig) : Prop where
  disj : Disjoint r.scope s.scope

namespace Twin

variable {r s : Rig} (h : Twin r s)
include h

lemma base : FParts₂ r.base s.base (r.base ∪ s.base) :=
  .of_disjoint (h.disj.mono r.base_subset s.base_subset)

lemma probe : FParts₂ r.probe s.probe (r.probe ∪ s.probe) :=
  .of_disjoint (h.disj.mono r.probe_subset s.probe_subset)

lemma split :
    FParts₂ (r.base ∪ s.base) (r.probe ∪ s.probe) (r.scope ∪ s.scope) := by
  constructor
  · exact Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr ⟨r.disj, h.disj.mono r.base_subset s.probe_subset⟩,
       Finset.disjoint_union_right.mpr ⟨h.disj.symm.mono s.base_subset r.probe_subset, s.disj⟩⟩
  · exact Finset.union_union_union_comm ..

lemma ne {y z : Axis} (hy : y ∈ r.scope) (hz : z ∈ s.scope) : y ≠ z :=
  fun e => Finset.disjoint_left.mp h.disj hy (e.symm ▸ hz)

lemma y_ne : r.y ≠ s.y := h.ne r.y_mem_scope s.y_mem_scope

lemma z_ne : r.z ≠ s.z := h.ne r.z_mem_scope s.z_mem_scope

lemma axes : FParts₂ {r.y, s.y} {r.z, s.z} (r.base ∪ s.base) := by
  have hyz : r.y ≠ s.z := h.ne r.y_mem_scope s.z_mem_scope
  have hzy : s.y ≠ r.z := (h.ne r.z_mem_scope s.y_mem_scope).symm
  constructor
  · simp [hyz.symm, hzy.symm]
  · simp only [Rig.base, ← Finset.singleton_union]
    exact Finset.union_union_union_comm ..

omit h in
lemma uniform_y (r s : Rig) : Uniform {r.y, s.y} .E := by simp [Uniform, AllDiv]

omit h in
lemma uniform_z (r s : Rig) : Uniform {r.z, s.z} .E := by simp [Uniform, AllDiv]

def pairEquiv {y z : Axis} (ne : y ≠ z) : Bool ≃ ({y,z} : Scope) :=
  Equiv.ofBijective (vec ⟨y, by simp⟩ ⟨z, by simp⟩) (by
    refine ⟨vec_injective (fun h => ne (congrArg Subtype.val h)), ?_⟩
    rintro ⟨a, ha⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    obtain rfl | rfl := ha
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩)

def z : Bool ≃ ({r.z, s.z} : Scope) := pairEquiv h.z_ne

@[simp] lemma z_false : h.z false = ⟨r.z, by simp⟩ := rfl
@[simp] lemma z_true : h.z true = ⟨s.z, by simp⟩ := rfl

variable {κ : Type} {i j : κ} (ne : i ≠ j) (a : κ → ℚ)

def view : View κ {r.y,s.y} where
  e := (pairEquiv h.y_ne).symm.toEmbedding.trans ⟨vec i j, vec_injective ne⟩
  a := a

@[simp] lemma e_left : (h.view ne a).e ⟨r.y, by simp⟩ = i := by
  change vec i j ((pairEquiv h.y_ne).symm (pairEquiv h.y_ne false)) = i
  rw [Equiv.symm_apply_apply]

@[simp] lemma e_right : (h.view ne a).e ⟨s.y, by simp⟩ = j := by
  change vec i j ((pairEquiv h.y_ne).symm (pairEquiv h.y_ne true)) = j
  rw [Equiv.symm_apply_apply]

lemma valid (ha : ∀ k, 0 < a k) : (h.view ne a).Valid .E :=
  ⟨uniform_y .., fun k _ => ha k⟩

lemma width (b : κ → ℚ) (c : Bool → ℚ) :
    diagW (fun y => b ((h.view ne a).e y)) + diagW (fun z => c (h.z.symm z)) =
      r.diag (b i) (c false) + s.diag (b j) (c true) := by
  rw [diagW_pair h.y_ne, diagW_pair h.z_ne, Rig.diag_rat, Rig.diag_rat, h.e_left,
    h.e_right, ← h.z_false, ← h.z_true, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact add_add_add_comm ..

lemma widths {x y : ℚ} (hx : 0 < x) (hy : 0 < y) (ha : ∀ k, 0 < a k) :
    ∃ b : κ → ℚ, (∀ k, 0 < b k) ∧ b i = x ∧ b j = y ∧
      ∀ k ∉ Set.range (h.view ne a).e, b k = a k := by
  let v := h.view ne a
  let c := vec x y ∘ (pairEquiv h.y_ne).symm
  have e (b) : v.fill c (vec i j b) = vec x y b := by
    have hv : v.e (pairEquiv h.y_ne b) = vec i j b := by
      change vec i j ((pairEquiv h.y_ne).symm (pairEquiv h.y_ne b)) = _
      rw [Equiv.symm_apply_apply]
    rw [← hv, View.fill_e]
    exact congrArg (vec x y) ((pairEquiv h.y_ne).symm_apply_apply b)
  exact ⟨v.fill c,
    (h.valid ne a ha).fill_pos (fun _ => vec_pos hx hy _), e false, e true,
    fun _ hk => v.fill_out c hk⟩

open Finset

open Classical in
def margin [Finite κ] (i j : κ) (a : κ → ℚ) : ℝ :=
  letI := Fintype.ofFinite κ
  ∏ k ∈ (univ.erase i).erase j, (a k : ℝ)

lemma prod_margin [Fintype κ] {b : κ → ℚ}
    (hb : ∀ k ∉ Set.range (h.view ne a).e, b k = a k) :
    ∏ k, (b k : ℝ) = margin i j a * b i * b j := by
  classical
  have hm : margin i j a = ∏ k ∈ (univ.erase i).erase j, (a k : ℝ) := by
    unfold margin
    rw [Subsingleton.elim (Fintype.ofFinite κ) (inferInstance : Fintype κ)]
  have hout (k : κ) (hk : k ∈ (univ.erase i).erase j) :
      k ∉ Set.range (h.view ne a).e := by
    obtain ⟨hnj, hk⟩ := mem_erase.mp hk
    have hni := (mem_erase.mp hk).1
    rintro ⟨⟨y,hy⟩, ey⟩
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl
    · rw [h.e_left] at ey
      exact hni ey.symm
    · rw [h.e_right] at ey
      exact hnj ey.symm
  rw [← prod_erase_mul _ _ (mem_univ i), ← prod_erase_mul _ _
    (show j ∈ univ.erase i from mem_erase.mpr ⟨ne.symm, mem_univ _⟩),
    mul_right_comm, hm, prod_congr rfl (fun k hk => congrArg (fun x : ℚ => (x:ℝ)) (hb k (hout k hk)))]

end Twin

end OAI.NumberTheory.BSD.C07.Rank
