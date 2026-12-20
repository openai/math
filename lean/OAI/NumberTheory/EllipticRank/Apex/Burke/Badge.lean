module
public import OAI.NumberTheory.EllipticRank.Apex.Burke.Route

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

namespace Burke
namespace Route

variable {l m n : ℕ}
variable (r : Route l m n)

/-- Inner indices i of route (a prefix). -/
abbrev Node := {i : Fin l // ∃ k, r.y i k}

def row (i : r.Node) : Fin m := i.property.choose

theorem row_mem (i : r.Node) : r.y i (r.row i) := i.property.choose_spec

theorem row_eq (i : r.Node) (k : Fin m) : r.y i k ↔ r.row i = k := by
  constructor
  · intro h
    rcases le_total k (r.row i) with le|le
    · exact (r.ychain (r.row_mem i) h le_rfl le).2
    · exact (r.ychain h (r.row_mem i) le_rfl le).2.symm
  · rintro rfl
    apply row_mem

def Mark (i : r.Node) := ∃ j, r.x i j

variable {r}

def lane {i : r.Node} (h : r.Mark i) : Fin n := h.choose

theorem lane_mem {i : r.Node} (h : r.Mark i) : r.x i (lane h) := h.choose_spec

theorem lane_eq {i : r.Node} (h : r.Mark i) (j : Fin n) : r.x i j ↔ lane h = j := by
  constructor
  · intro hj
    rcases le_total (lane h) j with le|le
    · exact (r.xchain (lane_mem h) hj le_rfl le).2
    · exact (r.xchain hj (lane_mem h) le_rfl le).2.symm
  · rintro rfl
    apply lane_mem

def base (l : ℕ) : ℤ := 2*((l:ℤ)^2+1)

/-- Competing injective column assignment f loses: first
deviation increases column number; its weight outweighs any later savings. -/
private theorem priority_aux (cost : r.Node → Fin l → ℤ)
    (f : r.Node → Fin l) (inj : Function.Injective f)
    (wt : r.Node → ℕ)
    (lin : ∀ i, f i ≠ i → ∀ j, cost i j = base l ^ wt i * j.val)
    (strict : ∀ i j, f i ≠ i → f j ≠ j → i.val < j.val → wt j < wt i)
    (ne : f ≠ Subtype.val) :
    ∑ i, cost i i < ∑ i, cost i (f i) := by
  have bad : (Finset.univ.filter fun i => f i ≠ i).Nonempty := by
    obtain ⟨i,h⟩ := Function.ne_iff.mp ne
    exact ⟨i, by simp [h]⟩
  obtain ⟨a,ha,first⟩ := Finset.exists_min_image _ Subtype.val bad
  simp only [Finset.mem_filter, Finset.mem_univ,true_and] at ha first
  have gt : a.val < f a := by
    by_contra! le
    let b : r.Node := ⟨f a,r.closed (r.row_mem a) le⟩
    have e : f b = f a := by
      by_contra h; exact ha (le.antisymm (first b h))
    exact ha (congrArg Subtype.val (inj e))
  have bp : 1 ≤ base l := by unfold base; nlinarith
  have wp : ∀ k : ℕ, 0 < base l ^ k := fun k => pow_pos (by omega) k
  let w := base l ^ wt a
  have pos : 0 < w := wp _
  have test (i : r.Node) :
      (if i = a then base l * w else 0) ≤
        w * l + base l * (cost i (f i) - cost i i) := by
    have bn : 0 ≤ base l := by omega
    split
    · subst i
      have le : w ≤ cost a (f a) - cost a a := by
        rw [lin a ha,lin a ha, ←mul_sub]
        exact le_mul_of_one_le_right pos.le (by omega)
      exact (mul_le_mul_of_nonneg_left le bn).trans
        (le_add_of_nonneg_left (by positivity))
    · rename_i h
      by_cases eq : f i = i
      · rw [eq,sub_self,mul_zero,add_zero]; positivity
      rw [lin i eq,lin i eq]
      have small : base l * base l ^ wt i ≤ w := by
        rw [←pow_succ']
        apply pow_le_pow_right₀ bp
        exact strict _ _ ha eq ((first i eq).lt_of_ne (fun e => h (Subtype.ext e.symm)))
      rw [←mul_sub,←mul_assoc, ←neg_le_iff_add_nonneg, neg_mul_eq_mul_neg,neg_sub]
      exact le_trans (mul_le_mul_of_nonneg_left
        (show ((i.val.val:ℤ)-(f i).val) ≤ (l:ℤ) from by omega)
        (mul_nonneg bn (wp _).le)) (mul_le_mul_of_nonneg_right small (by positivity))
  have q := Finset.sum_le_sum (s := Finset.univ) (fun i _ => test i)
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _),
    Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ←Finset.mul_sum, Finset.sum_sub_distrib] at q
  have count : Fintype.card r.Node ≤ l := by
    simpa using Fintype.card_le_of_injective
      (Subtype.val : r.Node → Fin l) Subtype.val_injective
  have area : (Fintype.card r.Node:ℤ) * l < base l := by
    unfold base; norm_cast; nlinarith
  by_contra! le
  nlinarith [mul_lt_mul_of_pos_right area pos]

def cx (i : Fin l) (j : Fin n) : ℤ := base l ^ j.val * i.val
def cy (k : Fin m) (i : Fin l) : ℤ := base l ^ (m-k.val) * i.val

variable (r)

def cx' (i : r.Node) (a : Fin l) :=
  if h : r.Mark i then cx a (lane h) else 0

/-- Weight in determinant term with column assignment f,
row permutation p. -/
def charge (f : r.Node → Fin l) (p : Equiv.Perm r.Node) :=
  ∑ i, (r.cx' i (f i) + cy (r.row (p i)) (f i))

/-- Both X and Y contributions minimized in diagonal term;
unique minimum for their sum. -/
theorem priority (f : r.Node → Fin l) (p : Equiv.Perm r.Node)
    (inj : Function.Injective f)
    (rule : ∀ i, ¬ r.Mark i → f i = i)
    (low : r.charge f p ≤ r.charge Subtype.val 1) :
    f = Subtype.val ∧ p = 1 := by
  have x (ne : f ≠ Subtype.val) :
      ∑ i, r.cx' i i < ∑ i, r.cx' i (f i) := by
    have mark i (ne : f i ≠ i) : r.Mark i :=
      of_not_not fun h => ne (rule i h)
    refine priority_aux _ f inj
      (fun i => if h : r.Mark i then (lane h).val else 0)
      (fun i h _ => by rw [cx',dite_eq_left (mark i h),dite_eq_left (mark i h)]; rfl) ?_ ne
    intro i j hi hj lt
    rw [dite_eq_left (mark i hi),dite_eq_left (mark j hj)]
    exact Fin.val_fin_lt.mpr (lt_of_not_ge fun le =>
      lt.ne (r.xchain (lane_mem (mark i hi)) (lane_mem (mark j hj)) lt.le le).1)
  have y (ne : f ∘ p.symm ≠ Subtype.val) :
      ∑ i, cy (r.row i) i.val < ∑ i, cy (r.row i) ((f ∘ p.symm) i) := by
    refine priority_aux (fun i => cy (r.row i)) _ (inj.comp p.symm.injective)
      (fun i => m-(r.row i).val) (fun _ _ _ => rfl) ?_ ne
    intro i j _ _ lt
    have : r.row i < r.row j := lt_of_not_ge fun le =>
      lt.ne (r.ychain (r.row_mem i) (r.row_mem j) lt.le le).1
    omega
  have reindex : (∑ i, cy (r.row (p i)) (f i)) =
      ∑ i, cy (r.row i) ((f ∘ p.symm) i) := by
    conv => rhs; rw [←Equiv.sum_comp p]
    simp
  simp only [charge, Finset.sum_add_distrib, Equiv.Perm.one_apply,reindex] at low
  by_cases hp : f ∘ p.symm = Subtype.val
  · rw [hp,add_le_add_iff_right] at low
    have hf : f = Subtype.val := by_contra fun ne => (x ne).not_ge low
    rw [hf] at hp
    refine ⟨hf,Equiv.ext fun i => Subtype.ext ?_⟩
    simpa using (congrFun hp (p i)).symm
  · have ylt := y hp
    by_cases hf : f = Subtype.val
    · subst f; omega
    · have := x hf; omega

end Route
end Burke
end OAI.NumberTheory.EllipticRank.Apex
