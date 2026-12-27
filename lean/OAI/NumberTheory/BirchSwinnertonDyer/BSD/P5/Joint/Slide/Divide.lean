module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint.Slide.Differentiate

/-! # Division of germs by z − a (including at a boundary point). -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint

open _root_.CategoryTheory CategoryTheory P3 P3.Vol

namespace Slide

open Germ Precision Filter Limits

variable {S : Probe} [S.Saturated] {d : Disk}
variable (i : Index) (x : Ban ℂ S) (X : Entire (Ban ℂ S))

open Linear Preadditive
variable {a : ℂ} {n : ℕ}

/-- Divided differences. -/
def down (ha : a ∈ d.set) : Lower d where
  a j k := if k < j then (a-d.c)^(j-(k+1)) else 0
  triangular j k h := _root_.ite_eq_right (by omega)
  moderate P hp ep := by
    have h := P.pos
    refine ⟨P.disk.r⁻¹, by positivity, fun j k => ?_⟩
    split
    · rename_i l
      have t : ‖a-d.c‖ ≤ P.disk.r := by
        rw [← ep, ← dist_eq_norm]
        exact Disk.mem.mp (Disk.le_iff_subset.mp hp.inside.le ha)
      rw [norm_div, norm_mul, norm_pow, norm_pow, norm_pow, r, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos h]
      refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (by simp))
      rw [← one_div, div_le_div_iff₀ (by positivity) h, one_mul, mul_assoc, ← pow_succ]
      exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) t _)
        (by positivity)) (by rw [← pow_add, Nat.sub_add_cancel l])
    · rw [zero_mul, zero_div, norm_zero]
      positivity

lemma col (ha : a ∈ d.set) (j k) :
    (down ha).a (j+1) k - (a-d.c) * (down ha).a j k = if j=k then 1 else 0 := by
  rcases lt_trichotomy k j with l|rfl|l
  · simp [down, l, Nat.lt_succ_of_lt l, l.ne', ← pow_succ',
      show j+1-(k+1) = (j-(k+1))+1 by omega]
  · simp [down]
  · simp [down, l.ne, l.not_gt, show ¬ k < j+1 by omega]

lemma row (ha : a ∈ d.set) (j k) :
    (down ha).a j k - (a-d.c) * (down ha).a j (k+1) = if j=k+1 then 1 else 0 := by
  cases j with
  | zero => simp [down]
  | succ j =>
    have t : (down ha).a (j+1) (k+1) = (down ha).a j k := by simp [down]
    simp [t,col]

variable {X} {f : X ⟶ X}

def LinearAt (d : Disk) (a : ℂ) (f : X ⟶ X) : Prop :=
  ∀ j, chart d f j =
    ((if j = 1 then (1 : ℂ) else 0) - (a-d.c) * (if j = 0 then 1 else 0)) • 𝟙 _

namespace LinearAt

lemma entry (hf : LinearAt d a f) (b : Round d) (j k : Fin n) :
    u _ b.toIdx j ≫ jAt b.toIdx n f ≫ v _ b.toIdx k =
      ((if j.val+1 = k.val then (1 : ℂ) else 0) -
       (a-d.c) * (if j.val = k.val then 1 else 0)) • 𝟙 _ := by
  rw [j_entry]
  split
  · simp only [hf _,show k.val-j.val=1 ↔ j.val+1=k.val by omega,
      show k.val-j.val=0 ↔ j.val=k.val by omega]
  · rw [_root_.ite_eq_right (by omega), _root_.ite_eq_right (by omega), mul_zero, sub_self, zero_smul]

lemma on_u (hf : LinearAt d a f) (b : Round d) (j : Fin n) (hj : j.val+1 < n) :
    u _ b.toIdx j ≫ jAt b.toIdx n f =
      u _ b.toIdx ⟨j.val+1,hj⟩ - (a-d.c) • u _ b.toIdx j := by
  refine v_ext _ b.toIdx fun k => ?_
  rw [Category.assoc, hf.entry, sub_comp, smul_comp, u_v, u_v, smul_smul, ← sub_smul]

lemma on_v (hf : LinearAt d a f) (b : Round d) (k : ℕ) (hk : k+1 < n) :
    jAt b.toIdx n f ≫ v _ b.toIdx ⟨k+1,hk⟩ =
      v _ b.toIdx ⟨k,by omega⟩ - (a-d.c) • v _ b.toIdx ⟨k+1,hk⟩ := by
  refine u_ext _ b.toIdx fun j => ?_
  rw [hf.entry, comp_sub, comp_smul, u_v, u_v, smul_smul, ← sub_smul]
  simp

/-- Multiplication then division. -/
lemma section_eq (hf : LinearAt d a f) (ha : a ∈ d.set) :
    (O i d).map f ≫ (down ha).slide i X = 𝟙 _ := by
  apply Reads.trim ((Reads.map i d f).comp ((down ha).reads i X)) (Reads.id ..)
  intro b n j k hj hk
  rw [Category.assoc, ← Category.assoc, hf.on_u _ _ hj, sub_comp, smul_comp,
    Lower.read, Lower.read, smul_smul, ← sub_smul, Category.id_comp, u_v]
  rw [col]

def eval (f : X ⟶ X) (ha : a ∈ d.set) : G i X d ⟶ (asFunctor i).obj X.base :=
  (𝟙 _ - (down ha).slide i X ≫ (O i d).map f) ≫ head i X d

lemma const_eval (ha : a ∈ d.set) :
    const i d X ≫ eval i f ha = 𝟙 _ := by
  rw [eval, ← Category.assoc, comp_sub, Category.comp_id, ← Category.assoc,
    (down ha).const_zero i (by simp [down]), zero_comp, sub_zero, const_head]

omit [S.Saturated] in
lemma freeze_v (P : Idx) (k : Fin n) :
    freeze x n ≫ v x P k = if k.val = 0 then v x P k else 0 := by
  have := Fin.pos k
  rw [freeze, _root_.dite_eq_left (by omega), v, comp_smul, Category.assoc]
  split
  · rw [show k = ⟨0,by omega⟩ by ext; assumption,
      Ban.ι_π_self, Category.comp_id]
  · rw [Ban.ι_π_ne _ (by intro h; subst k; simp_all), comp_zero, smul_zero]

lemma remainder (hf : LinearAt d a f) (ha : a ∈ d.set) :
    eval i f ha ≫ const i d X = 𝟙 _ - (down ha).slide i X ≫ (O i d).map f := by
  rw [eval, Category.assoc]
  have r := (Reads.id i X d).sub (((down ha).reads i X).comp (Reads.map i d f))
  apply Reads.trim (r.comp (head_reads i X d)) r
  intro b n j k _ _
  rw [Category.assoc _ (freeze ..), freeze_v]
  split
  · rfl
  · rcases k with ⟨_|k,hk⟩
    · contradiction
    rw [comp_zero, comp_zero, sub_comp, Category.id_comp, comp_sub,
      Category.assoc, hf.on_v, comp_sub, comp_smul, comp_sub, comp_smul,
      Lower.read, Lower.read, u_v, smul_smul, ← sub_smul _ ((a-d.c) * _), row, sub_self]

lemma kill (hf : LinearAt d a f) (ha : a ∈ d.set) :
    (O i d).map f ≫ eval i f ha = 0 := by
  rw [eval, ← Category.assoc, comp_sub, Category.comp_id, ← Category.assoc, hf.section_eq,
    Category.id_comp, sub_self, zero_comp]

/-- Endpoints are detected on constants after killing (z−a). -/
lemma only_const (hf : LinearAt d a f) (ha : a ∈ d.set)
    {Z} (g : G i X d ⟶ Z) (h : (O i d).map f ≫ g = 0) :
    eval i f ha ≫ const i d X ≫ g = g := by
  rw [← Category.assoc, hf.remainder, sub_comp, Category.assoc, h, comp_zero, sub_zero,
    Category.id_comp]

end LinearAt

end Slide
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint
