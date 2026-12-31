module
public import OAI.NumberTheory.Langlands.FiniteRS.GCD.Statement

/-!
# Adding a row: matrix identities

The stage with one more row is obtained by right translation. Right
translation by the opposite rectangle (in the *next* column) gives
modulation in this new row. Turning converts the first translation
to the second for the complementary stage.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FiniteRS.GCD

open Matrix BZ MGL

variable {K : Type} {n m d j k : ℕ}
variable [NontriviallyNormedField K]

def beam (i : Fin (d+1)) (x : Fin m → K) : Matrix (Fin m) (Fin (d+1)) K :=
  of fun a b => if b = i then x a else 0

def dropRow (l : j < d) (x : Fin m → K) : MGL (m+(d+1)) K :=
  MGL.transpose (rad₂ m _ rfl (beam ⟨j,by omega⟩ x))

def riseCol (l : j < d) (x : Fin m → K) : MGL (m+(d+1)) K :=
  rad₂ m _ rfl (beam ⟨j+1,by omega⟩ x)

lemma dropRow_zero (l : j < d) : dropRow l (0 : Fin m → K) = 1 := by
  simp [dropRow, show ∀ i : Fin (d+1), beam i (0 : Fin m → K) = 0 by intro i; ext; simp [beam],
    rad₂_zero,MGL.transpose_one]

lemma riseCol_zero (l : j < d) : riseCol l (0 : Fin m → K) = 1 := by
  simp [riseCol, show ∀ i : Fin (d+1), beam i (0 : Fin m → K) = 0 by intro i; ext; simp [beam],
    rad₂_zero]

lemma stage_drop (l : j < d) (g : MGL m K) (X : Matrix (Fin j) (Fin m) K) (x : Fin m → K) :
    stage g (padRows d X) * dropRow l x =
      stage g (padRows d (addRow X x)) := by
  rw [stage,mul_assoc,dropRow, ← MGL.transpose_mul, ← rad₂_add, stage]
  suffices beam (⟨j,by omega⟩ : Fin (d+1)) x + (addRow (padRows d X) 0)ᵀ =
      (addRow (padRows d (addRow X x)) 0)ᵀ by rw [this]
  ext a b
  induction b using cat_cases (rfl (a:=d+1)) with
  | l b =>
    simp [beam,addRow,padRows,Fin.ext_iff]
    rcases lt_trichotomy b.val j with h|h|h
    · erw [ite_eq_right h.ne,dite_eq_left h,dite_eq_left h.le,zero_add]
      rw [show (⟨b.val,_⟩ : Fin (j+1)) = catL rfl (⟨_,h⟩ : Fin j) from rfl]; simp
    · erw [ite_eq_left h,dite_eq_right (by omega),dite_eq_left h.le,add_zero]
      rw [show (⟨b.val,_⟩ : Fin (j+1)) = catR rfl (0 : Fin 1) by ext; simp [h]]; simp
    · simp [h.ne',h.not_ge,h.not_gt]
  | r b =>
    simp [beam,addRow,Fin.ext_iff,l.ne']


private lemma shear {ψ : AddCharacter K} {W} (w : ψ.IsWhittaker W)
    (g a : MGL n K) (p t : Fin n) (ht : p.val+1 = t.val) (v : Fin n → K)
    (av : ∀ z, a.val *ᵥ z = z + z t • v)
    (fixed : ∀ z i, t ≤ i → (g.val *ᵥ z) i = z i)
    (zero : ∀ i, t ≤ i → v i = 0) :
    W (g*a) = ψ ((g.val *ᵥ v) p) * W g := by
  let u := g*a*g⁻¹
  have act z : u.val *ᵥ z = z + z t • (g.val *ᵥ v) := by
    have e : g.val *ᵥ ((g⁻¹).val *ᵥ z) = z := by simp
    rw [show u = g*a*g⁻¹ from rfl,Units.val_mul,Units.val_mul,
      ← mulVec_mulVec,← mulVec_mulVec,av,mulVec_add,mulVec_smul,
      ← fixed ((g⁻¹).val *ᵥ z) _ le_rfl,e]

  have entry i k : u.val i k = (1 : Matrix (Fin n) (Fin n) K) i k +
      (if t = k then (g.val *ᵥ v) i else 0) := by
    have h := congrFun (act (Pi.single k 1)) i
    by_cases e : t = k <;> simpa [Pi.single_apply,Matrix.one_apply,e] using h
  have un : u ∈ unip n K := by
    refine mem_unip.mpr fun i k h => ?_
    rw [entry]
    by_cases e : t = k
    · subst k; rw [fixed _ _ h,zero _ h]; simp
    · simp [e]
  have sup i k (h : i.val+1 = k.val) :
      u.val i k = if t = k then (g.val *ᵥ v) i else 0 :=
    by rw [entry,Matrix.one_apply, ite_eq_right (by omega),zero_add]
  have sum : simpleSum u = (g.val *ᵥ v) p := by
    rw [simpleSum,Fintype.sum_eq_single p]
    · rw [Fintype.sum_eq_single t, ite_eq_left ht,sup _ _ ht,ite_eq_left rfl]
      exact fun k h => ite_eq_right (by omega)
    · intro i hi
      refine Finset.sum_eq_zero (fun k _ => ?_)
      split
      · rw [sup _ _ ‹_›, ite_eq_right (by omega)]
      · rfl
  rw [show g*a = u*g by simp [u],w.eq un,sum]

set_option backward.isDefEq.respectTransparency.types false in
lemma rise_modulate {ψ : AddCharacter K} {W : MGL (m+(d+1)) K → ℂ}
    (w : ψ.IsWhittaker W) (l : j < d) (g : MGL m K) (X : Matrix (Fin j) (Fin m) K)
    (x y : Fin m → K) :
    W (stage g (padRows d (addRow X x)) * riseCol l y) =
      ψ (y ⬝ᵥ x) * W (stage g (padRows d (addRow X x))) := by
  let v := cat rfl y (0 : Fin (d+1) → K)
  let p : Fin (d+1) := catL rfl (⟨j,l⟩ : Fin d)
  let t : Fin (d+1) := ⟨j+1,by omega⟩
  let Z := padRows d (addRow X x)
  let R := catR (rfl (a:=m+(d+1)))
  have e : (stage g Z).val *ᵥ v = _ := stage_mulVec Z g y 0
  have col : ((stage g Z).val *ᵥ v) (R p) = y ⬝ᵥ x := by
    unfold R
    rw [e,add_zero,cat_right,mulVec,dotProduct_comm y]
    congr 1
    ext i
    simp [p,Z,addRow,padRows]
    rw [show (⟨j,_⟩ : Fin (j+1)) = catR rfl (0 : Fin 1) by ext; simp]; simp
  rw [shear w _ _ (R p) (R t) (by simp [R,p,t,Nat.add_assoc]) v,col]
  · intro z
    rw [← cat_restrict (rfl (a:=m+(d+1))) z]
    generalize (fun i => z (catL (rfl (a:=m+(d+1))) i)) = a
    generalize (fun i => z (catR (rfl (a:=m+(d+1))) i)) = b
    unfold riseCol v R
    rw [rad₂_mulVec_cat,cat_right]
    apply cat_ext (rfl (a:=m+(d+1)))
    · intro i; simp [beam,mulVec,dotProduct,t,mul_comm]
    · intro i; simp
  · intro z
    rw [← cat_restrict (rfl (a:=m+(d+1))) z, stage_mulVec]
    intro i
    induction i using cat_cases (rfl (a:=m+(d+1)))
    · rename_i i; simp [Fin.le_def,R]; omega
    · rename_i i; intro hi
      have hi' : j < i.val := by simpa [Fin.le_def,R,t] using hi
      have row : addRow Z 0 i = 0 := by
        ext a
        induction i using cat_cases (rfl (a:=d+1)) with
        | l i =>
          have h : j < i.val := hi'
          simp [addRow,Z,padRows,h.not_ge]
        | r i => simp [addRow]
      rw [cat_right, cat_right,Pi.add_apply,mulVec,row]
      simp
  · intro i
    induction i using cat_cases (rfl (a:=m+(d+1)))
    · simp [Fin.le_def,R]; omega
    · simp [v]

lemma turn_drop (l : j < d) (r : k < d) (h : j+k+1=d) (x : Fin m → K)
    (W : MGL (m+(d+1)) K → ℂ) (g) :
    turned (fun a => W (a * dropRow l x)) g = turned W (g * riseCol r (-x)) := by
  let b := block₂ m _ rfl (1,long (d+1) K)
  let i : Fin (d+1) := ⟨j,by omega⟩
  let t : Fin (d+1) := ⟨k+1,by omega⟩
  have s : -beam i x * (long (d+1) K).val = beam t (-x) := by
    ext a c
    rw [Matrix.mul_apply,Fintype.sum_eq_single i]
    · simp [beam,long_apply]
      simp [Fin.ext_iff,i,t,Fin.val_rev]; split_ifs <;> first | rfl | omega
    · intro u hu; simp [beam,hu]
  have e : b * contragredient (dropRow l x) = riseCol r (-x) * b := by
    change b * (rad₂ m _ rfl (beam i x))⁻¹ = _
    rw [← rad₂_neg]
    unfold b
    rw [block₂_mul_rad₂]
    simp only [Units.val_one,Matrix.one_mul,inv_long,s]
    rfl
  unfold turned RS.tilde
  rw [mul_assoc g (riseCol r _),← e,← mul_assoc g,
    map_mul _ _ (contragredient _), contragredient_contragredient,← mul_assoc]

private lemma continuous_beam (i : Fin (d+1)) :
    Continuous (beam (K:=K) (m:=m) i) := by
  apply continuous_matrix
  intro a b
  by_cases h : b = i <;> simp [beam,h] <;> fun_prop

lemma continuous_rise (l : j < d) : Continuous (riseCol (K:=K) (m:=m) l) :=
  (continuous_rad₂ _).comp (continuous_beam _)

lemma continuous_drop (l : j < d) : Continuous (dropRow (K:=K) (m:=m) l) :=
  MGL.continuous_transpose.comp ((continuous_rad₂ _).comp (continuous_beam _))

lemma continuous_stage (d : ℕ) : Continuous (fun p : MGL m K × Matrix (Fin j) (Fin m) K =>
    stage p.1 (padRows d p.2)) := by
  refine (continuous_ul.comp continuous_fst).mul (MGL.continuous_transpose.comp
    ((continuous_rad₂ _).comp (Continuous.matrix_transpose ?_)))
  apply continuous_matrix
  intro i a
  induction i using cat_cases (rfl (a:=d+1)) with
  | l i =>
    by_cases h : i.val < j <;> simp [addRow,padRows,h] <;> fun_prop
  | r i => simp [addRow]; exact continuous_const


lemma turn_twice (W : MGL (m+(d+1)) K → ℂ) : turned (turned W) = W := by
  funext g
  simp [turned,RS.tilde,contragredient_block₂,contragredient_contragredient]
  rw [mul_assoc _ (g * _) _, ← mul_assoc,long_mul_long,one_mul,mul_assoc, ← map_mul]
  simp [Prod.mk_one_one]

lemma turn_rise (l : j < d) (r : k < d) (h : j+k+1=d) (x : Fin m → K)
    (W : MGL (m+(d+1)) K → ℂ) :
    turned (fun a => W (a * riseCol l (-x))) = fun g => turned W (g * dropRow r x) := by
  have e := funext (turn_drop r l (by omega) x (turned W))
  rw [turn_twice] at e
  rw [← e,turn_twice]
end OAI.NumberTheory.Langlands.FiniteRS.GCD
