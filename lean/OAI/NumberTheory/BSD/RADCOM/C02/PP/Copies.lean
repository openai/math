module
public import OAI.NumberTheory.BSD.RADCOM.C02.Moment.Stack
public import OAI.NumberTheory.BSD.RADCOM.C02.PP.MatBasic

/-! # Matrices on copies -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.PP

open OAI.NumberTheory.HeckeWeil.G Layout

variable {ι : Type 1} {τ : Type} {X : Tile ι τ}
variable {A B C Z : Rows ι} {L M N : Layout τ}
variable (I J : Slots)

/-! ## Row gates on copies -/

def permGate (A : Rows ι) (e : I ≃ J) : (arrayRows I A).Gate (arrayRows J A) :=
  fun _ => e.prodCongr (.refl _)

abbrev fuseGate (A : Rows ι) :
    (arrayRows I (arrayRows J A)).Gate (arrayRows (I.prod J) A) :=
  (.symm (.assoc _ _ _) : Rows.Gate _ (((Rows.copy ι I).prod (Rows.copy ι J)).prod A))

abbrev assocGate (A B : Rows ι) :
    ((arrayRows I A).prod B).Gate (arrayRows I (A.prod B)) :=
  .assoc _ _ _

/-! ## Coordinates -/

namespace Mat

def take (j : I) : Mat (arrayRows I A) A := (slot I j).tr

lemma take_comp_apply (j : I) (f : Mat Z (arrayRows I A)) (i a z) :
    (take I j ⋄ f) i a z = f i (j,a) z :=
  tr_send_comp_apply (C := A) _ f i a z

lemma ext_take {f g : Mat Z (arrayRows I A)} (h : ∀ j, take I j ⋄ f = take I j ⋄ g) :
    f = g := by
  ext _ ⟨j,a⟩
  rw [← take_comp_apply, h, take_comp_apply]

lemma take_slot (j k : I) [DecidableEq I] :
    take I j ⋄ slot (A := A) I k = if j = k then id else 0 := by
  classical
  ext i a b
  rw [take_comp_apply, slot, send_apply]
  by_cases h : j = k <;> simp [h, Matrix.one_apply]

lemma take_slot_comp (j k : I) [DecidableEq I] (f : Mat Z A) :
    take I j ⋄ slot I k ⋄ f = if j = k then f else 0 := by
  rw [← assoc, take_slot]
  split <;> simp

/-- Slot coordinates. -/
def coords : Mat Z (arrayRows I A) ≃ₗ[ℚ] (I → Mat Z A) where
  toFun f j := take I j ⋄ f
  map_add' _ _ := funext fun _ => comp_add ..
  map_smul' _ _ := funext fun _ => comp_smul ..
  invFun x := ∑ j, slot I j ⋄ x j
  left_inv f := by
    classical
    exact ext_take I fun j => by simp [comp_sum, take_slot_comp]
  right_inv x := by
    classical
    funext j
    simp [comp_sum, take_slot_comp]

lemma decompose (f : Mat Z (arrayRows I A)) :
    ∑ j, slot I j ⋄ take I j ⋄ f = f :=
  (coords I).symm_apply_apply f

lemma take_ctrl (g : I → A.Gate B) (f : Mat Z (arrayRows I A)) (j : I) :
    take I j ⋄ gate (.ctrl I g) ⋄ f = gate (g j) ⋄ take I j ⋄ f := by
  ext
  rw [take_comp_apply, gate_comp_apply, gate_comp_apply, take_comp_apply]
  rfl

lemma take_perm (e : I ≃ J) (f : Mat Z (arrayRows I A)) (k : J) :
    take J k ⋄ gate (permGate I J A e) ⋄ f = take I (e.symm k) ⋄ f := by
  ext
  rw [take_comp_apply, gate_comp_apply, take_comp_apply]
  rfl

lemma take_fuse (f : Mat Z (arrayRows I (arrayRows J A))) (jk) :
    take (I.prod J) jk ⋄ gate (fuseGate I J A) ⋄ f =
      take J jk.2 ⋄ take I jk.1 ⋄ f := by
  ext
  rw [take_comp_apply, gate_comp_apply, take_comp_apply, take_comp_apply]
  rfl

lemma assoc_slot (j : I) :
    gate (assocGate I A B) ⋄ slot I j ⊡ id = slot I j := by
  rw [slot, id, send_prod]
  ext
  rw [comp_send_apply]
  rfl

lemma take_assoc (j : I) :
    take I j ⋄ gate (assocGate I A B) = take I j ⊡ id := by
  let e := Iso.gate (assocGate I A B)
  rw [take, ← assoc_slot I, tr_comp, tr_prod, tr_id, tr_gate, assoc]
  change _ ⋄ e.inv ⋄ e.hom = _
  rw [e.inv_hom, comp_id]
  rfl

end Mat

/-! ## Mixing -/

lemma coeff_eq [DecidableEq I] (g : I.GLQ) :
    coeff I g = LinearMap.toMatrix' g.toLinearMap := by
  ext
  rw [coeff_apply, LinearMap.toMatrix'_apply]
  rfl

lemma coeff_extend [DecidableEq J] (g : I.GLQ) (p q : I.prod J) :
    coeff (I.prod J) (extendGL I J g) p q =
      if p.2 = q.2 then coeff I g p.1 q.1 else 0 := by
  classical
  obtain ⟨i,j⟩ := p
  obtain ⟨k,l⟩ := q
  rw [coeff_apply, extendGL_apply, coeff_apply]
  by_cases h : j = l
  · rw [ite_eq_left h]
    apply congrArg (fun x => g x i)
    ext
    simp [Pi.single_apply, h]
  · rw [ite_eq_right h]
    rw [show (fun a : I => (Pi.single (k, l) 1 : I.prod J → ℚ) (a, j)) = 0 by
      ext; simp [h]]
    rw [map_zero]
    rfl

namespace Mat

lemma mix_id : mix I (A := A) (.refl ..) = id := by
  classical
  have h : const ι (coeff I (.refl ..)) = id := by
    apply ext
    intro
    rw [const_val, coeff_eq, LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id, id_val]
  rw [mix, h, id_prod_id]

lemma mix_trans (g h : I.GLQ) :
    mix I (A := A) (g.trans h) = mix I h ⋄ mix I g := by
  classical
  have c : const ι (coeff I (g.trans h)) = const ι (coeff I h) ⋄ const ι (coeff I g) := by
    apply ext
    intro
    simp only [comp_val, const_val, coeff_eq, ← LinearMap.toMatrix'_comp]
    rfl
  rw [mix, mix, mix, c, prod_comp_prod, id_comp]

lemma mix_gate (g : I.GLQ) (f : A.Gate B) :
    mix I g ⋄ gate ((Rows.Gate.refl (Rows.copy ι I)).prod f) =
      gate ((Rows.Gate.refl (Rows.copy ι I)).prod f) ⋄ mix I g := by
  simp [mix, gate_prod]

lemma mix_assoc (g : I.GLQ) :
    mix I g ⋄ gate (assocGate I A B) =
      gate (assocGate I A B) ⋄ mix I g ⊡ id := by
  rw [mix, mix, assocGate, assoc_natural, id_prod_id]

lemma mix_apply (g : I.GLQ) (i : ι) [DecidableEq (A i)] (p q : (arrayRows I A) i) :
    mix I (A := A) g i p q = if p.2 = q.2 then coeff I g p.1 q.1 else 0 := by
  simp [mix, prod_apply, Matrix.one_apply]

lemma fuse_mix (g : I.GLQ) :
    gate (fuseGate I J A) ⋄ mix I g =
      mix (I.prod J) (extendGL I J g) ⋄ gate (fuseGate I J A) := by
  classical
  ext i ⟨⟨p,q⟩,a⟩ ⟨r,s,b⟩
  rw [gate_comp_apply, comp_gate_apply, mix_apply, mix_apply, coeff_extend]
  change (if (q,a) = (s,b) then coeff I g p r else 0) =
    if a = b then (if q = s then coeff I g p r else 0) else 0
  by_cases h : a = b <;> simp [h]

lemma sum_apply {K : Type*} (s : Finset K) (f : K → Mat Z A) (i a z) :
    (∑ k ∈ s, f k) i a z = ∑ k ∈ s, f k i a z :=
  map_sum ({ toFun := (fun g : Mat Z A => g i a z), map_add' := fun _ _ => rfl, map_zero' := rfl } :
    Mat Z A →+ ℚ) f _

lemma take_mix (g : I.GLQ) (f : Mat Z (arrayRows I A)) (j : I) :
    take I j ⋄ mix I g ⋄ f = ∑ k, coeff I g j k • (take I k ⋄ f) := by
  classical
  ext i a z
  rw [take_comp_apply, comp_val, Matrix.mul_apply, Fintype.sum_prod_type, sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_val, Matrix.smul_apply, take_comp_apply]
  simp [mix_apply]

end Mat

def Iso.mix (g : I.GLQ) : Iso (arrayRows I A) (arrayRows I A) where
  hom := Mat.mix I g
  inv := Mat.mix I g.symm
  inv_hom := by rw [← Mat.mix_trans, LinearEquiv.self_trans_symm, Mat.mix_id]
  hom_inv := by rw [← Mat.mix_trans, LinearEquiv.symm_trans_self, Mat.mix_id]

end OAI.NumberTheory.BSD.RADCOM.PP
