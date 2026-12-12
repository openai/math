module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.CopyLaw
public import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.PriceLaws
import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.CopyCost

/-!
# Entropy of readable labels

As in 4.1, copy the label and invoke directness in a type class of words.
Here we obtain power superadditivity by summing across all type classes;
entropy then by convexity.

Word argument modified/adapted from the ones for full labels:
`Tensor.Flat.Profile`, `Schanuel.ThermalPrice.Words`.

-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice
open scoped Classical

namespace Reader

open Real

variable {K S A X J : Type} [Field K] [Finite X] [Fintype J] [Nonempty J]
  [Finite A] [Nonempty A]

abbrev obj (L : Layout S X) (u : X → K) : Obj K S := (Raw.of L u).obj

variable (p : Price K S) (L : Layout S X) (t : J → X → K)
  (a : A → S)

/-- Keep part of a sum by projecting at a reader. -/
lemma part {s : S} (r : Reads L t s) {I : Type} [Fintype I]
    (e : I → J) (he : Function.Injective e) :
    (obj L (∑ j, t j)).Res (obj L (∑ i, t (e i))) := by
  obtain ⟨d,loc,h⟩ := r.decode
  let c j : K := if j ∈ Set.range e then 1 else 0
  have eq : (∑ i, t (e i)) = fun x => (∑ j, t j) x * c (d x) := by
    ext x
    simp only [Finset.sum_apply, Finset.sum_mul]
    apply Fintype.sum_of_injective e he
    · intro j hj
      by_cases z : t j x = 0
      · simp [z]
      rw [h _ _ z, show c j = 0 from ite_eq_right hj, mul_zero]
    · intro i
      by_cases z : t (e i) x = 0
      · simp [z]
      simp [h _ _ z, c]
  rw [eq]
  exact Obj.res_obj.mpr (Layout.res_mul _ (loc.then_apply c).pure)

lemma single {s : S} (r : Reads L t s) (j : J) :
    (obj L (∑ j, t j)).Res (obj L (t j)) := by
  simpa using part L t r (fun _ : Unit => j) (Function.injective_of_subsingleton _)

lemma award (r : J → ℝ) (pos : ∀ j, 0 ≤ r j) {w : ℝ} (hw : 0 < w)
    (j : J) (e : ∀ i, r i = r j) :
    ∑ i, r i ^ w⁻¹ = (r j * 2 ^ (w * bits J)) ^ w⁻¹ := by
  rw [mul_rpow (pos _) (by positivity), ← rpow_mul (by norm_num : (0:ℝ) ≤ 2),
    mul_right_comm, mul_inv_cancel₀ hw.ne', one_mul, rpow_bits, mul_comm,
    ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  exact Finset.sum_congr rfl fun i _ => by rw [e i]

variable [LabelCopyBound] [Infinite K]

lemma uniform
    (r : ∀ i, Reads L t (a i)) (wa : 0 < p.width a)
    (eq : ∀ i j, p.ρ (obj L (t i)) = p.ρ (obj L (t j))) :
    (∑ j, p.ρ (obj L (t j)) ^ (p.width a)⁻¹) ≤
      p.ρ (obj L (∑ j, t j)) ^ (p.width a)⁻¹ := by
  let : Finite L.supp := L.finite_supp
  let B := A ⊕ L.supp
  let b : B → S := Sum.elim a Subtype.val
  have inc : Set.range a ⊆ Set.range b := fun _ ⟨i,h⟩ => ⟨.inl i,h⟩
  have wb := wa.trans_le (p.width_mono inc)
  let j : J := Classical.ofNonempty
  rw [award _ (fun _ => p.nonneg_ρ _) wa j (fun i => eq i j)]
  apply rpow_le_rpow (mul_nonneg (p.nonneg_ρ _) (by positivity)) _ (by positivity)
  by_cases z : obj L (t j) = 0
  · simpa [z] using p.nonneg_ρ (obj L (∑ i, t i))
  -- Direct sum after copying.
  let H := Layout.shared b J
  let f i : (B → J) → K := fun y => if y = fun _ => i then 1 else 0
  let u i := tmul (t i) (f i)
  have cost (i : J) : p.ρ (obj H (f i)) = 1 := by
    have nz : obj H (f i) ≠ 0 :=
      Raw.obj_ne.mpr fun h => by simpa [f] using congrFun h (fun _ => i)
    rw [p.ρ_of nz,p.pure_cost _ (Layout.pure_eq H.local_id (H.local_const _ _)),rpow_zero]

  have drop (i : J) : p.ρ (obj (L.prod H) (u i)) = p.ρ (obj L (t i)) := by
    rw [show obj (L.prod H) (u i) = obj L (t i) * obj H (f i) from
        Raw.prod_obj (Raw.of L (t i)) (Raw.of H (f i)),
      p.ρ_mul, cost, mul_one]
  have support : (L.prod H).supp ⊆ Set.range b := by
    refine (L.supp_prod _).trans (Set.union_subset
      (fun s h => ⟨.inr ⟨s,h⟩, rfl⟩)
      ((Layout.supp_pi _).trans (Set.iUnion_subset fun i => ?_)))
    exact (Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr (Set.mem_range_self _))
  have read (k) : Reads (L.prod H) u (b k) := by
    rintro i m ⟨x,y⟩ ⟨z,v⟩ hx hz h
    have hy : y = fun _ => i := by
      by_contra w
      exact hx (by simp [u,f,w])
    have hv : v = fun _ => m := by
      by_contra w
      exact hz (by simp [u,f,w])
    have g : y k = v k := h.2 k rfl
    rwa [hy,hv] at g
  let o := (stamp L t b).obj
  have bonus : p.ρ o = p.ρ (obj L (t j)) * 2 ^ (p.width b * bits J) := by
    have key := Full.direct p _ _ b support read
    change SoftEq _ (p.ρ o) (fun i => p.ρ (obj (L.prod H) (u i))) at key
    simp only [SoftEq, ite_eq_left wb, drop] at key
    rw [award _ (fun _ => p.nonneg_ρ _) wb j (fun i => eq i j)] at key
    exact (rpow_left_inj (p.nonneg_ρ _) (mul_nonneg (p.nonneg_ρ _) (by positivity))
      (inv_ne_zero wb.ne')).mp key
  -- The bonus at width b less copy cost leaves the width-a bonus.
  have cheap := LabelCopyBound.copy p L t a b r
  rw [show p.width (Sum.elim a b) = p.width b by
    apply le_antisymm
    · exact p.width_mono (by rw [Set.Sum.elim_range]; exact Set.union_subset inc Set.Subset.rfl)
    · exact p.width_mono fun _ ⟨i,h⟩ => ⟨.inr i,h⟩] at cheap
  have no : o ≠ 0 := by
    intro h
    rw [h,p.ρ_zero] at bonus
    exact (mul_pos (p.pos_ρ z) (by positivity)).ne bonus
  have total := (single _ _ (r Classical.ofNonempty) j).ne z
  rw [p.ρ_of no, p.ρ_of z, ← rpow_add (by norm_num : (0:ℝ) < 2)] at bonus
  change p o ≤ p (obj L _) + _ at cheap
  rw [(rpow_right_inj (by norm_num : (0:ℝ) < 2) (by norm_num)).mp bonus] at cheap
  rw [p.ρ_of z, p.ρ_of total, ← rpow_add (by norm_num : (0:ℝ) < 2)]
  exact rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [cheap])

lemma power
    (r : ∀ i, Reads L t (a i)) (wa : 0 < p.width a) :
    (∑ j, p.ρ (obj L (t j)) ^ (p.width a)⁻¹) ≤
      p.ρ (obj L (∑ j, t j)) ^ (p.width a)⁻¹ := by
  let w := (p.width a)⁻¹
  let T := ∑ j, t j
  have nn := rpow_nonneg (p.nonneg_ρ (obj L T)) w
  refine Flat.Profile.le_of_slow J nn zero_le_one fun n => ?_
  let W := Fin n → J
  let M := L.pow n
  let x (f : W) := tpi (fun i => t (f i))
  let c f := p.ρ (obj M (x f))
  have prod (z : Fin n → X → K) :
      p.ρ (obj M (tpi z)) = ∏ i, p.ρ (obj L (z i)) := by
    rw [← p.ρ_prod]
    exact congrArg _ (Raw.pi_obj (fun i => Raw.of L (z i)))
  have prodc f : c f = ∏ i, p.ρ (obj L (t (f i))) := prod _
  have pool : (∑ j, p.ρ (obj L (t j)) ^ w) ^ n = ∑ f, c f ^ w := by
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      finsetProd_rpow _ _ (fun _ _ => p.nonneg_ρ _), ← prodc] using
      Fintype.prod_sum (fun (_ : Fin n) j => p.ρ (obj L (t j)) ^ w)

  have cost : p.ρ (obj M (∑ f, x f)) = p.ρ (obj L T) ^ n := by
    rw [show (∑ f, x f) = tpi (fun _ : Fin n => T) by
      ext; simp [x,T,W,Fintype.prod_sum], prod]
    simp
  have read (i) : Reads M x (a i) := by
    intro f g y z hy hz h
    simp [x, Finset.prod_eq_zero_iff] at hy hz
    exact funext (fun j => r i _ _ _ _ (hy j) (hz j) (h j))
  -- Group by word type. Within each group prices coincide,
  -- so we can apply the uniform case.
  rw [pool, ← Fintype.sum_fiberwise wordType, one_mul, rpow_bits, mul_comm,
    ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun d _ => ?_
  let e : {f : W // wordType f = d} → W := Subtype.val
  rcases isEmpty_or_nonempty {f : W // wordType f = d} with _|_
  · rw [Fintype.sum_empty]; exact pow_nonneg nn _
  refine le_trans (uniform p M (fun j => x (e j)) a
    (fun i _ _ _ _ hy hz h => Subtype.ext (read i _ _ _ _ hy hz h)) wa ?_) ?_
  · intro f g
    obtain ⟨σ,hs⟩ := perm_of_wordType_eq (f.property.trans g.property.symm)
    change c f = c g
    rw [prodc,prodc]
    exact Fintype.prod_equiv σ _ _ (fun j => by rw [hs])
  · rw [Flat.Profile.pow_rpow_comm (p.nonneg_ρ _), ← cost]
    exact rpow_le_rpow (p.nonneg_ρ _) (p.ρ_res
      (part M x (read Classical.ofNonempty) e Subtype.val_injective)) (inv_pos.mpr wa).le

lemma entropy
    (r : ∀ i, Reads L t (a i))
    (w : J → ℝ) (nn : ∀ j, 0 ≤ w j) (one : (∑ j, w j) = 1)
    (nz : ∀ j, 0 < w j → obj L (t j) ≠ 0) :
    p.width a * (-(∑ j, w j * logb 2 (w j))) + ∑ j, w j * p (obj L (t j))
      ≤ p (obj L (∑ j, t j)) := by
  have mono := single L t (r Classical.ofNonempty)
  rcases (p.width_nonneg a).eq_or_lt with z|wa
  · rw [← z,zero_mul,zero_add]
    exact le_trans (Finset.sum_le_sum (fun j _ =>
      mul_le_mul_of_nonneg_left (p.res (mono j)) (nn j))) (by rw [← Finset.sum_mul, one, one_mul])
  let T := obj L (∑ j, t j)
  let c := log 2 * (p.width a)⁻¹
  let rj j := p (obj L (t j)) * c - log (w j)
  have l := log_pos (by norm_num : (1:ℝ) < 2)
  have eq {x} (z : x ≠ 0) : p.ρ x ^ (p.width a)⁻¹ = exp (p x * c) := by
    rw [p.ρ_of z, ← rpow_mul (by norm_num : (0:ℝ) ≤ 2),
      rpow_def_of_pos (by norm_num : (0:ℝ) < 2), mul_left_comm]

  have jensen : (∑ j, w j * rj j) ≤ p T * c := by
    rw [← exp_le_exp]
    calc
      _ ≤ ∑ j, w j * exp (rj j) :=
        convexOn_exp.map_sum_le (fun j _ => nn j) one (fun _ _ => Set.mem_univ _)
      _ ≤ p.ρ T ^ (p.width a)⁻¹ := le_trans (Finset.sum_le_sum (fun j _ => by
        rcases (nn j).eq_or_lt with h|h
        · rw [← h, zero_mul]
          exact rpow_nonneg (p.nonneg_ρ _) _
        unfold rj
        rw [exp_sub, exp_log h, mul_div_cancel₀ _ h.ne', eq (nz j h)]
      )) (power p L t a r wa)
      _ ≤ _ := by
        by_cases z : T = 0
        · rw [z,p.ρ_zero, zero_rpow (by positivity)]; positivity
        exact (eq z).le
  apply le_of_mul_le_mul_right _ (by unfold c; positivity : 0 < c)
  refine le_trans ?_ jensen
  rw [← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  unfold rj logb c
  apply le_of_eq
  field_simp
  ring

end Reader

public theorem entropyCopyLaw [LabelCopyBound] : CopyLaw := by
  intro K S X J A _ _ _ _ _ _ p L t a r
  dsimp only
  refine ⟨fun b => Rates.copy_cost p L t a b r, ?_⟩
  intro w nn nz one
  obtain ⟨E,_,σ,_,_,q,g⟩ := p.big
  simp_rw [Rates.width, ← g.width, ← g _]
  rw [base_sum]
  exact Reader.entropy q L _ a (fun i => (r i).field σ) w nn one
    (fun j h => base_ne σ (show Reader.obj L (t j) ≠ 0 from Raw.obj_ne.mpr (nz j h)))

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
