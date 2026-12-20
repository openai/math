module

public import OAI.NumberTheory.HeckeWeil.G.Shear
public import OAI.NumberTheory.BSD.C02.Backup.Web

/-!
# Row web tray operations
Basic identities and distances for stack and mix.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.RowWeb

open HeckeWeil AR G

variable {I : Type*} {Site : Type} {C : Catalog Site}
variable (W : RowWeb I C) [W.TrayData] [W.Trays]
variable {R S : Rack C} {A B : Row I}

open Trays

/-! ## Stack -/

variable (K L : Slot)

private theorem npos : 0 < (Fintype.card K : ℝ) :=
  Nat.cast_pos.mpr Fintype.card_pos

lemma stack_zero : W.stack K (fun _ => 0 : K → W R A) = 0 := by
  rw [stack_const, o, ltensor_zero]

lemma dist_stack_le {x y : K → W R A} {d : ℝ} (h : ∀ k, dist (x k) (y k) ≤ d) :
    dist (W.stack K x) (W.stack K y) ≤ d := by
  have hd := dist_nonneg.trans (h (Classical.ofNonempty))
  refine le_of_sq_le_sq ?_ hd
  rw [dist_stack, div_le_iff₀ (npos K), mul_comm (d^2)]
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun k _ => pow_le_pow_left₀ dist_nonneg (h k) 2)

lemma dist_stack_of_const {x y : K → W R A} {d : ℝ} (h : ∀ k, dist (x k) (y k) = d) :
    dist (W.stack K x) (W.stack K y) = d := by
  have hd := dist_nonneg.trans (h (Classical.ofNonempty)).le
  refine (sq_eq_sq₀ dist_nonneg hd).mp ?_
  simp only [dist_stack, h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (npos K).ne'

lemma stack_injective : Function.Injective (W.stack K (R := R) (A := A)) := by
  intro x y e
  have t := dist_stack K x y
  rw [e, dist_self, zero_pow (by decide), eq_comm, div_eq_zero_iff] at t
  have h := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp
    (t.resolve_right (npos K).ne')
  funext k
  exact dist_eq_zero.mp (sq_eq_zero_iff.mp (h k (Finset.mem_univ k)))

lemma stack_le_stack_iff (x y : K → W R A) :
    W.stack K x ≤ W.stack K y ↔ ∀ k, x k ≤ y k := by
  rw [← inf_eq_left, ← stack_inf, (W.stack_injective K).eq_iff, funext_iff]
  simp only [inf_eq_left]

lemma stack_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (x : ι → K → W R A) :
    W.stack K (fun k => s.sup' hs (fun i => x i k)) =
      s.sup' hs (fun i => W.stack K (x i)) := by
  have e : (fun k => s.sup' hs (fun i => x i k)) = s.sup' hs x := by
    funext k
    rw [Finset.sup'_apply]
  rw [e]
  exact Finset.apply_sup'_eq_sup'_comp hs (W.stack K) (stack_sup K)

lemma size_stack (x : K → W R A) :
    size (W.stack K x) ^ 2 = (∑ k, size (x k) ^ 2) / Fintype.card K := by
  rw [size, ← W.stack_zero K]
  exact dist_stack K x _

lemma len_stack (x : K → W R A) :
    len (W.stack K x) = (∑ k, len (x k)) / Fintype.card K := by
  have e := W.size_stack K (fun k => shift (x k) 1)
  have sq {R : Rack C} {A : Row I} (y : W R A) :
      size (shift y 1) ^ 2 = size y ^ 2 + 2 * len y + 1 := by
    simp only [size, dist_sq_shift, mul_one, len_zero, sub_zero, W.rate_one, one_pow]
  simp only [stack_shift, sq, size_stack, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, add_div] at e
  rw [div_self (npos K).ne', mul_div_assoc] at e
  exact mul_left_cancel₀ (by norm_num) (add_left_cancel (add_right_cancel e))

lemma isRay_stack {x : K → ℝ → W R A} (hx : ∀ k, IsRay (x k)) :
    IsRay (fun t => W.stack K (fun k => x k t)) := by
  intro s t hs ht
  refine (sq_eq_sq₀ dist_nonneg (by positivity)).mp ?_
  rw [dist_stack, mul_pow, dist_stack, ← mul_div_assoc, Finset.mul_sum]
  simp only [hx _ hs ht, mul_pow]

lemma move_stack_prod (e : R.Iso S) (a : A.Iso B) (x : K → W R A) :
    W.move e (Row.Iso.prod (.refl K.row) a) (W.stack K x) =
      W.stack K (fun k => W.move e a (x k)) :=
  move_stack K K e (.refl _) (fun _ => a) x

lemma reindex_stack_perm (p : K ≃ L) (x : K → W R A) :
    W.reindex (Row.copyPerm K L A p) (W.stack K x) =
      W.stack L (fun l => x (p.symm l)) := by
  simpa only [move_refl] using! move_stack K L (.refl R) p (fun _ => .refl A) x

lemma pad_stack (x : K → W 1 A) :
    W.pad R (W.stack K x) = W.stack K (fun k => W.pad R (x k)) := by
  unfold pad
  rw [← move_stack_prod, ← stack_ten]
  unfold reindex
  rw [move_move]
  rfl

lemma stack_stack (x : K → L → W R A) :
    W.reindex (Row.prodExch K.row L.row A) (W.stack K (fun k => W.stack L (x k))) =
      W.stack L (fun l => W.stack K (fun k => x k l)) := by
  apply W.move_injective (.refl R) (Row.prodAssoc L.row K.row A).symm
  rw [show W.move (.refl R) (Row.prodAssoc L.row K.row A).symm = W.reindex _ from rfl,
    fuse_stack]
  refine Eq.trans ?_ (W.reindex_stack_perm (K * L) (L * K) (Equiv.prodComm K L)
      (fun kl => x kl.1 kl.2))
  rw [← fuse_stack]
  unfold reindex
  rw [move_move, move_move]
  rfl

/-! ## Repetition -/

lemma diag_shift (x : W R A) (s) :
    W.diag K (shift x s) = shift (W.diag K x) s :=
  stack_shift K (fun _ => x) s

lemma diag_inf (x y : W R A) :
    W.diag K (x ⊓ y) = W.diag K x ⊓ W.diag K y :=
  stack_inf K (fun _ => x) (fun _ => y)

lemma diag_sup (x y : W R A) :
    W.diag K (x ⊔ y) = W.diag K x ⊔ W.diag K y :=
  stack_sup K (fun _ => x) (fun _ => y)

lemma diag_le_diag_iff (x y : W R A) :
    W.diag K x ≤ W.diag K y ↔ x ≤ y := by
  unfold diag
  rw [stack_le_stack_iff, forall_const]

lemma len_diag (x : W R A) :
    len (W.diag K x) = len x := by
  unfold diag
  rw [stack_const, o, len_ltensor, len_zero, zero_add]

lemma dist_diag (x y : W R A) :
    dist (W.diag K x) (W.diag K y) = dist x y :=
  W.dist_stack_of_const K (fun _ => rfl)

lemma fuse_diag (x : W R A) :
    W.reindex (Row.prodAssoc K.row L.row A).symm (W.diag K (W.diag L x)) =
      W.diag (K*L) x :=
  fuse_stack K L (fun _ _ => x)

lemma move_diag (e : R.Iso S) (a : A.Iso B) (x : W R A) :
    W.move e (.prod (.refl K.row) a) (W.diag K x) =
      W.diag K (W.move e a x) :=
  W.move_stack_prod K e a (fun _ => x)

/-! ## Mixing -/

variable (g : K.GLQ)

lemma mix_zero : W.mix K g (0 : W R (K.row * A)) = 0 := by
  rw [← W.stack_zero K, mix_const]

lemma len_mix (x : W R (K.row * A)) :
    len (W.mix K g x) = len x := by
  rw [W.len_affine _ (dist_mix K g) (mix_shift K g), mix_zero, len_zero, add_zero]

lemma mix_symm_mix (x : W R (K.row * A)) :
    W.mix K g.symm (W.mix K g x) = x := by
  rw [← mix_trans, LinearEquiv.self_trans_symm, mix_id]

lemma mix_mix_symm (x : W R (K.row * A)) :
    W.mix K g (W.mix K g.symm x) = x :=
  W.mix_symm_mix K g.symm x

lemma mix_injective : Function.Injective (W.mix K (R := R) (A := A) g) :=
  Function.LeftInverse.injective (W.mix_symm_mix K g)

lemma mix_le_mix_iff (x y : W R (K.row * A)) :
    W.mix K g x ≤ W.mix K g y ↔ x ≤ y := by
  rw [← inf_eq_left, ← mix_inf, (W.mix_injective K g).eq_iff, inf_eq_left]

def mixOrderIso : W R (K.row * A) ≃o W R (K.row * A) where
  toFun := W.mix K g
  invFun := W.mix K g.symm
  left_inv := W.mix_symm_mix K g
  right_inv := W.mix_mix_symm K g
  map_rel_iff' := W.mix_le_mix_iff K g _ _

lemma mix_sup (x y : W R (K.row * A)) :
    W.mix K g (x ⊔ y) = W.mix K g x ⊔ W.mix K g y :=
  (W.mixOrderIso K g).map_sup _ _

lemma mix_pad (x : W 1 (K.row * A)) :
    W.mix K g (W.pad R x) = W.pad R (W.mix K g x) := by
  have e (y : W 1 (K.row * A)) :
      W.pad R y = W.move (.leftUnit R) (.prod (.refl K.row) (Row.prodUnit A))
        (W.reindex (Row.prodAssoc _ _ _) (W.ten y (W.o R 1))) := by
    unfold reindex
    rw [move_move]
    rfl
  rw [e, e, mix_move, mix_ten]

lemma isRay_mix {x : ℝ → W R (K.row * A)} (hx : IsRay x) :
    IsRay (fun t => W.mix K g (x t)) := by
  intro s t hs ht
  rw [dist_mix, dist_mix]
  exact hx hs ht

/-! ## Pairs -/

variable (x y z w : W R A)

omit [W.Trays] in
lemma pairStack_eq : W.pairStack x y = W.stack duo (Slots.lr x y) := rfl

omit [W.Trays] in
lemma stack_two (f : duo → W R A) :
    W.stack duo f = W.pairStack (f false) (f true) := by
  rw [pairStack_eq]
  exact congrArg (W.stack duo) (by funext i; cases i <;> rfl)

omit [W.Trays] in
lemma pairStack_self : W.pairStack x x = W.diag duo x :=
  (W.stack_two (fun _ => x)).symm

lemma pairStack_inf :
    W.pairStack (x ⊓ z) (y ⊓ w) = W.pairStack x y ⊓ W.pairStack z w := by
  rw [pairStack_eq W x, pairStack_eq W z, ← stack_inf, stack_two]
  rfl

lemma pairStack_sup :
    W.pairStack (x ⊔ z) (y ⊔ w) = W.pairStack x y ⊔ W.pairStack z w := by
  rw [pairStack_eq W x, pairStack_eq W z, ← stack_sup, stack_two]
  rfl

lemma pairStack_shift (s) :
    W.pairStack (shift x s) (shift y s) = shift (W.pairStack x y) s := by
  rw [pairStack_eq W x, ← stack_shift, stack_two]
  rfl

lemma pairStack_le_pairStack_iff :
    W.pairStack x y ≤ W.pairStack z w ↔ x ≤ z ∧ y ≤ w := by
  rw [pairStack_eq, pairStack_eq, stack_le_stack_iff]
  exact ⟨fun h => ⟨h false, h true⟩, fun h i => by cases i; exact h.1; exact h.2⟩

private lemma mean_duo (f : duo → ℝ) :
    (∑ i, f i) / Fintype.card duo = (f false + f true) / 2 := by
  change (∑ i : Bool, f i) / Fintype.card Bool = _
  simp only [Fintype.sum_bool, Fintype.card_bool, Nat.cast_ofNat, add_comm]

lemma dist_pairStack :
    dist (W.pairStack x y) (W.pairStack z w) ^ 2 = (dist x z ^ 2 + dist y w ^ 2) / 2 := by
  rw [pairStack_eq, pairStack_eq, dist_stack, mean_duo]
  rfl

lemma len_pairStack : len (W.pairStack x y) = (len x + len y) / 2 := by
  rw [pairStack_eq, len_stack, mean_duo]
  rfl

lemma pairStack_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (x y : ι → W R A) :
    W.pairStack (s.sup' hs x) (s.sup' hs y) =
      s.sup' hs (fun i => W.pairStack (x i) (y i)) := by
  simp only [pairStack_eq]
  rw [← stack_sup', stack_two, stack_two]
  rfl

lemma move_pairStack (e : R.Iso S) (a b : A.Iso B) :
    W.move e (Row.copyIso duo duo (.refl duo) (Slots.lr a b)) (W.pairStack x y) =
      W.pairStack (W.move e a x) (W.move e b y) := by
  rw [pairStack_eq, Trays.move_stack, stack_two]
  rfl

/-! ## Shear -/

lemma shear_inf :
    W.shear (x ⊓ z) (y ⊓ w) = W.shear x y ⊓ W.shear z w := by
  unfold shear
  rw [pairStack_inf, mix_inf]

lemma shear_sup :
    W.shear (x ⊔ z) (y ⊔ w) = W.shear x y ⊔ W.shear z w := by
  unfold shear
  rw [pairStack_sup, mix_sup]

lemma shear_le_shear_iff :
    W.shear x y ≤ W.shear z w ↔ x ≤ z ∧ y ≤ w := by
  unfold shear
  rw [mix_le_mix_iff, pairStack_le_pairStack_iff]

lemma shear_of_le (h : x ≤ y) : W.shear x y = W.pairStack x y := by
  unfold shear
  rw [pairStack_eq, ← Slots.only_right]
  exact mix_only duo _ _ _ boolShear_single y x h

lemma shear_self : W.shear x x = W.pairStack x x :=
  W.shear_of_le x x le_rfl

end OAI.NumberTheory.BSD.C02.RowWeb
