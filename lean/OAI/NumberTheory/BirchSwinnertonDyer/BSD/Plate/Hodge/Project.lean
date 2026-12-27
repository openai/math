module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Hodge.Deligne

/-!
# Deligne operators and strictness

Operator functoriality gives strictness of any additive filtration-preserving
map. We separately project to W, F, or WF by cutting out suitable sets of
pieces. To project to G, interchange F and G (`swap`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Function
open scoped TensorProduct

namespace BSD.Plate.Hodge

variable {V X Y Z : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z] [Module ℂ Z]
variable {H : Hodge V} {K : Hodge X} {L : Hodge Y} {M : Hodge Z}

variable {B : V →ₗ[ℂ] X →ₗ[ℂ] ℂ}

theorem Filtered.op {u} (h : Filtered H K u) (hH : H.Good) (hK : K.Good)
    (a) : ∀ x, K.op a (u x) = u (H.op a x) := by
  refine hH.induction ?_ ?_
  · intro n p x hx; rw [hK.on_piece _ (h.pure hx), hH.on_piece _ hx, map_smul]
  · intros; simp_all only [map_add]

theorem Product.op {u} (h : Product H K L u)
    (hH : H.Good) (hK : K.Good) (hL : L.Good)
    {a : ℤ → ℤ → ℂ} (ha : ∀ n p m q, a (n+m) (p+q) = a n p * a m q) :
    ∀ x y, L.op a (u x y) = u (H.op a x) (K.op a y) := by
  refine hH.induction ?_ ?_
  · intro n p x hx
    refine hK.induction ?_ ?_
    · intro m q y hy
      rw [hL.on_piece _ (h.pure hx hy), ha, hH.on_piece _ hx, hK.on_piece _ hy,
        map_smul (u), LinearMap.smul_apply, map_smul, mul_smul]
    · intros; simp_all only [map_add]
  · intros; simp_all only [map_add,LinearMap.add_apply]

theorem Pairs.op (h : Pairs H K B) (hK : K.Good)
    (a) : ∀ x y, B (H.op a x) y = B x (K.op (fun n p ↦ a (-n) (-p)) y) := by
  refine h.left.induction ?_ ?_
  · intro n p x hx
    refine h.right.induction ?_ ?_
    · intro m q y hy
      rw [h.good.on_piece _ hx,hK.on_piece _ hy,map_smul,LinearMap.smul_apply,map_smul]
      by_cases he : B x y = 0
      · simp [he]
      rw [(h.ortho hx hy he).1,(h.ortho hx hy he).2]
    · intros; simp_all only [map_add]
  · intros; simp_all only [map_add,LinearMap.add_apply]

theorem Good.op_dual (h : H.Good) (a : ℤ → ℤ → ℂ) (y : Module.Dual ℂ V) (x : V) :
    H.dual.op a y x = y (H.op (fun n p ↦ a (-n) (-p)) x) := by
  have e := h.pairs_dual.op h.dual (fun n p ↦ a (-n) (-p)) x y
  simp only [neg_neg] at e
  exact e.symm

theorem Half.ext_piece (h : H.Half) {f g : V →ₗ[ℂ] X}
    (e : ∀ n p, ∀ x ∈ H.I n p, f x = g x) : f = g :=
  LinearMap.ext (h.induction e (by intros; simp_all only [map_add]))

namespace Good

variable {a b : ℤ → ℤ → ℂ}

theorem op_congr (h : H.Good) (e : ∀ n p, H.I n p ≠ ⊥ → a n p = b n p) :
    H.op a = H.op b := by
  apply h.ext_piece
  intro n p x hx
  by_cases ht : H.I n p = ⊥
  · rw [ht, Submodule.mem_bot] at hx
    simp [hx]
  · rw [h.on_piece _ hx, h.on_piece _ hx, e n p ht]

variable (a b)

theorem op_mul (h : H.Good) :
    H.op (fun n p ↦ a n p * b n p) = (H.op a).comp (H.op b) := by
  apply h.ext_piece
  intro _ _ _ hx
  rw [h.on_piece _ hx, LinearMap.comp_apply, h.on_piece _ hx, map_smul, h.on_piece _ hx,
    ← mul_smul, mul_comm]

theorem op_add (h : H.Good) :
    H.op (fun n p ↦ a n p + b n p) = H.op a + H.op b := by
  apply h.ext_piece
  intro _ _ _ hx
  rw [h.on_piece _ hx, LinearMap.add_apply, h.on_piece _ hx, h.on_piece _ hx, add_smul]

theorem op_const (h : H.Good) (z : ℂ) :
    H.op (fun _ _ ↦ z) = z • LinearMap.id :=
  h.ext_piece (fun _ _ _ hx ↦ h.on_piece _ hx)

theorem op_one (h : H.Good) :
    H.op (fun _ _ ↦ 1) = LinearMap.id := by rw [h.op_const, one_smul]

variable {a b}

theorem op_comp_id (h : H.Good) (hab : ∀ n p, a n p * b n p = 1) :
    (H.op a).comp (H.op b) = LinearMap.id := by
  rw [← h.op_mul, ← h.op_one]
  exact h.op_congr (fun n p _ ↦ hab n p)

theorem op_bijective (h : H.Good) (ha : ∀ n p, a n p ≠ 0) :
    Bijective (H.op a) :=
  (_root_.LinearEquiv.ofLinearMap (H.op a) (H.op (fun n p ↦ (a n p)⁻¹))
    (h.op_comp_id fun n p ↦ mul_inv_cancel₀ (ha n p))
    (h.op_comp_id fun n p ↦ inv_mul_cancel₀ (ha n p)) : V ≃ₗ[ℂ] V).bijective

variable {P : ℤ → ℤ → Prop}

theorem proj_pos (h : H.Good) {n p x} (hx : x ∈ H.I n p) (hp : P n p) :
    H.proj P x = x := by
  rw [proj, h.on_piece _ hx, _root_.ite_eq_left hp, one_smul]

theorem proj_neg (h : H.Good) {n p x} (hx : x ∈ H.I n p) (hp : ¬P n p) :
    H.proj P x = 0 := by
  rw [proj, h.on_piece _ hx, _root_.ite_eq_right hp, zero_smul]

theorem proj_mem (h : H.Good) {s : Submodule ℂ V}
    (term : ∀ n p, P n p → H.I n p ≤ s) : ∀ x, H.proj P x ∈ s := by
  refine h.induction ?_ ?_
  · intro n p x hx
    by_cases hp : P n p
    · rw [h.proj_pos hx hp]
      exact term n p hp hx
    · rw [h.proj_neg hx hp]
      exact s.zero_mem
  · intro _ _ hu hv
    rw [map_add]
    exact s.add_mem hu hv

theorem proj_pure (h : H.Good) (n p : ℤ) (x : V) :
    H.proj (fun m q ↦ m = n ∧ q = p) x ∈ H.I n p :=
  h.proj_mem (by rintro _ _ ⟨rfl, rfl⟩; exact le_rfl) x

theorem proj_w (h : H.Good) (i : ℤ) (x : V) :
    H.proj (fun n _ ↦ n ≤ i) x ∈ H.W i :=
  h.proj_mem (fun _ _ e _ hx ↦ h.w_mono e hx.1) x

theorem proj_f (h : H.Good) (j : ℤ) (x : V) :
    H.proj (fun _ p ↦ j ≤ p) x ∈ H.F j :=
  h.proj_mem (fun _ _ e _ hx ↦ h.f_anti e hx.2.1) x

theorem proj_wf (h : H.Good) (i j : ℤ) (x : V) :
    H.proj (fun n p ↦ n ≤ i ∧ j ≤ p) x ∈ H.W i ⊓ H.F j :=
  h.proj_mem (s := H.W i ⊓ H.F j) (P := fun n p ↦ n ≤ i ∧ j ≤ p)
    (fun _ _ e _ hx ↦ ⟨h.w_mono e.1 hx.1, h.f_anti e.2 hx.2.1⟩) x

theorem proj_w_eq (h : H.Good) (i : ℤ) :
    ∀ x ∈ H.W i, H.proj (fun n _ ↦ n ≤ i) x = x := by
  refine h.induction_w (fun _ _ e _ hx ↦ h.proj_pos hx e) ?_
  intro _ _ hu hv
  rw [map_add, hu, hv]

theorem proj_f_eq (h : H.Good) (j : ℤ) :
    ∀ x ∈ H.F j, H.proj (fun _ p ↦ j ≤ p) x = x := by
  refine h.induction_f (fun _ _ e _ hx ↦ h.proj_pos hx e) ?_
  intro _ _ hu hv
  rw [map_add, hu, hv]

theorem proj_wf_eq (h : H.Good) (i j : ℤ) :
    ∀ x ∈ H.W i ⊓ H.F j, H.proj (fun n p ↦ n ≤ i ∧ j ≤ p) x = x := by
  refine h.induction_wf (fun _ _ e e' _ hx ↦ h.proj_pos hx ⟨e,e'⟩) ?_
  intro _ _ hu hv
  rw [map_add, hu, hv]

theorem op_w (h : H.Good) (a) (i : ℤ) :
    ∀ x ∈ H.W i, H.op a x ∈ H.W i := by
  refine h.induction_w ?_ ?_
  · intro _ _ e _ hx
    rw [h.on_piece _ hx]
    exact (H.W i).smul_mem _ (h.w_mono e hx.1)
  · intro _ _ hu hv
    rw [map_add]
    exact (H.W i).add_mem hu hv

theorem op_f (h : H.Good) (a) (j : ℤ) :
    ∀ x ∈ H.F j, H.op a x ∈ H.F j := by
  refine h.induction_f ?_ ?_
  · intro _ _ e _ hx
    rw [h.on_piece _ hx]
    exact (H.F j).smul_mem _ (h.f_anti e hx.2.1)
  · intro _ _ hu hv
    rw [map_add]
    exact (H.F j).add_mem hu hv

theorem proj_preserves_w (h : H.Good) (P) (i : ℤ) :
    ∀ x ∈ H.W i, H.proj P x ∈ H.W i := h.op_w _ i

theorem proj_preserves_f (h : H.Good) (P) (j : ℤ) :
    ∀ x ∈ H.F j, H.proj P x ∈ H.F j := h.op_f _ j

end Good

variable {u : V → X}

theorem Into.proj (h : H.Into K u) (hH : H.Good) (hK : K.Good)
    (add : ∀ x y, u (x+y) = u x + u y) (P) :
    ∀ x, K.proj P (u x) = u (H.proj P x) := by
  refine hH.induction ?_ ?_
  · intro n p _ hx
    have hu := h.pure add hx
    by_cases hp : P n p
    · rw [hH.proj_pos hx hp, hK.proj_pos hu hp]
    · rw [hH.proj_neg hx hp, hK.proj_neg hu hp]
      exact (show u 0 = 0 by simpa using (add 0 0).symm).symm
  · intro _ _ hx hy
    rw [add, map_add, hx, hy, map_add, add]

/-- Strictness for morphisms of complex mixed Hodge structures.
The map need only be additive. -/
theorem Into.strong (h : H.Into K u) (hH : H.Good) (hK : K.Good)
    (add : ∀ x y, u (x+y) = u x + u y) : H.Strong K u where
  toInto := h
  lifts_w i x hx := ⟨_, hH.proj_w i x, by rw [← h.proj hH hK add, hK.proj_w_eq i _ hx]⟩
  lifts_f i x hx := ⟨_, hH.proj_f i x, by rw [← h.proj hH hK add, hK.proj_f_eq i _ hx]⟩
  lifts_g i x hx :=
    ⟨_, hH.swap.proj_f i x, by
      rw [← h.swap.proj hH.swap hK.swap add, hK.swap.proj_f_eq i _ hx]⟩
  lifts_wf i j x hx :=
    ⟨_, hH.proj_wf i j x, by rw [← h.proj hH hK add, hK.proj_wf_eq i j _ hx]⟩
  lifts_wg i j x hx :=
    ⟨_, hH.swap.proj_wf i j x, by
      rw [← h.swap.proj hH.swap hK.swap add, hK.swap.proj_wf_eq i j _ hx]⟩

theorem Into.strict (h : H.Into K u) (hH : H.Good) (hK : K.Good)
    (add : ∀ x y, u (x+y) = u x + u y) : H.Strict K u :=
  (h.strong hH hK add).toStrict

variable {f : V →ₗ[ℂ] X}

namespace Filtered

theorem strong (h : H.Filtered K f) (hH : H.Good) (hK : K.Good) : H.Strong K f :=
  h.into.strong hH hK (map_add f)

theorem strict (h : H.Filtered K f) (hH : H.Good) (hK : K.Good) : H.Strict K f :=
  (h.strong hH hK).toStrict

theorem strict_w (h : H.Filtered K f) (hH : H.Good) (hK : K.Good) (i : ℤ) :
    (H.W i).map f = LinearMap.range f ⊓ K.W i :=
  ((h.strict hH hK).lifts_w i).map_eq (h.w i)

theorem strict_f (h : H.Filtered K f) (hH : H.Good) (hK : K.Good) (i : ℤ) :
    (H.F i).map f = LinearMap.range f ⊓ K.F i :=
  ((h.strict hH hK).lifts_f i).map_eq (h.f i)

theorem strict_g (h : H.Filtered K f) (hH : H.Good) (hK : K.Good) (i : ℤ) :
    (H.G i).map f = LinearMap.range f ⊓ K.G i :=
  ((h.strict hH hK).lifts_g i).map_eq (h.g i)

theorem strict_wf (h : H.Filtered K f) (hH : H.Good) (hK : K.Good) (i j : ℤ) :
    (H.W i ⊓ H.F j).map f = LinearMap.range f ⊓ (K.W i ⊓ K.F j) :=
  ((h.strong hH hK).lifts_wf i j).map_eq (fun _ hx ↦ h.wf i j hx)

theorem strict_wg (h : H.Filtered K f) (hH : H.Good) (hK : K.Good) (i j : ℤ) :
    (H.W i ⊓ H.G j).map f = LinearMap.range f ⊓ (K.W i ⊓ K.G j) :=
  h.swap.strict_wf hH.swap hK.swap i j

theorem strict_piece (h : H.Filtered K f) (hH : H.Good) (hK : K.Good) (n p : ℤ) :
    (H.I n p).map f = LinearMap.range f ⊓ K.I n p := by
  refine Lifts.map_eq ?_ (fun _ hx ↦ h.pure hx)
  intro x hx
  exact ⟨_, hH.proj_pure n p x, by
    rw [← h.proj hH hK (map_add f), hK.proj_pos hx ⟨rfl,rfl⟩]⟩

theorem reflects (h : H.Filtered K f) (hH : H.Good) (hK : K.Good) (hf : Injective f) :
    H.Reflects K f :=
  (h.strict hH hK).reflects hf

theorem map_eq (h : H.Filtered K f) (hH : H.Good) (hK : K.Good) (hf : Surjective f) :
    H.map f = K :=
  (h.strict hH hK).map_eq hf

theorem comap_eq (h : H.Filtered K f) (hH : H.Good) (hK : K.Good) (hf : Injective f) :
    K.comap f = H :=
  (h.reflects hH hK hf).comap_eq

theorem symm {e : V ≃ₗ[ℂ] X} (h : H.Filtered K e.toLinearMap)
    (hH : H.Good) (hK : K.Good) :
    K.Filtered H e.symm.toLinearMap :=
  ((h.reflects hH hK e.injective).symm e.apply_symm_apply).into

theorem cancel_injective {v : Y →ₗ[ℂ] V} (h : H.Filtered K f)
    (hH : H.Good) (hK : K.Good) (hf : Injective f)
    (hv : L.Filtered K (f.comp v)) : L.Filtered H v :=
  (h.reflects hH hK hf).cancel hv

theorem cancel_surjective {v : X →ₗ[ℂ] Y} (h : H.Filtered K f)
    (hH : H.Good) (hK : K.Good) (hf : Surjective f)
    (hv : H.Filtered L (v.comp f)) : K.Filtered L v :=
  (h.strict hH hK).cancel hf hv

end Filtered

end BSD.Plate.Hodge

end OAI.NumberTheory.BirchSwinnertonDyer
