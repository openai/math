module

public import OAI.NumberTheory.BSD.C02.PriceSpace.Defs
public import OAI.NumberTheory.BSD.C02.PriceSpace.RowModelApi

/-!
# Identities of the row algebra

We derive laws in `WAlgebra` using the transfer principle.

Usage for further identities:
```
  let M := W.model R
  apply M.eq ((M.r x).act _) ((M.r y).sum _ (M.r z))
  -- goal: subgroup identity in M.F
```
Instead of `M.eq` use `M.sep` for inequalities. Instead of the default representative
`M.pic x` (proof `M.r x`), one can use `obtain ⟨X,hx⟩ := M.total x` (proof `hx`).
Also see `M.total_le` for lifting a given inequality.

Theorems here on `WOps` take `W` explicit; fields of `WAlgebra` e.g. `WAlgebra.ten_sum`
may take it implicitly.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.WOps
open HeckeWeil.AR

universe u
variable {I : Type u} {K S : Type} [Field K] [CharZero K]
variable {a : Atmos I K} [a.Air] {c : Catalog S}
variable {A B C D : Row I} {R T : Rack c}

namespace Realizer

variable {W : WOps a c} (M : W.Realizer R)

def pic (x : W R A) : M.F.Sub A := (M.total x).choose

theorem r (x : W R A) : M.Rel x (M.pic x) := (M.total x).choose_spec

theorem eq {x y : W R A} {X Y} (hx : M.Rel x X) (hy : M.Rel y Y) (e : X = Y) :
    x = y :=
  (M.sep hx hy e.le).antisymm (M.sep hy hx e.ge)

theorem orig_sum :
    M.orig (A+B) = M.F.sum (M.orig A) (M.orig B) := by
  apply le_antisymm
  · exact le_inf
      (M.F.im_le_iff.mp (M.orig_im _ Mat.integral_fst))
      (M.F.im_le_iff.mp (M.orig_im _ Mat.integral_snd))
  · rw [M.F.sum_eq_sup]
    exact sup_le (M.orig_im _ Mat.integral_inl) (M.orig_im _ Mat.integral_inr)

variable {M}

namespace Rel

theorem inf {x y : W R A} {X Y} (hx : M.Rel x X) (hy : M.Rel y Y) :
    M.Rel (x ⊓ y) (X ⊓ Y) := M.rel_inf hx hy

theorem sup {x y : W R A} {X Y} (hx : M.Rel x X) (hy : M.Rel y Y) :
    M.Rel (x ⊔ y) (X ⊔ Y) := M.rel_sup hx hy

theorem act {x : W R A} {X} (hx : M.Rel x X) (g : Change a A B) :
    M.Rel (W.act g x) (M.F.act g X) := M.rel_act _ hx

theorem perm {x : W R A} {X} (hx : M.Rel x X) (e : Row.Iso A B) :
    M.Rel (W.perm e x) (M.F.perm e X) := hx.act _

theorem sum {x : W R A} {y : W R B} {X Y} (hx : M.Rel x X)
    (h : Row.Match a.U A B) (hy : M.Rel y Y) :
    M.Rel (W.sum h x y) (M.F.sum X Y) := M.rel_sum _ hx hy

theorem pr {z : W R (A+B)} {Z} (hz : M.Rel z Z) (h : Row.Match a.U A B) :
    M.Rel (W.pr h z) (M.F.pr Z) := M.rel_pr _ hz

theorem res {z : W R (A+B)} {Z} (hz : M.Rel z Z) (h : Row.Match a.U A B) :
    M.Rel (W.res h z) (M.F.res Z) := M.rel_res _ hz

theorem pr₂ {z : W R (A+B)} {Z} (hz : M.Rel z Z) (h : Row.Match a.U A B) :
    M.Rel (W.pr₂ h z) (M.F.im (Mat.snd a A B) Z) := by
  rw [← M.F.pr_sumComm]
  exact (hz.perm _).pr h.symm

theorem res₁ {z : W R (A+B)} {Z} (hz : M.Rel z Z) (h : Row.Match a.U A B) :
    M.Rel (W.res₁ h z) (M.F.pre (Mat.inl a A B) Z) := by
  rw [← M.F.res_sumComm]
  exact (hz.perm _).res h.symm

theorem stable {x : W R A} {X} (hx : M.Rel x X) : M.F.Stable X :=
  M.stable hx

theorem above {x y : W R A} {X} (hx : M.Rel x X) (le : x ≤ y) :
    ∃ Y, M.Rel y Y ∧ X ≤ Y :=
  ⟨_, (sup_eq_right.mpr le) ▸ hx.sup (M.r y), le_sup_left⟩

theorem below {x y : W R A} {Y} (hy : M.Rel y Y) (le : x ≤ y) :
    ∃ X, M.Rel x X ∧ X ≤ Y :=
  ⟨_, (inf_eq_left.mpr le) ▸ (M.r x).inf hy, inf_le_right⟩

theorem shift [WAlgebra W] {x : W R A} {X} (hx : M.Rel x X) (s : ℝ) :
    M.Rel (HeckeWeil.AR.shift x s) (M.F.act (.token a A s) X) := by
  rw [← WAlgebra.act_token]
  exact hx.act _

end Rel

variable (M)

theorem total_le {x y : W R A} (le : x ≤ y) :
    ∃ X Y, M.Rel x X ∧ M.Rel y Y ∧ X ≤ Y := by
  obtain ⟨X,hx⟩ := M.total x
  obtain ⟨Y,hY⟩ := hx.above le
  exact ⟨X,Y,hx,hY⟩

end Realizer

variable (W : WOps a c) [WAlgebra W]

def model (R : Rack c) : W.Realizer R := Classical.choice (WAlgebra.valid R)

/-! ## Changes -/

@[simp] theorem act_refl (x : W R A) : W.act (.refl a A) x = x := by
  let M := W.model R
  exact M.eq ((M.r x).act _) (M.r x) (M.F.act_refl _)

theorem act_trans (g : Change a A B) (h : Change a B C) (x : W R A) :
    W.act (g.trans h) x = W.act h (W.act g x) := by
  let M := W.model R
  exact M.eq ((M.r x).act _) (((M.r x).act _).act _) (M.F.act_trans ..)

@[simp] theorem act_symm (g : Change a A B) (y : W R B) :
    W.act g (W.act g.symm y) = y := by rw [← W.act_trans, g.symm_trans, W.act_refl]

@[simp] theorem symm_act (g : Change a A B) (x : W R A) :
    W.act g.symm (W.act g x) = x := W.act_symm g.symm x

theorem act_inj (g : Change a A B) : Function.Injective (W.act (R := R) g) :=
  Function.LeftInverse.injective (W.symm_act g)

theorem act_mono (g : Change a A B) : Monotone (W.act (R := R) g) := by
  intro x y h
  let M := W.model R
  obtain ⟨X,Y,hx,hy,h⟩ := M.total_le h
  exact M.sep (hx.act _) (hy.act _) (M.F.act_mono _ h)

theorem act_le_iff (g : Change a A B) {x : W R A} {y : W R B} :
    W.act g x ≤ y ↔ x ≤ W.act g.symm y := by
  constructor
  · intro h; simpa using W.act_mono g.symm h
  · intro h; simpa using W.act_mono g h

@[simp] theorem act_le_act (g : Change a A B) (x y : W R A) :
    W.act g x ≤ W.act g y ↔ x ≤ y := by rw [W.act_le_iff, W.symm_act]

theorem act_inf (g : Change a A B) (x y : W R A) :
    W.act g (x ⊓ y) = W.act g x ⊓ W.act g y := by
  let M := W.model R
  exact M.eq (((M.r x).inf (M.r y)).act _)
    (((M.r x).act _).inf ((M.r y).act _)) (M.F.act_inf ..)

theorem act_sup (g : Change a A B) (x y : W R A) :
    W.act g (x ⊔ y) = W.act g x ⊔ W.act g y := by
  let M := W.model R
  exact M.eq (((M.r x).sup (M.r y)).act _)
    (((M.r x).act _).sup ((M.r y).act _)) (M.F.act_sup ..)

theorem act_add_le (g g₁ g₂ : Change a A B) (e : g.hom = g₁.hom + g₂.hom) (x : W R A) :
    W.act g x ≤ W.act g₁ x ⊔ W.act g₂ x := by
  let M := W.model R
  apply M.sep ((M.r x).act g) (((M.r x).act g₁).sup ((M.r x).act g₂))
  unfold RowModel.act
  rw [e]
  exact M.F.im_add_le ..

theorem act_shift (g : Change a A B) (x : W R A) (s : ℝ) :
    W.act g (shift x s) = shift (W.act g x) s := by
  rw [← WAlgebra.act_token, ← W.act_trans, Change.token_trans_comm, W.act_trans, WAlgebra.act_token]

section
variable (R)

theorem act_zero_le {g : Change a A B} (h : g.hom.Integral) : W.act g (0 : W R A) ≤ 0 := by
  let M := W.model R
  exact M.sep ((M.rel_zero _).act _) (M.rel_zero _) (M.orig_im _ h)

theorem act_zero {g : Change a A B} (h : g.Integral) : W.act g (0 : W R A) = 0 :=
  le_antisymm (W.act_zero_le R h.1)
    ((W.act_le_iff g.symm).mp (W.act_zero_le R h.symm.1))

theorem act_zero_bound (g : Change a A B) {s : ℝ} (h : g.hom.Weigh s) :
    W.act g (0 : W R A) ≤ shift 0 s := by
  rw [← WAlgebra.act_token]
  apply (W.act_le_iff (Change.token a B s).symm).mp
  rw [← W.act_trans]
  apply W.act_zero_le
  rw [Change.trans_hom, Change.symm_hom]
  exact ((Change.weigh_token_inv _).mul h).mono (neg_add_cancel s).le

theorem act_zero_subadd (g : Change a A D) (g₁ : Change a B D) (g₂ : Change a C D)
    {m₁ : Mat a B A} {m₂ : Mat a C A} (h₁ : m₁.Integral) (h₂ : m₂.Integral)
    (e : g.hom = g₁.hom * m₁ + g₂.hom * m₂) :
    W.act g (0 : W R A) ≤ W.act g₁ 0 ⊔ W.act g₂ 0 := by
  let M := W.model R
  apply M.sep ((M.rel_zero _).act g) (((M.rel_zero _).act g₁).sup ((M.rel_zero _).act g₂))
  unfold RowModel.act
  rw [e]
  refine (M.F.im_add_le ..).trans ?_
  rw [M.F.im_mul, M.F.im_mul]
  exact sup_le_sup (M.F.im_mono _ (M.orig_im _ h₁)) (M.F.im_mono _ (M.orig_im _ h₂))

end

/-! ## Shift laws -/

theorem scalar_mono {z w : I → Kˣ} {s t : ℝ} (hz : a.Rate z s)
    (hw : a.Rate w t) (h : s ≤ t) (x : W R A) :
    W.act (.scalar A hz) x ≤ W.act (.scalar A hw) x := by
  let M := W.model R
  exact M.sep ((M.r x).act _) ((M.r x).act _)
    (RowModel.Stable.scalar_mono (M.stable (M.r x)) hz hw h)

theorem act_scalar {z : I → Kˣ} {s : ℝ} (hz : a.Rate z s) (x : W R A) :
    W.act (.scalar A hz) x = shift x s := by
  rw [← WAlgebra.act_token]
  exact (W.scalar_mono hz (a.rate_token _) le_rfl x).antisymm
    (W.scalar_mono (a.rate_token _) hz le_rfl x)

theorem monotone_shift_alg (x : W R A) : Monotone (shift x) := by
  intro s t h
  rw [← WAlgebra.act_token, ← WAlgebra.act_token]
  exact W.scalar_mono (a.rate_token _) (a.rate_token _) h x

theorem shift_mono_alg (s : ℝ) : Monotone (fun x : W R A => shift x s) := by
  intro x y h
  dsimp only
  rw [← WAlgebra.act_token, ← WAlgebra.act_token]
  exact W.act_mono _ h

theorem shift_zero_alg (x : W R A) : shift x 0 = x := by
  have e : Change.scalar A a.rate_one = .refl a A := Change.ext (Mat.scalar_one _)
  rw [← W.act_scalar a.rate_one, e, W.act_refl]

theorem shift_shift_alg (x : W R A) (s t : ℝ) :
    shift (shift x s) t = shift x (s+t) := by
  rw [← WAlgebra.act_token, ← WAlgebra.act_token, ← W.act_trans]
  unfold Change.token
  rw [Change.trans_scalar, W.act_scalar, add_comm]

/-! ## Row permutations -/

@[simp] theorem perm_zero (R : Rack c) (e : Row.Iso A B) :
    W.perm e (0 : W R A) = 0 :=
  W.act_zero R (Change.integral_perm e)

@[simp] theorem perm_refl (x : W R A) : W.perm (.refl A) x = x := by simp [perm]

theorem perm_trans (e : Row.Iso A B) (f : Row.Iso B C) (x : W R A) :
    W.perm (e.trans f) x = W.perm f (W.perm e x) := by
  rw [perm, Change.perm_trans, W.act_trans]

@[simp] theorem perm_symm (e : Row.Iso A B) (y : W R B) :
    W.perm e (W.perm e.symm y) = y := W.act_symm (.perm a e) y

@[simp] theorem symm_perm (e : Row.Iso A B) (x : W R A) :
    W.perm e.symm (W.perm e x) = x := W.perm_symm e.symm x

theorem perm_inj (e : Row.Iso A B) : Function.Injective (W.perm (R := R) e) :=
  W.act_inj _

theorem perm_mono (e : Row.Iso A B) : Monotone (W.perm (R := R) e) := W.act_mono _

theorem perm_inf (e : Row.Iso A B) (x y : W R A) :
    W.perm e (x ⊓ y) = W.perm e x ⊓ W.perm e y := W.act_inf ..

theorem perm_sup (e : Row.Iso A B) (x y : W R A) :
    W.perm e (x ⊔ y) = W.perm e x ⊔ W.perm e y := W.act_sup ..

theorem perm_shift (e : Row.Iso A B) (x : W R A) (s : ℝ) :
    W.perm e (shift x s) = shift (W.perm e x) s := W.act_shift ..

/-! ## Sums and grading -/

@[simp] theorem sum_zero (R : Rack c) (h : Row.Match a.U A B) :
    W.sum (R := R) h 0 0 = 0 := by
  let M := W.model R
  exact M.eq ((M.rel_zero _).sum _ (M.rel_zero _)) (M.rel_zero _) M.orig_sum.symm

section
variable (h : Row.Match a.U A B)

theorem sum_mono {x x' : W R A} {y y' : W R B} (hx : x ≤ x') (hy : y ≤ y') :
    W.sum h x y ≤ W.sum h x' y' := by
  let M := W.model R
  obtain ⟨X,X',hX,hX',hx⟩ := M.total_le hx
  obtain ⟨Y,Y',hY,hY',hy⟩ := M.total_le hy
  exact M.sep (hX.sum _ hY) (hX'.sum _ hY') (M.F.sum_mono hx hy)

theorem sum_inf (x x' : W R A) (y y' : W R B) :
    W.sum h (x ⊓ x') (y ⊓ y') = W.sum h x y ⊓ W.sum h x' y' := by
  let M := W.model R
  exact M.eq (((M.r x).inf (M.r x')).sum _ ((M.r y).inf (M.r y')))
    (((M.r x).sum _ (M.r y)).inf ((M.r x').sum _ (M.r y'))) (M.F.sum_inf ..)

theorem sum_sup (x x' : W R A) (y y' : W R B) :
    W.sum h (x ⊔ x') (y ⊔ y') = W.sum h x y ⊔ W.sum h x' y' := by
  let M := W.model R
  exact M.eq (((M.r x).sup (M.r x')).sum _ ((M.r y).sup (M.r y')))
    (((M.r x).sum _ (M.r y)).sup ((M.r x').sum _ (M.r y'))) (M.F.sum_sup ..)

theorem pr_mono : Monotone (W.pr (R := R) h) := by
  intro x y le
  let M := W.model R
  obtain ⟨X,Y,hX,hY,le⟩ := M.total_le le
  exact M.sep (hX.pr _) (hY.pr _) (M.F.im_mono _ le)

theorem res_mono : Monotone (W.res (R := R) h) := by
  intro x y le
  let M := W.model R
  obtain ⟨X,Y,hX,hY,le⟩ := M.total_le le
  exact M.sep (hX.res _) (hY.res _) (M.F.pre_mono _ le)

@[simp] theorem pr_sum (x : W R A) (y : W R B) : W.pr h (W.sum h x y) = x := by
  let M := W.model R
  exact M.eq (((M.r x).sum _ (M.r y)).pr _) (M.r x) (M.F.pr_sum ..)

@[simp] theorem res_sum (x : W R A) (y : W R B) : W.res h (W.sum h x y) = y := by
  let M := W.model R
  exact M.eq (((M.r x).sum _ (M.r y)).res _) (M.r y) (M.F.res_sum ..)

theorem pr_sup (x y : W R (A+B)) :
    W.pr h (x ⊔ y) = W.pr h x ⊔ W.pr h y := by
  let M := W.model R
  exact M.eq (((M.r x).sup (M.r y)).pr _)
    (((M.r x).pr _).sup ((M.r y).pr _)) (M.F.im_sup ..)

theorem res_inf (x y : W R (A+B)) :
    W.res h (x ⊓ y) = W.res h x ⊓ W.res h y := by
  let M := W.model R
  exact M.eq (((M.r x).inf (M.r y)).res _)
    (((M.r x).res _).inf ((M.r y).res _)) (M.F.pre_inf ..)

theorem sum_comm (x : W R A) (y : W R B) :
    W.perm (Row.sumComm A B) (W.sum h x y) = W.sum h.symm y x := by
  let M := W.model R
  exact M.eq (((M.r x).sum _ (M.r y)).perm _) ((M.r y).sum _ (M.r x)) (M.F.sum_comm ..)

theorem le_sum_pr (z : W R (A+B)) :
    z ≤ W.sum h (W.pr h z) (W.pr₂ h z) := by
  let M := W.model R
  exact M.sep (M.r z) (((M.r z).pr _).sum _ ((M.r z).pr₂ _)) (M.F.le_sum_pr _)

theorem sum_res_le (z : W R (A+B)) :
    W.sum h (W.res₁ h z) (W.res h z) ≤ z := by
  let M := W.model R
  exact M.sep (((M.r z).res₁ _).sum _ ((M.r z).res _)) (M.r z) (M.F.sum_res_le _)

theorem pr₂_mono : Monotone (W.pr₂ (R := R) h) := by
  intro _ _ e; exact W.pr_mono h.symm (W.perm_mono _ e)

@[simp] theorem pr₂_sum (x : W R A) (y : W R B) : W.pr₂ h (W.sum h x y) = y := by
  rw [pr₂, W.sum_comm, W.pr_sum]

theorem res₁_mono : Monotone (W.res₁ (R := R) h) := by
  intro _ _ e; exact W.res_mono h.symm (W.perm_mono _ e)

@[simp] theorem res₁_sum (x : W R A) (y : W R B) : W.res₁ h (W.sum h x y) = x := by
  rw [res₁, W.sum_comm, W.res_sum]

theorem le_sum_iff (z : W R (A+B)) (x : W R A) (y : W R B) :
    z ≤ W.sum h x y ↔ W.pr h z ≤ x ∧ W.pr₂ h z ≤ y := by
  constructor
  · intro e; simpa using And.intro (W.pr_mono h e) (W.pr₂_mono h e)
  · rintro ⟨hx,hy⟩; exact (W.le_sum_pr h z).trans (W.sum_mono h hx hy)

theorem sum_le_iff (x : W R A) (y : W R B) (z : W R (A+B)) :
    W.sum h x y ≤ z ↔ x ≤ W.res₁ h z ∧ y ≤ W.res h z := by
  constructor
  · intro e; simpa using And.intro (W.res₁_mono h e) (W.res_mono h e)
  · rintro ⟨hx,hy⟩; exact (W.sum_mono h hx hy).trans (W.sum_res_le h z)

theorem res₁_le_pr (z : W R (A+B)) : W.res₁ h z ≤ W.pr h z := by
  simpa using W.pr_mono h (W.sum_res_le h z)

theorem res_le_pr₂ (z : W R (A+B)) : W.res h z ≤ W.pr₂ h z := by
  simpa using W.pr₂_mono h (W.sum_res_le h z)

theorem pr_lower (m : Mat a B A) (z : W R (A+B)) :
    W.pr h (W.act (.lower m) z) = W.pr h z := by
  let M := W.model R
  exact M.eq (((M.r z).act _).pr _) ((M.r z).pr _) (M.F.pr_lower ..)

theorem res_lower (m : Mat a B A) (z : W R (A+B)) :
    W.res h (W.act (.lower m) z) = W.res h z := by
  let M := W.model R
  exact M.eq (((M.r z).act _).res _) ((M.r z).res _) (M.F.res_lower ..)

end

theorem pr_shear (x y : W R A) :
    W.pr (.refl _) (W.act (.shear 1) (W.sum (.refl _) x y)) = x ⊔ y := by
  let M := W.model R
  refine M.eq ((((M.r x).sum _ (M.r y)).act _).pr _) ((M.r x).sup (M.r y)) ?_
  rw [M.F.pr_shear, M.F.im_one]

theorem res_shear (x y : W R A) :
    W.res (.refl _) (W.act (.shear 1) (W.sum (.refl _) x y)) = x ⊓ y := by
  let M := W.model R
  refine M.eq ((((M.r x).sum _ (M.r y)).act _).res _) ((M.r x).inf (M.r y)) ?_
  rw [M.F.res_shear, M.F.pre_one]

@[simp] theorem pr_zero (R : Rack c) (h : Row.Match a.U A B) :
    W.pr (R := R) h 0 = 0 := by simpa only [W.sum_zero] using W.pr_sum (R := R) h 0 0

@[simp] theorem res_zero (R : Rack c) (h : Row.Match a.U A B) :
    W.res (R := R) h 0 = 0 := by simpa only [W.sum_zero] using W.res_sum (R := R) h 0 0

/-! ## Compatibility -/

section
variable (g : Change a A C) (g' : Change a B D) (h : Row.Match a.U A B) (k : Row.Match a.U C D)

theorem act_sum (x : W R A) (y : W R B) :
    W.act (g.sum g') (W.sum h x y) = W.sum k (W.act g x) (W.act g' y) := by
  let M := W.model R
  exact M.eq (((M.r x).sum _ (M.r y)).act _)
    (((M.r x).act _).sum _ ((M.r y).act _)) (M.F.act_sum ..)

theorem pr_act (z : W R (A+B)) :
    W.pr k (W.act (g.sum g') z) = W.act g (W.pr h z) := by
  let M := W.model R
  exact M.eq (((M.r z).act _).pr _) (((M.r z).pr _).act _) (M.F.pr_act ..)

theorem res_act (z : W R (A+B)) :
    W.res k (W.act (g.sum g') z) = W.act g' (W.res h z) := by
  let M := W.model R
  exact M.eq (((M.r z).act _).res _) (((M.r z).res _).act _) (M.F.res_act ..)

theorem sum_shift (x : W R A) (y : W R B) (s : ℝ) :
    W.sum h (shift x s) (shift y s) = shift (W.sum h x y) s := by
  rw [← WAlgebra.act_token, ← WAlgebra.act_token, ← W.act_sum _ _ h, Change.sum_token,
    WAlgebra.act_token]

theorem pr_shift (z : W R (A+B)) (s : ℝ) :
    W.pr h (shift z s) = shift (W.pr h z) s := by
  rw [← WAlgebra.act_token, ← Change.sum_token, W.pr_act _ _ h, WAlgebra.act_token]

theorem res_shift (z : W R (A+B)) (s : ℝ) :
    W.res h (shift z s) = shift (W.res h z) s := by
  rw [← WAlgebra.act_token, ← Change.sum_token, W.res_act _ _ h, WAlgebra.act_token]

end

section
variable (e : Row.Iso A C) (f : Row.Iso B D) (h : Row.Match a.U A B) (k : Row.Match a.U C D)

theorem perm_sum (x : W R A) (y : W R B) :
    W.perm (e.sum f) (W.sum h x y) = W.sum k (W.perm e x) (W.perm f y) := by
  rw [perm, Change.perm_sum, W.act_sum _ _ _ k]

theorem pr_perm (z : W R (A+B)) :
    W.pr k (W.perm (e.sum f) z) = W.perm e (W.pr h z) := by
  rw [perm, Change.perm_sum, W.pr_act _ _ h]

theorem res_perm (z : W R (A+B)) :
    W.res k (W.perm (e.sum f) z) = W.perm f (W.res h z) := by
  rw [perm, Change.perm_sum, W.res_act _ _ h]

end

/-! ## Via -/

theorem via_mono (p : R.Iso T) : Monotone (W.via (A := A) p) := by
  intro x y h
  rw [← inf_eq_left, ← WAlgebra.via_inf, inf_eq_left.mpr h]

@[simp] theorem via_symm (p : R.Iso T) (y : W T A) : W.via p (W.via p.symm y) = y := by
  rw [← WAlgebra.via_trans, p.symm_trans, WAlgebra.via_refl]

@[simp] theorem symm_via (p : R.Iso T) (x : W R A) : W.via p.symm (W.via p x) = x :=
  W.via_symm p.symm x

theorem via_inj (p : R.Iso T) : Function.Injective (W.via (A := A) p) :=
  Function.LeftInverse.injective (W.symm_via p)

@[simp] theorem via_le_via (p : R.Iso T) (x y : W R A) :
    W.via p x ≤ W.via p y ↔ x ≤ y := by
  refine ⟨fun h => ?_, fun h => W.via_mono p h⟩
  simpa using W.via_mono p.symm h

theorem via_shift (p : R.Iso T) (x : W R A) (s : ℝ) :
    W.via p (shift x s) = shift (W.via p x) s := by
  rw [← WAlgebra.act_token, WAlgebra.via_act, WAlgebra.act_token]

theorem via_perm (p : R.Iso T) (e : Row.Iso A B) (x : W R A) :
    W.via p (W.perm e x) = W.perm e (W.via p x) :=
  WAlgebra.via_act ..

/-! ## Tensor -/

theorem perm_ten (e : Row.Iso A C) (f : Row.Iso B D) (x : W R A) (y : W T B) :
    W.perm (e.prod f) (W.ten x y) = W.ten (W.perm e x) (W.perm f y) := by
  rw [perm, Change.perm_prod, WAlgebra.act_ten]

theorem ten_mono_snd (x : W R A) : Monotone (W.ten (T := T) (B := B) x) := by
  intro y z h
  rw [← inf_eq_left, ← WAlgebra.ten_inf, inf_eq_left.mpr h]

theorem ten_act_fst (g : Change a A C) (x : W R A) (y : W T B) :
    W.ten (W.act g x) y = W.act (g.prod (.refl a B)) (W.ten x y) := by
  rw [WAlgebra.act_ten, W.act_refl]

theorem ten_act_snd (g : Change a B C) (x : W R A) (y : W T B) :
    W.ten x (W.act g y) = W.act ((Change.refl a A).prod g) (W.ten x y) := by
  rw [WAlgebra.act_ten, W.act_refl]

theorem ten_shift (x : W R A) (y : W T B) (s : ℝ) :
    W.ten x (shift y s) = shift (W.ten x y) s := by
  rw [← WAlgebra.act_token, W.ten_act_snd, Change.refl_prod_token, WAlgebra.act_token]

theorem shift_ten (x : W R A) (y : W T B) (s : ℝ) :
    W.ten (shift x s) y = shift (W.ten x y) s := by
  rw [← WAlgebra.act_token, W.ten_act_fst, Change.token_prod_refl, WAlgebra.act_token]

theorem ten_perm_fst (e : Row.Iso A C) (x : W R A) (y : W T B) :
    W.ten (W.perm e x) y = W.perm (e.prod (.refl B)) (W.ten x y) := by
  rw [W.perm_ten, W.perm_refl]

theorem ten_perm_snd (e : Row.Iso B C) (x : W R A) (y : W T B) :
    W.ten x (W.perm e y) = W.perm ((Row.Iso.refl A).prod e) (W.ten x y) := by
  rw [W.perm_ten, W.perm_refl]

theorem ten_via_fst {R' : Rack c} (p : R.Iso R') (x : W R A) (y : W T B) :
    W.ten (W.via p x) y = W.via (p.prod (.refl T)) (W.ten x y) := by
  rw [WAlgebra.via_ten, WAlgebra.via_refl]

theorem ten_via_snd {T' : Rack c} (p : T.Iso T') (x : W R A) (y : W T B) :
    W.ten x (W.via p y) = W.via ((Rack.Iso.refl R).prod p) (W.ten x y) := by
  rw [WAlgebra.via_ten, WAlgebra.via_refl]

/-! ## Coherence -/

section
variable (h : Row.Match a.U A B) (k : Row.Match a.U B C)

theorem sum_assoc (x : W R A) (y : W R B) (z : W R C) :
    W.perm (Row.sumAssoc A B C) (W.sum (h.right.symm.trans k) (W.sum h x y) z) =
      W.sum (h.trans k.left) x (W.sum k y z) := by
  let M := W.model R
  exact M.eq ((((M.r x).sum _ (M.r y)).sum _ (M.r z)).perm _)
    ((M.r x).sum _ ((M.r y).sum _ (M.r z))) (M.F.sum_assoc ..)

theorem pr_pr (z : W R (A+B+C)) :
    W.pr h (W.pr (h.right.symm.trans k) z) =
      W.pr (h.trans k.left) (W.perm (Row.sumAssoc A B C) z) := by
  let M := W.model R
  exact M.eq (((M.r z).pr _).pr _) (((M.r z).perm _).pr _) (M.F.pr_pr ..)

theorem res_pr (z : W R (A+B+C)) :
    W.res h (W.pr (h.right.symm.trans k) z) =
      W.pr k (W.res (h.trans k.left) (W.perm (Row.sumAssoc A B C) z)) := by
  let M := W.model R
  exact M.eq (((M.r z).pr _).res _) ((((M.r z).perm _).res _).pr _) (M.F.res_pr ..)

theorem res_res (z : W R (A+B+C)) :
    W.res (h.right.symm.trans k) z =
      W.res k (W.res (h.trans k.left) (W.perm (Row.sumAssoc A B C) z)) := by
  let M := W.model R
  exact M.eq ((M.r z).res _) ((((M.r z).perm _).res _).res _) (M.F.res_res ..)

end

section
variable (h : Row.Match a.U A B) (k : Row.Match a.U C D) (l : Row.Match a.U A C)
local notation "bd" => h.symm.trans (l.trans k)
local notation "vert" => h.left.symm.trans (l.trans k.left)
local notation "horiz" => l.left.symm.trans (h.trans (Row.Match.left bd))

theorem sum_sumSum (x : W R A) (y : W R B) (z : W R C) (t : W R D) :
    W.perm (Row.sumSum A B C D) (W.sum vert (W.sum h x y) (W.sum k z t)) =
      W.sum horiz (W.sum l x z) (W.sum bd y t) := by
  let M := W.model R
  exact M.eq ((((M.r x).sum _ (M.r y)).sum _ ((M.r z).sum _ (M.r t))).perm _)
    (((M.r x).sum _ (M.r z)).sum _ ((M.r y).sum _ (M.r t))) (M.F.sum_sumSum ..)

theorem pr_sumSum (x : W R (A+B)) (y : W R (C+D)) :
    W.pr horiz (W.perm (Row.sumSum A B C D) (W.sum vert x y)) =
      W.sum l (W.pr h x) (W.pr k y) := by
  let M := W.model R
  exact M.eq ((((M.r x).sum _ (M.r y)).perm _).pr _)
    (((M.r x).pr _).sum _ ((M.r y).pr _)) (M.F.pr_sumSum ..)

theorem res_sumSum (x : W R (A+B)) (y : W R (C+D)) :
    W.res horiz (W.perm (Row.sumSum A B C D) (W.sum vert x y)) =
      W.sum bd (W.res h x) (W.res k y) := by
  let M := W.model R
  exact M.eq ((((M.r x).sum _ (M.r y)).perm _).res _)
    (((M.r x).res _).sum _ ((M.r y).res _)) (M.F.res_sumSum ..)

end

end OAI.NumberTheory.BSD.C02.WOps
