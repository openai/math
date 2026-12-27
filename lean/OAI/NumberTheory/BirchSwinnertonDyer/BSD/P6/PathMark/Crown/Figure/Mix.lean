module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Crown.Figure.Vault

@[expose] public noncomputable section

/-!
# Averaged block product on the raw rows
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.PathMark.Crown.Figure

open Paint CategoryTheory

section

variable {C D H : Type 1} [Category.{0} C] [Category.{0} D] [Category.{0} H]
variable {a b c m n k : ℕ}

theorem sew_assoc (i : Split a b m) (j : Split m c k) (s : Split b c n) (t : Split a n k)
    (x : Wire a ⥤ C) (y : Wire b ⥤ D) (z : Wire c ⥤ H) :
    sew j (sew i x y) z ⋙ prod.associator _ _ _ =
      sew t x (sew s y z) := by
  have e : project (A := Bit) j.r = project t.r ⋙ project s.r :=
    gridExt fun w _ => congrArg w.c (Fin.ext (by simp [← Nat.add_assoc, i.eqn]))
  change ((project j.l ⋙ sew i x y).prod' (project j.r ⋙ z)) ⋙ _ = _
  rw [e]
  rfl

theorem cross_assoc (x : Row C) (y : Row D) (z : Row H) :
    push (prod.associator _ _ _) (cross (cross x y) z) = cross x (cross y z) := by
  induction x using Row.ind with
  | tile a X =>
    induction y using Row.ind with
    | tile b Y =>
      induction z using Row.ind with
      | tile c Z =>
        let j : Split (a + b) c (a + (b + c)) := ⟨Nat.add_assoc ..⟩
        rw [cross_dab (.std ..), cross_dab j, cross_dab (.std ..), cross_dab (.std ..),
          push_dab, sew_assoc _ _ (.std ..) (.std ..)]
      | _ => simp_all
    | _ => simp_all
  | _ => simp_all

end

section

variable {M N I J : Type*} [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
variable [Fintype I] [Fintype J]

def mean (f : I → M) : M := (Fintype.card I : ℚ)⁻¹ • ∑ i, f i

theorem map_mean (h : M →ₗ[ℚ] N) (f : I → M) : h (mean f) = mean (fun i => h (f i)) := by
  simp [mean]

theorem mean_apply (f : I → M →ₗ[ℚ] N) (x : M) :
    mean f x = mean (fun i => f i x) := by simp [mean, LinearMap.sum_apply]

@[simp] theorem mean_const [Nonempty I] (x : M) : mean (fun _ : I => x) = x := by
  simp [mean, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, Fintype.card_ne_zero]

theorem mean_equiv (e : I ≃ J) (f : I → M) (g : J → M) (h : ∀ i, f i = g (e i)) :
    mean f = mean g := by
  rw [mean, mean, Fintype.card_congr e, Fintype.sum_equiv e f g h]

theorem mean_pair (f : I → J → M) :
    mean (fun i => mean (f i)) = mean (fun p : I × J => f p.1 p.2) := by
  simp [mean, Fintype.sum_prod_type, ← Finset.smul_sum, smul_smul, mul_comm]

theorem mean_add (f g : I → M) :
    mean (fun i => f i + g i) = mean f + mean g := by simp [mean, Finset.sum_add_distrib]

theorem mean_smul (x : ℚ) (f : I → M) :
    mean (fun i => x • f i) = x • mean f := by rw [mean, mean, ← Finset.smul_sum, smul_comm]

end

variable {F : Type} [Field F] {a b c m n r a' b' c' m' n' r' : ℕ}

def glue (s : Shuffle a b m) (t : Shuffle a' b' m') :
    Raw F a a' →ₗ[ℚ] Raw F b b' →ₗ[ℚ] Raw F m m' :=
  cross.compr₂ (push (Frame.join s t))

theorem glue_eq (s : Shuffle a b m) (t : Shuffle a' b' m') (x : Raw F a a') (y) :
    glue s t x y = push (Frame.join s t) (cross x y) := rfl

theorem glue_assoc
    {i : Shuffle a b m} {j : Shuffle m c r} {k : Shuffle b c n} {l : Shuffle a n r}
    {i' : Shuffle a' b' m'} {j' : Shuffle m' c' r'} {k' : Shuffle b' c' n'} {l' : Shuffle a' n' r'}
    (p : Shuffle.Matches i j k l) (q : Shuffle.Matches i' j' k' l')
    (x : Raw F a a') (y : Raw F b b') (z : Raw F c c') :
    glue j j' (glue i i' x y) z = glue l l' x (glue k k' y z) := by
  simp only [glue_eq]
  conv_lhs => rw [← push_id z, cross_push, push_push, Frame.join_assoc p q]
  conv_rhs => rw [← push_id x, cross_push, push_push]
  rw [← push_push, cross_assoc]

def blend (_h : a + b = m) (t : Shuffle a' b' m') :
    Raw F a a' →ₗ[ℚ] Raw F b b' →ₗ[ℚ] Raw F m m' :=
  mean (fun s => glue s t)

theorem blend_eq (h : a + b = m) (t : Shuffle a' b' m') (x : Raw F a a') (y) :
    blend h t x y = mean (fun s : Shuffle a b m => glue s t x y) := by
  simp [blend, mean_apply]

theorem blend_assoc (hi : a + b = m) (hj : m + c = r) (hk : b + c = n) (hl : a + n = r)
    {i : Shuffle a' b' m'} {j : Shuffle m' c' r'} {k : Shuffle b' c' n'} {l : Shuffle a' n' r'}
    (q : Shuffle.Matches i j k l)
    (x : Raw F a a') (y : Raw F b b') (z : Raw F c c') :
    blend hj j (blend hi i x y) z = blend hl l x (blend hk k y z) := by
  obtain ⟨e, p⟩ := Shuffle.reassociate (r := r) hi hk
  rw [blend_eq hi, map_mean, mean_apply, blend_eq hk, map_mean]
  simp only [blend_eq]
  rw [mean_pair, mean_pair]
  exact mean_equiv e _ _ (fun _ => glue_assoc (p _) q ..)

variable (h : a + b = m) (t : Shuffle a' b' m') (x : Raw F a a') (y : Raw F b b')

theorem blend_unit (z : Frame F 0 0) : blend (Nat.add_zero a) (.last a') x (point z) = x := by
  have : Nonempty (Shuffle a 0 a) := ⟨.last a⟩
  rw [blend_eq]
  refine Eq.trans ?_ (mean_const (I := Shuffle a 0 a) x)
  exact congrArg mean (funext fun s => by
    rw [Subsingleton.elim s (.last a), glue_eq, cross_point, push_push, Frame.join_unit,
      push_id])

theorem blend_swap (z : Frame F a a') :
    blend h t (point z) y = blend ((Nat.add_comm ..).trans h) t.swap y (point z) := by
  rw [blend_eq, blend_eq]
  refine mean_equiv Shuffle.swapEquiv _ _ (fun s => ?_)
  change _ = glue s.swap _ _ _
  rw [glue_eq, glue_eq, point_cross, cross_point, push_push, push_push, Frame.join_point_swap]

theorem blend_nil :
    blend h (.last 0) (point (Frame.nil F a)) (point (Frame.nil F b)) =
      point (Frame.nil F m) := by
  rw [blend_eq]
  have := Shuffle.nonempty h
  refine Eq.trans ?_ (mean_const (I := Shuffle a b m) _)
  exact congrArg mean (funext fun s => by
    rw [glue_eq, point_cross, push_point, push_point]
    exact congrArg point (Subsingleton.elim ..))

theorem blend_pull {A B W : ℕ} (u : Shuffle A B W) (f : Frame F a' A) (g : Frame F b' B) :
    push (Frame.pull (Frame.block t u f g)) (blend h t x y) =
      blend h u (push (Frame.pull f) x) (push (Frame.pull g) y) := by
  simp [blend_eq, map_mean, glue_eq, cross_push, push_push, Frame.join_pull]

theorem cure_blend : cure (blend h t x y) = blend h t (cure x) (cure y) := by
  simp [blend_eq, map_mean, glue_eq, cure_push, cure_cross]

theorem aug_blend : aug (blend h t x y) = aug x * aug y := by
  have := Shuffle.nonempty h
  simp [blend_eq, map_mean, glue_eq]

variable {x y} {d e : ℤ}

theorem at_blend (hx : At d x) (hy : At e y) : At (d + e) (blend h t x y) := by
  simp only [blend_eq, mean, glue_eq]
  exact At.smul _ (At.sum (fun _ _ => (hx.cross hy).push _))

theorem bd_blend (hx : At d x) (y : Raw F b b') :
    bd (blend h t x y) = blend h t (bd x) y + crimp d • blend h t x (bd y) := by
  simp [blend_eq, map_mean, glue_eq, ← push_bd, bd_cross hx, mean_add, mean_smul]

end BSD.P6.PathMark.Crown.Figure

/-!
# Block product on normalized rows
-/

namespace BSD.P6.PathMark.Crown.Figure

open Paint CategoryTheory

variable {F : Type} [Field F] {a b c m n r a' b' m' : ℕ}

/-- Average the block products over rank shuffles. Fixed shuffle
of the width coordinates. -/
def mix (i : Shuffle a b m) :
    Vault F a →ₗ[ℚ] Vault F b →ₗ[ℚ] Vault F m :=
  fest₂ (fun _ _ => (blend rfl i).compr₂ mint)

theorem mix_mint (h : a' + b' = m') (i : Shuffle a b m)
    (x : Raw F a' a) (y : Raw F b' b) :
    mix i (mint x) (mint y) = mint (blend h i x y) := by
  subst m'
  rw [mix, fest₂_mint]
  change mint (blend rfl _ _ _) = _
  rw [← cure_blend, mint_cure]

theorem mass_mix (i : Shuffle a b m) (x : Vault F a) (y : Vault F b) :
    mass (mix i x y) = mass x * mass y := by
  induction x using Vault.ind with
  | atom =>
    induction y using Vault.ind with
    | atom =>
      rw [mix_mint rfl]
      simp [mass_mint, cure_blend, aug_blend]
    | _ => simp_all [mul_add, mul_left_comm]
  | _ => simp_all [add_mul, mul_assoc]

theorem mix_assoc
    {i : Shuffle a b m} {j : Shuffle m c r} {k : Shuffle b c n} {l : Shuffle a n r}
    (q : Shuffle.Matches i j k l)
    (x : Vault F a) (y : Vault F b) (z : Vault F c) :
    mix j (mix i x y) z = mix l x (mix k y z) := by
  induction x using Vault.ind with
  | atom =>
    induction y using Vault.ind with
    | atom =>
      induction z using Vault.ind with
      | atom =>
        rw [mix_mint rfl, mix_mint (Nat.add_assoc ..), mix_mint rfl, mix_mint rfl,
          blend_assoc _ _ _ _ q]
      | _ => simp_all
    | _ => simp_all
  | _ => simp_all

theorem fetch_mix (i : Shuffle a b m) (j : Shuffle a' b' m')
    (f : Frame F a a') (g : Frame F b b') (x : Vault F a) (y : Vault F b) :
    fetch (Frame.block i j f g) (mix i x y) = mix j (fetch f x) (fetch g y) := by
  induction x using Vault.ind with
  | atom =>
    induction y using Vault.ind with
    | atom => simp [mix_mint rfl, blend_pull]
    | _ => simp_all
  | _ => simp_all

abbrev act : Vault F a →ₗ[ℚ] Vault F 0 →ₗ[ℚ] Vault F a :=
  mix (.last a)

theorem fetch_act (f : Frame F a b) (x : Vault F a) (y : Vault F 0) :
    fetch f (act x y) = act (fetch f x) y := by
  simpa [Frame.block_last] using fetch_mix (.last a) (.last b) f (Frame.full F 0) x y

theorem mix_act (i : Shuffle a b m) (x : Vault F a) (y : Vault F b) (z : Vault F 0) :
    act (mix i x y) z = mix i x (act y z) :=
  mix_assoc ⟨fun _ => rfl, fun _ => rfl, fun t => Fin.elim0 t⟩ ..

theorem act_assoc (x : Vault F a) (y z : Vault F 0) :
    act (act x y) z = act x (act y z) := mix_act ..

theorem act_zero_rank (x : Vault F a) : act x (unit F 0) = x := by
  induction x using Vault.ind with
  | atom => rw [act, unit, mix_mint (Nat.add_zero _), blend_unit]
  | _ => simp_all

theorem unit_comm (r : ℕ) (x : Vault F 0) :
    act (unit F r) x = act x (unit F r) := by
  induction x using Vault.ind with
  | atom a y =>
    unfold unit act
    rw [mix_mint rfl, mix_mint (Nat.add_comm a r), blend_swap,
      Subsingleton.elim (Shuffle.last 0).swap (Shuffle.last 0)]
  | _ => simp_all

theorem unit_mul_unit (a b : ℕ) : act (unit F a) (unit F b) = unit F (a + b) := by
  unfold unit act
  rw [mix_mint rfl, blend_nil]

def suspend (a : ℕ) : Vault F b →ₗ[ℚ] Vault F (a + b) :=
  mix (.std a b) (pillar F a)

theorem suspend_act (a : ℕ) (x : Vault F b) (y : Vault F 0) :
    suspend a (act x y) = act (suspend a x) y :=
  (mix_act ..).symm

theorem suspend_mass (a : ℕ) (x : Vault F b) :
    mass (suspend a x) = mass x := by
  simp [suspend, mass_mix, pillar, mass_mint]

theorem suspend_fetch (a : ℕ) (f : Frame F b c) (x : Vault F b) :
    suspend a (fetch f x) =
      fetch (Frame.block (.std a b) (.std a c) (Frame.full F a) f) (suspend a x) := by
  simp [suspend, fetch_mix]

theorem δv_mix (i : Shuffle a b m) {d : ℤ} {x : Raw F a' a} (hx : At d x) (y : Vault F b) :
    δv (mix i (mint x) y) =
      mix i (δv (mint x)) y + crimp d • mix i (mint x) (δv y) := by
  induction y using Vault.ind with
  | atom => simp [mix_mint rfl, bd_blend _ _ hx]
  | zero => simp
  | add _ _ u v => simp [u, v]; exact add_add_add_comm ..
  | smul t _ ih => simp [ih, smul_comm t (crimp d)]

end BSD.P6.PathMark.Crown.Figure

end OAI.NumberTheory.BirchSwinnertonDyer
