module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SumFrame.SumFrameTools
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SumFrame.SumFrameShear
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Rig
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.ShiftBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Device
import Mathlib.Tactic.Linarith


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory MonoidalCategory
namespace BSD.H2

structure Raw (G : Rig) extends Device.{0, 0, 0} G where
  [zero (A) : Zero (pt A)]
  [lattice (A) : Lattice (pt A)]
  [shifted (A) : Shifted (pt A)]
  [loose (A) : Loose (pt A)]
  [based (A) : Based (pt A)]
  mass_eq (A) : mass (pt A) = 1
  act_zero {A B} (e : A ≅ B) : act e 0 = 0
  act_sup {A B} (e : A ≅ B) (x y) : act e (x ⊔ y) = act e x ⊔ act e y
  act_shift {A B} (e : A ≅ B) (t) (x) : act e (shift t x) = shift t (act e x)
  ten_zero_zero (A B) : ten (0 : pt A) (0 : pt B) = 0
  sup_ten {A B} (x x' : pt A) (y : pt B) : ten (x ⊔ x') y = ten x y ⊔ ten x' y
  inf_ten {A B} (x x' : pt A) (y : pt B) : ten (x ⊓ x') y = ten x y ⊓ ten x' y
  shift_ten {A B} (t) (x : pt A) (y : pt B) : ten (shift t x) y = shift t (ten x y)
  blk {A B C} (s : SumFrame A B C) : pt A → pt B → pt C
  proj {A B C} (s : SumFrame A B C) : pt C → pt A
  restr {A B C} (s : SumFrame A B C) : pt C → pt B
  blk_zero {A B C} (s : SumFrame A B C) : blk s 0 0 = 0
  blk_sup {A B C} (s : SumFrame A B C) (x x' y y') :
    blk s (x ⊔ x') (y ⊔ y') = blk s x y ⊔ blk s x' y'
  blk_inf {A B C} (s : SumFrame A B C) (x x' y y') :
    blk s (x ⊓ x') (y ⊓ y') = blk s x y ⊓ blk s x' y'
  blk_shift {A B C} (s : SumFrame A B C) (t x y) :
    blk s (shift t x) (shift t y) = shift t (blk s x y)
  dist_blk_sq {A B C} (s : SumFrame A B C) (x y x' y') :
    dist (blk s x y) (blk s x' y') ^ 2 =
      share A B * dist x x' ^ 2 + share B A * dist y y' ^ 2
  blk_swap {A B C} (s : SumFrame A B C) (y x) :
    blk s.swap y x = blk s x y
  blk_assoc {A B C D E F} (s : SumFrame D C F) (l : SumFrame A B D)
      (r : SumFrame B C E) (x y z) :
    blk (s.assoc l r) x (blk r y z) = blk s (blk l x y) z
  act_mapIso_blk {A B C A' B' C'} (s : SumFrame A B C) (t : SumFrame A' B' C')
      (e : A ≅ A') (f : B ≅ B') (x y) :
    act (s.mapIso t e f) (blk s x y) = blk t (act e x) (act f y)
  blk_ten {A B C D} (s : SumFrame A B C) (x y) (z : pt D) :
    ten (blk s x y) z = blk (s.right D) (ten x z) (ten y z)
  shear_id {A C} (s : SumFrame A A C) {x y} :
    x ≤ y → act (s.shearIso (𝟙 A)) (blk s x y) = blk s x y
  le_upper {A B C} (s : SumFrame A B C) (z) :
    z ≤ blk s (proj s z) (proj s.swap z)
  upper_le {A B C} (s : SumFrame A B C) (z x) :
    blk s (proj s z) (proj s.swap z) ≤ z ⊔ blk s x (proj s.swap z)
  lower_le {A B C} (s : SumFrame A B C) (z) :
    blk s (restr s.swap z) (restr s z) ≤ z
  le_lower {A B C} (s : SumFrame A B C) (z y) :
    z ⊓ blk s (restr s.swap z) y ≤ blk s (restr s.swap z) (restr s z)

attribute [instance] Raw.zero Raw.lattice Raw.shifted Raw.loose Raw.based

scoped notation:1024 s:1024 "⟬" x ", " y "⟭" => Raw.blk _ s x y
scoped notation "prj" => Raw.proj _
scoped notation "rst" => Raw.restr _

namespace Raw

attribute [simp] mass_eq act_zero ten_zero_zero blk_zero blk_swap act_mapIso_blk

variable {G : Rig} {A B C D A' B' C' : G} {X : Raw G}

@[simp] theorem act_le_iff (e : A ≅ B) (x y : X.pt A) :
    e ◃ x ≤ e ◃ y ↔ x ≤ y := by
  rw [← sup_eq_right, ← act_sup, Device.act_inj, sup_eq_right]

theorem act_mono (X : Raw G) (e : A ≅ B) : Monotone (X.act e) :=
  fun _ _ => (act_le_iff e _ _).mpr

def orderIso (X : Raw G) (e : A ≅ B) : X.pt A ≃o X.pt B where
  toEquiv := (X.iso e).toEquiv
  map_rel_iff' := act_le_iff e _ _

theorem act_inf (e : A ≅ B) (x y : X.pt A) :
    e ◃ (x ⊓ y) = e ◃ x ⊓ e ◃ y :=
  (X.orderIso e).map_inf _ _

theorem ten_sup (x : X.pt A) (y y' : X.pt B) :
    x ⊗ₛ (y ⊔ y') = x ⊗ₛ y ⊔ x ⊗ₛ y' := by
  apply X.act_injective (β_ _ _)
  simp [sup_ten, act_sup]

theorem ten_inf (x : X.pt A) (y y' : X.pt B) :
    x ⊗ₛ (y ⊓ y') = x ⊗ₛ y ⊓ x ⊗ₛ y' := by
  apply X.act_injective (β_ _ _)
  simp [inf_ten, act_inf]

theorem ten_shift (x : X.pt A) (t) (y : X.pt B) :
    x ⊗ₛ shift t y = shift t (x ⊗ₛ y) := by
  apply X.act_injective (β_ _ _)
  simp [shift_ten, act_shift]

@[simp] theorem ten_le_left (x : X.pt A) (y y' : X.pt B) :
    x ⊗ₛ y ≤ x ⊗ₛ y' ↔ y ≤ y' := by
  rw [← sup_eq_right, ← ten_sup, Device.ten_left_inj, sup_eq_right]

@[simp] theorem ten_le_right (x x' : X.pt A) (y : X.pt B) :
    x ⊗ₛ y ≤ x' ⊗ₛ y ↔ x ≤ x' := by
  rw [← sup_eq_right, ← sup_ten, Device.ten_right_inj, sup_eq_right]

theorem ten_mono {x x' : X.pt A} {y y' : X.pt B} (hx : x ≤ x') (hy : y ≤ y') :
    x ⊗ₛ y ≤ x' ⊗ₛ y' :=
  ((ten_le_right ..).2 hx).trans ((ten_le_left ..).2 hy)

theorem ten_blk (s : SumFrame A B C) (x : X.pt D) (y z) :
    x ⊗ₛ s⟬y, z⟭ = (s.left D)⟬x ⊗ₛ y, x ⊗ₛ z⟭ := by
  apply X.act_injective (β_ _ _)
  rw [Device.act_braid, blk_ten, ← s.braid, act_mapIso_blk, Device.act_braid, Device.act_braid]

private theorem act_triangle (x : X.pt A) (y : X.pt B) :
    x ⊗ₛ λ_ B ◃ (0 ⊗ₛ y) = ρ_ A ◃ (x ⊗ₛ 0) ⊗ₛ y := by
  rw [← Device.act_whiskerLeft, ← Device.act_whiskerRight, ← Device.act_assoc, ← Device.act_trans]
  exact Device.act_congr (triangle ..) _

@[simp] theorem act_leftUnitor (x : X.pt A) : λ_ A ◃ (0 ⊗ₛ x) = x := by
  simpa using act_triangle (0 : X.pt A) x

@[simp] theorem act_rightUnitor (x : X.pt A) : ρ_ A ◃ (x ⊗ₛ 0) = x := by
  simpa using (act_triangle x (0 : X.pt A)).symm

theorem act_leftUnitor_symm (x : X.pt A) : (λ_ A).symm ◃ x = 0 ⊗ₛ x := by
  rw [Device.act_eq_iff]; simp

theorem act_rightUnitor_symm (x : X.pt A) : (ρ_ A).symm ◃ x = x ⊗ₛ 0 := by
  rw [Device.act_eq_iff]; simp

theorem vol_sub (x y : X.pt A) :
    vol x - vol y = (dist (shift 1 x) y ^ 2 - dist x y ^ 2 - 1) / 2 := by
  rw [dist_sq_shift, mass_eq]
  ring

@[simp] theorem vol_act (e : A ≅ B) (x : X.pt A) : vol (e ◃ x) = vol x := by
  have h : vol (e ◃ x) - vol (X.act e 0) = vol x - vol (0 : X.pt A) := by
    rw [vol_sub, vol_sub, ← act_shift, Device.dist_act, Device.dist_act]
  simpa using h

@[simp] theorem vol_ten (x : X.pt A) (y : X.pt B) :
    vol (x ⊗ₛ y) = vol x + vol y := by
  have h : vol (x ⊗ₛ y) - vol ((0 : X.pt A) ⊗ₛ y) = vol x - vol (0 : X.pt A) := by
    rw [vol_sub, vol_sub, ← shift_ten, Device.dist_ten_right, Device.dist_ten_right]
  have h' : vol ((0 : X.pt A) ⊗ₛ y) - vol ((0 : X.pt A) ⊗ₛ (0 : X.pt B)) =
      vol y - vol (0 : X.pt B) := by
    rw [vol_sub, vol_sub, ← ten_shift, Device.dist_ten_left, Device.dist_ten_left]
  rw [ten_zero_zero, vol_zero, vol_zero, sub_zero, sub_zero] at h'
  rw [← h', ← sub_eq_iff_eq_add, h, vol_zero, sub_zero]

variable (s : SumFrame A B C)

@[simp] theorem vol_blk (x : X.pt A) (y : X.pt B) :
    vol s⟬x, y⟭ = share A B * vol x + share B A * vol y := by
  have h : vol s⟬x, y⟭ - vol (X.blk s 0 0) =
      share A B * (vol x - vol (0 : X.pt A)) + share B A * (vol y - vol (0 : X.pt B)) := by
    rw [vol_sub, vol_sub, vol_sub, ← blk_shift, dist_blk_sq, dist_blk_sq]
    linarith only [add_share A B]
  simpa using h

@[simp] theorem blk_inj (x : X.pt A) (y : X.pt B) (x' y') :
    s⟬x, y⟭ = s⟬x', y'⟭ ↔ x = x' ∧ y = y' := by
  rw [← dist_eq_zero, ← sq_eq_zero_iff, dist_blk_sq, add_eq_zero_iff_of_nonneg,
    mul_eq_zero, or_iff_right (share_pos _ _).ne', mul_eq_zero,
    or_iff_right (share_pos _ _).ne', sq_eq_zero_iff, sq_eq_zero_iff,
    dist_eq_zero, dist_eq_zero]
  all_goals exact mul_nonneg (share_pos _ _).le (sq_nonneg _)

@[simp] theorem blk_le_iff (x : X.pt A) (y : X.pt B) (x' y') :
    s⟬x, y⟭ ≤ s⟬x', y'⟭ ↔ x ≤ x' ∧ y ≤ y' := by
  rw [← sup_eq_right, ← blk_sup, blk_inj, sup_eq_right, sup_eq_right]

theorem blk_mono {x x' : X.pt A} {y y' : X.pt B} (hx : x ≤ x') (hy : y ≤ y') :
    s⟬x, y⟭ ≤ s⟬x', y'⟭ :=
  (blk_le_iff s ..).2 ⟨hx, hy⟩

theorem blk_changePt (e : C ≅ C') (x : X.pt A) (y : X.pt B) :
    (s.changePt e)⟬x, y⟭ = e ◃ s⟬x, y⟭ := by
  simpa using (X.act_mapIso_blk s (s.changePt e) (.refl _) (.refl _) x y).symm

/-! ## The hull laws -/

theorem proj_le_of {z : X.pt C} {x y} (h : z ≤ s⟬x, y⟭) : prj s z ≤ x :=
  ((blk_le_iff s ..).mp <| (X.upper_le s z x).trans <|
    sup_le (h.trans (blk_mono s le_rfl le_sup_left)) (blk_mono s le_rfl le_sup_right)).1

theorem le_blk (z : X.pt C) (x y) :
    z ≤ s⟬x, y⟭ ↔ prj s z ≤ x ∧ prj s.swap z ≤ y :=
  ⟨fun h => ⟨proj_le_of s h, proj_le_of s.swap ((X.blk_swap s y x).symm ▸ h)⟩,
    fun h => (X.le_upper s z).trans (blk_mono s h.1 h.2)⟩

theorem proj_mono (X : Raw G) : Monotone (X.proj s) :=
  fun _ _ h => proj_le_of s (h.trans (X.le_upper ..))

@[simp] theorem proj_blk (x : X.pt A) (y : X.pt B) : prj s s⟬x, y⟭ = x :=
  (proj_le_of s le_rfl).antisymm ((blk_le_iff s ..).mp (X.le_upper s _)).1

@[simp] theorem proj_swap_blk (x : X.pt A) (y : X.pt B) : prj s.swap s⟬x, y⟭ = y := by
  rw [← blk_swap, proj_blk]

@[simp] theorem proj_zero (X : Raw G) : X.proj s 0 = 0 := by
  rw [← X.blk_zero s, proj_blk]

theorem le_restr_of {z : X.pt C} {x y} (h : s⟬x, y⟭ ≤ z) : y ≤ rst s z :=
  ((blk_le_iff s ..).mp <| (le_inf ((blk_mono s inf_le_left le_rfl).trans h)
    (blk_mono s inf_le_right le_rfl)).trans (X.le_lower s z y)).2

theorem blk_le (z : X.pt C) (x y) :
    s⟬x, y⟭ ≤ z ↔ x ≤ rst s.swap z ∧ y ≤ rst s z :=
  ⟨fun h => ⟨le_restr_of s.swap ((X.blk_swap s y x).symm ▸ h), le_restr_of s h⟩,
    fun h => (blk_mono s h.1 h.2).trans (X.lower_le s z)⟩

theorem restr_mono (X : Raw G) : Monotone (X.restr s) :=
  fun _ _ h => le_restr_of s ((X.lower_le ..).trans h)

@[simp] theorem restr_blk (x : X.pt A) (y : X.pt B) : rst s s⟬x, y⟭ = y :=
  ((blk_le_iff s ..).mp (X.lower_le s _)).2.antisymm (le_restr_of s le_rfl)

@[simp] theorem restr_swap_blk (x : X.pt A) (y : X.pt B) : rst s.swap s⟬x, y⟭ = x := by
  rw [← blk_swap, restr_blk]

@[simp] theorem restr_zero (X : Raw G) : X.restr s 0 = 0 := by
  rw [← X.blk_zero s, restr_blk]

theorem restr_le_proj (z : X.pt C) : rst s z ≤ prj s.swap z :=
  ((blk_le_iff s ..).mp ((X.lower_le s z).trans (X.le_upper s z))).2

theorem proj_sup (z w : X.pt C) : prj s (z ⊔ w) = prj s z ⊔ prj s w :=
  (proj_le_of s (sup_le ((X.le_upper s z).trans (blk_mono s le_sup_left le_sup_left))
    ((X.le_upper s w).trans (blk_mono s le_sup_right le_sup_right)))).antisymm
    (sup_le (X.proj_mono s le_sup_left) (X.proj_mono s le_sup_right))

theorem restr_inf (z w : X.pt C) : rst s (z ⊓ w) = rst s z ⊓ rst s w :=
  (le_inf (X.restr_mono s inf_le_left) (X.restr_mono s inf_le_right)).antisymm
    (le_restr_of s (le_inf ((blk_mono s inf_le_left inf_le_left).trans (X.lower_le s z))
      ((blk_mono s inf_le_right inf_le_right).trans (X.lower_le s w))))

theorem sup_blk {z : X.pt C} {x y}
    (hx : x ≤ prj s z) (hy : prj s.swap z ≤ y) :
    z ⊔ s⟬x, y⟭ = s⟬prj s z, y⟭ := by
  apply (sup_le ((X.le_upper s z).trans (blk_mono s le_rfl hy)) (blk_mono s hx le_rfl)).antisymm
  have h := sup_le_sup_right (X.upper_le s z x) s⟬x, y⟭
  rw [← blk_sup, sup_eq_left.mpr hx, sup_eq_right.mpr hy, sup_assoc] at h
  rwa [sup_eq_right.mpr (blk_mono s le_rfl hy)] at h

theorem inf_blk {z : X.pt C} {x y}
    (hx : x ≤ rst s.swap z) (hy : rst s z ≤ y) :
    z ⊓ s⟬x, y⟭ = s⟬x, rst s z⟭ := by
  refine le_antisymm ?_ (le_inf ((blk_mono s hx le_rfl).trans (X.lower_le s z))
    (blk_mono s le_rfl hy))
  have h := inf_le_inf_right s⟬x, y⟭ (X.le_lower s z y)
  rw [← blk_inf, inf_eq_right.mpr hx, inf_eq_left.mpr hy, inf_assoc] at h
  rwa [inf_eq_right.mpr (blk_mono s hx le_rfl)] at h

/-- Projection and restriction can be computed by sorting with one corner of any box. -/
theorem window {z : X.pt C} {x x' y y'}
    (hl : s⟬x, y⟭ ≤ z) (hu : z ≤ s⟬x', y'⟭) :
    z ⊔ s⟬x, y'⟭ = s⟬prj s z, y'⟭ ∧ z ⊓ s⟬x, y'⟭ = s⟬x, rst s z⟭ :=
  ⟨sup_blk s (by simpa using X.proj_mono s hl) ((le_blk s ..).mp hu).2,
    inf_blk s ((blk_le s ..).mp hl).1 (by simpa using X.restr_mono s hu)⟩

theorem vol_grade (z : X.pt C) :
    share A B * vol (prj s z) + share B A * vol (rst s z) = vol z := by
  obtain ⟨h, k⟩ := window s (X.lower_le s z) (X.le_upper s z)
  have hv := vol_modular z s⟬rst s.swap z, prj s.swap z⟭
  rw [h, k, vol_blk, vol_blk, vol_blk] at hv
  linarith only [hv]

theorem dist_grade_sq (z w : X.pt C) :
    share A B * dist (prj s z) (prj s w) ^ 2 + share B A * dist (rst s z) (rst s w) ^ 2 ≤
      dist z w ^ 2 := by
  obtain ⟨h, k⟩ := window s ((X.lower_le s (z ⊓ w)).trans inf_le_left)
    ((show z ≤ z ⊔ w from le_sup_left).trans (X.le_upper s _))
  obtain ⟨h', k'⟩ := window s ((X.lower_le s (z ⊓ w)).trans inf_le_right)
    ((show w ≤ z ⊔ w from le_sup_right).trans (X.le_upper s _))
  let d := s⟬rst s.swap (z ⊓ w), prj s.swap (z ⊔ w)⟭
  have hd := dist_sq_sort z d w d
  unfold d at hd
  rw [k, k', h, h', dist_blk_sq, dist_blk_sq, dist_self, dist_self, dist_self] at hd
  linarith only [hd]

theorem dist_proj (z w : X.pt C) :
    share A B * dist (prj s z) (prj s w) ≤ dist z w := by
  apply le_of_sq_le_sq _ dist_nonneg
  rw [mul_pow, sq (share _ _)]
  exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (share_pos _ _).le (share_lt_one _ _).le)
    (sq_nonneg _)).trans ((le_add_of_nonneg_right
      (mul_nonneg (share_pos _ _).le (sq_nonneg _))).trans (dist_grade_sq s z w))

theorem dist_restr (z w : X.pt C) :
    share B A * dist (rst s z) (rst s w) ≤ dist z w := by
  apply le_of_sq_le_sq _ dist_nonneg
  rw [mul_pow, sq (share _ _)]
  exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (share_pos _ _).le (share_lt_one _ _).le)
    (sq_nonneg _)).trans ((le_add_of_nonneg_left
      (mul_nonneg (share_pos _ _).le (sq_nonneg _))).trans (dist_grade_sq s z w))

theorem lipschitz_proj (X : Raw G) : LipschitzWith
    ⟨(share A B)⁻¹, inv_nonneg.mpr (share_pos _ _).le⟩ (X.proj s) :=
  LipschitzWith.of_dist_le_mul fun _ _ => (le_inv_mul_iff₀ (share_pos ..)).mpr (dist_proj s ..)

theorem lipschitz_restr (X : Raw G) : LipschitzWith
    ⟨(share B A)⁻¹, inv_nonneg.mpr (share_pos _ _).le⟩ (X.restr s) :=
  LipschitzWith.of_dist_le_mul fun _ _ => (le_inv_mul_iff₀ (share_pos ..)).mpr (dist_restr s ..)

theorem dist_blk_le (x : X.pt A) (y : X.pt B) (x' y') :
    dist s⟬x, y⟭ s⟬x', y'⟭ ≤ max (dist x x') (dist y y') := by
  apply le_of_sq_le_sq _ (le_max_of_le_left dist_nonneg)
  rw [dist_blk_sq, ← one_mul ((max ..) ^ 2), ← add_share A B, add_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (le_max_left ..) _)
      (share_pos _ _).le)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (le_max_right ..) _)
      (share_pos _ _).le)

theorem lipschitz_blk (X : Raw G) :
    LipschitzWith 1 (fun p : X.pt A × X.pt B => s⟬p.1, p.2⟭) :=
  LipschitzWith.of_dist_le_mul fun p q => by rw [NNReal.coe_one, one_mul]; exact dist_blk_le ..

@[fun_prop] theorem continuous_blk (X : Raw G) :
    Continuous (fun p : X.pt A × X.pt B => s⟬p.1, p.2⟭) :=
  (X.lipschitz_blk s).continuous

@[fun_prop] theorem continuous_proj (X : Raw G) : Continuous (X.proj s) :=
  (X.lipschitz_proj s).continuous

@[fun_prop] theorem continuous_restr (X : Raw G) : Continuous (X.restr s) :=
  (X.lipschitz_restr s).continuous

/-- Naturality of both grades under any lattice homomorphism preserving blocks on s. -/
theorem grade_map {G' : Rig} {Y : Raw G'} {A' B' C' : G'} (t : SumFrame A' B' C')
    (f : X.pt C → Y.pt C') (l : X.pt A → Y.pt A') (r : X.pt B → Y.pt B')
    (hs : ∀ z w, f (z ⊔ w) = f z ⊔ f w)
    (hi : ∀ z w, f (z ⊓ w) = f z ⊓ f w)
    (hb : ∀ x y, f s⟬x, y⟭ = t⟬l x, r y⟭)
    (z : X.pt C) :
    prj t (f z) = l (prj s z) ∧ rst t (f z) = r (rst s z) := by
  have hm : Monotone f := fun x y h => by
    rw [← sup_eq_right, ← hs, sup_eq_right.mpr h]
  have hl := X.lower_le s z
  have hu := X.le_upper s z
  obtain ⟨h1, h2⟩ := window s hl hu
  have hl' := hm hl
  have hu' := hm hu
  rw [hb] at hl' hu'
  obtain ⟨h3, h4⟩ := window t hl' hu'
  rw [← hb, ← hs, h1, hb, blk_inj] at h3
  rw [← hb, ← hi, h2, hb, blk_inj] at h4
  exact ⟨h3.1.symm, h4.2.symm⟩

private def shIso (X : Raw G) (A : G) (t : ℝ) : X.pt A ≃o X.pt A where
  toFun := shift t
  invFun := shift (-t)
  left_inv _ := by simp
  right_inv _ := by simp
  map_rel_iff' := ⟨fun h => by
    change shift t _ ≤ shift t _ at h
    simpa using shift_mono (le_refl (-t)) h, shift_mono le_rfl⟩

@[simp] theorem proj_shift (t : ℝ) (z : X.pt C) :
    prj s (shift t z) = shift t (prj s z) :=
  (grade_map s s (shift t) (shift t) (shift t) ((X.shIso C t).map_sup)
    ((X.shIso C t).map_inf) (fun _ _ => (X.blk_shift ..).symm) z).1

@[simp] theorem restr_shift (t : ℝ) (z : X.pt C) :
    rst s (shift t z) = shift t (rst s z) :=
  (grade_map s s (shift t) (shift t) (shift t) ((X.shIso C t).map_sup)
    ((X.shIso C t).map_inf) (fun _ _ => (X.blk_shift ..).symm) z).2

@[simp] theorem proj_mapIso (t : SumFrame A' B' C') (e : A ≅ A') (f : B ≅ B') (z : X.pt C) :
    prj t (s.mapIso t e f ◃ z) = e ◃ prj s z :=
  (grade_map s t (X.act _) (X.act e) (X.act f) (X.act_sup _) (act_inf _)
    (X.act_mapIso_blk s t e f) z).1

@[simp] theorem proj_right (z : X.pt C) (w : X.pt D) :
    prj (s.right D) (z ⊗ₛ w) = prj s z ⊗ₛ w :=
  (grade_map s (s.right D) (· ⊗ₛ w) (· ⊗ₛ w) (· ⊗ₛ w)
    (fun _ _ => X.sup_ten ..) (fun _ _ => X.inf_ten ..)
    (fun _ _ => X.blk_ten ..) z).1

@[simp] theorem proj_left (w : X.pt D) (z : X.pt C) :
    prj (s.left D) (w ⊗ₛ z) = w ⊗ₛ prj s z :=
  (grade_map s (s.left D) (w ⊗ₛ ·) (w ⊗ₛ ·) (w ⊗ₛ ·)
    (ten_sup w) (ten_inf w) (ten_blk s w) z).1

@[simp] theorem restr_mapIso (t : SumFrame A' B' C') (e : A ≅ A') (f : B ≅ B') (z : X.pt C) :
    rst t (s.mapIso t e f ◃ z) = f ◃ rst s z :=
  (grade_map s t (X.act _) (X.act e) (X.act f) (X.act_sup _) (act_inf _)
    (X.act_mapIso_blk s t e f) z).2

@[simp] theorem restr_right (z : X.pt C) (w : X.pt D) :
    rst (s.right D) (z ⊗ₛ w) = rst s z ⊗ₛ w :=
  (grade_map s (s.right D) (· ⊗ₛ w) (· ⊗ₛ w) (· ⊗ₛ w)
    (fun _ _ => X.sup_ten ..) (fun _ _ => X.inf_ten ..)
    (fun _ _ => X.blk_ten ..) z).2

@[simp] theorem restr_left (w : X.pt D) (z : X.pt C) :
    rst (s.left D) (w ⊗ₛ z) = w ⊗ₛ rst s z :=
  (grade_map s (s.left D) (w ⊗ₛ ·) (w ⊗ₛ ·) (w ⊗ₛ ·)
    (ten_sup w) (ten_inf w) (ten_blk s w) z).2

end Raw
end BSD.H2

end OAI.NumberTheory.BirchSwinnertonDyer
