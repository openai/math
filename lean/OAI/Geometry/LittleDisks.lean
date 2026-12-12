import OAI.Geometry.Skein.FramedFamily.SmoothGerms

/-!
Positive homotheties place small disks and rescale intervals. Composition tracks the centers and
radii.
-/

namespace OAI.Geometry.LittleDisks

noncomputable section

open Set Function Filter _root_.Topology
open Manifold.Gluing Skein.FramedFamily

structure Homothety (E : Type) where
  c : E
  r : ℝ
  pos : 0 < r

namespace Homothety

lemma ext {E : Type} {a b : Homothety E} (ec : a.c = b.c) (er : a.r = b.r) : a = b := by
  cases a; cases b; cases ec; cases er; rfl

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (a b : Homothety E)

def f (x : E) := a.c + a.r • x

instance : One (Homothety E) := ⟨⟨0, 1, one_pos⟩⟩

instance : Mul (Homothety E) := ⟨fun a b => ⟨a.f b.c, a.r * b.r, mul_pos a.pos b.pos⟩⟩

instance : Inv (Homothety E) := ⟨fun a => ⟨a.r⁻¹ • -a.c, a.r⁻¹, inv_pos.mpr a.pos⟩⟩

lemma one_f (x : E) : (1 : Homothety E).f x = x := by
  change 0 + (1 : ℝ) • x = _
  rw [zero_add, one_smul]

lemma mul_f (x : E) : (a*b).f x = a.f (b.f x) := by
  change a.c + a.r • b.c + (a.r * b.r) • x = _ + _ • (_ + _ • x)
  rw [smul_add, mul_smul, add_assoc]

lemma inv_f (x : E) : a⁻¹.f x = a.r⁻¹ • (x - a.c) := by
  change a.r⁻¹ • -a.c + a.r⁻¹ • x = _
  rw [sub_eq_add_neg, smul_add, add_comm]

lemma zero_f : a.f 0 = a.c := by rw [f, smul_zero, add_zero]

instance : Group (Homothety E) where
  mul_assoc a b _ := ext (mul_f a b _) (mul_assoc _ _ _)
  mul_one a := ext a.zero_f (mul_one _)
  one_mul a := ext (one_f _) (one_mul _)
  inv_mul_cancel a := ext (by
    change a⁻¹.f a.c = 0
    rw [inv_f, sub_self, smul_zero]) (inv_mul_cancel₀ a.pos.ne')

lemma f_inv (x : E) : a.f (a⁻¹.f x) = x := by rw [← mul_f, mul_inv_cancel, one_f]

lemma inv_cancel (x : E) : a⁻¹.f (a.f x) = x := by rw [← mul_f, inv_mul_cancel, one_f]

lemma inj : Injective a.f := LeftInverse.injective a.inv_cancel

def closedBall := {x : E | ‖a⁻¹.f x‖ ≤ 1}

def openBall := {x : E | ‖a⁻¹.f x‖ < 1}

lemma mem_closedBall (x : E) : x ∈ a.closedBall ↔ ‖x - a.c‖ ≤ a.r := by
  change ‖a⁻¹.f x‖ ≤ 1 ↔ _
  rw [inv_f, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr a.pos),
    inv_mul_le_iff₀ a.pos, mul_one]

lemma mem_openBall (x : E) : x ∈ a.openBall ↔ ‖x - a.c‖ < a.r := by
  change ‖a⁻¹.f x‖ < 1 ↔ _
  rw [inv_f, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr a.pos),
    inv_mul_lt_iff₀ a.pos, mul_one]

lemma closedBall_f (x : E) : a.f x ∈ a.closedBall ↔ ‖x‖ ≤ 1 := by
  change ‖a⁻¹.f (a.f x)‖ ≤ 1 ↔ _
  rw [inv_cancel]

lemma openBall_f (x : E) : a.f x ∈ a.openBall ↔ ‖x‖ < 1 := by
  change ‖a⁻¹.f (a.f x)‖ < 1 ↔ _
  rw [inv_cancel]

lemma closedBall_mul (x : E) : x ∈ (a*b).closedBall ↔ a⁻¹.f x ∈ b.closedBall := by
  change ‖(a*b)⁻¹.f x‖ ≤ 1 ↔ _
  rw [mul_inv_rev, mul_f]
  rfl

lemma openBall_mul (x : E) : x ∈ (a*b).openBall ↔ a⁻¹.f x ∈ b.openBall := by
  change ‖(a*b)⁻¹.f x‖ < 1 ↔ _
  rw [mul_inv_rev, mul_f]
  rfl

lemma center : a.c ∈ a.closedBall :=
  (a.mem_closedBall _).mpr (by rw [sub_self, norm_zero]; exact a.pos.le)

lemma norm_f (x : E) : ‖a.f x‖ ≤ ‖a.c‖ + a.r * ‖x‖ :=
  (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos a.pos])

lemma max_norm_f [Nontrivial E] : ∃ x, ‖x‖ = 1 ∧ ‖a.f x‖ = ‖a.c‖ + a.r := by
  have : ∃ x : E, ‖x‖ = 1 ∧ ‖a.c‖ • x = a.c := by
    by_cases e : a.c = 0
    · obtain ⟨x, hx⟩ := exists_norm_eq E zero_le_one
      exact ⟨x, hx, by simp [e]⟩
    have h : 0 < ‖a.c‖ := norm_pos_iff.mpr e
    exact ⟨‖a.c‖⁻¹ • a.c,
      by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h),inv_mul_cancel₀ h.ne'],
      by rw [smul_smul,mul_inv_cancel₀ h.ne',one_smul]⟩
  obtain ⟨x, hx, j⟩ := this
  have e : a.f x = (‖a.c‖+a.r) • x := by rw [add_smul,j]; rfl
  exact ⟨x,hx,by rw [e,norm_smul,hx,mul_one,Real.norm_eq_abs,abs_of_pos
    (add_pos_of_nonneg_of_pos (norm_nonneg _) a.pos)]⟩

variable [FiniteDimensional ℝ E] {k l : ℕ} {P : OpenManifold k} {A : OpenManifold l}

/-- Smooth motion near a parameter. -/
structure SmoothFamilyAt (P : OpenManifold k) (g : P.X → Homothety E) (s : Set P.X) (p : P.X) :
    Prop where
  c : SmoothGermWithin P (vec E) (fun q => (g q).c) s p
  r : SmoothGermWithin P R (fun q => (g q).r) s p

variable {g h : P.X → Homothety E} {s : Set P.X} {p : P.X}

lemma smoothFamilyAt_const : SmoothFamilyAt P (fun _ => a) s p :=
  ⟨(smoothAt_const _).smoothGermWithin, (smoothAt_const _).smoothGermWithin⟩

lemma SmoothFamilyAt.f {x : P.X → E} (u : SmoothFamilyAt P g s p)
    (v : SmoothGermWithin P (vec E) x s p) :
    SmoothGermWithin P (vec E) (fun q => (g q).f (x q)) s p :=
  u.c.add (u.r.smul v)

lemma SmoothFamilyAt.mul (u : SmoothFamilyAt P g s p) (v : SmoothFamilyAt P h s p) :
    SmoothFamilyAt P (fun q => g q * h q) s p :=
  ⟨u.f v.c, u.r.mul v.r⟩

lemma SmoothFamilyAt.inv (u : SmoothFamilyAt P g s p) (hp : p ∈ s) :
    SmoothFamilyAt P (fun q => (g q)⁻¹) s p :=
  ⟨(u.r.inv hp (g p).pos.ne').smul u.c.neg, u.r.inv hp (g p).pos.ne'⟩

lemma SmoothFamilyAt.congr (u : SmoothFamilyAt P g s p) (e : g =ᶠ[𝓝[s] p] h) :
    SmoothFamilyAt P h s p :=
  ⟨u.c.congr (e.fun_comp Homothety.c), u.r.congr (e.fun_comp Homothety.r)⟩

lemma SmoothFamilyAt.comp {a : A.X} {t : Set A.X} {i : A.X → P.X}
    (u : SmoothFamilyAt P g s (i a)) (hi : SmoothGermWithin A P i t a)
    (ha : a ∈ t) (hs : ∀ᶠ y in 𝓝[t] a, i y ∈ s) :
    SmoothFamilyAt A (g ∘ i) t a :=
  ⟨u.c.comp hi ha hs, u.r.comp hi ha hs⟩

lemma smoothAt (x : E) : SmoothAt (vec E) (vec E) a.f x :=
  (smoothAt_const (B := vec E) a.c).add ((smoothAt_const (B := R) a.r).smul smoothAt_id)

lemma d_eq (x : E) : derivAt (vec E) (vec E) a.f x = a.r • ContinuousLinearMap.id ℝ E :=
  (d_self rfl rfl _ _).trans (((hasFDerivAt_id x).const_smul a.r).const_add a.c).fderiv

def plot (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    Topology.AffinePlot (Homothety E) where
  Admissible {F} _ _ _ {s} _ g := ∀ x ∈ s, SmoothFamilyAt (vec F) g s x
  const _ _ _ _ := smoothFamilyAt_const _
  pull h a i e x hx :=
    ((h _ (i hx)).comp (smoothAt_affine a x).smoothGermWithin hx (mem_of_superset self_mem_nhdsWithin i)).congr
      (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun _ hy => (e hy).symm))

end Homothety

structure LittleDisk (E : Type) [NormedAddCommGroup E] extends Homothety E where
  bound : ‖c‖ + r ≤ 1

namespace LittleDisk

variable {E : Type} [NormedAddCommGroup E]

lemma ext {a b : LittleDisk E} (e : a.toHomothety = b.toHomothety) : a = b := by
  cases a; cases b; cases e; rfl

variable [NormedSpace ℝ E] (a b : LittleDisk E)

instance : One (LittleDisk E) := ⟨⟨1, by change ‖(0 : E)‖ + 1 ≤ _; simp⟩⟩

instance : Mul (LittleDisk E) := ⟨fun a b => ⟨a.toHomothety * b.toHomothety, by
  change ‖a.f b.c‖ + a.r * b.r ≤ 1
  refine le_trans (add_le_add_left (a.norm_f _) _) (le_trans ?_ a.bound)
  nth_rw 1 [add_assoc]
  rw [← mul_add]
  exact add_le_add_right (mul_le_of_le_one_right a.pos.le b.bound) _
⟩⟩

instance : Monoid (LittleDisk E) where
  mul_assoc _ _ _ := ext (mul_assoc _ _ _)
  mul_one _ := ext (mul_one _)
  one_mul _ := ext (one_mul _)

instance : IsCancelMul (LittleDisk E) where
  mul_left_cancel _ _ _ h := ext (mul_left_cancel (congrArg toHomothety h))
  mul_right_cancel _ _ _ h := ext (mul_right_cancel (congrArg toHomothety h))

lemma mul_f (x : E) : (a*b).f x = a.f (b.f x) := a.toHomothety.mul_f ..

lemma one_f (x : E) : (1 : LittleDisk E).f x = x := Homothety.one_f x

omit [NormedSpace ℝ E] in
lemma norm_le (x : E) : ‖x‖ ≤ ‖a.c‖ + ‖x - a.c‖ := by
  rw [norm_sub_rev]
  exact norm_le_norm_add_norm_sub ..

lemma fits_closedBall {x : E} (hx : x ∈ a.closedBall) : ‖x‖ ≤ 1 :=
  (le_trans (a.norm_le x) (le_trans
    (add_le_add_right ((a.mem_closedBall x).mp hx) _) a.bound))

lemma fits_openBall {x : E} (hx : x ∈ a.openBall) : ‖x‖ < 1 :=
  (a.norm_le x).trans_lt
    ((add_lt_add_right ((a.mem_openBall x).mp hx) _).trans_le a.bound)

lemma closedBall_mul (x : E) : x ∈ (a*b).closedBall ↔ a.toHomothety⁻¹.f x ∈ b.closedBall :=
  a.toHomothety.closedBall_mul ..

lemma openBall_mul (x : E) : x ∈ (a*b).openBall ↔ a.toHomothety⁻¹.f x ∈ b.openBall :=
  a.toHomothety.openBall_mul ..

lemma nest_closedBall : (a*b).closedBall ⊆ a.closedBall :=
  fun _ h => b.fits_closedBall ((a.closedBall_mul _ _).mp h)

lemma nest_openBall : (a*b).openBall ⊆ a.openBall :=
  fun _ h => b.fits_openBall ((a.openBall_mul _ _).mp h)

lemma factor [Nontrivial E] (i : b.closedBall ⊆ a.closedBall) :
    ∃ c : LittleDisk E, b = a * c := by
  let z := a.toHomothety⁻¹ * b.toHomothety
  have ez : a.toHomothety * z = b.toHomothety := mul_inv_cancel_left ..
  refine ⟨⟨z, ?_⟩, ext ez.symm⟩
  obtain ⟨x, hx, h⟩ := z.max_norm_f
  rw [← h, show z.f x = a.toHomothety⁻¹.f (b.f x) from Homothety.mul_f ..]
  exact i ((b.closedBall_f _).mpr hx.le)

def plot (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    Topology.AffinePlot (LittleDisk E) :=
  (Homothety.plot E).induced toHomothety

end LittleDisk

namespace Homothety

variable (a : Homothety ℝ)

def lo := a.f (-1)

def hi := a.f 1

lemma lo_eq : a.lo = a.c - a.r := by simp [lo, f, sub_eq_add_neg]

lemma hi_eq : a.hi = a.c + a.r := by simp [hi, f]

lemma mono : StrictMono a.f :=
  fun _ _ h => add_lt_add_right ((mul_lt_mul_of_pos_left h a.pos)) _

lemma lo_lt_hi : a.lo < a.hi := a.mono (by norm_num)

lemma closedBall_real : a.closedBall = Icc a.lo a.hi := by
  ext x
  rw [lo_eq, hi_eq, mem_closedBall, Real.norm_eq_abs, abs_le, mem_Icc]
  constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith

lemma openBall_real : a.openBall = Ioo a.lo a.hi := by
  ext x
  rw [lo_eq, hi_eq, mem_openBall, Real.norm_eq_abs, abs_lt, mem_Ioo]
  constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith

lemma ext_real {a b : Homothety ℝ} (l : a.lo = b.lo) (h : a.hi = b.hi) : a = b := by
  simp only [lo_eq, hi_eq] at l h
  apply ext <;> linarith

lemma low (x : ℝ) : a⁻¹.f x ≤ -1 ↔ x ≤ a.lo := by
  rw [← a.mono.le_iff_le, f_inv]
  rfl

lemma high (x : ℝ) : 1 ≤ a⁻¹.f x ↔ a.hi ≤ x := by
  rw [← a.mono.le_iff_le, f_inv]
  rfl

end Homothety

namespace LittleDisk
variable (a b : LittleDisk ℝ)

lemma neg_one_le_lo : -1 ≤ a.lo :=
  (abs_le.mp (a.fits_closedBall ((a.closedBall_f _).mpr (by norm_num)))).1

lemma hi_le_one : a.hi ≤ 1 :=
  (abs_le.mp (a.fits_closedBall ((a.closedBall_f _).mpr (by norm_num)))).2

lemma lo_mul : (a*b).lo = a.f b.lo := a.mul_f ..

lemma hi_mul : (a*b).hi = a.f b.hi := a.mul_f ..

lemma one_lo : (1 : LittleDisk ℝ).lo = -1 := one_f _

lemma one_hi : (1 : LittleDisk ℝ).hi = 1 := one_f _

lemma nest_lo : a.lo ≤ (a*b).lo :=
  (a.lo_mul b).symm ▸ a.mono.monotone b.neg_one_le_lo

lemma nest_hi : (a*b).hi ≤ a.hi :=
  (a.hi_mul b).symm ▸ a.mono.monotone b.hi_le_one

variable {x y : ℝ}

def interval (hx : -1 ≤ x) (hy : y ≤ 1) (lt : x < y) : LittleDisk ℝ :=
  ⟨⟨(x+y)/2, (y-x)/2, by linarith⟩, by
    change ‖(x+y)/2‖ + (y-x)/2 ≤ 1
    rw [Real.norm_eq_abs, ← le_sub_iff_add_le, abs_le]
    constructor <;> linarith⟩

lemma lo_interval (hx : -1 ≤ x) (hy : y ≤ 1) (lt : x < y) :
    (interval hx hy lt).lo = x := by
  rw [Homothety.lo_eq]
  dsimp [interval]
  ring

lemma hi_interval (hx : -1 ≤ x) (hy : y ≤ 1) (lt : x < y) :
    (interval hx hy lt).hi = y := by
  rw [Homothety.hi_eq]
  dsimp [interval]
  ring

end LittleDisk

end

end OAI.Geometry.LittleDisks
