module
public import OAI.NumberTheory.BSD.C02.Fiscal.Cash
public import OAI.NumberTheory.BSD.C02.Rot.Site
public import OAI.NumberTheory.RankCircuits.Bose.Device

/-!
# Matrix observation semantics (syntax)

Finite tensors at temperature t (positive integer). Both archimedean and
nonarchimedean semantics will use these, at the same t.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C02.Mill

open RankCircuits hiding Config
open Transcendence.Tensor ExtendedRiemannHypothesis Bose
open scoped Classical

variable {K L α β : Type} [Field K] [Field L]

/-- Realization of a record. -/
@[simps!]
abbrev tokenDev (L : Type) [Field L] (p : Site) (f : α → β) : Device Site (α → L) :=
  Device.atom p (fun _ => 0) fun i a => if f a = i then 1 else 0

/-- Site with center, size and displacement. -/
def whereAt (c s : ℝ) (d : Base) : Site :=
  loc (s • d + Scene.xy c 0)

@[simp] lemma whereAt_zero (c) (d : Base) : whereAt c 0 d = scene.core c := by
  simp [whereAt]

@[simp] lemma zero_whereAt (s) (d : Base) : whereAt 0 s d = loc (s • d) := by
  change loc (_ + (0 : Base)) = _
  rw [add_zero]

lemma whereAt_shift (c s a : ℝ) (d : Base) :
    whereAt (c+a) s d = Scene.shift a (whereAt c s d) := by
  simp only [whereAt, ← shift_xy_zero, shift_loc, add_assoc]
  congr 2
  simp [Scene.xy, ← WithLp.toLp_add]

lemma whereAt_scale (c s r : ℝ) (d : Base) :
    whereAt (r*c) (r*s) d = r • whereAt c s d := by
  simp only [whereAt, ← loc_smul, smul_add, smul_smul]
  congr 2
  simp [Scene.xy, ← WithLp.toLp_smul]

lemma rho_whereAt (c s : ℝ) (hs : 0 ≤ s) (u v : Base) :
    rho (whereAt c s u) (whereAt c s v) = s * dist u v := by
  rw [whereAt, whereAt, rho_loc, dist_add_right, dist_smul₀, Real.norm_of_nonneg hs]

lemma whereAt_mix (c s c' s' t : ℝ) (d : Base) :
    Scene.Mix t (whereAt c s d) (whereAt c' s' d)
      (whereAt ((1-t)*c+t*c') ((1-t)*s+t*s') d) := by
  unfold whereAt loc
  have h : (Scene.xy ((1-t)*c+t*c') 0 : Base)
      = (1-t) • Scene.xy c 0 + t • Scene.xy c' 0 := by
    simp [Scene.xy, ← WithLp.toLp_add, ← WithLp.toLp_smul]
  rw [add_smul, mul_smul, mul_smul, h, add_add_add_comm, ← smul_add, ← smul_add]
  exact .apt _ _ _

namespace Invoice

variable (z : Invoice (.cash K) α)

def col : Site := whereAt z.center z.size (Cash.u z.val)
def row : Site := whereAt z.center z.size (Cash.v z.val)

lemma rho_eq (hz : 0 ≤ z.size) :
    rho z.col z.row = z.size * Cash.A z.val :=
  rho_whereAt _ _ hz ..

end Invoice

/-- A device with a column and a row leg, in that order. -/
@[simps!]
abbrev sheet {α I J S : Type} (p q : S) (a : I → ℝ) (b : J → ℝ) (f : I → J → α) :
    Device S α where
  X := I × J
  loc := (Layout.atom p I).prod (Layout.atom q J)
  w := fun x => a x.1 + b x.2
  isScore := (Layout.isScore_atom p a).prod (Layout.isScore_atom q b)
  val := fun x => f x.1 x.2

namespace Invoice

@[simps!]
abbrev device (t : ℕ+) (σ : K →+* L) (z : Invoice (.cash K) α) :
    Device Site (α → L) :=
  let w : Cash K := z.val
  (sheet z.col z.row (fun i => z.size * (w.g t).score i)
    (fun j => z.size * (w.h t).score j) (fun i j a => σ (w.coeff t (z.read a) i j))).bonus
    (-(z.size * w.rent t))

end Invoice

namespace Cash

/-- At this temperature both score bounds hold. -/
def Regular (w : Cash K) (t : ℕ+) : Prop :=
  (∀ i, |(w.g t).score i| ≤ w.a) ∧ (∀ i, |(w.h t).score i| ≤ w.b)

lemma eventually_regular (w : Cash K) : ∀ᶠ t in divF, w.Regular t :=
  w.g_bound.and w.h_bound

/-- Net cost per size of the matrix wire, when raw row scores are set to zero. -/
def wire (w : Cash K) (t : ℕ+) : ℝ :=
  w.A * Real.log (∑ i, Real.exp ((w.g t).score i / w.A)) - w.rent t

lemma coeff_integral (w : Cash K) (t : ℕ+) (x : w.X) (i : (w.g t).col) (j : (w.h t).col) :
    IsIntegral ℤ (w.coeff t x i j) := by
  apply IsIntegral.sum
  intro k _
  exact IsIntegral.mul ((w.g t).mat k i).property (isIntegral_intCast _)

end Cash

end OAI.NumberTheory.BSD.C02.Mill
