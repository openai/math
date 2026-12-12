import OAI.Geometry.ExoticSphere.Width.SignalSeries

/-!
Derive cubic trace identities for based loops from the polarization relation.
-/

/-! We calculate the trace relations from polarization in any commutative algebra, with
concatenation as multiplication. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Width.PageSeries
open Sweep Skein.SweepTrace

variable {G : Type} [Group G]
variable {A B : Type} [Ring A] [_root_.Algebra ℂ A] [Ring B] [_root_.Algebra ℂ B]
variable {K : Type} [CommRing K] [_root_.Algebra ℂ K]

structure PolarizedTrace (T : G → A) : Prop where
  two : T 1 = 2
  cycle (g h) : T (g*h) = T (h*g)
  triple_identity (g h k) :
    T g * T h * T k - T g * T (h*k) - T h * T (k*g) -
    T k * T (g*h) + T (g*h*k) + T (g*k*h) = 0

namespace PolarizedTrace

lemma restrict (f : A →ₐ[ℂ] B) (hf : Function.Injective f)
    {S : G → A} {T : G → B} (eq : ∀ g, f (S g) = T g)
    (h : PolarizedTrace T) : PolarizedTrace S where
  two := hf (by rw [eq, h.two, map_ofNat])
  cycle _ _ := hf (by rw [eq, eq, h.cycle])
  triple_identity _ _ _ := hf (by simpa only [map_add, map_mul, map_sub, map_zero, eq] using h.triple_identity _ _ _)

def det (T : G → A) (g : G) := (2⁻¹ : ℂ) • (T g * T g - T (g*g))

private lemma two_inj {x y : K} (h : 2*x = 2*y) : x = y := by
  have h' : (2 : ℂ) • x = (2 : ℂ) • y := by
    simpa only [Algebra.smul_def, map_ofNat] using h
  exact smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0) h'

variable {T : G → K} (d : PolarizedTrace T)

lemma det_twice (g : G) :
    2 * det T g = T g * T g - T (g*g) := by
  rw [det, mul_smul_comm, two_mul]
  simp [← two_smul ℂ, smul_smul]

include d

omit [_root_.Algebra ℂ K] in
lemma cycle3 (g h k : G) : T (g*h*k) = T (k*g*h) := by
  rw [d.cycle, mul_assoc]

lemma recurrence (g h : G) :
    T (g*g*h) = T g * T (g*h) - det T g * T h := by
  have f := d.triple_identity g g h
  rw [d.cycle h g, d.cycle3 g h g] at f
  apply two_inj
  linear_combination f + T h * (det_twice (T := T) g)

lemma div_rule (g h : G) :
    det T g * T (g⁻¹*h) = T g * T h - T (g*h) := by
  have e := d.recurrence g (g⁻¹*h)
  rw [mul_assoc, mul_inv_cancel_left] at e
  linear_combination e

lemma det_mul_trace_inv (g : G) : det T g * T g⁻¹ = T g := by
  have e := d.div_rule g 1
  rw [mul_one, mul_one, d.two] at e
  linear_combination e

lemma cancel (g : G) : det T g * det T g⁻¹ = 1 := by
  have e := d.div_rule g g⁻¹
  rw [mul_inv_cancel, d.two] at e
  apply two_inj
  linear_combination det T g * (det_twice (T := T) g⁻¹) +
    T g⁻¹ * d.det_mul_trace_inv g - e

lemma det_unit (g : G) : IsUnit (det T g) := by
  exact isUnit_iff_exists_inv.mpr ⟨_, d.cancel g⟩

lemma trace_square_mul (g h : G) :
    T (g*h*(g*h)) = T (g*h) * T (g*h) - 2 * det T g * det T h := by
  have e := d.triple_identity g h (g*h)

  rw [← mul_assoc h, d.cycle3 h g h, d.cycle3 g h g,
      d.recurrence h, d.recurrence g h, d.cycle h g,
      show g*(g*h)*h = g*g*(h*h) by group, d.recurrence g,
      d.cycle g (h*h), d.recurrence h, d.cycle h g] at e
  linear_combination e + det T g * (det_twice (T := T) h)

lemma cubic (g h : G) :
    det T g * det T h * (2 + T (g*h*g⁻¹*h⁻¹)) =
      det T h * T g ^ 2 + det T g * T h ^ 2 +
      T (g*h) ^ 2 - T g * T h * T (g*h) := by
  rw [mul_assoc (g*h), d.cycle, mul_assoc g⁻¹]
  have e := d.div_rule g (h⁻¹*(g*h))
  have tx : T (h⁻¹ * (g*h)) = T g := by
    rw [d.cycle, mul_assoc, mul_inv_cancel, mul_one]
  rw [tx, d.cycle g, mul_assoc h⁻¹] at e
  have f := d.div_rule h (g*h*g)
  rw [d.cycle h, mul_assoc (g*h), d.trace_square_mul, d.cycle3, d.recurrence] at f
  linear_combination det T h * e - f

lemma symmetric (g h : G) :
    T (h*g*h⁻¹*g⁻¹) = T (g*h*g⁻¹*h⁻¹) := by
  apply add_left_cancel (a := 2)
  apply ((d.det_unit g).mul (d.det_unit h)).mul_left_cancel
  rw [d.cubic, mul_comm (det T g) (det T h), d.cubic, d.cycle h]
  ring

end PolarizedTrace

def loopMonomial (g : Bool → G) : LoopPattern → G :=
  let h (i : Bool) (s : Bool) := if s then g i else (g i)⁻¹
  let comm (i j : Bool) := g i * g j * (g i)⁻¹ * (g j)⁻¹
  fun
  | .once .a s => h false s
  | .once .b s => h true s
  | .once .d s => if s then comm false true else comm true false
  | .twice i s => h i s * h i s
  | .together => g false * g true

namespace PolarizedTrace

variable {T : G → Algebra.LaurentSeriesAtInfinity K} (d : PolarizedTrace T)

def inverseConstant (S : G → Algebra.LaurentSeriesAtInfinity K) (a : G) :=
  Algebra.LaurentSeriesAtInfinity.const (S a⁻¹ 0)

include d

lemma p_inverse (a : G) :
    (inverseConstant T a * inverseConstant T a * det T a) *
    (Algebra.LaurentSeriesAtInfinity.const (T a 0) * Algebra.LaurentSeriesAtInfinity.const (T a 0) *
        det T a⁻¹)
    = Algebra.LaurentSeriesAtInfinity.const ((inverseConstant T a * T a) 0 ^ 2) := by
  have e : (inverseConstant T a * T a) 0 = T a⁻¹ 0 * T a 0 := by
    change (Algebra.LaurentSeriesAtInfinity.single 0 (T a⁻¹ 0) * T a) 0 = _
    rw [Algebra.LaurentSeriesAtInfinity.single_mul, sub_zero]
  rw [e, map_pow, map_mul]
  unfold inverseConstant
  linear_combination (Algebra.LaurentSeriesAtInfinity.const (T a⁻¹ 0) * Algebra.LaurentSeriesAtInfinity.const (T a 0))^2 * d.cancel a

lemma a_sq (a : G) :
    (inverseConstant T a * T a) * (inverseConstant T a * T a) =
    (inverseConstant T a * inverseConstant T a * det T a) * (T a * T a⁻¹) := by
  linear_combination - (inverseConstant T a ^ 2 * T a) * d.det_mul_trace_inv a

lemma evaluates (g : Bool → G) :
    CubicIdentities (signalSeries (fun r => T (loopMonomial g r))) where
  p_inverse := d.p_inverse (g false)
  q_inverse := d.p_inverse (g true)
  a_sq := d.a_sq (g false)
  b_sq := d.a_sq (g true)
  d_sq := congrArg (_ * ·) (d.symmetric (g true) (g false))
  eqn := by
    let a := g false
    let b := g true
    let u := inverseConstant T a
    let v := inverseConstant T b
    change u * u * det T a * (v * v * det T b * (2 + T (a*b*a⁻¹*b⁻¹))) =
      v * v * det T b * (u * T a * (u * T a)) +
      u * u * det T a * (v * T b * (v * T b)) +
      u * v * T (a*b) * (u * v * T (a*b)) -
      u * T a * (v * T b * (u * v * T (a*b)))
    linear_combination (u*v)^2 * d.cubic a b

end PolarizedTrace

open scoped IsMulCommutative in
lemma PolarizedTrace.to_cubic {T : G → Algebra.LaurentSeriesAtInfinity A} (h : PolarizedTrace T)
    (comm : ∀ x y i j, Commute (T x i) (T y j))
    (g : Bool → G) :
    CubicIdentities (signalSeries (fun r => T (loopMonomial g r))) := by
  let U := Algebra.adjoin ℂ (Set.range (fun p : G × ℤ => T p.1 p.2))
  have : IsMulCommutative U := Algebra.isMulCommutative_adjoin ℂ (by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ _; exact comm ..)
  have inside (x : G) : T x ∈ (Algebra.LaurentSeriesAtInfinity.mapAlg U.val).range :=
    (Algebra.LaurentSeriesAtInfinity.mem_range_mapAlg ..).mpr (fun i =>
      ⟨⟨_, Algebra.subset_adjoin ⟨(x, i), rfl⟩⟩, rfl⟩)
  choose S eq using inside
  have hf : Function.Injective U.val := Subtype.val_injective
  have d : PolarizedTrace S :=
    h.restrict _ (Algebra.LaurentSeriesAtInfinity.mapAlg_injective _ hf) eq
  refine (CubicIdentities.iff U.val hf ?_).mp (d.evaluates g)
  exact map_signalSeries _ (fun r => eq (loopMonomial g r))

variable {X : Type} [TopologicalSpace X]

/-- Path classes with multiplication in path order. -/
def BasedLoopGroup (x : X) := PathClass x x

instance {x : X} : Group (BasedLoopGroup x) where
  one := Path.Homotopic.Quotient.refl x
  mul := Path.Homotopic.Quotient.trans
  inv := Path.Homotopic.Quotient.symm
  mul_assoc := Path.Homotopic.Quotient.trans_assoc
  one_mul := Path.Homotopic.Quotient.refl_trans
  mul_one := Path.Homotopic.Quotient.trans_refl
  inv_mul_cancel := Path.Homotopic.Quotient.symm_trans

lemma realizeWord_loopMonomial {x : X} (g : Bool → PathClass x x) (r : LoopPattern) :
    Skein.SweepTrace.evaluate g r.word = loopMonomial (G := BasedLoopGroup x) g r := by
  open Path.Homotopic.Quotient in
  cases r with
  | once l s =>
    cases l <;> cases s <;>
      simp [LoopPattern.word, loopWord, single, Skein.SweepTrace.evaluate, trans_refl, ← trans_assoc] <;> rfl
  | twice i s =>
    cases i <;> cases s <;>
      simp [LoopPattern.word, generatorLoop, loopWord, single, Skein.SweepTrace.evaluate, trans_refl] <;> rfl
  | together =>
    simp [LoopPattern.word, single, Skein.SweepTrace.evaluate, trans_refl]; rfl

open Skein.EnhancedSewing

lemma bareSweep_cubic {P : TangleCategories} (F : Skein.SweepTrace.Sweep P)
    {s U} (c : CircleFamily s U) (a : s.obj) {x : U.X} (g : Bool → PathClass x x) :
    CubicIdentities (signalSeries (fun r => F.trace c a (Skein.SweepTrace.evaluate g r.word))) := by
  have h : PolarizedTrace (G := BasedLoopGroup x) (F.trace c a) := {
    two := F.refl_eq_two c a x
    cycle := F.cyclic c a
    triple_identity := F.polarized_identity c a
  }
  rw [show (fun r : LoopPattern => F.trace c a (Skein.SweepTrace.evaluate g r.word)) =
           fun r => F.trace c a (loopMonomial (G := BasedLoopGroup x) g r)
      from funext fun r => by rw [realizeWord_loopMonomial]]
  exact h.to_cubic (F.comm c a) g

end Width.PageSeries

end

end OAI.Geometry.ExoticSphere
