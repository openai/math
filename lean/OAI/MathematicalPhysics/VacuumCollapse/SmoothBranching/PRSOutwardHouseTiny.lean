module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.OutwardHouseDesk
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Jets
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetInterpolation

/-!
# Negligibility on the cylinder

The errors of our engine are negligible, i.e., small to all orders in
carrier frequency. Here we collect arithmetic and the elementary principle
for promoting a value estimate to a jet estimate (by interpolation; see
`SmoothBranching.Ultra.JetInterpolation`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

public section

open Ultra Cyl
open scoped FastInstances FastInstances.Normed

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace PRS.Tiny

theorem cdn (j : Hy ℕ) : EvValid (cdGauge (n := n) (E := E) j) :=
  Ev.of_forall (cdGauge_valid j)

theorem cnorm_scale {a : ℝ} (ha : 0 < a) (j : ℕ) (f : V n → E) (x : V n) :
    cnorm j (fun y => f (a • y)) x = cnorm j f (a • x) := by
  simp only [cnorm, rad_smul, dir_smul ha, abs_of_pos ha, mul_smul]

theorem ball_scale {a r : ℝ} {j : ℕ} {f : V n → E} (ha : 0 < a) (h : CdBall j f r) :
    CdBall j (fun y => f (a • y)) r where
  isCd :=
    { at_zero := by simp only [smul_zero, h.isCd.at_zero]
      contDiffAt := fun {x} hx =>
        (h.isCd.contDiffAt (smul_ne_zero ha.ne' hx)).comp x
          (contDiffAt_id.const_smul a) }
  nonneg := h.nonneg
  bound hx := (cnorm_scale ha ..).le.trans (h.bound (smul_ne_zero ha.ne' hx))

end PRS.Tiny

namespace Ultra.GBound

open PRS.Tiny

variable {b : Budget} {A : Hy ℝ} {f : Hy (V n → E)}

section
open scoped FilterAll
variable {j k : Hy ℕ} {R : Hy ℝ → Hy ℝ → Prop}

theorem tiny_isCd (h : GBound R (cdGauge j) f A) : Ev (IsCd j f) :=
  h.mem.mono fun ⟨_, hf⟩ => hf.isCd

theorem tiny_lower (h : GBound R (cdGauge j) f A) (hk : Ev (k ≤ j)) :
    GBound R (cdGauge k) f A :=
  h.map (hk.mono fun hk _ hf => CdBall.lower hf hk)

theorem tiny_dilate (h : GBound R (cdGauge j) f A) {a : Hy ℝ} (ha : Ev (0 < a)) :
    GBound R (cdGauge j) (fun y => f (a • y)) A :=
  h.map (ha.mono fun ha _ => ball_scale ha)

variable [hR : GRel R b]
include hR

theorem tiny_eval (h : GBound R (cdGauge j) f A) (x : Hy (V n)) : R ‖f x‖ A :=
  gbound_ofNorm_iff.mp <| h.map (.of_forall fun _ hf => CdBall.eval hf x)

theorem tiny_cnorm (h : GBound R (cdGauge j) f A) {x : Hy (V n)} (hx : Ev (x ≠ 0)) :
    R (cnorm j f x) A := by
  obtain ⟨_, hf, hr⟩ := h
  exact GRel.pre (.of_le (.of_forall (cnorm_nonneg ..)) (filter_all _ => CdBall.bound ¡hf ¡hx)) hr

theorem tiny_of_cnorm (hd : Ev (IsCd j f)) (h : ∀ x : Hy (V n), Ev (x ≠ 0) → R (cnorm j f x) A) :
    GBound R (cdGauge j) f A := by
  obtain ⟨C, hC, hp, hf⟩ := GRel.uniform (· ≠ 0) (cnorm j f) (fun _ => A) h
  refine ⟨_, ?_, GRel.scale hC A⟩
  exact filter_all _ =>
    ⟨¡hd, mul_nonneg (¡hp).le (abs_nonneg _), fun hx => (le_abs_self _).trans ((¡hf) _ hx)⟩

end

/-! ## Interpolation through the cylinder -/

variable {j k : ℕ}

private theorem annulus (h : f ≲g[b, cdGauge j] A)
    {z : Hy (V n)} (hz : Ev (2⁻¹ ≤ rad z)) : JetAt b j A f z := by
  obtain ⟨_, hf, hr⟩ := h
  refine JetAt.of_bound ((Budget.Bound.const (2 ^ j)).mul_left hr) ?_
  filter_upwards [hf, hz] with i hf hz
  have hz' : z ≠ 0 := rad_pos_iff.mp ((by positivity : 0 < (2 : ℝ)⁻¹).trans_le hz)
  have hg := CdBall.isCd hf
  refine ⟨hg.contDiffAt hz', (jnorm_le_cnorm hg hz').trans ?_⟩
  have hi : (rad z)⁻¹ ≤ 2 := by
    simpa only [one_div, inv_inv] using one_div_le_one_div_of_le (by positivity) hz
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) (max_le (by norm_num) hi) j)
    (CdBall.bound hf hz') (cnorm_nonneg ..) (by positivity)

private theorem annulusCone {x : Hy (V n)} (hx : Ev (x ≠ 0)) :
    InterpCone b (fun z => Ev (z ∈ {y | 2⁻¹ ≤ rad y})) (dir x) 1 := by
  refine InterpCone.halo.mono fun z hz => ?_
  have ht := (Bound.const (Real.sqrt n)).mul_strict hz.strict (.of_forall one_ne_zero)
  filter_upwards [hx, ht.lt_mul (by norm_num : 0 < (2 : ℝ)⁻¹)] with i hx ht
  rw [one_mul, abs_one, mul_one] at ht
  have h := (rad_le _).trans ((le_abs_self _).trans ht.le)
  rw [rad_sub_comm] at h
  have ha := (rad_sub_rad_le ..).trans h
  rw [rad_dir hx, sub_le_comm] at ha
  exact le_trans (by norm_num) ha

/-- Cylinder interpolation: with a jet bound and a value improvement to
little-oh, one has the same improvement in every lower ordinary jet. -/
theorem tiny_interp (h : f ≲g[b, cdGauge j] A)
    (hv : ∀ x : Hy (V n), ‖f x‖ ≺₀[b] A) (hk : k < j) :
    f ≺₀g[b, cdGauge k] A := by
  refine tiny_of_cnorm (h.tiny_lower (.of_forall hk.le)).tiny_isCd fun x hx => ?_
  have hd := h.tiny_dilate (hx.mono fun hx => rad_pos_iff.mpr hx)
  exact (annulusCone hx).jnorm_little (.const j) (fun z _ => hv (rad x • z))
    (fun _ hz => annulus hd hz) (.of_forall hk)

end Ultra.GBound

namespace PRS
open Tiny

variable {K K' : Hy ℝ} {f g f' : Hy (V 4 → E)}

/-! ## Calculus of polynomial bounds and negligible errors -/

namespace CdPoly

theorem zero (K : Hy ℝ) : CdPoly (E := E) K 0 := fun j => (cdn j).zero

theorem add (h : CdPoly K f) (h' : CdPoly K g) : CdPoly K (f + g) :=
  fun j => (cdn j).add (h j) (h' j)

theorem neg (h : CdPoly K f) : CdPoly K (-f) := fun j => (cdn j).neg (h j)

theorem sub (h : CdPoly K f) (h' : CdPoly K g) : CdPoly K (f - g) :=
  fun j => (cdn j).sub (h j) (h' j)

theorem isCd (h : CdPoly K f) (j : ℕ) : Ev (IsCd j f) := (h j).tiny_isCd

theorem congr (h : CdPoly K f) (he : Ev (f = g)) : CdPoly K g := fun j => (h j).congr he

theorem eval (h : CdPoly K f) (x : Hy (V 4)) : ‖f x‖ ≲[Budget.poly 0 K] 1 :=
  (h 0).tiny_eval x

theorem of_poly_le (h : CdPoly K f) (hle : Budget.poly 0 K ≤ Budget.poly 0 K') : CdPoly K' f :=
  fun j => (h j).mono hle

/-- To verify negligibility on a polynomially bounded error it suffices to
evaluate (no derivative test). -/
theorem negl (hf : CdPoly K f) (h : ∀ x : Hy (V 4), ‖f x‖ ≺[Budget.poly 0 K] 1) : CdNegl K f :=
  fun j => (hf (j+1)).tiny_interp (fun x => .inr (h x)) j.lt_succ_self

end CdPoly

theorem Tiny.strict_one {b : Budget} {a : Hy ℝ} (h : a ≺₀[b] 1) : a ≺[b] 1 := by
  rcases h with h | h
  · exact fun hc => ev_not.mp (hc.nz (.of_forall one_ne_zero)) h
  · exact h

namespace CdNegl

theorem zero (K : Hy ℝ) : CdNegl (E := E) K 0 := fun j => (cdn j).zero

theorem add (h : CdNegl K f) (h' : CdNegl K g) : CdNegl K (f + g) :=
  fun j => (cdn j).add (h j) (h' j)

theorem neg (h : CdNegl K f) : CdNegl K (-f) := fun j => (cdn j).neg (h j)

theorem sub (h : CdNegl K f) (h' : CdNegl K g) : CdNegl K (f - g) :=
  fun j => (cdn j).sub (h j) (h' j)

theorem isCd (h : CdNegl K f) (j : ℕ) : Ev (IsCd j f) := (h j).tiny_isCd

theorem congr (h : CdNegl K f) (he : Ev (f = g)) : CdNegl K g := fun j => (h j).congr he

theorem eval (h : CdNegl K f) (x : Hy (V 4)) : ‖f x‖ ≺[Budget.poly 0 K] 1 :=
  strict_one ((h 0).tiny_eval x)

theorem of_poly_le (h : CdNegl K f) (hle : Budget.poly 0 K' ≤ Budget.poly 0 K) : CdNegl K' f :=
  fun j => (h j).little_mono hle

theorem poly (h : CdNegl K f) : CdPoly K f := fun j => (h j).bound

theorem refl (K : Hy ℝ) (f : Hy (V 4 → E)) : CdNegl K (f - f) := by
  simp only [sub_self]
  exact zero K

theorem symm (h : CdNegl K (f - g)) : CdNegl K (g - f) :=
  h.neg.congr (.of_forall (neg_sub ..))

theorem trans (h : CdNegl K (f - g)) (h' : CdNegl K (g - f')) : CdNegl K (f - f') :=
  (h.add h').congr (.of_forall (sub_add_sub_cancel ..))

end CdNegl

end PRS

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
