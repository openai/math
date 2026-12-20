module
public import OAI.NumberTheory.BSD.RADCOM.EC.Local.Fields
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Sector
import OAI.NumberTheory.RankCircuits.EC.Extend
import OAI.NumberTheory.RankCircuits.EC.Metric
import OAI.NumberTheory.ShaFiniteness.Green.Local
import OAI.NumberTheory.BSD.RADCOM.EC.Local.Algebraic

/-!
# Local Green values and contact

Transfer between KB absolute values and worlds for the fixed complex
embedding of KB. Standard comparisons.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.RankCircuits.EC

variable {r : RP} {p : Nat.Primes}

public section

/-- An archimedean embedding extends to a world. -/
theorem Emb.exists_arch (σ : Emb KB none) :
    ∃ g : ℂ ≃+* ℂ, ∀ x, g (algebraMap KB ℂ x) = σ x :=
  extend_pair _ σ

/-- A nonarchimedean embedding extends to a world. -/
theorem Emb.exists_finite (σ : Emb KB (some p)) :
    ∃ g : ℂ ≃+* OAI.NumberTheory.RankCircuits.Cp p, ∀ x, g (algebraMap KB ℂ x) = σ x :=
  extend_pair_Cp _ σ

theorem AV.exists_arch (v : Abs none) :
    ∃ g : ℂ ≃+* ℂ, ∀ x, (World.inf g).v (algebraMap KB ℂ x) = v.abs x := by
  obtain ⟨σ,rfl⟩ := Emb.av_surjective v
  obtain ⟨g,hg⟩ := Emb.exists_arch σ
  exact ⟨g, fun x => congrArg (fun z : ℂ => ‖z‖) (hg x)⟩

theorem AV.exists_finite (v : Abs (some p)) :
    ∃ g : ℂ ≃+* OAI.NumberTheory.RankCircuits.Cp p, ∀ x, (World.fin g).v (algebraMap KB ℂ x) = v.abs x := by
  obtain ⟨σ,rfl⟩ := Emb.av_surjective v
  obtain ⟨g,hg⟩ := Emb.exists_finite σ
  exact ⟨g, fun x => congrArg (fun z : OAI.NumberTheory.RankCircuits.Cp p => ‖z‖) (hg x)⟩

theorem AV.exists_world (v : Abs r) :
    ∃ w : World, ∀ x, w.v (algebraMap KB ℂ x) = v.abs x := by
  cases r with
  | none =>
    obtain ⟨g,hg⟩ := v.exists_arch
    exact ⟨_, hg⟩
  | some p =>
    obtain ⟨g,hg⟩ := v.exists_finite
    exact ⟨_, hg⟩

def AV.world (v : Abs r) := v.exists_world.choose

@[simp] theorem AV.v_world (v : Abs r) (x) :
    v.world.v (algebraMap KB ℂ x) = v.abs x := v.exists_world.choose_spec x

namespace Curve

variable (E : Curve) (v : Abs r) (P : E.Point KB)

/-- The torus point at an embedding. -/
@[expose] def arch (σ : Emb KB none) : E.Point KB →+ Pt :=
  E.uniform.toAddMonoidHom.comp (E.map σ)

/-- Unpatched multiplicative Green function. -/
@[expose] def deltaV : ℝ :=
  E.geo.delta v.world (E.uniform (E.uc P))

/-- Green function patched to one at zero. -/
@[expose] def greenV : ℝ :=
  E.green v.world (E.uc P)

/-- Contact depth used for nonzero points, set to zero at O.
At a good finite place this is exactly minus the log of `greenV`. -/
@[expose] def contact : ℝ :=
  Real.log (max 1 (v.abs P.x)) / 2

theorem arch_injective (σ : Emb KB none) : Function.Injective (E.arch σ) :=
  E.uniform.injective.comp (E.map_injective σ)

@[simp] theorem arch_eq_zero (σ : Emb KB none) (P) :
    E.arch σ P = 0 ↔ P = 0 :=
  (by simpa using (E.arch_injective σ).eq_iff (a := P) (b := 0))

@[simp] theorem deltaV_zero : E.deltaV v 0 = 0 := by simp [deltaV]

@[simp] theorem greenV_zero : E.greenV v 0 = 1 := by simp [greenV]

@[simp] theorem contact_zero : E.contact v 0 = 0 := by simp [contact]

theorem greenV_of_ne {P} (h : P ≠ 0) : E.greenV v P = E.deltaV v P :=
  E.green_of_ne _ (by simpa)

theorem deltaV_nonneg : 0 ≤ E.deltaV v P := E.geo.delta_nonneg ..

theorem deltaV_pos {P} (h : P ≠ 0) : 0 < E.deltaV v P :=
  E.geo.delta_pos _ (by simpa)

theorem greenV_pos : 0 < E.greenV v P := E.green_pos ..

theorem contact_nonneg : 0 ≤ E.contact v P :=
  div_nonneg (Real.log_nonneg (le_max_left ..)) (by norm_num)

@[simp] theorem deltaV_neg : E.deltaV v (-P) = E.deltaV v P := by simp [deltaV]

@[simp] theorem greenV_neg : E.greenV v (-P) = E.greenV v P := by
  rcases eq_or_ne P 0 with rfl|hp
  · simp
  rw [greenV_of_ne _ _ (neg_ne_zero.mpr hp), deltaV_neg, greenV_of_ne _ _ hp]

@[simp] theorem contact_neg : E.contact v (-P) = E.contact v P := by simp [contact]

end Curve

/-- Image field in the complex numbers. -/
@[expose] def NF.ambField (F : NF) : OAI.NumberTheory.ShaFiniteness.Amb :=
  F.field.map (algebraMap KB ℂ).toRatAlgHom

theorem NF.mem_ambField (F : NF) {z} :
    z ∈ F.ambField ↔ ∃ x ∈ F, algebraMap KB ℂ x = z :=
  IntermediateField.mem_map F.field

namespace Curve

variable (E : Curve) {F : NF} {P : E.Point KB}

theorem uniform_defined (hP : P ∈ E.rational F) :
    E.uniform (E.uc P) ∈ OAI.NumberTheory.ShaFiniteness.Defined E.geo F.ambField := by
  rw [OAI.NumberTheory.ShaFiniteness.mem_defined, x_uniform, y_uniform, x_uc, y_uc, F.mem_ambField, F.mem_ambField]
  obtain ⟨hx,hy⟩ := E.mem_rational.mp hP
  exact ⟨⟨_, hx, rfl⟩, ⟨_, hy, rfl⟩⟩

theorem greenV_eq_over (hP : P ∈ E.rational F) (v : Abs r) (w : World)
    (hw : ∀ x ∈ F, w.v (algebraMap KB ℂ x) = v.abs x) :
    E.greenV v P = E.green w (E.uc P) :=
  OAI.NumberTheory.ShaFiniteness.green_congr (fun z hz => by
    obtain ⟨x,hx,rfl⟩ := F.mem_ambField.mp hz
    rw [hw x hx, v.v_world]) (E.uniform_defined hP)

theorem greenV_eq (v : Abs r) (w : World) (hw : ∀ x, w.v (algebraMap KB ℂ x) = v.abs x) (P) :
    E.greenV v P = E.green w (E.uc P) :=
  E.greenV_eq_over (E.rational_pointField P) v w (fun x _ => hw x)

theorem deltaV_eq (v : Abs r) (w : World) (hw : ∀ x, w.v (algebraMap KB ℂ x) = v.abs x) (P) :
    E.deltaV v P = E.geo.delta w (E.uniform (E.uc P)) := by
  rcases eq_or_ne P 0 with rfl|hp
  · simp
  rw [← E.greenV_of_ne _ hp, E.greenV_eq v w hw, green_of_ne _ _ (by simpa)]

theorem greenV_congr (hP : P ∈ E.rational F) {v v' : Abs r} (h : v.restr F = v'.restr F) :
    E.greenV v P = E.greenV v' P :=
  E.greenV_eq_over hP v v'.world fun x hx => by
    rw [v'.v_world]
    exact AV.restr_eq_iff.mp h.symm x hx

theorem contact_congr (hP : P ∈ E.rational F) {v v' : Abs r} (h : v.restr F = v'.restr F) :
    E.contact v P = E.contact v' P := by
  unfold contact
  rw [AV.restr_eq_iff.mp h _ (E.mem_rational.mp hP).1]

theorem arch_eq (σ : Emb KB none) (g : ℂ ≃+* ℂ)
    (h : ∀ x, g (algebraMap KB ℂ x) = σ x) (P) :
    E.arch σ P = E.geo.auto g (E.uniform (E.uc P)) := by
  rw [← uniform_map, uc, map_map, show g.toRingHom.comp (algebraMap KB ℂ) = σ from
    RingHom.ext h]
  rfl

theorem arch_bound (σ : Emb KB none) (P : E.Point KB) :
    E.deltaV σ.av P ≤ E.geo.Cgeo * ‖E.arch σ P‖ ∧
      ‖E.arch σ P‖ ≤ E.geo.Cgeo * E.deltaV σ.av P := by
  obtain ⟨g,hg⟩ := Emb.exists_arch σ
  have hv : ∀ x, (World.inf g).v (algebraMap KB ℂ x) = σ.av.abs x :=
    fun x => congrArg (fun z : ℂ => ‖z‖) (hg x)
  rw [E.deltaV_eq σ.av (.inf g) hv, E.arch_eq σ g hg]
  exact ⟨E.geo.arch_upper .., E.geo.arch_lower ..⟩

theorem Cgeo_ge : (1:ℝ) ≤ E.geo.Cgeo := E.geo.Cgeo_ge

theorem greenV_x (v : Abs r) (P : E.Point KB) :
    E.greenV v P ^ 2 * max 1 (v.abs P.x) ∈ Set.Icc ((1:ℝ) / E.geo.Cgeo) (E.geo.Cgeo : ℝ) := by
  rcases eq_or_ne P 0 with rfl|hp
  · simpa only [greenV_zero, Point.x_zero, map_zero, max_eq_left zero_le_one, one_pow,
      mul_one] using (show (1:ℝ) ∈ Set.Icc ((1:ℝ) / E.geo.Cgeo) E.geo.Cgeo from
        ⟨div_le_one_of_le₀ E.Cgeo_ge (by positivity), E.Cgeo_ge⟩)
  rw [E.greenV_of_ne _ hp]
  simpa only [deltaV, x_uniform, x_uc, AV.v_world] using
    E.geo.x_metric v.world (E.uniform (E.uc P)) (by simpa)

theorem greenV_x_exact (v : Abs (some p)) (P : E.Point KB)
    (h : E.Good p ∨ 1 < v.abs P.x) :
    E.greenV v P ^ 2 * max 1 (v.abs P.x) = 1 := by
  rcases eq_or_ne P 0 with rfl|hp
  · simp
  obtain ⟨g,hg⟩ := v.exists_finite
  have hx : ‖g (E.geo.T.x (E.uniform (E.uc P)))‖ = v.abs P.x := by
    rw [x_uniform, x_uc]
    exact hg P.x
  rw [E.greenV_of_ne _ hp, E.deltaV_eq _ _ hg, ← hx]
  exact E.geo.x_exact _ _ (by simpa) (h.imp_right fun h => hx.symm ▸ h)

theorem contact_good (hp : E.Good p) (v : Abs (some p)) (P : E.Point KB) :
    E.contact v P = - Real.log (E.greenV v P) := by
  have h := congrArg Real.log (E.greenV_x_exact v P (.inl hp))
  rw [Real.log_mul (pow_ne_zero _ (E.greenV_pos v P).ne')
    (ne_of_gt (lt_of_lt_of_le one_pos (le_max_left ..))), Real.log_one, Real.log_pow] at h
  push_cast at h
  unfold contact
  linarith

theorem deltaV_chord (v : Abs r) {P Q : E.Point KB} (hp : P ≠ 0) (hq : Q ≠ 0) :
    E.deltaV v P ^ 2 * E.deltaV v Q ^ 2 * v.abs (P.x - Q.x) =
      E.deltaV v (P + Q) * E.deltaV v (P - Q) := by
  have h := E.geo.chordal v.world (P := E.uniform (E.uc P)) (Q := E.uniform (E.uc Q))
    (by simpa) (by simpa)
  rw [x_uniform, x_uniform, x_uc, x_uc, ← map_sub (algebraMap KB ℂ), v.v_world] at h
  simpa only [deltaV, map_add, map_sub] using h

end Curve
end
end OAI.NumberTheory.BSD.RADCOM
