import OAI.Geometry.Manifold.CircleReparametrization

/-!
Angular velocity computes derivatives of circle coordinates and their integer powers.
-/

/-! ## The angular unit tangent vector -/

namespace OAI.Geometry.Skein.FramedFamily

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Function Filter _root_.Topology
open scoped _root_.Manifold ContDiff
open FramedFamily FramedCurve

open Manifold.PlanarIsotopy

open Manifold.Surface (smoothCircle)

variable {k : ℕ} {A : OpenManifold k} {s : Set A.X} {x : A.X}

def angularVelocity (p : Circle) : ModelSpace smoothCircle :=
  speed smoothCircle (fun (z : Circle × ℝ) => z.1 * spin z.2) p

lemma smoothAt_spin (u) : SmoothAt R smoothCircle spin u := (spin_here u).smoothAt

lemma SmoothAt.wrap {u : A.X → ℝ} (h : SmoothAt A R u x) :
    SmoothAt A smoothCircle (spin ∘ u) x :=
  (smoothAt_spin _).comp h

lemma angularVelocity_spin (u) :
    angularVelocity (spin u) = derivAt R smoothCircle spin u (1 : ℝ) := by
  change derivAt R smoothCircle (fun t => spin u * spin t) 0 (1 : ℝ) = _
  erw [show (fun t => spin u * spin t) = spin ∘ (fun t => u + id t) from
    funext fun _ => (spin_add ..).symm]
  have k : SmoothAt R R (fun _ => u) (0 : ℝ) := smoothAt_const (B := R) u
  erw [(smoothAt_spin _).d_comp (k.add smoothAt_id), k.d_add smoothAt_id, d_id, d_const, zero_add,
    id_eq, add_zero]
  rfl

lemma d_spin (u v : ℝ) :
    derivAt R smoothCircle spin u v = v • angularVelocity (spin u) := by
  rw [angularVelocity_spin, ← map_smul]
  exact congrArg _ (mul_one v).symm

lemma angularVelocity_ne (p) : angularVelocity p ≠ 0 := by
  obtain ⟨u, rfl⟩ := spin_surj p
  rw [angularVelocity_spin]
  exact ((spin_here u).bij.1.ne (show (1 : ℝ) ≠ 0 by simp)).trans_eq (map_zero _)

/-- Express a velocity in turns at a point of the circle. -/
def angularCoord (p : Circle) : ModelSpace smoothCircle ≃L[ℝ] ℝ :=
  (LinearEquiv.ofBijective (ContinuousLinearMap.toSpanSingleton ℝ (angularVelocity p))
    (by obtain ⟨u,rfl⟩ := spin_surj p
        change Bijective (fun v : ℝ => v • angularVelocity (spin u))
        simp_rw [← d_spin]
        exact (spin_here u).bij)).toContinuousLinearEquiv.symm

lemma angularCoord_smul_angularVelocity (p v) : angularCoord p (v • angularVelocity p) = v :=
  (angularCoord p).apply_symm_apply v

lemma angularCoord_angularVelocity (p) : angularCoord p (angularVelocity p) = 1 := by
  simpa using angularCoord_smul_angularVelocity p 1

lemma angularCoord_d_spin (u v : ℝ) :
    angularCoord (spin u) (derivAt R smoothCircle spin u v) = v := by
  rw [d_spin, angularCoord_smul_angularVelocity]

/-- Angular derivative in turns. -/
def dθ (A : OpenManifold k) (f : A.X → Circle) (x : A.X) : ModelSpace A →L[ℝ] ℝ :=
  (angularCoord (f x)).toContinuousLinearMap.comp (derivAt A smoothCircle f x)

variable {f g : A.X → Circle}

lemma dθ_const (p) : dθ A (fun _ => p) x = 0 := by
  rw [dθ, d_const]
  ext
  simp

lemma dθ_congr (h : f =ᶠ[𝓝 x] g) : dθ A f x = dθ A g x := by
  rw [dθ, dθ, d_congr h, h.eq_of_nhds]

lemma SmoothAt.dθ_comp {l} {B : OpenManifold l} {e : A.X → B.X} {p : B.X → Circle}
    (hp : SmoothAt B smoothCircle p (e x)) (he : SmoothAt A B e x) :
    dθ A (p ∘ e) x = (dθ B p (e x)).comp (derivAt A B e x) := by
  rw [dθ, hp.d_comp he]; rfl

lemma dθ_spin (u) : dθ R spin u = ContinuousLinearMap.id ℝ ℝ :=
  ContinuousLinearMap.ext (angularCoord_d_spin u)

lemma SmoothAt.dθ_wrap {u : A.X → ℝ} (h : SmoothAt A R u x) :
    dθ A (spin ∘ u) x = derivAt A R u x := by
  ext v
  erw [(smoothAt_spin _).dθ_comp h, dθ_spin]
  rfl

lemma SmoothAt.unwrap (h : SmoothAt A smoothCircle f x) :
    ∃ u : A.X → ℝ, SmoothAt A R u x ∧ spin ∘ u =ᶠ[𝓝 x] f := by
  obtain ⟨t, e⟩ := spin_surj (f x)
  have k := (spin_here t)
  exact ⟨k.inv ∘ f, (e ▸ k.localDiffeoAt_inv.smoothAt).comp h,
    (e ▸ k.right).comp_tendsto h.continuous⟩

private lemma dθ_pair (hf : SmoothAt A smoothCircle f x) (hg : SmoothAt A smoothCircle g x) :
    (SmoothAt A smoothCircle (fun y => f y * g y) x ∧
      dθ A (fun y => f y * g y) x = dθ A f x + dθ A g x) ∧
    (SmoothAt A smoothCircle (fun y => f y / g y) x ∧
      dθ A (fun y => f y / g y) x = dθ A f x - dθ A g x) := by
  obtain ⟨u, hu, eu⟩ := hf.unwrap
  obtain ⟨v, hv, ev⟩ := hg.unwrap
  have ea : spin ∘ (fun y => (u y : ℝ) + v y) =ᶠ[𝓝 x] (fun y => f y * g y) := by
    filter_upwards [eu, ev] with y e g
    rw [← e, ← g]
    exact spin_add ..
  have es : spin ∘ (fun y => (u y : ℝ) - v y) =ᶠ[𝓝 x] (fun y => f y / g y) := by
    filter_upwards [eu, ev] with y e g
    rw [← e, ← g]
    exact spin_sub ..
  erw [← dθ_congr ea, ← dθ_congr es, ← dθ_congr eu, ← dθ_congr ev,
    hu.dθ_wrap, hv.dθ_wrap, (hu.add hv).dθ_wrap, (hu.sub hv).dθ_wrap]
  exact ⟨⟨(hu.add hv).wrap.congr ea, hu.d_add hv⟩,
    ⟨(hu.sub hv).wrap.congr es, hu.d_sub hv⟩⟩

lemma SmoothAt.mulCirc (hf : SmoothAt A smoothCircle f x) (hg : SmoothAt A smoothCircle g x) :
    SmoothAt A smoothCircle (fun y => f y * g y) x :=
  (dθ_pair hf hg).1.1

lemma SmoothAt.dθ_mul (hf : SmoothAt A smoothCircle f x) (hg : SmoothAt A smoothCircle g x) :
    dθ A (fun y => f y * g y) x = dθ A f x + dθ A g x :=
  (dθ_pair hf hg).1.2

lemma SmoothAt.divCirc (hf : SmoothAt A smoothCircle f x) (hg : SmoothAt A smoothCircle g x) :
    SmoothAt A smoothCircle (fun y => f y / g y) x :=
  (dθ_pair hf hg).2.1

lemma SmoothAt.dθ_div (hf : SmoothAt A smoothCircle f x) (hg : SmoothAt A smoothCircle g x) :
    dθ A (fun y => f y / g y) x = dθ A f x - dθ A g x :=
  (dθ_pair hf hg).2.2

lemma SmoothAt.invCirc (hf : SmoothAt A smoothCircle f x) :
    SmoothAt A smoothCircle (fun y => (f y)⁻¹) x := by
  simp_rw [← one_div]
  exact (smoothAt_const (B := smoothCircle) (1 : Circle)).divCirc hf

lemma SmoothAt.dθ_inv (hf : SmoothAt A smoothCircle f x) :
    dθ A (fun y => (f y)⁻¹) x = -dθ A f x := by
  simp_rw [← one_div]
  erw [(smoothAt_const (B := smoothCircle) (1 : Circle)).dθ_div hf, dθ_const, zero_sub]

lemma SmoothAt.powCirc (hf : SmoothAt A smoothCircle f x) (n : ℕ) :
    SmoothAt A smoothCircle (fun y => f y ^ n) x := by
  induction n with
  | zero => simp_rw [pow_zero]; exact smoothAt_const (B := smoothCircle) _
  | succ n ih => simp_rw [pow_succ]; exact ih.mulCirc hf

lemma SmoothAt.dθ_pow (hf : SmoothAt A smoothCircle f x) (n : ℕ) :
    dθ A (fun y => f y ^ n) x = (n : ℝ) • dθ A f x := by
  induction n with
  | zero => simp [dθ_const]
  | succ n ih =>
    simp_rw [pow_succ]
    erw [(hf.powCirc n).dθ_mul hf, ih, Nat.cast_succ, add_smul, one_smul]

/-- Invariant angular velocity is a smooth global vector field. -/
lemma velocityAlong_angularVelocity {s : Set Circle} {x} :
    VelocityAlong smoothCircle smoothCircle id angularVelocity s x := by
  have h :
      SmoothAt (smoothCircle.prod R) smoothCircle (fun z : Circle × ℝ => z.1 * spin z.2) (x, 0) :=
    smoothAt_fst.mulCirc smoothAt_snd.wrap
  exact h.velocityAlong.congr (Eventually.of_forall fun _ => by simp [spin_zero]) .rfl

lemma SmoothGermWithin.angularVelocity (h : SmoothGermWithin A smoothCircle f s x) (hx : x ∈ s) :
    VelocityAlong A smoothCircle f (angularVelocity ∘ f) s x :=
  velocityAlong_angularVelocity.pre h hx (t := s) (s := univ)
    (Eventually.of_forall fun _ => trivial)

end

end OAI.Geometry.Skein.FramedFamily
