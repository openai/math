module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.RotatingShear.Decode.Rigidity
import OAI.MathematicalPhysics.NavierStokes.StableCascade.RotatingShear.AngularGaugeRecoveryAtLabel
import OAI.MathematicalPhysics.NavierStokes.StableCascade.MaterialKernel.VariationWithRelabeling
import OAI.MathematicalPhysics.NavierStokes.StableCascade.RotatingShear.BasicAlgebra
import OAI.Analysis.AsymptoticField.Param
import OAI.Analysis.AsymptoticField.Derivative
import OAI.Analysis.AsymptoticField.Regular
import OAI.Analysis.AsymptoticField.Tropical.NormRules


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.RotatingShear.Decode

open Analysis.AsymptoticField MaterialKernel Set
open Real (exp)
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]
variable {a : Aperture} {m : Motion} {C : Capture}
  {v : AsymptoticVector3 → AsymptoticVector3} {fee : AsymptoticVector3 → 𝓡}

/-! ### Generator algebra -/

section

variable (g : Generator)

-- Each matrix entry is a signed coordinate functional.
theorem entry_formula (i j) :
    ∃ k, (∀ g : Generator, g.mat i j = g k) ∨ (∀ g : Generator, g.mat i j = -g k) := by
  fin_cases i <;> fin_cases j
  · exact ⟨0, .inl fun _ ↦ rfl⟩
  · exact ⟨3, .inr fun _ ↦ rfl⟩
  · exact ⟨2, .inl fun _ ↦ rfl⟩
  · exact ⟨3, .inl fun _ ↦ rfl⟩
  · exact ⟨0, .inl fun _ ↦ rfl⟩
  · exact ⟨1, .inr fun _ ↦ rfl⟩
  · exact ⟨2, .inr fun _ ↦ rfl⟩
  · exact ⟨1, .inl fun _ ↦ rfl⟩
  · exact ⟨0, .inl fun _ ↦ rfl⟩

public theorem norm_mat : ‖g.mat‖ ≤ ‖g‖ := by
  apply (Matrix.norm_le_iff (norm_nonneg _)).mpr
  intro i j
  obtain ⟨k, h | h⟩ := entry_formula i j
  · rw [h]
    exact norm_le_pi_norm g k
  · rw [h, norm_neg]
    exact norm_le_pi_norm g k

public theorem regular_age : Regular g.age :=
  ((RegularOn.const _).mul .id).add (.const _)

def matL : Generator →ₗ[𝓡] AsymptoticMatrix3 where
  toFun := Generator.mat
  map_add' u w := by
    ext i j
    obtain ⟨k, h | h⟩ := entry_formula i j
    · rw [Matrix.add_apply, h, h, h, Pi.add_apply]
    · rw [Matrix.add_apply, h, h, h, Pi.add_apply, neg_add]
  map_smul' r u := by
    rw [RingHom.id_apply]
    ext i j
    obtain ⟨k, h | h⟩ := entry_formula i j
    · rw [Matrix.smul_apply, h, h, Pi.smul_apply]
    · rw [Matrix.smul_apply, h, h, Pi.smul_apply, smul_neg]

def ageL (t : 𝓡) : Generator →ₗ[𝓡] 𝓡 where
  toFun g := g.age t
  map_add' u w := by simp only [Generator.age, Pi.add_apply, add_mul]; abel
  map_smul' r u := by
    simp only [RingHom.id_apply, Generator.age, Pi.smul_apply, smul_eq_mul, mul_add, mul_assoc]

def jacL (m : Motion) (x : AsymptoticVector3) (t : 𝓡) : Generator →ₗ[𝓡] AsymptoticMatrix3 where
  toFun g := matL g * m.A t x + ageL t g • A' m t x
  map_add' u w := by rw [map_add, map_add, Matrix.add_mul, add_smul]; abel
  map_smul' r u := by
    rw [RingHom.id_apply, map_smul, map_smul, Matrix.smul_mul, smul_add, smul_assoc]

end

variable {g : Generator} {x : AsymptoticVector3} {W : Window} {ψ : 𝓡 → 𝓡}

public theorem band_age (g : Generator) : Band W g.age ‖g‖ :=
  (((Band.const (g 4)).mul Slow.id.band).add (.const (g 5))).mono
    (by rw [mul_one]; exact max_le (norm_le_pi_norm ..) (norm_le_pi_norm ..))

/-! ### Regularity -/

open Function (uncurry)

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]

public theorem time_slice {f : 𝓡 → AsymptoticVector3 → X}
    (hf : Regular (uncurry f)) (x : AsymptoticVector3) :
    Regular (fun t ↦ f t x) :=
  hf.after (.prod .id (.const x))

end

/-- Position residual for a candidate frame. -/
@[expose] public def offset (m : Motion) (C : Capture) (v : AsymptoticVector3 → AsymptoticVector3)
    (g : Generator) (t : 𝓡) (x : AsymptoticVector3) : AsymptoticVector3 :=
  inputColumn m C.r v t x - column m g t x

variable (hc : Controls a m) (H : ScanOK a m C) (hs : NullSignal a m v fee)

section

include hc

theorem regular_vel : Regular (uncurry (dt m.F)) :=
  hc.regular_F.sliceCds_left_open isOpen_univ [1]

theorem regular_column (g : Generator) : Regular (uncurry (column m g)) :=
  ((RegularOn.const _).mulVec hc.regular_F).add
    (((regular_age g).after RegularOn.id.fst).smul (regular_vel hc))

public theorem regular_Z_time (x : AsymptoticVector3) : Regular (fun t ↦ m.Z v t x) :=
  (time_slice hc.regular_Y x).add ((time_slice hc.A_regular x).mulVec (.const _))

include H

public theorem regular_offset_time (g : Generator) (x : AsymptoticVector3) :
    Regular (fun t ↦ offset m C v g t x) :=
  ((regular_Z_time hc x).sub ((H.window false).regular_r.smul (time_slice (regular_vel hc) x))).sub
    (time_slice (regular_column hc g) x)

include hs

omit H in
theorem reg_Z : RegularOn (uncurry (m.Z v)) (univ ×ˢ a.core) :=
  hc.regular_Y.onSet.add (hc.A_regular.onSet.mulVec
    (hs.reg_v.comp RegularOn.id.snd fun _ hp ↦ hp.2))

theorem reg_input : RegularOn (uncurry (inputColumn m C.r v)) (univ ×ˢ a.core) :=
  (reg_Z hc hs).sub (((H.window false).regular_r.after RegularOn.id.fst).smul (regular_vel hc).onSet)

theorem reg_offset (g : Generator) :
    RegularOn (uncurry (offset m C v g)) (univ ×ˢ a.core) :=
  (reg_input hc H hs).sub (regular_column hc g).onSet

end

/-! ### Time measurements, differentiated in label -/

def collect (W : Window) (ψ : 𝓡 → 𝓡) (f : Flow) (x : AsymptoticVector3) :=
  W.pair ψ (fun t ↦ f t x)

section
variable {f : Flow}

theorem core_slice (hf : RegularOn (uncurry f) (univ ×ˢ a.core)) (t : 𝓡)
    (hx : x ∈ a.core) : RegularAt (f t) x :=
  (hf.comp (.prod (.const t) .id) (fun _ hx ↦ ⟨trivial, hx⟩)).regAt
    (a.isOpen_core.mem_nhds hx)

theorem integrand_reg (hf : RegularOn (uncurry f) (univ ×ˢ a.core)) (ht : Test W ψ) :
    RegularOn (fun p ↦ ψ p.2 • f p.2 p.1) (a.core ×ˢ W.span) :=
  (ht.reg.after RegularOn.id.snd).smul
    (hf.comp (.prod RegularOn.id.snd RegularOn.id.fst) fun _ hp ↦ ⟨trivial, hp.1⟩)

variable (hf : RegularOn (uncurry f) (univ ×ˢ a.core)) (ht : Test W ψ)
include hf ht

theorem collect_reg : RegularOn (collect W ψ f) a.core :=
  RegularOn.intervalIntegral_const_open (integrand_reg hf ht) a.isOpen_core

theorem dirDerivWithin_collect (hx : x ∈ a.core) (u : AsymptoticVector3) :
    dirDerivWithin univ u (collect W ψ f) x =
      W.pair ψ (fun t ↦ dirDerivWithin univ u (f t) x) := by
  refine (RegularOn.cds_intervalIntegral_const_open (f := fun y t ↦ ψ t • f t y)
    (integrand_reg hf ht) a.isOpen_core hx [u]).trans ?_
  unfold Window.pair
  congr 1
  funext t
  exact (core_slice hf t hx).cdr.dirDerivWithin_const_smul _ _

theorem collect_jet (hx : x ∈ a.core)
    (hj : ∀ t ∈ W.span, JetBound (microDirs a) (f t) x (exp (10 * a.d))) :
    JetBound (microDirs a) (collect W ψ f) x (exp (10 * a.d)) := by
  rw [← one_mul (exp _), ← W.length]
  exact JetBound.ci (f := fun y t ↦ ψ t • f t y) (integrand_reg hf ht) a.isOpen_core hx
    (fun t h ↦ ((JetBound.const _).smul (hj t h)).mono (by trop [ht.norm t]))

end

/-! ### Gradient response -/

def jac (m : Motion) (C : Capture) (v : AsymptoticVector3 → AsymptoticVector3) (g : Generator)
    (x : AsymptoticVector3) (t : 𝓡) : AsymptoticMatrix3 :=
  jacobianWithin univ (m.Z v t) x - g.mat * m.A t x - (C.r t + g.age t) • A' m t x

section

include hc

lemma diff_vel (hx : x ∈ a.core) (t) (u : AsymptoticVector3) :
    HasRegularDerivAlongAt x u (dt m.F t) (A' m t x *ᵥ u) := by
  have jac : A' m t x = jacobianWithin univ (dt m.F t) x :=
    (hc.regular_F.atPoint.cdat_jacobianWithin (p := t) (x := x) 1).eqn
  rw [jac, jacobianWithin_mulVec]
  exact (core_slice (regular_vel hc).onSet t hx).cdat u

lemma diff_column (hx : x ∈ a.core) (g : Generator) (t) (u : AsymptoticVector3) :
    HasRegularDerivAlongAt x u (column m g t) (columnJac m g x t *ᵥ u) := by
  have hf := (core_slice hc.regular_F.onSet t hx).cdat u
  refine (((HasRegularDerivAlongAt.const g.mat).mulVec hf).add
    ((diff_vel hc hx t u).const_smul (g.age t))).of_eq ?_
  rw [Matrix.zero_mulVec, zero_add, columnJac, Matrix.add_mulVec,
    Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, Motion.A, jacobianWithin_mulVec]

include hs

theorem dirDerivWithin_offset (hx : x ∈ a.core) (t : 𝓡) (u : AsymptoticVector3) :
    dirDerivWithin univ u (offset m C v g t) x = jac m C v g x t *ᵥ u := by
  have hz := (core_slice (reg_Z hc hs) t hx).cdat u
  apply HasRegularDerivAlongAt.eqn
  refine ((hz.sub ((diff_vel hc hx t u).const_smul (C.r t))).sub
    (diff_column hc hx g t u)).of_eq ?_
  rw [jac, columnJac, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.add_mulVec,
    Matrix.smul_mulVec, Matrix.smul_mulVec, jacobianWithin_mulVec, add_smul]
  abel

include H

theorem gradient_test {r : ℝ} (hx : x ∈ a.core)
    (hw : Weak W (jac m C v g x) r) (hp : Test W ψ) {u : AsymptoticVector3} (hu : ‖u‖ ≤ 1) :
    ‖dirDerivWithin univ u (collect W ψ (offset m C v g)) x‖ ≤ r := by
  rw [dirDerivWithin_collect (reg_offset hc H hs g) hp hx]
  simp only [dirDerivWithin_offset hc hs hx]
  exact ((hw.mulVec (.const u)).test hp).trans (mul_le_of_le_one_right hw.nonneg hu)

end

/-! ### The action on moments -/

open Rigidity

def potential (C : Capture) (f : Flow) : Potential :=
  fun i x ↦ collect (C.window false) (C.pilot.test i.1) f x i.2

include H

lemma smooth {f : Flow} (hf : RegularOn (uncurry f) (univ ×ˢ a.core))
    (hj : ∀ x ∈ a.core, ∀ t ∈ (C.window false).span,
      JetBound (microDirs a) (f t) x (exp (10 * a.d))) :
    Smooth a (potential C f) := by
  rintro ⟨s, i⟩
  have t := H.pilot.test false s
  exact ⟨(collect_reg hf t).apply i, fun x hx ↦ (collect_jet hf t hx (hj x hx)).apply i⟩

lemma grad_eq {f : Flow} (hf : RegularOn (uncurry f) (univ ×ˢ a.core))
    (hx : x ∈ a.core) (s : Spot) (i k) :
    grad (potential C f) x ((s, i), k) =
      dirDerivWithin univ (asymptoticUnitVec k) (collect (C.window false) (C.pilot.test s) f) x i :=
  ((collect_reg hf (H.pilot.test false s)).regAt
    (a.isOpen_core.mem_nhds hx)).cdr.dirDerivWithin_apply i _

omit H in
public theorem column_band {r : 𝓡 → 𝓡} (w : WindowHyp a m W r) (hx : x ∈ a.core)
    (g : Generator) : Band W (columnJac m g x) (‖g‖ * exp a.d) :=
  (((Band.const g.mat).matMul (w.band_A x hx)).add
    ((band_age g).smul (w.band_A' x hx))).mono (by trop [norm_mat g])

section

variable (hx : x ∈ a.core)
include hx

def imageL : Generator →ₗ[𝓡] Forms where
  toFun := C.pilot.image m (C.window false) x
  map_add' g h := by
    funext ⟨⟨s, i⟩, k⟩
    have ni v := (column_band (H.window false) hx v).ni.entry i k
    have e t : columnJac m (g + h) x t = _ := map_add (jacL m x t) g h
    simp only [Pilot.image, Pi.add_apply, e, Matrix.add_apply]
    exact Window.pair_add (H.pilot.test false s).ni (ni g) (ni h)
  map_smul' r g := by
    funext ⟨⟨s, i⟩, k⟩
    have e t : columnJac m (r • g) x t = _ := map_smul (jacL m x t) r g
    simp only [Pilot.image, Pi.smul_apply, e, Matrix.smul_apply, RingHom.id_apply]
    exact Window.pair_smul (H.pilot.test false s).ni
      ((column_band (H.window false) hx g).ni.entry i k) _

include hc

/-- The measured gradient of a column is the moment of its Jacobian. -/
lemma column_measured (g : Generator) :
    grad (potential C (column m g)) x = C.pilot.image m (C.window false) x g := by
  funext ⟨⟨s, i⟩, k⟩
  have hr := (regular_column hc g).onSet (S := univ ×ˢ a.core)
  have p := H.pilot.test false s
  rw [grad_eq H hr hx, dirDerivWithin_collect hr p hx]
  simp only [(diff_column hc hx g _ _).eqn, asymptoticUnitVec, Matrix.mulVec_single_one]
  exact Window.pair_apply p.ni ((column_band (H.window false) hx g).ni.col k) i

/-- The reading matrix in `Rigidity` acts via `Pilot.image`. -/
lemma action (g : Generator) :
    table (fun j ↦ potential C (column m (asymptoticUnitVec j))) x *ᵥ g =
      C.pilot.image m (C.window false) x g := by
  have e : C.pilot.image m (C.window false) x g =
      ∑ j, g j • C.pilot.image m (C.window false) x (asymptoticUnitVec j) := by
    change imageL H hx g = ∑ j, g j • imageL H hx (asymptoticUnitVec j)
    simp only [← map_smul, ← map_sum, sum_smul_asymptoticUnitVec]
  rw [e]
  funext i
  simp only [Matrix.mulVec, dotProduct, table, Matrix.of_apply,
    column_measured hc H hx, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

end

section

include hc hs

def data : Data a where
  basis j := potential C (column m (asymptoticUnitVec j))
  rhs := potential C (inputColumn m C.r v)
  smooth_basis j := smooth H (regular_column hc _).onSet fun x hx t ht ↦
    H.pilot.column_jet x hx t ht j
  smooth_rhs := smooth H (reg_input hc H hs) fun x hx t ht ↦
    H.pilot.input_jet x hx t ht v (hs.jet_v x hx)
  rank x hx := by
    simp only [action hc H hx]
    exact H.pilot.wedge x hx

omit hs in
lemma split (g : Generator) (b : Bool) (s : Spot) :
    collect (C.window false) (C.pilot.test s) (inputColumn m C.r v) =
    fun x ↦ collect (C.window b) (C.pilot.test s) (offset m C v g) x +
      collect (C.window false) (C.pilot.test s) (column m g) x := by
  funext x
  have hu := regular_offset_time (v := v) hc H g x
  have hw := time_slice (regular_column hc g) x
  unfold collect
  rw [← H.pilot.same b s _ hu,
    ← Window.pair_add (H.pilot.test false s).ni hu.ni.onSet hw.ni.onSet]
  simp only [offset, sub_add_cancel]

/-- A pointwise angular answer fits the pilot system. -/
lemma fits {b r} (hx : x ∈ a.core) (hw : Weak (C.window b) (jac m C v g x) r) :
    ‖(data hc H hs).b x - (data hc H hs).A x *ᵥ g‖ ≤ r := by
  change ‖grad (potential C (inputColumn m C.r v)) x -
    table (fun j ↦ potential C (column m (asymptoticUnitVec j))) x *ᵥ g‖ ≤ r
  rw [action hc H hx, ← column_measured hc H hx]
  apply (pi_norm_le_iff_of_nonneg hw.nonneg).mpr
  rintro ⟨⟨s, i⟩, k⟩
  have p := H.pilot.test b s
  have nx := a.isOpen_core.mem_nhds hx
  have hc' := (regular_column hc g).onSet (S := univ ×ˢ a.core)
  have h₁ := (collect_reg (reg_offset hc H hs g) p).regAt nx
  have h₂ := (collect_reg hc' (H.pilot.test false s)).regAt nx
  rw [Pi.sub_apply, grad_eq H (reg_input hc H hs) hx, grad_eq H hc' hx,
    split hc H g b, h₁.cdr.dirDerivWithin_add h₂.cdr, Pi.add_apply, add_sub_cancel_right]
  exact (norm_le_pi_norm _ _).trans (gradient_test hc H hs hx hw p (norm_asymptoticUnitVec k).le)

end

/-! ### Synchronization -/

theorem change_generator {b} (hx : x ∈ a.core)
    (hw : Weak (C.window b) (jac m C v g x) (exp (-(C.window b).δ + 10 ^ 6 * a.d)))
    {h : Generator} (hclose : ‖g - h‖ ≤ exp (-0.997 * (C.window b).δ)) :
    Weak (C.window b) (jac m C v h x) (exp (-0.996 * (C.window b).δ)) := by
  have heq : jac m C v h x = fun t ↦ jac m C v g x t + columnJac m (g - h) x t := by
    funext t
    have l : columnJac m (g - h) x t = columnJac m g x t - columnJac m h x t :=
      map_sub (jacL m x t) g h
    rw [l]
    simp only [jac, columnJac, add_smul]
    abel
  rw [heq]
  exact (hw.add (column_band (H.window b) hx (g - h)).weak).mono (by
    trop [hclose, lin% (H.window b).gain, lin% a.d_pos])

include hc hs

theorem synchronized_gradient :
    ∃ g : Generator, ‖g‖ ≤ exp (10 ^ 6 * a.d) ∧
      ∀ b, ∀ x ∈ a.core, Weak (C.window b) (jac m C v g x) (exp (-0.996 * (C.window b).δ)) := by
  obtain ⟨g, hg, w⟩ := angle hc (H.window false) hs (zero_core a)
  refine ⟨g, hg, fun b x hx ↦ ?_⟩
  obtain ⟨u, _, hw⟩ := angle hc (H.window b) hs hx
  apply change_generator H hx hw
  refine ((data hc H hs).rigidity (Real.exp_nonneg _) ?_ hx
    (fits hc H hs (zero_core a) w) (fits hc H hs hx hw)).trans ?_
  · intro y hy
    obtain ⟨g, _, hw⟩ := angle hc (H.window false) hs hy
    exact ⟨g, fits hc H hs hy hw⟩
  · trop [lin% (H.window b).gain, lin% H.ordered b, lin% H.strong, lin% a.d_pos]

/-- Position recovery up to time-dependent translations. -/
public structure InSync (a : Aperture) (m : Motion) (C : Capture)
    (v : AsymptoticVector3 → AsymptoticVector3) (g : Generator) : Prop where
  linear : ‖g‖ ≤ exp (10 ^ 6 * a.d)
  position : ∀ b, ∀ x ∈ a.core, ∀ ψ, Test (C.window b) ψ →
    ‖(C.window b).pair ψ (fun t ↦ offset m C v g t x) -
      (C.window b).pair ψ (fun t ↦ offset m C v g t 0)‖ ≤
        exp (-0.996 * (C.window b).δ)

public theorem synchronized : ∃ g, InSync a m C v g := by
  obtain ⟨g, hg, hw⟩ := synchronized_gradient hc H hs
  refine ⟨g, hg, fun b x hx ψ hp ↦ ?_⟩
  exact core_mvt hx (collect_reg (reg_offset hc H hs g) hp) fun y hy ↦
    gradient_test hc H hs hy (hw b y hy) hp (core_unit hx)

end StableCascade.RotatingShear.Decode

end

end OAI.MathematicalPhysics.NavierStokes
