import OAI.Geometry.ExoticSphere.Holonomy.Stacking
import OAI.RepresentationTheory.Algebraic.TensorWords

/-!
A matrix specifies a local system trivial on the strip whose monodromy on the negative meridian is
the given matrix.
-/

/-! The torus meridian section and its gauges. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Holonomy

open Manifold.Gluing Manifold.Cutting Manifold.Surface Set Function Filter _root_.Topology
open Skein.EnhancedSewing AnnularWords OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

set_option backward.isDefEq.respectTransparency false

variable {X : Type} [TopologicalSpace X] {x y : X}

lemma LocalSystem.ext_on_paths {ρ σ : LocalSystem X}
    (h : ∀ ⦃x y : X⦄ (p : Path.Homotopic.Quotient x y), ρ.transport p = σ.transport p) :
    ρ = σ := by
  cases ρ; cases σ; exact congrLocalSystem (funext fun _ => funext fun _ => funext (fun p => h p))
where
  congrLocalSystem {a b} {r s t u} (e : a = b) : LocalSystem.mk (X := X) a r s = ⟨b, t, u⟩ := by
    cases e; rfl

lemma LocalSystem.see_symm (ρ : LocalSystem X) (p : Path.Homotopic.Quotient x y) :
    ρ.transport p.symm = (ρ.transport p)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← ρ.transport_comp, Path.Homotopic.Quotient.trans_symm, ρ.transport_id]

open OAI.RepresentationTheory.Algebraic

lemma see_entry_mem (p : Path.Homotopic.Quotient x y) (i j : BasisIndex) :
    (fun ρ : LocalSystem X => (ρ.transport p).val i j) ∈ regular X :=
  Algebra.subset_adjoin ⟨x, y, p, i, j, rfl⟩

lemma see_reg (p : Path.Homotopic.Quotient x y) :
    IsRegular (regular X) GL2.O (fun ρ => ρ.transport p) := by
  apply IsRegular.adjoin
  rintro _ (⟨⟨i,j⟩,rfl⟩|⟨⟨i,j⟩,rfl⟩)
  · exact see_entry_mem p i j
  · have := see_entry_mem p.symm i j
    simp only [LocalSystem.see_symm] at this
    exact this

/-- Strict meridian section. -/
def ofMonodromy (g : GL₂) : LocalSystem torus.surface.X where
  transport p := g ^ windingNumber p
  transport_id x := by rw [windingNumber_refl, zpow_zero]
  transport_comp p q := by rw [windingNumber_trans, add_comm, zpow_add]

lemma normalizedHolonomy_ofMonodromy (g : GL₂) : NormalizedHolonomy (ofMonodromy g) where
  left := LocalSystem.ext_on_paths fun _ _ p =>
    congrArg (g ^ ·) (windingNumber_vertical p _ (fun _ => rfl))
  right := LocalSystem.ext_on_paths fun _ _ p =>
    congrArg (g ^ ·) (windingNumber_vertical p _ (fun _ => rfl))
  window := LocalSystem.ext_on_paths fun _ _ p =>
    (congrArg (g ^ ·) (windingNumber_strip p)).trans (zpow_zero _)

private lemma powers {G : Type} [Group G] {O : CoordinateRing G} (s : RegularGroup O)
    (n : ℤ) : IsRegular O O (fun g => g ^ n) := by
  induction n using Int.induction_on with
  | zero => simp only [zpow_zero]; exact IsRegular.const 1
  | succ n ih =>
    simp_rw [zpow_add, zpow_one]
    exact s.reg_mul.comp (ih.pair IsRegular.id)
  | pred n ih =>
    simp_rw [zpow_sub, zpow_one]
    exact s.reg_mul.comp (ih.pair s.reg_inv)

lemma isRegular_ofMonodromy : IsRegular GL2.O (regular torus.surface.X) ofMonodromy := by
  apply IsRegular.adjoin
  rintro _ ⟨x, y, p, i, j, rfl⟩
  exact powers GL2.regular (windingNumber p) (GL2.entry_mem i j)

lemma projectivelyEquivalent_ofMonodromy (g k : GL₂) (z : ℂ) (e : g.val = z • k.val) :
    projectivelyEquivalent (ofMonodromy g) (ofMonodromy k) := by
  have nz : z ≠ 0 := by
    rintro rfl
    exact g.ne_zero (e.trans (zero_smul _ _))
  let w := Units.mk0 z nz
  have h : g = GL2.center w * k :=
    Units.ext (e.trans (by rw [Units.val_mul, GL2.center_val,
      smul_mul_assoc, one_mul]; rfl))
  rw [h]
  intro _ _ p
  simp only [ofMonodromy, Commute.mul_zpow (show Commute (GL2.center w) k from GL2.center_comm _ _),
    ← map_zpow, Units.val_mul, GL2.center_val, smul_mul_assoc, one_mul]
  exact ⟨_, rfl⟩

lemma ofMonodromy_conj (g k : GL₂) :
    ofMonodromy (g * k * g⁻¹) = (ofMonodromy k).gauge (fun _ => g) := by
  apply LocalSystem.ext_on_paths
  intro _ _ p
  exact conj_zpow

abbrev axis : torus.surface.X := (1, 0)

/-- Holonomy at the negative meridian, based at the strip center. -/
def monodromy (ρ : LocalSystem torus.surface.X) := ρ.transport (arc axis axis 1)

lemma monodromy_reg : IsRegular (regular torus.surface.X) GL2.O monodromy := see_reg _

lemma monodromy_ofMonodromy (g : GL₂) : monodromy (ofMonodromy g) = g := by
  simp [monodromy, ofMonodromy, windingNumber_arc]

lemma monodromy_gauge (ρ : LocalSystem torus.surface.X) (f) :
    monodromy (ρ.gauge f) = f axis * monodromy ρ * (f axis)⁻¹ := rfl

def focusAt (ρ : LocalSystem torus.surface.X) (x) := ρ.transport (arc axis x 0)

lemma focus_axis (ρ : LocalSystem torus.surface.X) : focusAt ρ axis = 1 := by
  rw [focusAt, arc_refl, ρ.transport_id]

lemma monodromy_zpow (ρ : LocalSystem torus.surface.X) (n : ℤ) :
    ρ.transport (arc axis axis n) = monodromy ρ ^ n := by
  induction n using Int.induction_on with
  | zero => rw [arc_refl,ρ.transport_id,zpow_zero]
  | succ n ih =>
    rw [add_comm, ← arc_trans axis axis axis, ρ.transport_comp, ih, add_comm, zpow_add, zpow_one]
    rfl
  | pred n ih =>
    apply mul_right_cancel (b := monodromy ρ)
    conv_lhs => rw [monodromy, ← ρ.transport_comp, arc_trans, add_comm, sub_add_cancel, ih]
    rw [zpow_sub, zpow_one, inv_mul_cancel_right]

lemma from_focus (ρ : LocalSystem torus.surface.X) :
    (ofMonodromy (monodromy ρ)).gauge (focusAt ρ) = ρ := by
  apply LocalSystem.ext_on_paths
  intro x y p
  change focusAt ρ y * (monodromy ρ ^ windingNumber p) * (focusAt ρ x)⁻¹ = _
  rw [mul_inv_eq_iff_eq_mul, focusAt, focusAt, ← monodromy_zpow,
    ← ρ.transport_comp, ← ρ.transport_comp, arc_trans, add_zero]
  congr 1
  apply windingNumber_injective
  rw [windingNumber_arc, windingNumber_trans, windingNumber_arc, zero_add]

variable {R : PhasedCategories} {b : CylinderOps} {h : PhaseMode} {D : AnnularModelAt R b models h}

lemma tensorMatrix_kron (w : Word h) (g : Fin w.n → GL₂) :
    tensorMatrix w g = kron (fun i => letter (w.sign i) (g i)) := by
  ext i j
  rw [tensorMatrix, Matrix.of_apply, kron_apply]
  exact Finset.prod_congr rfl fun i _ => by cases w.sign i <;> rfl

lemma tensorMatrix_one (w : Word h) : tensorMatrix w 1 = 1 := act_one w

lemma tensorMatrix_mul (w : Word h) (g k : Fin w.n → GL₂) :
    tensorMatrix w (g*k) = tensorMatrix w g * tensorMatrix w k := by
  rw [tensorMatrix_kron, tensorMatrix_kron, tensorMatrix_kron, ← kron_mul]
  simp only [Pi.mul_apply, letter_mul]

lemma Configuration.gauge_one {F : ProductChart} (x : Configuration D F) : x.gauge 1 = 1 :=
  tensorMatrix_one x.word

lemma Configuration.gauge_mul {F : ProductChart} (x : Configuration D F) (g k) :
    x.gauge (g*k) = x.gauge g * x.gauge k :=
  tensorMatrix_mul x.word (g ∘ x.centers) (k ∘ x.centers)

lemma HolonomyReader.read_eq_holonomy_conjugate (A : HolonomyReader D) (hs : torus.Decomposable) (ρ)
    (x y : Configuration D torus) (u : x.span y) :
    A.read ρ x y u =
      y.gauge (focusAt ρ) * A.read (ofMonodromy (monodromy ρ)) x y u * x.gauge ((focusAt ρ)⁻¹) := by
  rw [← (A.admissible hs x y u).gauge_equivariant (ofMonodromy (monodromy ρ)) (focusAt ρ),
      from_focus,
    Matrix.mul_assoc, ← x.gauge_mul, mul_inv_cancel, x.gauge_one, Matrix.mul_one]

lemma HolonomyReader.eq_zero_of_read_ofMonodromy (A : HolonomyReader D) (hs : torus.Decomposable)
    (x y : Configuration D torus) (u : x.span y) (hg : Morita.Homogeneous 0 u)
    (hz : ∀ g, A.read (ofMonodromy g) x y u = 0) : u = 0 :=
  A.faithful hs x y u hg fun ρ => by rw [A.read_eq_holonomy_conjugate hs ρ, hz, Matrix.mul_zero, Matrix.zero_mul]

lemma Admissible.coefficient {x y : Configuration D torus} {f} (hf : Admissible x y f) :
    MatrixCoefficient x.word y.word (fun g => f (ofMonodromy g)) where
  regular i j := isRegular_ofMonodromy (hf.regular i j)
  conjugation_equivariant g k := by
    rw [ofMonodromy_conj]
    exact hf.gauge_equivariant (ofMonodromy k) _
  scale_invariant e g k z t := hf.projectively_invariant e _ _ (projectivelyEquivalent_ofMonodromy g k z t)

def Centered (x : Configuration D torus) : Prop := ∀ i, x.centers i = axis

lemma Centered.gauge {x : Configuration D torus} (hx : Centered x) (g) :
    x.gauge g = act x.word (g axis) := by
  have : g ∘ x.centers = fun _ => g axis := funext fun i => congrArg g (hx i)
  rw [Configuration.gauge, this]
  rfl

lemma admissible_axis {x y : Configuration D torus} (hx : Centered x) (hy : Centered y)
    {f} (hf : MatrixCoefficient x.word y.word f) :
    Admissible x y (fun ρ => f (monodromy ρ)) where
  regular i j := monodromy_reg (hf.regular i j)
  gauge_equivariant ρ g := by rw [monodromy_gauge, hx.gauge,hy.gauge]; apply hf.conjugation_equivariant
  projectively_invariant e ρ σ t := by
    obtain ⟨z, w⟩ := t (arc axis axis 1)
    exact hf.scale_invariant e (monodromy ρ) (monodromy σ) z w

namespace HolonomyReader
variable (A : HolonomyReader D)

lemma axis_read (hs : torus.Decomposable) (ρ) {x y : Configuration D torus} (hx : Centered x)
    (hy : Centered y)
    (u : x.span y) :
    A.read ρ x y u = A.read (ofMonodromy (monodromy ρ)) x y u := by
  rw [A.read_eq_holonomy_conjugate hs ρ, hx.gauge, hy.gauge, Pi.inv_apply, focus_axis, inv_one,
    act_one, act_one, Matrix.one_mul, Matrix.mul_one]

lemma axis_range (hs : torus.Decomposable) {x y : Configuration D torus} (hx : Centered x)
    (hy : Centered y) (f) :
    MatrixCoefficient x.word y.word f ↔
      ∃ u, Morita.Homogeneous 0 u ∧ ∀ g, A.read (ofMonodromy g) x y u = f g := by
  constructor
  · intro hf
    obtain ⟨u, gu, e⟩ := A.full hs x y _ (admissible_axis hx hy hf)
    exact ⟨u, gu, fun g => by rw [e (ofMonodromy g), monodromy_ofMonodromy]⟩
  · rintro ⟨u, -, e⟩
    rw [← funext e]
    exact (A.admissible hs x y u).coefficient

open Configuration
variable {A}

def holAt (hA : A.Matched) (hs : torus.Decomposable) :
    TorusModelAt D models.annulusInTorus where
  tensorIso := torusTensorIso D
  read g := chart hA hs (ofMonodromy g) (normalizedHolonomy_ofMonodromy g)
  degrees x y _ u gu := A.degreeBound hs (torusConfig D x) (torusConfig D y) u gu
  faithful {x y} := A.eq_zero_of_read_ofMonodromy hs (torusConfig D x) (torusConfig D y)
  range x y := A.axis_range hs (ribbon_here D x) (ribbon_here D y)
  constants g := A.illuminates_constants hs (ofMonodromy g)

lemma holAt_diskLabel (hA : A.Matched) (hs : torus.Decomposable) (g : GL₂)
    (u : (vac D torus).span (vac D torus)) :
    ((holAt hA hs).read g).map (x := .nil) (y := .nil) u =
      A.read (ofMonodromy g) (vac D torus) (vac D torus) u :=
  (A.read_cast (ofMonodromy g) (ribbon_diskLabel D) (ribbon_diskLabel D) u).symm

end HolonomyReader

end Holonomy

end

end OAI.Geometry.ExoticSphere
