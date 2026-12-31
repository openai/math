module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BStaveRelief
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Inputs

/-!
# Pose data of paired points

Mesh derivatives agree by the matching increments; Rosen frames match by
differentiating the spacetime match on pitch-width patches (for all offsets).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Paired

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc
open DSL Stave
open scoped Matrix

variable [Zoom]

open Filter

section
variable [ArcTheory] {X A : Type}
    [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {a b : X} {p : ℝ}

omit [ArcTheory] in
private theorem high_line (p : ℝ) (v : X) : ∀ᶠ t in nhdsZ (0 : K), High p (t • v) := by
  simpa only [zero_add, sub_zero] using (limZ_line 0 v).high p

/-- Differentiate a match with possible constant shift. -/
theorem dif_shift {F G : X → A} (h : HolAt F a) {c d : A}
    (m : ∀ ⦃x⦄, High p x → G (b + x) - d = F (a + x) - c) (v) :
    difZ G b v = difZ F a v := by
  have h' := ((h.hasDifZ v).sub (.const c)).add (.const d)
  rw [sub_zero, add_zero] at h'
  refine (h'.congr_line ?_).difZ
  exact (high_line p v).mono fun _ e => by rw [← m e, sub_add_cancel]

theorem dif_pos {F G : X → K4} {i : Iso} (h : HolAt F a)
    (m : ∀ ⦃x⦄, High p x → G (b + x) = i.pos (F (a + x))) (v) :
    difZ G b v = i.m *ᵥ difZ F a v := by
  have h' := ((h.hasDifZ v).linear i.m.mulVecLin).add (.const i.a)
  rw [add_zero] at h'
  exact (h'.congr_line ((high_line p v).mono fun _ e => (m e).symm)).difZ

end

private theorem strip_hol {X A : Type} [Sub X] [Prices X] [Arcs X] [Arcs A]
    {F : K × X → A} {z : K} {x : X} {p q}
    (h : Hol F (disc p z ×ˢ disc q x)) : HolAt F (z, x) := by
  obtain ⟨r, hr⟩ := (NearZ.disc p z).prod (.disc q x)
  exact ⟨r, h.mono hr⟩

variable [ArcTheory] {pitch : ℝ} {ratio : K} {i : Iso} {f g : Wing K} {a b : Coord K} {r : Gear}
  (h : Paired pitch ratio i f g a b) (s : Wing.Smooth r f)

include h s

theorem d_theta (v) : difZ g.theta b.1 v = difZ f.theta a.1 v :=
  dif_shift ⟨_, s.theta.hol _⟩ (fun _ e => h.theta_shift e) v

theorem d_knit (v) : difZ g.knit b.1 v = difZ f.knit a.1 v :=
  dif_shift ⟨_, s.knit.hol _⟩ (fun _ e => h.knit_shift e) v

theorem d_fine (v) : difZ g.fine b.1 v = difZ f.fine a.1 v :=
  dif_shift ⟨_, s.fine.hol _⟩ (fun _ e => h.fine_shift e) v

theorem direction (j) : g.direction b j = f.direction a j := by
  rw [Wing.direction, Wing.direction, h.d_theta s]

theorem mesh : g.mesh b.1 = f.mesh a.1 := by simp only [Wing.mesh, h.d_knit s]

theorem d_pos (v) : difZ g.chart.pos b v = i.m *ᵥ difZ f.chart.pos a v :=
  dif_pos ⟨_, s.chart_pos.hol _⟩ (fun _ hv => (h.halo hv).pos) v

theorem d_hit (z v) :
    difZ (fun x : K × Coord K => g.hit x.1 x.2) (z, b) v =
    i.m *ᵥ difZ (fun x : K × Coord K => f.hit x.1 x.2) (z, a) v :=
  dif_pos (strip_hol (s.hit.hol z a)) (fun _ hv => (h.halo hv.snd).hit _) v

theorem jac (z) : g.jac z b = i.m * f.jac z a := by
  apply Matrix.ext
  intro j k
  rw [Wing.jac, Matrix.of_apply, h.direction s, h.d_hit s]
  rfl

theorem d_u (z v) :
    difZ (fun x : K × Coord K => g.u x.1 x.2.1) (z, b) v =
    difZ (fun x : K × Coord K => f.u x.1 x.2.1) (z, a) v :=
  let hp : HolAt (fun x : K × Coord K => (x.1, x.2.1)) (z, a) := .pair (HolAt.fst .id) (HolAt.fst (.snd .id))
  let hu := HolAt.comp (f := fun x : K × Coord K => (x.1, x.2.1)) (x := (z, a))
    (strip_hol (s.u.hol z a.1)) hp
  dif_shift hu (fun _ hv => h.u_shift hv.snd.fst _) v

theorem opt (z) : g.opt z b = f.opt z a := by
  funext j
  simp only [Wing.opt, h.direction s, h.d_u s]

theorem adapt (z) : g.adapt z b = f.adapt z a := by
  rw [Wing.adapt, Wing.adapt, h.opt s]

theorem frame (δ z) : g.frame δ z b = i.m * f.frame δ z a := by
  rw [Wing.frame, Wing.frame, h.adapt s, h.jac s, Matrix.mul_assoc]

variable {U : Set K4} {F G : K4 → RM}

theorem metric (m : NomMatch i U F G) (δ) {z} (hu : f.hit z a ∈ U) :
    g.metric G δ z b = f.metric F δ z a := by
  simp only [Wing.metric, h.frame s, h.patch.hit, m hu, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc i.mᵀ i.m, i.orth, Matrix.one_mul,
    ← Matrix.mul_assoc i.mᵀ i.m, i.orth, Matrix.one_mul]

theorem screen (m : NomMatch i U F G) (δ) {z} (hu : f.hit z a ∈ U) :
    g.screen G δ z b = f.screen F δ z a := by
  rw [Wing.screen, Wing.screen, h.metric s m δ hu]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Paired
