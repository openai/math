module

public import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Radiation.Frames.Shear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.GeometryAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.RUniqueness

/-!
# The shear law on valid collars

Putting both markings in a common tractor picture.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Radiation.Frames

open scoped Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
sb_fix_matrix

noncomputable section

open SmoothBranching SmoothBranching.Extensions

open SmoothBranching.News SmoothBranching.NP _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

open SmoothBranching.Cartan SmoothBranching.NP.G

variable [GeometryAPI] [GAPI] [YMAPI]
variable {c : Collar} {f : News}

def Lift (c : Collar) (A : Conn) (I : V 4 → V 6) : Prop :=
  ∀ {z w v}, Parametrizes z → Round c.g c.Ω z w v → ∀ p ∈ cyl,
    MarkAt A c.g c.Ω I z w v p

lemma lift (h : c.Valid f) : ∃ A I, Lift c A I := by
  obtain ⟨_, _, σ, _, hs, hprim⟩ := h.mark
  have ha : Angular σ := fun p hp => (hs p hp).1
  obtain ⟨r, rfl⟩ := Identification.represent h ha hprim
  refine ⟨r.A, r.I, ?_⟩

  -- As in `Identification.mark` of the uniqueness argument,
  -- but now with an arbitrary round marking on the face.
  have d := r.tr.dev
  intro z w v hz hr p hp
  have hx := (hz.bij.1 hp).1
  have n := h.isOpen.mem_nhds (h.sub hx)
  have e : r.c.g =ᶠ[𝓝 (z p)] toMetric r.A :=
    mem_of_superset n (fun _ hy => (r.met hy).symm)
  have m : Matches r.A r.c.g r.c.Ω (z p) (r.I (z p)) := by
    refine ⟨e.eq_of_nhds, ?_, by rw [← r.scale]; exact d.scale hx⟩
    change _ = Coord.christ (toMetric r.A) _
    funext i j k
    simp only [Coord.christ, e.eq_of_nhds, e.pd_eq]
  have orth : pair (r.I (z p)) X = 0 := by rw [pair_X_right]; exact d.zero hx
  exact ⟨hr p hp, d.reg hx, hz.cd p hp, d.cdI hx,
    (h.cdΩ.contDiffAt n).differentiableAt infinity,
    m, h.zero _ hx, orth, (d.vacuum hx).parallel, d.K_eq hx, d.F_shape hx⟩

variable {z z' v v' : V 4 → V 4} {w w' : V 4 → ℝ} {σ σ' : News}

public lemma shear_exists (h : c.Valid f) (hz : Parametrizes z) (hr : Round c.g c.Ω z w v) :
    ∃ τ, Shear c.g z w v τ := by
  obtain ⟨A, I, k⟩ := lift h
  exact ⟨_, fun _ hp => canonical_shear hp (mem_of_superset self_mem_nhdsWithin (k hz hr))⟩

omit [GeometryAPI] [YMAPI] in
lemma Lift.trace {A I} (k : Lift c A I) (hz : Parametrizes z) (hr : Round c.g c.Ω z w v)
    (hs : Shear c.g z w v σ) :
    ∃ T, ∀ p ∈ cyl, ConfigAt T A z w v σ p ∧ T.L p = I (z p) :=
  ⟨_, fun _ hp =>
    config_of_shear hp (mem_of_superset self_mem_nhdsWithin (k hz hr))
      (mem_of_superset self_mem_nhdsWithin hs)⟩

public lemma shear_law (h : c.Valid f)
    (hz : Parametrizes z) (hr : Round c.g c.Ω z w v) (hs : Shear c.g z w v σ)
    (hz' : Parametrizes z') (hr' : Round c.g c.Ω z' w' v') (hs' : Shear c.g z' w' v' σ')
    {l : Label} (hl : l.Admissible)
    (e : ∀ p ∈ cyl, z' p = z (l.map p) ∧ w' p = l.a (sp p) * w (l.map p)) :
    ∀ p ∈ cyl, σ' p - l.a (sp p) • l.act (sp p) (σ (l.map p)) = l.offset p := by
  obtain ⟨A, I, k⟩ := lift h
  obtain ⟨T, ht⟩ := k.trace hz hr hs
  obtain ⟨T', ht'⟩ := k.trace hz' hr' hs'
  have s : Seam l A T z w v σ T' z' w' v' σ' :=
    ⟨fun hp => (ht _ (l.mem hp)).1, fun hp => (ht' _ hp).1, fun hp => (e _ hp).1, fun hp => (e _ hp).2,
     fun hp => by rw [(ht' _ hp).2, (e _ hp).1, (ht _ (l.mem hp)).2]⟩
  exact fun _ => s.law hl

end

end OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Radiation.Frames
