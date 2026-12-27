module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SNC.Spiral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Slice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Actual
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.MonoLog.MonoLog

/-!
# Holomorphic dlog is smooth-logarithmic
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate


namespace SNC
open BSD.Common Filter Set Stage
open scoped BSD.Common.Analytic Topology

variable {R : Type} [CommRing R] (K : SNC R) (r : R →+* ℂ)
  {x : K.X.space.pt r}

private theorem step {f : K.X.space.All → ℂ} (hf : K.D.Clears f ⟨r,x⟩)
    {g h} (hg : (K.dome r).SmoothAt (Room ℂ) g x)
    (nz : ∀ᶠ y in 𝓝 x, y ∈ range (K.rise r) → g y ≠ 0)
    (e : (fun y => f ⟨r,y⟩ * g y) =ᶠ[𝓝 x] h)
    (a : K.Spiral r x (K.float r ((K.dome r).dLog g))) :
    K.Spiral r x (K.float r ((K.dome r).dLog h)) := by
  apply Spiral.congr ((K.spiral_hook r hf).add a)
  have u := (K.X.holAt_of_algAt r hf.algAt).smooth
  have t := (K.rise r).tendsto_up x
  filter_upwards [t.eventually u.eventually,t.eventually hg.eventually,K.sky_nz r hf,
    t.eventually nz,t.eventually ((K.dome r).agree_dLog_congr e)] with y v w vf vg eq
  rw [Pi.add_apply,hook,← (K.rise_smooth r y).pull_dLog v]
  rw [pull_apply,pull_apply,pull_apply,← eq,v.dLog_mul w vf (vg ⟨_,rfl⟩),map_add]


/-- The logarithmic differential of a holomorphic germ at a point of the
compactification, nowhere zero on the interior there, is smooth-logarithmic.
Factor locally as a holomorphic unit times a monomial in algebraic equations
of the boundary. -/
theorem spiral_dLog {f} (hf : (K.dome r).HolAt (Salon ℂ) f x)
    (ho : ∀ᶠ y in 𝓝 x, y ∈ range (K.rise r) → f y ≠ 0) :
    K.Spiral r x (K.float r ((K.dome r).dLog f)) := by
  obtain ⟨p,hp⟩ := K.D.exists_plaque ⟨r,x⟩
  obtain ⟨e,he,hx,h0,hc,de⟩ := hp.exists_map
  have l := he.localIso hx
  have t := l.smooth.continuousAt
  have s : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa [e.left_inv hx] using l.hol_inv.smooth.continuousAt.tendsto
  have d : ∀ᶠ y in 𝓝 x, y ∈ range (K.rise r) ↔ ∀ i, e y (p.slot i) ≠ 0 := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    rw [K.rise_range,p.mem_inner_iff (x := ⟨r,y⟩) (hc y hy)]
    simp_rw [de,← p.eqn_slot]
  have a : AnalyticAt ℂ (f ∘ e.symm) (e x) :=
    (l.hol_inv.trans (by rwa [e.left_inv hx])).analyticAt
  have o : MonoLog.Off p.slot (e x) (f ∘ e.symm) := by
    filter_upwards [s.eventually ho,s.eventually d,l.right] with z hz dz ez
    intro h
    change e (e.symm z) = z at ez
    exact hz (dz.mpr (by rwa [ez]))
  refine (MonoLog.elim (by rw [h0]; exact fun _ => rfl) a o
    (fun g => K.Spiral r x (K.float r ((K.dome r).dLog (g ∘ e)))) ?_ ?_).congr ?_
  · intro g ag ng
    exact .plain ((l.hol.trans (Scene.holAt_salon_iff.mpr ag)).smooth.good_dLog ng)
  · intro u i g _ ag og eq ih
    refine step K r (p.clears hp.mem i) (l.hol.trans (Scene.holAt_salon_iff.mpr ag)).smooth
      ?_ ?_ ih
    · exact (d.and (t.eventually og)).mono fun _ h hy => h.2 (h.1.mp hy)
    · exact (t.eventually eq).mono fun y q => by dsimp; rw [← de y i]; exact q.symm
  · refine ((K.dome r).agree_dLog_congr ?_).twins
    exact l.left.mono fun y hy => congrArg f hy

end SNC
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
