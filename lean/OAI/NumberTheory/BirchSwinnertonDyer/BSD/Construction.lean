module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Projective
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Fubini
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GeometryQP

/-!
# Metric construction

A projective embedding gives a Kähler metric (on complex points in
the smooth setting below), with smooth strict psh potentials from holomorphic
lifts. On the preimage of a standard chart, in the compact case, we can patch
to match any smooth strict psh potential on a prescribed compact.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open Plate Common CategoryTheory AlgebraicGeometry Filter
open scoped Analytic Topology

variable {R ι : Type} [CommRing R]

namespace Common.Sch.NatHom
open PS VK

variable [Fintype ι] {X : Sch R}
  [Smooth X.scheme.hom] [IsSeparated X.scheme.hom] [QuasiCompact X.scheme.hom]
  (u : X ⟶ PS R ι) {r : R →+* ℂ} {i : ι} {x : X.pt r}

omit [Fintype ι] [Smooth X.scheme.hom] [IsSeparated X.scheme.hom] [QuasiCompact X.scheme.hom] in
lemma isOpen_inChart (r : R →+* ℂ) (i : ι) :
    IsOpen {x | Point.InChart (u.app r x) i} :=
  (PS.isOpen_inChart r i).preimage (u.continuous_app _)

/-- Fubini–Study potential on the ith chart. -/
@[expose] def logSpot (r : R →+* ℂ) (i : ι) : X.pt r → ℝ :=
  logSq fun y ↦ spot i (u.app r y)

lemma curvature_logSpot (hx : Point.InChart (u.app r x) i)
    {z : X.pt r → ι → ℂ}
    (hz : (X.scene r).HolAt (Salon (ι → ℂ)) z x)
    (hc : ∀ᶠ y in 𝓝 x, Point.Coords (u.app r y) (z y)) :
    (X.scene r).curvature (u.logSpot r i) x = (X.scene r).curvature (logSq z) x := by
  have h : ∀ᶠ y in 𝓝 x, Point.InChart (u.app r y) i :=
    (u.isOpen_inChart r i).mem_nhds hx
  symm
  apply curvature_scale (hz.apply i) (hc.self_of_nhds.inChart_iff_ne_zero.mp hx)
  · exact h.mono fun _ k ↦ (coords_spot k).sq_pos
  · exact (h.and hc).mono fun _ k ↦ k.2.eq_spot k.1

/-- Pullback of the Fubini–Study form, expressed via chart potentials. -/
def fsForm (r : R →+* ℂ) : (X.scene r).Form :=
  fun x ↦ (X.scene r).curvature
    (u.logSpot r (Point.exists_inChart (u.app r x)).choose) x

lemma fsForm_coords {z : X.pt r → ι → ℂ}
    (hz : (X.scene r).HolAt (Salon (ι → ℂ)) z x)
    (hc : ∀ᶠ y in 𝓝 x, Point.Coords (u.app r y) (z y)) :
    u.fsForm r x = (X.scene r).curvature (logSq z) x :=
  u.curvature_logSpot (Point.exists_inChart _).choose_spec hz hc

lemma fsForm_chart (hx : Point.InChart (u.app r x) i) :
    u.fsForm r x = (X.scene r).curvature (u.logSpot r i) x := by
  apply u.fsForm_coords (u.holAt_spot hx)
  filter_upwards [(u.isOpen_inChart r i).mem_nhds hx] with y hy
  exact coords_spot hy

section Pull
variable {Y : Type} [TopologicalSpace Y] {C : Scene Y}
    {f : Y → X.pt r} {y : Y} {z : Y → ι → ℂ}
    (hf : C.HolAt (X.scene r) f y)
    (hz : C.HolAt (Salon (ι → ℂ)) z y)
    (hc : ∀ᶠ t in 𝓝 y, Point.Coords (u.app r (f t)) (z t))

include hf hz hc

theorem pull_fsForm :
    C.pull (X.scene r).toStage f (u.fsForm r) y = C.curvature (logSq z) y := by
  obtain ⟨i,hx⟩ := Point.exists_inChart (u.app r (f y))
  have h : ∀ᶠ t in 𝓝 y, Point.InChart (u.app r (f t)) i :=
    hf.continuousAt ((u.isOpen_inChart r i).mem_nhds hx)
  have hs : (X.scene r).SmoothAt (Room ℝ) (u.logSpot r i) (f y) :=
    smooth_logSq (u.holAt_spot hx) (coords_spot hx).sq_pos
  refine Eq.trans (C.pull_eq (X.scene r).toStage (u.fsForm_chart hx)) ?_
  have e : (fun t ↦ u.logSpot r i (f t)) = logSq (fun t ↦ spot i (u.app r (f t))) := rfl
  rw [hf.pull_curvature hs, e]
  symm
  apply curvature_scale (z := fun t ↦ spot i (u.app r (f t))) (hz.apply i)
    (hc.self_of_nhds.inChart_iff_ne_zero.mp hx)
  · exact h.mono fun _ k ↦ (coords_spot k).sq_pos
  · exact (h.and hc).mono fun _ k ↦ k.2.eq_spot k.1

end Pull

variable [Mono u]

theorem strict_logSpot (hx : Point.InChart (u.app r x) i) :
    (X.scene r).StrictPSH (u.logSpot r i) x := by
  apply strict_logSq (u.holAt_spot hx) (i := i) _ (u.injective_dv_spot hx)
  filter_upwards [(u.isOpen_inChart r i).mem_nhds hx] with y hy
  exact spot_self hy

private lemma fsForm_ok (x : X.pt r) : (X.scene r).KahlerAt (u.fsForm r) x := by
  obtain ⟨i,hx⟩ := Point.exists_inChart (u.app r x)
  apply (u.strict_logSpot hx).kahlerAt.congr
  filter_upwards [(u.isOpen_inChart r i).mem_nhds hx] with y hy
  exact (u.fsForm_chart hy).symm

/-- The Fubini–Study metric induced by a monomorphism into projective space. -/
def fs (r : R →+* ℂ) : Kahler (X.scene r) :=
  .ofLocal (u.fsForm r) u.fsForm_ok

lemma fs_omega (r : R →+* ℂ) : (u.fs r).ω = u.fsForm r := by rfl

/-- Potential formula from any local holomorphic lift. -/
theorem fs_coords {z : X.pt r → ι → ℂ}
    (hz : (X.scene r).HolAt (Salon (ι → ℂ)) z x)
    (hc : ∀ᶠ y in 𝓝 x, Point.Coords (u.app r y) (z y)) :
    (u.fs r).ω x = (X.scene r).curvature (logSq z) x :=
  u.fsForm_coords hz hc

theorem strict_coords {z : X.pt r → ι → ℂ}
    (hz : (X.scene r).HolAt (Salon (ι → ℂ)) z x)
    (hc : ∀ᶠ y in 𝓝 x, Point.Coords (u.app r y) (z y)) :
    (X.scene r).StrictPSH (logSq z) x :=
  ⟨smooth_logSq hz hc.self_of_nhds.sq_pos,((u.fs r).pos x).congr (u.fs_coords hz hc)⟩

/-- Patch a smooth strictly psh potential on the preimage of a standard chart. -/
theorem exists_kahler_patch [CompactSpace (X.pt r)]
    {K : Set (X.pt r)} (hk : IsCompact K)
    (hku : ∀ x ∈ K, Point.InChart (u.app r x) i)
    {φ} (hp : ∀ x, Point.InChart (u.app r x) i → (X.scene r).StrictPSH φ x) :
    ∃ g : Kahler (X.scene r), ∀ x ∈ K, g.ω x = (X.scene r).curvature φ x :=
  (u.fs r).patch (u.isOpen_inChart r i)
    (fun _ hx ↦ (u.strict_logSpot hx).smooth) (fun _ hx ↦ u.fsForm_chart hx)
    (u.compact_log r i) hk (fun _ hx ↦ hku _ hx) hp

end Common.Sch.NatHom

namespace Plate

theorem QP.nonempty_kahler (X : QP R) (r : R →+* ℂ) :
    Nonempty (Kahler (X.space.scene r)) := by
  obtain ⟨ι,hfin,u,hu⟩ := X.qp
  let := Fintype.ofFinite ι
  have : Mono u := (Sch.mono_scheme_iff u).mp inferInstance
  exact ⟨u.fs r⟩

end Plate
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
