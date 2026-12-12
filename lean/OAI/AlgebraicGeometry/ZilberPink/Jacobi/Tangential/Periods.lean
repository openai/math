module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Tangential.Frame
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Coinvariant.BoundaryValue
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.VChart

/-!
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence Analytic Groups Pink AG PurePeriod Matrix Set Filter _root_.Topology
open scoped Plot PointedDomain Matrix.Norms.Operator
open scoped Flank

variable [DomainLaws] [PureDomainLaws] {s : System} {J : PointedDomain} {S B : Flank s} {sng : JacobiPresentation s J S B}
  {k : GeometricPeriods B}


namespace Spot

variable {d : Spot sng k} {c : k.Sheets → k.C.T} {f : k.Sheets → B.dom}

variable {F : k.Sheets → B.P.Mat}

variable (d) in
def slice (z : ℂ) : B.P.Mat :=
  (sng.E.f (-z)).val * k.P.e (sng.arc (d.x,z))

variable (d) in
def note : B.P.Mat := limUnder high d.slice

lemma StateSpace.slice (h : d.StateSpace c f F) :
    Tendsto d.slice high (𝓝 (F (d.w,0))) := by
  refine (h.limit.comp (d.track.comp sky_const)).congr' ?_
  filter_upwards [sky_const.eventually h.fits] with z e
  rw [Spot.slice,← e]
  rfl

lemma StateSpace.note (h : d.StateSpace c f F) : d.note = F (d.w,0) := h.slice.limUnder_eq

lemma Cap.limit (h : d.Cap c f) :
    Tendsto (fun y => (sng.E.f (-y.2)).val * k.P.e (f y))
      (sky d.w) (𝓝 d.note) := by
  obtain ⟨F,p⟩ := h.pad
  rw [p.note]
  exact p.limit

variable (d)

lemma pad : ∃ c f F, d.StateSpace c f F := by
  obtain ⟨c,f,h⟩ := d.cap
  exact ⟨c,f,h.pad⟩

lemma slice_limit : Tendsto d.slice high (𝓝 d.note) := by
  obtain ⟨_,_,_,p⟩ := d.pad
  rw [p.note]
  exact p.slice

open OAI.NumberTheory.Transcendence.MumfordTate.Spec

lemma unit : IsUnit d.note := by
  obtain ⟨_,_,_,p⟩ := d.pad
  rw [p.note]
  exact p.unit

lemma ready : ∀ᶠ z in high, (d.x,z) ∈ sng.tube ∧ k.C.p (sng.arc (d.x,z)) ∈ k.P.U :=
  (sky_const.eventually (eventually_mem_set.mpr (sng.through d.x))).and
    ((d.awaits.center.comp sky_const) (k.P.zo.isOpen.mem_nhds d.side.mem))

def play : Play sng.toScore k.P.grade where
  x := d.x
  P := d.unit.unit
  A := k.res d.v
  residue := by
    change _ * d.note = _ • (d.note * _)
    obtain ⟨_,_,_,p⟩ := d.pad
    rw [p.note]
    exact p.res
  flag := by
    let G := ((J.h d.x).map sng.I).F
    let D := OAI.NumberTheory.Transcendence.IteratedPeriods.standardFiltration k.P.grade
    have often : ∀ᶠ z in high, IsUnit (d.slice z) ∧ push (d.slice z) D = G := by
      filter_upwards [d.ready] with z ⟨m,v⟩
      refine ⟨(sng.E.f _).isUnit.mul (k.P.unit v), ?_⟩
      rw [slice,push_mul,← k.P.flag v]
      ext p x
      rw [mem_push_iff (sng.E.f _).isUnit,sng.E.neg]
      rw [← Matrix.coe_units_inv, inv_inv]
      exact (sng.flag m p x).symm
    change G = push d.note D
    refine (push_eq_of_maps d.unit ?_ ?_).symm
    · obtain ⟨z,u,e⟩ := often.exists
      rw [← e]
      exact fun p => (finrank_push u _ p).le
    intro p x hx
    have c : Continuous (fun a : B.P.Mat => a *ᵥ x) := by fun_prop
    refine (G p).closed_of_finiteDimensional.mem_of_tendsto
      ((c.tendsto _).comp d.slice_limit) ?_
    filter_upwards [often] with z h
    rw [← h.2]
    exact mulVec_mem_push _ hx

lemma moves (d' : Spot sng k) {g} (hg : g ∈ sng.Γ) (gx : J.act g d.x = d'.x) :
    d'.play.P = sng.I.rep g * d.play.P := by
  ext : 1
  refine tendsto_nhds_unique d'.slice_limit
    ((d.slice_limit.const_mul (sng.I.rep g).val).congr' ?_)
  filter_upwards [d.ready] with z ⟨m,v⟩
  have c : Commute (sng.I.rep g) (sng.E.f (-z)) :=
    Commute.map (show Commute g (sng.n (-z)) from by
      rw [Commute, SemiconjBy, ← mul_inv_eq_iff_eq_mul, sng.conj_n,sng.move hg]
      simp) sng.I.rep
  rw [slice,slice,← gx,sng.arc_move hg m,k.eqvt v (sng.I_mem hg),← mul_assoc,
    (show Commute (sng.I.rep g).val (sng.E.f (-z)).val from
      c.map (Units.coeHom _)).eq,mul_assoc]
  rfl

end Spot
end OAI.AlgebraicGeometry.ZilberPink.Jacobi
