module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Transport.ChartPaths

/-!
Contract a thread into an awning.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence Analytic Groups Pink AG PurePeriod Matrix Set Filter _root_.Topology
open scoped Plot PointedDomain Matrix.Norms.Operator
open scoped Flank
open PeriodBounds.MarkedSystems

variable [DomainLaws] [PureDomainLaws] {s : Pink.System} {J : PointedDomain} {S B : Flank s}
  (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E]
  (sng : JacobiPresentation s J S B) (k : GeometricPeriods B)

namespace Scene
variable {E sng k} (r : Scene E sng k)
open scoped unitInterval

namespace Thread
variable {r} {x : r.X.H.Mark} (a : r.Thread x)
  {u : I} (p : 0 < u)

omit [DomainLaws] [PureDomainLaws] in
lemma positive {i j : I} (p : 0 < i) (h : 0 < j) : 0 < i*j := (mul_pos (α:=ℝ) p h)

omit [DomainLaws] [PureDomainLaws] in
include p in
lemma short : Tendsto (u * ·) (𝓝[>] 0) (𝓝[>] 0) := by
  have z : ContinuousWithinAt (u * ·) (Ioi 0) 0 :=
    (continuous_const.mul continuous_id).continuousWithinAt
  simpa using z.tendsto_nhdsWithin (t := Ioi 0) (fun _ h => positive p h)

def trim (p : 0 < u) : r.Thread x where
  v i := a.v (u*i)
  b i := a.b (u*i)
  y i := a.y (u*i)
  skyLim := a.skyLim.comp (short p)
  lim := a.lim.comp (short p)
  cy := a.cy.comp ((continuous_const.mul continuous_id).continuousOn) (fun _ h => positive p h)
  cv := a.cv.comp ((continuous_const.mul continuous_id).continuousOn) (fun _ h => positive p h)
  cb := a.cb.comp ((continuous_const.mul continuous_id).continuousOn) (fun _ h => positive p h)
  lies i := a.lies (positive p i)
  coord i := a.coord (positive p i)

lemma trim_one : (a.trim zero_lt_one).Same a := by
  constructor <;> simp [trim]

variable [Tangent.Current]

/-- Cutting short is still. -/
lemma still_trim : (a.trim p).Still a := by
  let z (i : I) := max u i
  have pos i : 0 < z i := p.trans_le (le_max_left ..)
  have c : Continuous z := continuous_const.max continuous_id
  refine still_family _ _ (fun i => a.trim (pos i)) ?_ ?_ ?_
  · have : a.trim (pos 0) = a.trim p := by congr 1; exact max_eq_left p.le
    rw [this]; exact same _
  · have : a.trim (pos 1) = a.trim zero_lt_one := by congr 1; exact max_eq_right le_top
    rw [this]; exact trim_one _
  · let t (ij : I × I) := z ij.1 * ij.2
    have ct : ContinuousOn t Channel :=
      ((c.comp continuous_fst).mul continuous_snd).continuousOn
    have m : MapsTo t Channel (Ioi 0) := fun _ h => positive (pos _) h
    refine ⟨a.cv.comp ct m,a.cb.comp ct m,a.cy.comp ct m,fun i => a.lim.comp ?_⟩
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using ((c.continuousAt (x:=i)).tendsto.comp tendsto_fst).mul
        (((tendsto_id (x:=𝓝[>] (0:I))).mono_right nhdsWithin_le_nhds).comp tendsto_snd)
    · exact (tendsto_snd.eventually (eventually_mem_nhdsWithin)).mono (fun _ h => m h)

variable {a}

lemma Tuned.fit (t : a.Tuned) {o : r.LiftChart} (h : o.Suits x) :
    ∃ d : o.Aim x, a.Still d.play := by
  obtain ⟨_,cap⟩ := h.cap
  obtain ⟨U,m,inj⟩ := (r.glass_iso (r.foot x)).holImmersionAt.injOn
  have ev : ∀ᶠ i in 𝓝[>] (0:I), a.y i ∈ o.T ∧
      a.b i = o.f (a.y i) ∧ a.v i = o.g (a.y i) := by
    filter_upwards [self_mem_nhdsWithin,a.skyLim h.sky_mem,t cap,a.lim m,
      (h.lim.comp a.skyLim) m] with i pos tall b v gv
    exact ⟨tall,b,r.D.star.inj (inj v gv ((a.coord pos).trans (o.covers tall).symm))⟩
  obtain ⟨w,p,sub⟩ := (nhdsGT_basis_Ioc_of_exists_gt ⟨1,zero_lt_one⟩).mem_iff.mp ev
  have chord {i} (m : 0 < i) := sub (show w*i ∈ Ioc 0 w from
    ⟨positive p m,unitInterval.mul_le_left⟩)
  let s := a.trim p
  let d : o.Aim x := ⟨s.y,s.cy,s.skyLim,fun _ m => (chord m).1,h⟩
  exact ⟨d,(a.still_trim p).symm.trans (still_family _ _ (fun _ => s) s.same
    ⟨fun _ m => (chord m).2.2,fun _ m => (chord m).2.1,fun _ => rfl⟩ s.constant)⟩

lemma Tuned.still (t : a.Tuned) {b : r.Thread x} (s : b.Tuned) : a.Still b := by
  obtain ⟨o,h⟩ := r.awning x
  obtain ⟨d,ad⟩ := t.fit h.self_of_nhds
  obtain ⟨e,be⟩ := s.fit h.self_of_nhds
  exact ad.trans ((d.still e).trans be.symm)

end Thread
end Scene
end OAI.AlgebraicGeometry.ZilberPink.Jacobi
