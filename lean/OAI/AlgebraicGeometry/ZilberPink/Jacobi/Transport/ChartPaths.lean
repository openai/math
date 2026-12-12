module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Transport.Comparison

/-!
# Threads played in one chart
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

namespace LiftChart

variable {r} (o : r.LiftChart) {x : r.X.H.Mark}

@[ext] structure Aim (x : r.X.H.Mark) where
  y : I → k.Sheets
  cy : ContinuousOn y (Ioi 0)
  lim : Tendsto y (𝓝[>] 0) (sky (r.baseW x))
  mem : MapsTo y (Ioi 0) o.T
  suits : o.Suits x

variable {o}

def Aim.play (a : o.Aim x) : r.Thread x where
  v := o.g ∘ a.y
  b := o.f ∘ a.y
  y := a.y
  skyLim := a.lim
  lim := a.suits.lim.comp a.lim
  cy := a.cy
  cv := o.cg.comp a.cy a.mem
  cb := o.cf.comp a.cy a.mem
  lies i := o.joins (a.mem i)
  coord i := o.covers (a.mem i)

lemma Aim.tuned (a : o.Aim x) : a.play.Tuned :=
  let ⟨_,h⟩ := a.suits.cap
  Thread.tuned _ h (.of_forall fun _ => rfl)

lemma family {p : I → r.X.H.Mark} (a : ∀ i, o.Aim (p i))
    (c : ContinuousOn (fun ij => (a ij.1).y ij.2) Thread.Channel)
    (h : ∀ i, Tendsto (fun ij => (a ij.1).y ij.2) (𝓝 i ×ˢ 𝓝[>] 0) (sky (r.baseW (p i)))) :
    Thread.Family (fun i => (a i).play) where
  cy := c
  cv := o.cg.comp c (fun ij m => (a ij.1).mem m)
  cb := o.cf.comp c (fun ij m => (a ij.1).mem m)
  lim i := (a i).suits.lim.comp (h i)

omit [DomainLaws] [PureDomainLaws] in
private lemma tween {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : Set V} {a b : I → V} {l : Filter V} (cv : Convex ℝ T)
    (basis : ∀ U ∈ l, ∃ W ∈ l, IsOpen W ∧ Convex ℝ W ∧ W ⊆ U)
    (ta : Tendsto a (𝓝[>] 0) l) (tb : Tendsto b (𝓝[>] 0) l)
    (ca : ContinuousOn a (Ioi 0)) (cb : ContinuousOn b (Ioi 0))
    (ma : MapsTo a (Ioi 0) T) (mb : MapsTo b (Ioi 0) T) :
    ∃ y : I → I → V, y 0 = a ∧ y 1 = b ∧ (∀ i, MapsTo (y i) (Ioi 0) T) ∧
      ContinuousOn (fun ij => y ij.1 ij.2) Thread.Channel ∧
      ∀ i, Tendsto (fun ij => y ij.1 ij.2) (𝓝 i ×ˢ 𝓝[>] 0) l := by
  refine ⟨fun i j => AffineMap.lineMap (a j) (b j) (i:ℝ), by ext; simp, by ext; simp,
    fun i j p => cv.lineMap_mem (ma p) (mb p) i.property,
    (ca.comp continuous_snd.continuousOn (fun _ h => h)).lineMap
    (cb.comp continuous_snd.continuousOn (fun _ h => h)) continuous_fst.subtype_val.continuousOn,
    fun i U hU => ?_⟩
  obtain ⟨W,m,-,c,t⟩ := basis _ hU
  rw [mem_map]
  exact mem_of_superset (prod_mem_prod univ_mem (inter_mem (ta m) (tb m))) fun {ij} h =>
    t (c.lineMap_mem h.2.1 h.2.2 ij.1.property)

lemma Aim.still [Tangent.Current] (a b : o.Aim x) : a.play.Still b.play := by
  obtain ⟨y,y0,y1,m,c,lim⟩ := tween o.convex (fun _ => sky_convex)
    a.lim b.lim a.cy b.cy a.mem b.mem
  let d (i) : o.Aim x := {
    y := y i
    cy := c.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ h => h)
    lim := (lim i).comp (tendsto_const_nhds.prodMk tendsto_id)
    mem := m i
    suits := a.suits }
  refine Thread.still_family _ _ (fun i => (d i).play) ?_ ?_ (family d c lim)
  · rw [show d 0 = a from Aim.ext y0]; exact a.play.same
  · rw [show d 1 = b from Aim.ext y1]; exact b.play.same

omit [DomainLaws] [PureDomainLaws] in
private lemma rising {S : Set ℂ} (h : S ∈ high) :
    ∃ z : I → ℂ, ContinuousOn z (Ioi 0) ∧ Tendsto z (𝓝[>] 0) high ∧ MapsTo z (Ioi 0) S := by
  obtain ⟨t,m⟩ := high_iff.mp h
  have e : Tendsto (fun i : I => (i:ℝ)) (𝓝[>] 0) (𝓝[>] 0) :=
    continuous_subtype_val.continuousWithinAt.tendsto_nhdsWithin (fun _ h => h)
  refine ⟨fun i => ((i:ℝ)⁻¹+t:ℝ)*Complex.I,
    (Complex.continuous_ofReal.comp_continuousOn ((continuous_subtype_val.continuousOn.inv₀ (fun _ h => ne_of_gt h)).add
      continuousOn_const)).mul continuousOn_const, ?_,fun i p => m _ ?_⟩
  · exact tendsto_comap_iff.mpr (by simpa [Function.comp_def] using tendsto_atTop_add_const_right _ t e.inv_tendsto_nhdsGT_zero)
  · simpa using p

structure SweepEstimates (r : Scene E sng k) where
  o : r.LiftChart
  z : I → ℂ
  c : ContinuousOn z (Ioi 0)
  lim : Tendsto z (𝓝[>] 0) high

def SweepEstimates.Good (u : SweepEstimates r) (x : r.X.H.Mark) : Prop :=
  u.o.Suits x ∧ MapsTo (fun i => (r.baseW x,u.z i)) (Ioi 0) u.o.T

lemma rise (x) : ∃ u : SweepEstimates r, ∀ᶠ w in 𝓝 x, u.Good w := by
  obtain ⟨o,h⟩ := r.awning x
  obtain ⟨V,m,W,m',i⟩ := mem_prod_iff.mp h.self_of_nhds.sky_mem
  obtain ⟨z,c,l,zm⟩ := rising m'
  refine ⟨⟨o,z,c,l⟩,?_⟩
  filter_upwards [h,r.continuousW.continuousAt m] with w hw vw using
    ⟨hw,fun _ p => i ⟨vw,zm p⟩⟩

namespace SweepEstimates.Good
variable {u : SweepEstimates r}

def aim (h : u.Good x) : u.o.Aim x :=
  ⟨_,continuousOn_const.prodMk u.c,tendsto_const_nhds.prodMk u.lim,h.2,h.1⟩

def shoot (h : u.Good x) := h.aim.play

lemma tuned (h : u.Good x) : h.shoot.Tuned := h.aim.tuned

variable {w : r.X.H.Mark}

lemma same (hx : u.Good x) (hw : u.Good w) (e : x = w) : hx.shoot.Same hw.shoot := by
  subst w; exact Thread.same _

lemma sail [Tangent.Current] (hx : u.Good x) (hw : u.Good w)
    (p : Path x w) (h : ∀ i, u.Good (p i)) :
    hx.shoot.fare hw.shoot (r.X.H.sail ⟦p.map r.X.H.loc.continuous⟧) = 1 :=
  Thread.fare_sail _ _ p (fun i => (h i).shoot)
    (same _ _ p.source) (same _ _ p.target) (family (fun i => (h i).aim)
      (((r.continuousW.comp p.continuous).comp continuous_fst).continuousOn.prodMk
        (u.c.comp continuous_snd.continuousOn (fun _ h => h)))
      (fun _ => (((r.continuousW.comp p.continuous).continuousAt.tendsto).comp tendsto_fst).prodMk
        (u.lim.comp tendsto_snd)))

end SweepEstimates.Good
end LiftChart
end Scene
end OAI.AlgebraicGeometry.ZilberPink.Jacobi
