module

public import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.InitialGroup
public import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.Intertwiner
public import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.Curve
public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.HorizontalLift
public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Records
public import OAI.AlgebraicGeometry.ZilberPink.Period.TensorSystem

/-!
# The two areas

The second areaGroup models the period graph's low closure.
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates

open Period OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

open ReturnEstimates Set AG MumfordTate Filter _root_.Topology

namespace OptimizationInput

variable (q : OptimizationInput)

abbrev b := FI.of (q.a ⊕ q.d)
abbrev Joint := q.b → ℂ
abbrev ρ : q.T.ipow q.r → q.b := Sum.inl ∘ q.π
abbrev left : q.Joint →L[ℂ] q.Space := select Sum.inl
abbrev right : q.Joint →L[ℂ] (q.d → ℂ) := select Sum.inr
abbrev vm := q.X.tensorSystem q.e
abbrev graph (v : q.Col) : q.Space → q.Joint :=
  horizontal q.vm q.π q.j (column v)
abbrev P (p : q.Joint) : GL q.d ℂ := q.vm.P q.j (p ∘ q.ρ)
abbrev t : q.Joint → (q.d → ℂ) := periodCoordinates q.vm q.ρ Sum.inr q.j
abbrev dt : q.Joint → q.Joint →L[ℂ] (q.d → ℂ) := cmpVelocity q.vm q.ρ Sum.inr q.j
abbrev K : q.Joint → q.Joint →L[ℂ] (q.d → ℂ) := curve q.vm q.ρ Sum.inr
abbrev M (p : q.Joint) := piece q.X q.ρ q.j p

abbrev H := sym q.X q.ρ q.j
abbrev basin (τ : Root q.b) (p : q.Joint) :=
  q.left '' τ.hull p

lemma graph_t (v : q.Col) (x : q.Space) : q.t (q.graph v x) = column v := by
  let g := q.P (q.graph v x)
  change g.val *ᵥ (g⁻¹.val *ᵥ column v) = column v
  rw [mulVec_mulVec, Units.mul_inv, one_mulVec]

lemma P_eq (p) : q.P p = q.e.eval (q.X.P q.j (p ∘ q.ρ)) :=
  pan_P ..

lemma left_morph : Morph q.left := Morph.pi fun _ => Morph.id.apply _

/-- Two graph-modeling root charts.
`τ`: low
`θ`: tiny -/
structure PairedAreas (bnd : ℕ)
    (σ : Root q.a) (τ θ : Root q.b) (p : q.Joint) (v : q.Col) : Prop
    extends q.Request bnd where
  solo : q.InitialEstimate σ (q.left p) v
  graph_left : q.graph v (q.left p) = p
  enters : MapsTo (q.graph v) (q.Zq σ (q.left p)) (τ.hull p)
  low : p ∈ τ.base
  tiny : p ∈ θ.base
  towers : τ.hull p ⊆ θ.hull p
  records : Records (bnd+1) p (θ.hull p)

namespace PairedAreas

variable {q} {bnd : ℕ} {σ : Root q.a} {τ θ : Root q.b} {p : q.Joint} {v : q.Col}
  (a : q.PairedAreas bnd σ τ θ p v)
include a

lemma periodValue : q.t p = column v :=
  (congrArg q.t a.graph_left.symm).trans (q.graph_t ..)

lemma wide : InArea q.X q.ρ q.j θ p := by
  have i : Function.Injective q.ρ := Sum.inl_injective.comp Sum.inl_injective
  refine ⟨i, a.tiny, a.solo.area.sector,
    (a.records.mono (Nat.le_succ bnd)).into_base a.size i ?_⟩
  exact a.solo.area.projects (σ.mem_hull a.solo.area.mem)

lemma seat : InArea q.X q.ρ q.j τ p :=
  { a.wide with mem := a.low, projects := fun _ h => a.wide.projects (a.towers h) }

lemma contains : q.Z ⊆ AG.zcl (q.basin τ p) := by
  rw [← a.solo.models, ← a.solo.area.zcl_area a.good]
  exact zcl_mono (fun _ hy => ⟨_,a.enters hy,rfl⟩)

lemma contained : q.basin θ p ⊆ q.Y := by
  have hp := a.opt.subset a.solo.mem
  obtain ⟨P,hc,e⟩ := a.input
  rw [e] at hp ⊢
  have rd : Records (bnd+1) (q.left p) (q.basin θ p) :=
    a.records.proj Sum.inl_injective (by omega)
  refine subset_inter ?_ (rd.zeros (by omega) (Nat.le_succ_of_le a.cost) hc hp.2)
  rintro _ ⟨y,hy,rfl⟩
  exact show y ∘ q.ρ ∈ _ from a.tuned.base ▸ a.wide.projects hy

lemma basin_zi : ZI (q.basin τ p) := (τ.zi_hull a.low).image q.left_morph

lemma rank : orbitRank (tangent (q.H τ p)) (q.M p).F = q.T.amp (q.basin τ p) := by
  rw [Tile.amp, basin, image_image]
  exact rank_sym a.spec a.good a.tuned a.seat

lemma an {f} (hf : σ.Stem (q.left p) f) :
    AnalyticAt ℂ (q.graph v ∘ f) (σ.param (q.left p)) :=
  (horizontal_jet (X := q.vm) (a.good.tensorSystem q.e) (column v) hf.analytic
    (π := q.π) (j := q.j)
    ((hf.tendsto.eventually (a.solo.area.germ a.good)).mono fun _ => area_sector (X := q.X))).1

lemma travel :
    Tendsto (q.graph v) (𝓝[σ.base] (q.left p)) (𝓝[τ.hull p] p) := by
  obtain ⟨f,hf⟩ := σ.exists_stem a.solo.area.mem
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,
    Eventually.mono (a.solo.area.germ a.good) (fun _ hx => a.enters hx)⟩
  intro s hs
  refine hf.eventually_iff.mpr ((a.an hf).continuousAt ?_)
  rwa [Function.comp_apply, hf.center, a.graph_left]

lemma visit :
    Tendsto (q.graph v) (𝓝[σ.base] (q.left p)) (𝓝[θ.base] p) := by
  rw [← θ.nhdsWithin_hull a.tiny]
  exact a.travel.mono_right (nhdsWithin_mono _ a.towers)

lemma bridge : q.G σ (q.left p) ≤ q.H τ p := by
  have fr := freq_sym a.good a.solo.area
  rw [a.solo.area.nhds_eq a.good] at fr
  obtain ⟨y,e,hy⟩ :=
    (fr.and_eventually (a.travel.eventually (a.seat.germ_hull a.good))).exists
  rw [G, ← e]
  exact le_sym (π := q.ρ) (y := q.graph v y) hy

end PairedAreas
end OptimizationInput
end OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates
