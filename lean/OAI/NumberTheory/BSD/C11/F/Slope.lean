module

public import OAI.NumberTheory.BSD.C11.F.Spec
public import OAI.NumberTheory.BSD.C11.C.Lift.Interface
public import OAI.NumberTheory.BSD.C05.Energy.Grad.API
public import OAI.NumberTheory.BSD.AG.Rel.Serre
public import OAI.NumberTheory.BSD.AG.End.Turn
import OAI.NumberTheory.BSD.AG.Pos.Embed
import OAI.NumberTheory.BSD.C11.F.Rank.Fair
import OAI.NumberTheory.BSD.C11.F.Bounds
import OAI.NumberTheory.BSD.C11.C.Lift.RepPi
import OAI.NumberTheory.BSD.C11.F.Resolve.Pi
import OAI.NumberTheory.BSD.C11.D.Joint.ChartRepeat

set_option autoImplicit false

noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.HeckeWeil.AR MeasureTheory
open scoped Quaternion

namespace OAI.NumberTheory.BSD

variable {G : Stage} [G.Full] {P : Palette G}
variable {α : Type*} [MeasurableSpace α] {g : α → ℝ}

namespace Chart
open Obj

variable {D : Chart P} {a b : P.Expr} {f : P.obj a ⟶ₒ P.obj b}
  {x : Label (P.obj a).Cut α} {y : Label (P.obj b).Cut α}

/-- Upper bounds via embedding. -/
lemma SatMono.upper (hf : D.SatMono a b f)
    (he : x.Intertwines f y) (hy : (D.d b).Resolved y g)
    (hs : x.All (D.d a).Splits) :
    (D.d a).UpperScore x g :=
  hy.upper hs f.map f.map_mono (Hom.len_map_of_injective hf.injective)
    (fun _ => hf.reg_map.mpr) (fun _ _ => hf.d_map _) he

/-- Lower bounds via quotient. -/
lemma StrictEpi.lower (hf : D.StrictEpi a b f)
    (he : x.Intertwines f y) (hx : (D.d a).Resolved x g)
    (hs : y.All (D.d b).Splits) :
    (D.d b).LowerScore y g := by
  refine hx.lower hs f.comap ?_ (fun _ => hf.reg_comap.mpr) ?_
    (fun s h => (f.gc _ _).mp (he s h))
  · -- as in Masks.colen_comap
    intro u
    change len ⊤ - _ = len ⊤ - _
    rw [← gap_of_ge le_top, ← gap_of_ge le_top, ← f.gap_map,
      Hom.map_top, Hom.range_eq_top.mpr hf.surjective]
  · intro u hu
    rw [hf.d_eq, hf.d_comap hu, add_sub_add_left_eq_sub]

end Chart

open AG

variable [Nonempty α] {R : P.Domain}

namespace LexMod.Rep.Valid

variable {S : LexChart} {F : LexMod S G} {x : Label F.base.Cut α}
  {A : F.Rep R} {D : Chart R.palette} (h : A.Valid D)
  (hr : F.HomRank) (hx : F.Act x)
include hr hx

lemma inter_hom {U V : VB S.X} (f : U ⟶ᵥ V) :
    (F.label x (.ofVB U)).Intertwines (F.hom f) (F.label x (.ofVB V)) :=
  hx.intertwines hr (.ofVB U) (.ofVB V) f

include h

/-- Resolution preserved on products in a representation. -/
lemma resolved_pi {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : ι → VB S.X)
    (hu : ∀ i, (D.d (A.on (U i)).expr).Resolved (F.label x (.ofVB (U i))) g) :
    (D.d (A.on (VB.pi U)).expr).Resolved (F.label x (.ofVB (VB.pi U))) g := by
  refine Degree.Resolved.pi_iso (h.isPi U).piSplit ?_ hu
  rw [Label.intertwines_into_pi]
  intro i
  exact inter_hom hr hx (VB.proj U i)

variable {V : VB S.X}

lemma upper (L : Line S.X)
    (hs : (F.label x (.ofVB V)).All (D.d (A.on V).expr).Splits)
    (hL : (D.d (A.on L.vb).expr).Resolved (F.label x (.ofVB L.vb)) g)
    (hg : (V.dual.twist L).Generated) :
    (D.d (A.on V).expr).UpperScore (F.label x (.ofVB V)) g := by
  obtain ⟨n,f,hf⟩ := hg.embed
  exact (h.satMono_hom hf).upper (inter_hom hr hx f)
    (h.resolved_pi hr hx _ (fun _ => hL)) hs

lemma lower (L : Line S.X)
    (hs : (F.label x (.ofVB V)).All (D.d (A.on V).expr).Splits)
    (hL : (D.d (A.on L.vb).expr).Resolved (F.label x (.ofVB L.vb)) g)
    (hg : (V.twist (-L)).Generated) :
    (D.d (A.on V).expr).LowerScore (F.label x (.ofVB V)) g := by
  obtain ⟨n,f,hf⟩ := hg.cover
  exact (h.strictEpi_hom hf).lower (inter_hom hr hx f)
    (h.resolved_pi hr hx _ (fun _ => hL)) hs

end LexMod.Rep.Valid

namespace C11.Prediction
open AuxGeom
open scoped AuxFast

variable {ι : Type} [Fintype ι]

variable {F : LexMod (powChart (ι × Fin 2)) G}
  {A : F.Rep R} {D : QChart (ι × Fin 2) R.palette}
  {x : Label F.base.Cut α} {v : α → Score ι}
  {V : VB (pow (ι × Fin 2)).sp} {pred : Prediction ι}

omit [Nonempty α] in
lemma through {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {v : α → E} {μ : Measure α}
    (l : E →ₗ[ℝ] ℝ) (hi : Integrable v μ) :
    Integrable (fun a => l (v a)) μ :=
  l.toContinuousLinearMap.integrable_comp hi

lemma Bounds.resolve
    (hb : pred.Bounds V)
    (hr : F.HomRank) (hx : F.Act x)
    (hi : Integrable v x.mass)
    (hv : ∀ᵐ a ∂x.mass, IsScore (v a))
    (hs : ∀ p, (F.label x (.ofVB V)).All ((D.d (A.on V).expr).probe p).Splits)
    (ha : A.QValid D)
    (hp : ∀ (f : Frame2) (T U : Double ι) z,
      let L := (f.pure T U).line.vb
      ((D.d (A.on L).expr).probe (colProbe f.x z)).Resolved (F.label x (.ofVB L)) (fun a => Score.test z T (v a)))
    (r : Fin 2 → ℝ) (z : ι → ℍ) :
    ((D.d (A.on V).expr).probe (colProbe r z)).Resolved (F.label x (.ofVB V)) (fun a => pred r z (v a)) := by
  have hi' : Integrable v (F.label x (.ofVB V)).mass := by
    rw [hx.label_mass hr]
    exact hi.smul_measure (ENNReal.natCast_ne_top _)
  have hv' := hv.filter_mono (hx.label_mass_ac hr (.ofVB V)).ae_le
  have int (l : Score ι →ₗ[ℝ] ℝ) : Integrable (fun a => l (v a)) (F.label x (.ofVB V)).mass :=
    through l hi'
  obtain ⟨K,hK⟩ := hb.sandwich
  refine resolved_column hi' hs pred hb.smul hb.cont K ?_ ?_ r z
  · intro f z
    obtain ⟨T,U,hg,hc⟩ := (hK f).1
    exact ((ha (colProbe f.x z)).upper hr hx _ (hs _) (hp f T U z) hg).mono ((int _).add (int _))
      (hv'.mono (fun _ => hc z _))
  · intro f z
    obtain ⟨T,U,hg,hc⟩ := (hK f).2
    exact ((ha (colProbe f.x z)).lower hr hx _ (hs _) (hp f T U z) hg).mono ((int _).sub (int _))
      (hv'.mono (fun _ => hc z _))

end C11.Prediction
end OAI.NumberTheory.BSD

namespace OAI.NumberTheory.BSD.C11
open AG AuxGeom
open scoped AuxFast

section

variable {G : Stage} [G.Full] {ι : Type} [Fintype ι]
  {X : G.Obj} {D : QColumn (ι × Fin 2) X}
  {F : LexMod (powChart (ι × Fin 2)) G} {A : F.Rep D.domain}
  {α : Type} [MeasurableSpace α] [Nonempty α] {x : Label F.base.Cut α}
  {v : α → Score ι} {β : Set.Ioc (0:ℝ) 1}
  (h : FValid β D A) (k : FResolved D A x v)
include h k

lemma FResolved.predict {pred : Prediction ι} {V} (hb : pred.Bounds V) r z :
    ((D.wd (A.on V)).probe (colProbe r z)).Resolved
      (F.label x (.ofVB V)) (fun o => pred r z (v o)) := by
  rw [← D.win_d]
  apply hb.resolve k.homRank k.act k.integrable k.score_ae _ h.valid
  · intro f T U z L
    rw [D.win_d]
    exact k.resolved f T U z
  · intro p
    rw [D.win_d]
    exact k.splits _ p

lemma FResolved.event [Nonempty ι] [TransverseLift] [PureEI] :
    A.EventEI D.chart x β := by
  refine ⟨k.homRank, k.act, k.splits, fun _ hr => (h.tv.cuts.sub _ hr).valid, ?_, ?_⟩
  · intro n
    exact (PureEI.clear h _ n (.refl _)).1
  · intro n Y w f hf hz
    exact ((PureEI.clear h _ n (.refl _)).sub w f hf hz).2

end

public theorem slopeLaw
    [SemiAPI] [Paints.GradeTheory] [Curve.CubeAPI] [Curve.CoordAPI] [Curve.ThetaAPI]
    [Curve.TurnAPI] [Serre] [TransverseLift] [PureEI] :
    SlopeLaw where
  surface h k ε V B hV r z := by
    dsimp only
    exact k.predict h (Prediction.bounds_surface ε V B hV) r z
  theta h k ε n r z := by
    dsimp only
    obtain ⟨g,hg,e⟩ := Prediction.bounds_theta ε n
    simpa only [e] using k.predict h hg r z
  rank h k a ha hb :=
    (k.event h).boundedRank k.measurable k.score_ae
      (fun L => k.predict h (Prediction.bounds_mixed L)) a ha hb

end OAI.NumberTheory.BSD.C11
