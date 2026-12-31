module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Overlap
public import OAI.NumberTheory.Langlands.CAT0Projection

/-! Available BT region and specializing on its d₂ closure. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss

open Langlands

open _root_.Filter Topology MeasureTheory Langlands.BT

universe u v
variable {X : Type u} [Lattice X] [Ranked X] [BT X] [MetricSpace X] [BTMetric X]
variable {Y : Type v} [Lattice Y] [Ranked Y] [BT Y] [MetricSpace Y] [BTMetric Y]

variable {A : BT.Subspace X} {f : X → Y}

lemma Drift.short (d : Drift A f) {x y : X} (hx : A.has x) (hy : A.has y) :
    dist (f x) (f y) ≤ dist x y := by
  rw [dist_eq_d₂, dist_eq_d₂, d₂, d₂]
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (add_le_add
    (integral_mono (BT.integrable_gap ..) (BT.integrable_gap ..) (d.tight_shift hy hx))
    (integral_mono (BT.integrable_gap ..) (BT.integrable_gap ..) (d.tight_shift hx hy)))
    (by norm_num))

def haven (A : BT.Subspace X) : BT.Subspace X where
  has x := x ∈ closure {x | A.has x}
  shifted hx t :=
    (show Set.MapsTo (fun x => shift x t) {x | A.has x} {x | A.has x}
      from fun _ h => A.shifted h t).closure
      (BTMetric.continuous_shift.comp (continuous_id.prodMk continuous_const)) hx
  sup hx hy := by
    have := BTMetric.topologicalLattice X
    exact map_mem_closure₂ continuous_sup hx hy (fun _ hu _ hv => A.sup hu hv)
  inf hx hy := by
    have := BTMetric.topologicalLattice X
    exact map_mem_closure₂ continuous_inf hx hy (fun _ hu _ hv => A.inf hu hv)

lemma land {x : X} (h : A.has x) : (haven A).has x := subset_closure h

lemma haven_closed (A : BT.Subspace X) : IsClosed {x | (haven A).has x} := isClosed_closure

lemma land_seq {x : X} (h : (haven A).has x) :
    ∃ p : ℕ → X, (∀ n, A.has (p n)) ∧ Tendsto p atTop (𝓝 x) :=
  mem_closure_iff_seq_limit.mp h

lemma land_induct {x : X} (h : (haven A).has x) {P : X → Prop}
    (hc : IsClosed {x | P x}) (hP : ∀ x, A.has x → P x) : P x :=
  closure_minimal (s := {x | A.has x}) (t := {x | P x}) (fun x => hP x) hc h

variable [CompleteSpace X] [BT.AptAPI.{u}]

lemma convex_space (A : BT.Subspace X) (hc : IsClosed {x | A.has x}) :
    GeoConvex {x | A.has x} := by
  have : CompleteSpace A.Pt := hc.completeSpace_coe
  have := BTMetric.rankCC X
  have := BTMetric.rankCC A.Pt
  have := BT.cat X
  have := BT.cat A.Pt
  have iso : Isometry (Subtype.val : A.Pt → X) := Isometry.of_dist_eq fun _ _ => rfl
  intro x hx y hy t _ _
  have he : interp x y t = (interp (⟨x,hx⟩ : A.Pt) ⟨y,hy⟩ t).val :=
    (iso.interp ⟨x,hx⟩ ⟨y,hy⟩ t).symm
  rw [he]
  exact (interp (⟨x,hx⟩ : A.Pt) ⟨y,hy⟩ t).property

lemma haven_convex (A : BT.Subspace X) :
    GeoConvex {x | (haven A).has x} :=
  convex_space _ (haven_closed A)

variable [CompleteSpace Y]

theorem Drift.sail (d : Drift A f) (inh : ∃ x, A.has x) :
    ∃ g : X → Y, Drift (haven A) g ∧ LipschitzWith 1 g ∧ ∀ x, A.has x → g x = f x := by
  have := BTMetric.rankCC X
  have := BT.cat X
  let s := {x | (haven A).has x}
  let e := geoProj s
  have hn : s.Nonempty := inh.imp fun _ => land
  have P (x : X) := (haven_convex A).isGeoProj (haven_closed A).isComplete hn x
  choose a ha ta using fun x => land_seq (A := A) (x := e x) (P x).1
  have c (x) : CauchySeq (fun n => f (a x n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N,h⟩ := Metric.cauchySeq_iff.mp (ta x).cauchySeq ε hε
    exact ⟨N, fun m hm n hn => (d.short (ha _ _) (ha _ _)).trans_lt (h m hm n hn)⟩
  choose g tg using fun x => cauchySeq_tendsto_of_complete (c x)
  have ae (x) (hx : (haven A).has x) : Tendsto (a x) atTop (𝓝 x) := by
    have hp : e x = x := geoProj_of_mem (s := s) hx
    simpa only [hp] using ta x
  have ge (x) (hx : (haven A).has x) (z : Y) (u : ℕ → X) (hu : ∀ n, A.has (u n))
      (tu : Tendsto u atTop (𝓝 x)) (tf : Tendsto (fun n => f (u n)) atTop (𝓝 z)) :
      g x = z := by
    have : dist (g x) z ≤ dist x x :=
      le_of_tendsto_of_tendsto' ((tg x).dist tf) ((ae x hx).dist tu)
        (fun n => d.short (ha _ _) (hu _))
    simpa using this
  refine ⟨g, ⟨?_,?_,?_⟩, ?_, ?_⟩
  · intro x y hx hy hxy
    have : gap (g x) (g y) ≤ gap x y :=
      le_of_tendsto_of_tendsto'
        ((BTMetric.continuous_gap.tendsto _).comp ((tg x).prodMk_nhds (tg y)))
        ((BTMetric.continuous_gap.tendsto _).comp ((ae x hx).prodMk_nhds (ae y hy)))
        (fun n => d.tight (ha _ _) (ha _ _))
    exact gap_nonpos.mp (this.trans (gap_nonpos.mpr hxy))
  · intro x y hx hy
    apply tendsto_nhds_unique_of_eventuallyEq
      (((BTMetric.continuous_rk.tendsto _).comp (tg x)).sub
        ((BTMetric.continuous_rk.tendsto _).comp (tg y)))
      (((BTMetric.continuous_rk.tendsto _).comp (ae x hx)).sub
        ((BTMetric.continuous_rk.tendsto _).comp (ae y hy)))
    exact .of_forall fun n => d.mass (ha _ _) (ha _ _)
  · intro x hx t
    apply ge _ ((haven A).shifted hx t) _ (fun n => shift (a x n) t)
      (fun n => A.shifted (ha _ _) t)
      ((BTMetric.continuous_shift.tendsto _).comp ((ae x hx).prodMk_nhds tendsto_const_nhds))
    exact ((BTMetric.continuous_shift.tendsto _).comp
      ((tg x).prodMk_nhds tendsto_const_nhds)).congr fun n => (d.move (ha _ _) _).symm
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NNReal.coe_one, one_mul]
    exact (le_of_tendsto_of_tendsto' ((tg x).dist (tg y)) ((ta x).dist (ta y))
      (fun n => d.short (ha _ _) (ha _ _))).trans ((P x).dist_le (P y))
  · intro x hx
    exact ge _ (land hx) _ (fun _ => x) (fun _ => hx) tendsto_const_nhds tendsto_const_nhds

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss
