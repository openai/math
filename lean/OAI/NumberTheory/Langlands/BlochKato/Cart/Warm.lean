module

public import OAI.NumberTheory.Langlands.BlochKato.Motor
import OAI.NumberTheory.Langlands.CAT0BusemannCocycles
import OAI.NumberTheory.Langlands.ScoreTensorSpace
import OAI.NumberTheory.Langlands.CAT0ParallelSet

/-!
# Warming

A contraction that preserves J along one end and lands in the Busemann-zero
set compares distances to those at *any* positive time on parallel rays.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Section Fam Scope Descent _root_.Filter _root_.Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {B : Surface G} {F : Fam B.D}

namespace Cart

variable [Scene F] [Gates F] (C : Cart F)

def tip (g : F.Glint) (x) := g.R.dir (C.hom.mapScore2 x)

def Warms (g : F.Glint) (x y : Score2 C.Ext) (z w : g.R.Room) : Prop :=
  C.Gloss g x y w ∧ Tendsto
    (fun t => dist ((C.tip g x).ray z t) ((C.tip g x).ray w t))
    atTop (𝓝 0)

namespace Meter

open Langlands

variable [F.Sound] [AxisAPI] [BasicAPI] [OrdinaryAPI] [RoomAPI] [SunAPI]
variable {C} (A : C.Meter) (g : F.Glint) (d : Dial C.Ext)

private lemma back (z) {t} (ht : 0 ≤ t) :
    A.turn g d z = (C.tip g d.down).ray (A.turn g d ((C.tip g d.up).ray z t)) t := by
  have n x : dist (C.tip g x) 0 = dist x 0 := by
    rw [tip,g.valid.sf.dir_norm]
    have Z : C.hom.mapScore2 0 = 0 := by apply Score2.toScore_injective; simp
    simpa [Z] using C.hom.dist_mapScore2 x 0
  have s : dist (C.tip g d.down) 0 = dist (C.tip g d.up) 0 := by
    rw [n,n,d.opposite.radius_eq]
  apply Tits.eq_ray _ _ _ ht
  · rw [s,← Tits.dist_ray_base _ z ht]
    simpa using (A.turn_lip g d).dist_le_mul ((C.tip g d.up).ray z t) z
  · have e u :
        (C.tip g d.down).busemann 0 (A.turn g d u) = -(C.tip g d.up).busemann 0 u := by
      have p := A.turn_gloss g d u
      rw [Gloss,A.turn_J,g.valid.sf.J_eq,g.valid.sf.J_eq] at p
      unfold tip
      linarith
    rw [← Tits.busemann_sub _ 0,e,e,neg_sub_neg,Tits.busemann_sub,Tits.busemann_ray _ _ ht,s]

lemma dist_turn (z w) {t} (ht : 0 ≤ t) :
    dist (A.turn g d z) (A.turn g d w) ≤
      dist ((C.tip g d.up).ray z t) ((C.tip g d.up).ray w t) := by
  rw [A.back g d z ht, A.back g d w ht]
  refine (Tits.ray_dist_le ..).trans ?_
  simpa using (A.turn_lip g d).dist_le_mul ((C.tip g d.up).ray z t) ((C.tip g d.up).ray w t)

lemma turn_limit {d : ℕ → Dial C.Ext} {x y : Score2 C.Ext}
    (o : ConeOpposite x y) (trim : ∀ n, (d n).Trims x y)
    (approx : Tendsto (fun n => (d n).up) atTop (𝓝 x))
    {z w} (warm : C.Warms g x y z w) :
    Tendsto (fun n => A.turn g (d n) z) atTop (𝓝 w) := by
  refine Metric.tendsto_nhds.mpr fun ε p => ?_
  obtain ⟨t,lt,ht⟩ := ((warm.2.eventually (gt_mem_nhds p)).and (eventually_ge_atTop 0)).exists
  have L : LipschitzWith 1 (C.tip g) := LipschitzWith.of_dist_le_mul fun u v => by
    simpa [tip,C.hom.dist_mapScore2] using g.valid.sf.dir_dist
      (C.hom.mapScore2 u) (C.hom.mapScore2 v)
  have H v := ((L.continuous.tendsto _).comp approx).tits_ray
    (tendsto_const_nhds (x:=v)) (tendsto_const_nhds (x:=t))
  filter_upwards [((H z).dist (H w)).eventually (gt_mem_nhds lt)] with n m
  rw [← A.turn_fixed g _ o (trim n) warm.1]
  exact (A.dist_turn g _ z w ht).trans_lt m

end Meter
end Cart
end OAI.NumberTheory.Langlands.BlochKato
