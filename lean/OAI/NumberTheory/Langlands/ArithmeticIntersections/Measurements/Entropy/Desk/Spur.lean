module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Spark
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Kite.Ride
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene.Record

/-!
# Aperture stock
At the origin.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

open Desk _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal Thin Filter NumberField MeasureTheory
open Real (log exp)
open scoped Topology RealInnerProductSpace Classical

set_option autoImplicit false

namespace Desk

variable [VerticalSystem] {V : Venue} {L : Type} [Finite L]
variable (C : Hood) (o : Pole) (n : ℕ)
def hub : Post := ⟨0,o⟩

lemma hub_send (x : Code L) (σ d) :
    (hub o).send (V := V) x σ d = record (V.ap.site (d • o.axis)) x := by
  simp only [Post.send,axis_eq,Post.time,hub]
  congr 2
  apply Complex.ext <;> simp
  ring

/-- The full vertex stock. -/
def spur : Stack V L :=
  fun σ _ => ⨆ z : C.vertices o (σ n), record (V.ap.site z) (sparkCode L)

lemma spur_vertex (σ z) (hz : z ∈ C.vertices o (σ n)) :
    record (V.ap.site z) (sparkCode L) ≤ spur (V := V) C o n σ 0 :=
  le_iSup (fun z : C.vertices o (σ n) => record (V.ap.site z) (sparkCode L)) (⟨z,hz⟩ : C.vertices o (σ n))

lemma spur_wall (σ z) (hz : z ∈ C.vertices o (σ n)) :
    record (V.ap.atTime ((hub o).clock.read σ) z) (sparkCode L) ≤
      spur (V := V) C o n σ 0 := by
  simpa [hub,Apt.atTime,Apt.site] using spur_vertex (L := L) (V := V) C o n σ z hz

lemma spur_fresh {m} (hm : n < m) : Fresh (spur (V := V) (L := L) C o n) (hub o) m where
  stack _ _ h := by funext t; unfold spur; rw [h n hm]
  time := by simp [Scale.Uses,hub]


namespace Spur



private def fork : Stack V L :=
  ⨆ i, fun σ _ => record (V.ap.site (σ n • C.edgeVec o i)) (sparkCode L)

private def bar (σ : Scale) (d : ℝ) : Pad V L :=
  fork C o n σ 0 ⊔ (hub o).send (sparkCode L) σ d

private lemma bar_eq (σ d) :
    bar (V := V) (L := L) C o n σ d =
      ⨆ z : (insert (d • o.axis) (C.wings o (σ n)) : Finset Plane),
        record (V.ap.site z) (sparkCode L) := by
  apply eq_of_forall_ge_iff
  intro S
  simp [bar,hub_send,fork,C.mem_wings,or_imp,forall_and]
  exact and_comm

private lemma bar_zero (σ t) :
    bar (V := V) (L := L) C o n σ 0 = spur C o n σ t := by
  rw [bar_eq,zero_smul]; rfl

private lemma back {x d : ℝ} (hx : x ≤ d) :
    ∀ᶠ σ in through,
      (hub o).send (sparkCode L) σ x ≤ bar (V := V) C o n σ d := by
  filter_upwards [(Scale.tendsto_coord n).eventually (eventually_ge_atTop (-x))] with σ hσ
  apply Post.interpolate _ _ _ (neg_le.mpr hσ) hx _ le_sup_right
  rw [hub_send,← bar,bar_eq]
  apply le_iSup_of_le ⟨_, Finset.mem_insert_of_mem (C.back o (σ n))⟩
  exact le_rfl

variable [Nonempty L]

private lemma price (s : Finset Plane) (h : s.Nonempty) :
    (⨆ z : s, record (V := V) (V.ap.site z) (sparkCode L)).rate =
      Tensor.meanWidth s * log (Nat.card L) := by

  apply rate_of_const; intro p i
  simp only [sparkCode, record_info]
  rw [← (V.B.loc p i).bookLaw.width_apt V.ap, ← Scene.price_records_id _ _ (h.image _)]
  simp [Pad.pack,Scene.records]
  erw [iSup_apply,iSup_apply]
  rw [Finset.sup_eq_iSup]
  simp [iSup_subtype]

private lemma core :
    let A : Stack V L := fork C o n
    Sound A := by
  simp only [fork]
  rw [← Finset.sup_univ_eq_iSup,← Finset.sup'_eq_sup Finset.univ_nonempty]
  apply Finset.sup'_induction (p := fun a => Sound a)
  · intro A ha B hb
    exact ha.sup hb.toStable
  intro i _
  let v := C.edgeVec o i
  have h := ((shape_record V.ap (sparkCode L)).pre
    (fun σ : Scale => σ n • v) (fun _ _ => add_smul ..) (fun _ _ => mul_smul ..)).stable
    ((Sparse.coord n).map (fun t => record (V := V) (V.ap.site (t • v)) (sparkCode L)))
  exact ⟨h,fun _ _ ht => ⟨h.ok _ _ ht,fun _ _ => (sample_spark ..).ge⟩⟩

private lemma tends (d) :
    Tendsto (fun σ => (bar (V := V) (L := L) C o n σ d).rate -
      (spur (V := V) (L := L) C o n σ 0).rate) through (𝓝 (d * C.arch * log (Nat.card L))) := by
  simp_rw [← bar_zero,bar_eq,price _ (Finset.insert_nonempty ..),zero_smul,← sub_mul]
  exact ((C.slope_width o d).comp (Scale.tendsto_coord n)).mul_const _

lemma ready : Ready (spur (V := V) C o n) {⟨hub o,sparkCode L,C.arch * log (Nat.card L)⟩} := by
  refine ⟨fork C o n,core ..,?_,?_,?_⟩
  · funext σ t
    simp [home]
    rw [← bar_zero]
    simp [bar,fork]
  · intro D e r
    obtain ⟨d,D,rfl,h⟩ := Drift.split e
    simp [Drift.cast] at h
    subst D
    simp only [walk_cons,walk_zero,Drift.slope_cons,Drift.slope_zero,add_zero,← mul_assoc]
    exact tends ..

  · intro D e r a d x h hx
    obtain ⟨d',D,rfl,h'⟩ := Drift.split e
    simp [Drift.cast] at h'
    subst D
    simp at h
    obtain ⟨rfl,rfl⟩ := h
    simp only [walk_cons,walk_zero]
    exact back C o n hx


omit [Nonempty L] in
lemma typed (C : Cone) (r : Lengths) (w : View V) :
    w.Typed (focus (spur (C.hood r) o n) (hub o).clock) o C (sparkCode L) := by
  intro d t ht
  apply w.free_of_eventually
  have q := (Scale.tendsto_coord n).atTop_mul_const (r d).property
  filter_upwards [q.eventually (eventually_gt_atTop t)] with σ hσ
  change t < σ n * (r d).val at hσ
  simp [focus,Raster.vert,hub,plate]
  have hp := ht.trans_lt hσ
  have hu : t/(σ n * (r d).val) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity, (div_le_one hp).mpr hσ.le⟩
  exact (arc_record _ _ _ (by rw [smul_zero,zero_add,smul_smul,div_mul_cancel₀ _ hp.ne']; rfl)).le hu
    (spur_vertex (C.hood r) o n _ _ ((C.hood r).vertices_zero ..)) (spur_vertex (C.hood r) o n _ _ (Finset.mem_insert_of_mem (C.wing_mem r o d _)))



lemma bit {M : Type} [Finite M] [Nonempty M] :
    energy (spur (V := V) (L := L × M) C o n) (hub o) (info Prod.fst) =
      C.arch * log (Nat.card L) := by
  have eq : spur (V := V) (L := L × M) C o n =
      stacksBoth (spur C o n) (spur C o n) := by
    funext
    simp only [spur,stacksBoth,Pad.both,Pad.pull_iSup,pull_record,sparkCode,
      Code.pull_info,id_eq,← iSup_sup_eq,← record_sup,← info_prod]
    rfl
  rw [eq,show (info Prod.fst : Code (L × M)) = (sparkCode L).pull Prod.fst by
    rw [sparkCode,Code.pull_info];rfl,energy_left (ready ..).sound (ready ..).sound]
  exact (ready ..).energy

end Spur

end Desk

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
