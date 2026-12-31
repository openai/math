module

public import Mathlib.Order.Filter.Cocardinal
public import Mathlib.Topology.Algebra.Module.Cardinality

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.DAGBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray

/-!
# Private vertices

On the marked configuration real meetings of distinct lifted rays must be transverse
in the weak sense of having different velocities, hence at most countably many.
Thus we can choose vertices avoiding all such meetings, at co-countably many times.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Set Topology
namespace Bichar

variable {g : Met} {P : ℝ}

/-- Any two lifted rays almost never meet with different directions. -/
lemma private_ray (per : Function.Periodic g (tx P 0))
    (s : ℝ) (e : Phase) (s' : ℝ) (e' : Phase) :
    ∀ᶠ t in cocountable,
      Lives g s e t → Lives g s' e' (t + P) →
      (pRay g s e t).1 = (pRay g s' e' (t + P)).1 → pRay g s e t = pRay g s' e' (t + P) := by
  apply mem_cocountable.mpr
  apply (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
  rw [isDiscrete_iff_nhdsNE]
  intro t ht
  simp only [mem_compl_iff, mem_ofPred_eq, not_forall] at ht
  obtain ⟨hl, hl', hx, hd⟩ := ht
  rw [inf_principal_eq_bot, compl_compl]
  have d := (deriv_fst hl'.deriv).scomp_of_eq t ((hasDerivAt_id' t).add_const P) rfl
  rw [one_smul] at d
  refine mem_of_superset (((deriv_fst hl.deriv).sub d).eventually_ne (c := 0) ?_) ?_
  · rw [sub_ne_zero]
    rw [pRay_fst, pRay_fst] at hx
    change vel (g (tx t _)) _ ≠ vel (g (tx (t+P) _)) _
    rw [← hx, ← tx_shift, per, Ne, vel_eq_iff hl.finish.1.sliced hl.finish.2 hl'.finish.2]
    exact fun he ↦ hd (Prod.ext hx he)
  · intro u hu _ _ hx
    exact False.elim (hu (sub_eq_zero.mpr hx))

end Bichar

lemma cocountable_dense {p : ℝ → Prop} (h : ∀ᶠ t in cocountable, p t) : Dense {t | p t} := by
  simpa only [compl_compl] using Set.Countable.dense_compl ℝ (mem_cocountable.mp h)

lemma ev_forall_cocountable {X : Sort*} [Countable X] {p : ℝ → X → Prop}
    (h : ∀ x, ∀ᶠ t in cocountable, p t x) :
    ∀ᶠ t in cocountable, ∀ x, p t x := by
  have : CountableInterFilter (cocountable : Filter ℝ) :=
    CardinalInterFilter.toCountableInterFilter _ Cardinal.aleph0_lt_aleph_one
  exact eventually_countable_forall.mpr h

lemma cocountable_avoid (P s : ℝ) :
    ∀ᶠ t in cocountable, ∀ n : ℤ, t + n * P ≠ s :=
  ev_forall_cocountable fun n ↦ (eventually_cocardinal_ne (s - n * P)).mono fun _ h ↦
    mt eq_sub_iff_add_eq.mpr h

namespace Hb

open Bichar hiding Phase
open Code Geometry

/-- Privacy at a time slice. Includes avoidance of all marked cord endpoint times.
Remember that the bridges and source have periodic projective rays. -/
structure Program.Private (p : Program) (c : Circuit) (P : ℝ) (g : Met) (t : ℝ) : Prop where
  time {w} : w ∈ c.cords → ∀ n : ℤ, t + n * P ≠ p.time w
  bridge {x y} : x ∈ c.nodes → y ∈ c.nodes →
    (pRay g 0 (p.bridge x) t).1 = (pRay g 0 (p.bridge y) t).1 → x = y
  cord {w w'} {n : ℤ} : w ∈ c.cords → w' ∈ c.cords →
    p.followsTo g w t → p.followsTo g w' (t + n * P) →
    (p.along g w t).1 = (p.along g w' (t + n * P)).1 → w = w' ∧ n = 0
  bridge_cord {x w} {n : ℤ} : x ∈ c.nodes → w ∈ c.cords → p.followsTo g w (t + n * P) →
    (pRay g 0 (p.bridge x) t).1 ≠ (p.along g w (t + n * P)).1
  red_cord {w} {n : ℤ} : w ∈ c.cords → p.followsTo g w (t + n * P) →
    (pRay g 0 p.source t).1 ≠ (p.along g w (t + n * P)).1

variable {c : Circuit} {P R : ℝ} {g : Met} {h : Sheet} {src sink : ℝ → V 3} {p : Program}

lemma Program.Private.cord_bridge {t w x} (ht : p.Private c P g t)
    (hw : w ∈ c.cords) (hx : x ∈ c.nodes) (hl : p.followsTo g w t) :
    (p.along g w t).1 ≠ (pRay g 0 (p.bridge x) t).1 := by
  have := ht.bridge_cord (n := 0) hx hw
  simp only [Int.cast_zero, zero_mul, add_zero] at this
  exact (this hl).symm

lemma Program.Private.cord_red {t w} (ht : p.Private c P g t)
    (hw : w ∈ c.cords) (hl : p.followsTo g w t) :
    (p.along g w t).1 ≠ (pRay g 0 p.source t).1 := by
  have := ht.red_cord (n := 0) hw
  simp only [Int.cast_zero, zero_mul, add_zero] at this
  exact (this hl).symm

namespace MarkedGeo

variable [DAGAPI] (d : MarkedGeo c P R g h src sink p)
include d

lemma red_periodic : Function.Periodic (pRay g 0 p.source) P := by
  intro t
  rw [(d.red_all _).2, (d.red_all _).2, d.poles.periodic_src]
  change (h.shift P).phase t _ = _
  rw [d.dag.setting.periodic.sheet]

lemma red_gap (t : ℝ) : h.gap (tx t (pRay g 0 p.source t).1) = 0 := by
  rw [(d.red_all t).2]
  exact d.dag.setting.valid.gap_pt ..

lemma bridge_red {x} (hx : x ∈ c.nodes) (t : ℝ) :
    (pRay g 0 (p.bridge x) t).1 ≠ (pRay g 0 p.source t).1 := by
  intro he
  have := (d.dag.inside _ hx t).ne
  rw [he, d.red_gap] at this
  exact this rfl

lemma privacy [EndAPI] : ∀ᶠ t in cocountable, p.Private c P g t := by
  classical
  let X := insert (0, p.source) ((c.nodes.image fun x ↦ ((0 : ℝ), p.bridge x)) ∪
    c.cords.image fun w ↦ (p.time w, p.ray w))
  have node {x} (hx : x ∈ c.nodes) : ((0 : ℝ), p.bridge x) ∈ X :=
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx))
  have wire {w} (hw : w ∈ c.cords) : (p.time w, p.ray w) ∈ X :=
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw))
  have time : ∀ᶠ t in cocountable, ∀ w ∈ c.cords, ∀ n : ℤ, t + n * P ≠ p.time w :=
    (eventually_all_finset _).mpr fun _ _ ↦ cocountable_avoid ..
  have ray : ∀ᶠ t in cocountable, ∀ x ∈ X, ∀ y ∈ X, ∀ n : ℤ,
      Lives g x.1 x.2 t → Lives g y.1 y.2 (t + n * P) →
      (pRay g x.1 x.2 t).1 = (pRay g y.1 y.2 (t + n * P)).1 →
      pRay g x.1 x.2 t = pRay g y.1 y.2 (t + n * P) := by
    refine (eventually_all_finset _).mpr fun x _ ↦ (eventually_all_finset _).mpr fun y _ ↦
      ev_forall_cocountable fun n ↦ private_ray ?_ x.1 x.2 y.1 y.2
    have := d.dag.per.zsmul n
    rwa [← Int.cast_smul_eq_zsmul ℝ, ← tx_smul, smul_zero] at this
  filter_upwards [time, ray] with t htime eq
  refine ⟨fun hw ↦ htime _ hw, ?_, ?_, ?_, ?_⟩
  · intro x y hx hy he
    have xm := d.dag.closedRay hx
    have ym := d.dag.closedRay hy
    have := eq _ (node hx) _ (node hy) 0
    simp only [Int.cast_zero, zero_mul, add_zero] at this
    have ha := xm.end_self .stable t
    rw [this (xm.complete _) (ym.complete _) he] at ha
    exact d.dag.distinct hx hy (ha.unique (ym.end_self ..) xm ym)
  · intro w w' n hw hw' hl hl' he
    exact (d.cord hw).unique hw' hl hl' (eq _ (wire hw) _ (wire hw') n hl hl' he)
  · intro x w n hx hw hl he
    apply (d.cord hw).not_bridge hx hl
    rw [(d.dag.closedRay hx).periodic_pRay.int_mul]
    exact (eq _ (node hx) _ (wire hw) n ((d.dag.closedRay hx).complete _) hl he).symm
  · intro w n hw hl he
    apply (d.cord hw).defect hl
    have ee : pRay g 0 p.source t = p.along g w (t + n * P) :=
      eq _ (Finset.mem_insert_self ..) _ (wire hw) n (d.red_all t).1 hl he
    rw [← ee, ← d.red_periodic.int_mul n t, (d.red_all _).2]
    exact d.dag.setting.valid.defect_phase ..

lemma dense_private [EndAPI] : Dense {t | p.Private c P g t} := cocountable_dense d.privacy

end MarkedGeo
end Hb

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
