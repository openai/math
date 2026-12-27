module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Casting.Lit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Casting.Glass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.OrbitMove

/-!
# Archimedean recoloring at a lit place
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Casting
open MeasureTheory Set Filter Topology Displacement
open scoped ENNReal
open scoped Pointwise

variable {F L : Level} {C : Casting} {ω : Sample}

open Classical in
def recolor (F : Level) (v : IPlace L) (x : F.Time) : L.Time :=
  ⟨x.t,if x.g = 1 then 1 else v.conjOver ℚ⟩

variable {v : IPlace L}

lemma recolor_one : recolor F v 1 = 1 := TimeType.ext rfl (by simp [recolor])

lemma recolor_g (x) : (recolor F v x).g = 1 ↔ x.g = 1 := by
  simp [recolor,conj_distinct]

lemma recolor_meas : Measurable (recolor F v) := by
  classical
  have c : Continuous (recolor F v) :=
    TimeType.continuous_mk TimeType.continuous_t
      ((continuous_of_discreteTopology (f := fun g => if g = 1 then 1 else v.conjOver ℚ)).comp
        TimeType.continuous_g)
  exact c.measurable

lemma recolor_gamma (w : IPlace F) (v : IPlace L) (I : Set L.Time) :
    gamma F (.infinite w) (recolor F v ⁻¹' I) = gamma L (.infinite v) I := by
  simp [gamma_infinite_apply,recolor,conj_distinct]

lemma Scene.recolor_xi (S : C.Scene ω) (hv : C.Lit ω (.infinite v))
    {I : Set L.Time} (hi : MeasurableSet I) (ne : 1 ∉ I) (F : Level) :
    C.xi F ω (recolor F v ⁻¹' I) = C.xi L ω I := by
  have f : F ≤ F ⊔ L := le_sup_left
  have l : L ≤ F ⊔ L := le_sup_right
  obtain ⟨_ | w,hw,e⟩ := hv.lift l
  · cases e
  have ev : Level.belowI l w = v := Place.infinite.inj e
  rw [← S.project f _ (hi.preimage recolor_meas) (by simpa [recolor_one]),
    ← S.project l _ hi ne]
  apply measure_congr
  filter_upwards [S.support _ _ hw] with x hx
  change (recolor F v (Level.restrTime f x) ∈ I) = (Level.restrTime l x ∈ I)
  suffices h : recolor F v (Level.restrTime f x) = Level.restrTime l x from congrArg (· ∈ I) h
  refine TimeType.ext rfl ?_
  rw [Place.smul_infinite] at hx
  classical
  change (if Level.restr f x.g = 1 then 1 else v.conjOver ℚ) = Level.restr l x.g
  rcases IPlace.smul_eq_iff.mp (Place.infinite.inj hx) with c|c
  · simp [c]
  · rw [c, Level.restr_conjOver f w, Level.restr_conjOver l w, _root_.ite_eq_right (conj_distinct _),ev]

def shadow (F : Level) (u : Place ℚ) := box F (window u) ∩ {x | x.g ≠ 1}

lemma shadow_meas (F u) : MeasurableSet (shadow F u) :=
  (box_meas (window_meas u)).inter ((measurableSet_singleton _).compl.preimage
    TimeType.continuous_g.measurable)

lemma Scene.shadow_eq (S : C.Scene ω) (hv : C.Lit ω (.infinite v)) (F : Level) (u) :
    C.xi F ω (shadow F u) = C.xi L ω (shadow L u) := by
  rw [← S.recolor_xi hv (shadow_meas L u) (fun m => m.2 rfl) F]
  congr 1
  ext
  simp [shadow,recolor_g]
  exact fun _ => Iff.rfl

lemma Scene.recolor_clear (S : C.Scene ω) (hv : C.Lit ω (.infinite v))
    {w : IPlace F} {r} (cl : C.Clear ω (.infinite w) r) :
    C.Clear ω (.infinite v) r := by
  apply Agree.ext (box_meas clean_meas)
  intro I hi sub
  rw [← S.recolor_xi hv hi (fun m => lt_irrefl (0 : ℝ) (sub m).1) F,
    Agree.apply (t := recolor F v ⁻¹' I) cl (fun _ hx => sub hx), Measure.smul_apply, recolor_gamma]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Casting
