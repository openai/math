module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcColumns -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections

-- internal

/-!
# Further band and translation lemmas in views

`band_one_iff` characterizes a one-order reserve by drift bounds.
Translation restrictions need no domain regularity.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View

set_option autoImplicit false

variable {K : Scale} {E F ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {d d' : View K E} {x b : ℝ} {n : ℕ} {f : ℋ (E → F)}

/-! ## Zero bandwidth -/

lemma band_slow_iff : d.Band n 0 b f ↔ ∀ m, d.Low m b f := /-impl-/ by
  simp [Band]

lemma Band.of_slow {n' : ℕ} (h : d.Band n 0 b f) : d.Band n' x b f := /-impl-/ by
  intro m
  exact (band_slow_iff.mp h m).grow (le_add_of_nonneg_right (by positivity))

/-! ## One-order reserve -/

lemma band_one_iff (hx : 0 ≤ x) :
    d.Band 1 x b f ↔
    d.Bd b f ∧ ∀ y : ℋ E, d.has y →
      K.g.Drift ⊤ f y (fun _ => K.val ^ x) (d.w y * K.val ^ (b - x)) := /-impl-/ by
  have eq (y : ℋ E) (w : List ι) (hw : w ≠ []) :
      Ev (d.w y * K.val ^ (b + ((w.length - 1 : ℕ) : ℝ) * max x 0)
        = d.w y * K.val ^ (b - x) * (w.map (fun _ => K.val ^ x)).prod) := by
    have hw' : 1 ≤ w.length := List.length_pos_iff.mpr hw
    rw [max_eq_left hx, Nat.cast_sub hw', Nat.cast_one, sub_mul, one_mul,
      ← add_sub_assoc, add_sub_right_comm]
    exact scale_eq y w

  constructor
  · intro h
    refine ⟨h.bd, fun y hy => ⟨h.uc y hy, ?_⟩⟩
    exact fun w hw _ _ => (h.jet w y hy).congr_right (eq y w hw)
  · rintro ⟨hb, h⟩
    refine Band.intro (fun y hy => (h y hy).uc) fun w => ?_
    by_cases hw : w = []
    · subst w
      rw [List.length_nil, Nat.zero_sub, Nat.cast_zero, zero_mul, add_zero]
      exact hb
    · exact fun y hy =>
        ((h y hy).bound w hw le_top).congr_right ((eq y w hw).mono fun h => h.symm)

lemma Band.drift (h : d.Band 1 x b f) (hx : 0 ≤ x) :
    ∀ y : ℋ E, d.has y →
      K.g.Drift ⊤ f y (fun _ => K.val ^ x) (d.w y * K.val ^ (b - x)) := /-impl-/
  ((band_one_iff hx).mp h).2

lemma band_one_bare (hx : 0 ≤ x) :
    d.bare.Band 1 x b f ↔
    ∀ y : ℋ E, d.has y → K.Bd b (f y) ∧
      K.g.Drift ⊤ f y (fun _ => K.val ^ x) (K.val ^ (b - x)) := /-impl-/ by
  rw [band_one_iff hx, bd_bare]
  simp only [bare, weigh, one_mul, forall_and]

lemma band_one_all (hx : 0 ≤ x) :
    (all K E).Band 1 x b f ↔
    ∀ y : ℋ E, K.Bd b (f y) ∧
      K.g.Drift ⊤ f y (fun _ => K.val ^ x) (K.val ^ (b - x)) := /-impl-/ by
  rw [band_one_iff hx, bd_all]
  simp only [all, one_mul, true_implies, forall_and]

/-! ## Derivative -/

section
variable [Finite ι]

lemma Low.fderiv (h : d.Low (n+1) b f) :
    d.Low n b (fderiv ℝ f) := /-impl-/ by
  let := Fintype.ofFinite ι
  simp_rw [fderiv_columns]
  exact Low.sum _ fun i _ => (h.pd i).map (columnL E F i)

lemma Band.fderiv_free (h : d.Band (n+1) x b f) :
    d.Band n x b (fderiv ℝ f) := /-impl-/ by
  intro m
  simpa only [Nat.add_sub_add_right] using (h (m+1)).fderiv

lemma Band.fderiv (h : d.Band n x b f) :
    d.Band n x (b + max x 0) (fderiv ℝ f) := /-impl-/ by
  simpa only [Nat.add_sub_cancel_left, Nat.cast_one, one_mul] using (h.trade (n+1)).fderiv_free

lemma Cap.fderiv (h : d.Cap x f) : d.Cap x (fderiv ℝ f) := /-impl-/
  h.elim fun _ h => h.fderiv.cap

lemma Null.fderiv (h : d.Null f) : d.Null (fderiv ℝ f) := /-impl-/
  fun _ _ => (h _ _).fderiv

end

/-! ## Translation -/

lemma pds_translate (g : E → F) (w : List ι) (a : E) :
    pds w (fun y => g (y + a)) = fun y => pds w g (y + a) := /-impl-/
  pds_comp_add_right w g a

omit [Axes E ι] in
lemma cAt_translate {g : E → F} {y a : E} {k : ℕ∞}
    (h : CAt k g (y + a)) : CAt k (fun y => g (y + a)) y := /-impl-/
  h.chain (f := fun y => y + a) (contDiffAt_id.add contDiffAt_const)

variable {a : ℋ E}

lemma Low.translate (h : d.Low n b f)
    (hs : ∀ y : ℋ E, d'.has y →
      d.has (y + a) ∧ K.g.Dom (d.w (y + a)) (d'.w y)) :
    d'.Low n b (fun y => f (y + a)) := /-impl-/ by
  apply Low.intro
  · exact fun y hy _ hk => (h.uc _ (hs y hy).1 _ hk).mono cAt_translate
  · intro w hw y hy
    obtain ⟨hy, hd⟩ := hs y hy
    apply Gauge.Dom.congr ((h.jet w hw _ hy).trans (hd.mul_right _))
    evt []
    rw [pds_translate]

lemma Band.translate (h : d.Band n x b f)
    (hs : ∀ y : ℋ E, d'.has y →
      d.has (y + a) ∧ K.g.Dom (d.w (y + a)) (d'.w y)) :
    d'.Band n x b (fun y => f (y + a)) := /-impl-/
  fun _ => (h _).translate hs

lemma Cap.translate (h : d.Cap x f)
    (hs : ∀ y : ℋ E, d'.has y →
      d.has (y + a) ∧ K.g.Dom (d.w (y + a)) (d'.w y)) :
    d'.Cap x (fun y => f (y + a)) := /-impl-/
  h.elim fun _ h => (h.translate hs).cap

lemma Null.translate (h : d.Null f)
    (hs : ∀ y : ℋ E, d'.has y →
      d.has (y + a) ∧ K.g.Dom (d.w (y + a)) (d'.w y)) :
    d'.Null (fun y => f (y + a)) := /-impl-/
  fun _ _ => (h _ _).translate hs

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View
