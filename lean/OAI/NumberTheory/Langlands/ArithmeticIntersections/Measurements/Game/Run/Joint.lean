module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Game.Payments
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.ActivateAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RectangleSave
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Window
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Reading.ReadingBasic

/-!
# Joint record increment
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open MeasureTheory Tensor
open scoped ENNReal RealInnerProductSpace

namespace Game

variable {p : ℕ} [Fact p.Prime] {X D N : Type} [Finite X] [Finite D]
variable {G : Game p X D} {c : LocalScene p N} {ap : Apt N}
variable {s : State c.D.data X} {g j d : Plane → ℝ}

namespace Run

variable [VerticalSystem] [Nontrivial N] [Nonempty X]
variable [TestAPI]

/-- Activate to recover a joint record having sent base and spectator and a test. -/
private lemma pay_active [Activation] [LocalScene.RecordIncrement]
    (h : G.Run c ap s g j d) (hv : G.Valid) (v)
    {B I : Type} [Finite B] [Finite I] (e : X ≃ (B × D) × I)
    (hside : ∀ i, G.side i = (e i).1.2) (hM : G.M = Nat.card I)
    (y : X → unitBall (Cp p))
    (hsep : ∀ i k, (e i).1 = (e k).1 → i ≠ k → ‖(y i : Cp p) - y k‖ = 1)
    (hr : G.r = .physical y) :
    Pays s (c.D.record (ap.site v) id)
      (G.wt * G.diff g (reach g v) + G.r.weight * G.diff j (reach j v)
        + G.dwt * G.diff d (reach d v)) := by
  obtain ⟨t,hc,_⟩ := h.origin
  let f (q : Plane) := ENNReal.ofReal ⟪v - axis t,q⟫
  let F := G.shell.indicator f
  have hf : LowerSemicontinuous F := by
    intro q b hb
    by_cases hq : q ∈ G.shell
    · rw [show F q = f q by exact Set.indicator_of_mem hq _] at hb
      have h : LowerSemicontinuous f :=
        Continuous.lowerSemicontinuous (ENNReal.continuous_ofReal.comp
          (show Continuous (fun q => ⟪v - axis t,q⟫) by fun_prop))
      filter_upwards [G.isOpen_shell.mem_nhds hq, h q b hb] with q' hq' h'
      simpa only [F, Set.indicator_of_mem hq'] using h'
    simp [F, hq] at hb
  let z (i : X) := (e i).1
  let z₁ (i : X) := (e i).1.1
  let base := c.D.record (ap.site v) z₁
  let spec := c.D.record (ap.site v) G.side
  let read := c.etest ap t G.r F
  let S := s ⊔ (base ⊔ read ⊔ spec)
  have hp : Pays s read (G.r.weight * G.diff j (reach j v)) := by
    refine h.pay_read hv hc hf ((h.ij hv).sup (hv.integrable_inner _)) le_sup_left
      (ae_of_all _ fun q hq => ?_) (ae_of_all _ fun q hq => ?_)
    · simp only [F, Set.indicator_of_mem hq, f, inner_sub_left, inner_axis]
      exact ENNReal.ofReal_le_ofReal (sub_le_sub_right le_sup_right _)
    · simp [F, hq]
  rw [hv.wt_active e hM (by rw [hr]; rfl)]
  refine ((((h.sites.of_id z₁).pay hv v).sup hp).sup (h.sideSites.pay hv v)).keep.mono ?_
  change c.D.record (ap.site v) id ≤ S
  rw [← c.held_iff, ← atTime_sub_axis ap t v]
  have hcard (i : B × D) : Nat.card {l // z l = i} ≤ Nat.card I :=
    Nat.card_le_card_of_injective (fun l => (e l.1).2) fun l l' h =>
      Subtype.ext (e.injective (Prod.ext (l.2.trans l'.2.symm) h))
  have hM' : 1 < Nat.card I := by exact_mod_cast hM ▸ hv.hM
  refine c.window.activate (s := fun _ => S)
    (c.held_iff.mpr (hc.trans le_sup_left)) z ?_ hM' hcard hv.hu hv.ha y hsep ?_
  · change c.Held _ _ z
    have he : z = fun i => (z₁ i,G.side i) := funext fun i => by rw [hside]
    rw [atTime_sub_axis, he, c.held_iff, Scene.record_prod]
    exact le_trans (sup_le_sup le_sup_left le_rfl) le_sup_right
  · have ha : (c.etest ap t G.r F).pull id ≤ S := by
      rw [State.pull_id]; exact le_trans (le_trans le_sup_right le_sup_left) le_sup_right
    rw [← hM, ← hr]
    filter_upwards [((c.etest_le_iff hv.valid hf).mp ha).2] with q he hq
    exact (show f q = F q from (Set.indicator_of_mem (show q ∈ G.shell from hq) _).symm).le.trans he

open NumberField

private lemma pay_box [RectangleSave] [Subsingleton D]
    (h : G.Run c ap s g j d) (hv : G.Valid) (v)
    (hM : G.M = p)
    {K : Type} [Field K] [NumberField K] (σ : K →+* Cp p)
    {ι : Type} [Finite ι] (e : Module.Basis ι ℤ (𝓞 K))
    (m : ℕ) (L : ι → ℕ) (hp : ∀ l, p^m ∣ L l)
    (y : X → 𝓞 K)
    (hbox : ∀ l, ∃ b : ℤ, ∀ i, e.repr (y i) l ∈ Set.Ico b (b + L l))
    (hinj : Function.Injective y)
    (hcard : Nat.card X = ∏ᶠ l, L l)
    (hr : G.r = .arith σ m y) :
    Pays s (c.D.record (ap.site v) id)
      (G.wt * G.diff g (reach g v) + G.r.weight * G.diff j (reach j v)) := by
  have hg := mul_nonneg hv.wt_nonneg (hv.diff_reach (h.ig hv) v)
  have hj := mul_nonneg hv.weight_nonneg (hv.diff_reach (h.ij hv) v)
  let := Fintype.ofFinite ι
  rw [finprod_eq_prod_of_fintype] at hcard
  have hL (l) : L l ≠ 0 :=
    Finset.prod_ne_zero_iff.mp (hcard ▸ Nat.card_pos.ne') l (Finset.mem_univ l)
  have hm : (m : ℝ) = G.r.weight := by rw [hr]; rfl
  have hw : (∑ᶠ l, Real.log (L l)) / Real.log p - m = G.wt := by
    rw [finsum_eq_sum_of_fintype, wt, dwt_zero, sub_zero, hM, hcard,
      Nat.cast_prod, Real.log_prod (fun l _ => Nat.cast_ne_zero.mpr (hL l)), hm]
  obtain ⟨t,hc,_⟩ := h.origin
  have ht := c.held_iff.mpr hc
  have hb := c.window.save_rectangle (s := fun _ => s) ht ap (v - axis t) hv.hu hv.ha σ e m hL
    hp y hbox id (fun _ _ hx => hinj hx)
  have hμ : (Λ Plane).restrict (slab G.u G.a (p*G.a)) = G.μ := by rw [← hM]; rfl
  rw [atTime_sub_axis, hμ, hw, ← ENNReal.ofReal_natCast m, hm, ← hr] at hb
  have hi := hv.integrable_inner v
  refine ⟨add_nonneg hg hj, ?_⟩
  rw [← State.gapLim_const c.window.U, ENNReal.ofReal_add hg hj,
    fee_eq hv.wt_nonneg (h.ig hv) ((h.ig hv).sup hi) le_sup_left,
    fee_eq hv.weight_nonneg (h.ij hv) ((h.ij hv).sup hi) le_sup_left,
    ← lintegral_add_left']
  swap
  · exact aemeasurable_const.mul
      ((((h.ig hv).sup hi).aemeasurable.sub (h.ig hv).aemeasurable).ennreal_ofReal)
  refine hb.trans (lintegral_mono_ae ?_)
  have hle : ae G.μ ≤ ae (Λ Plane) := ae_restrict_le ..
  filter_upwards [hle (h.profile_j hv le_rfl ht)] with q hj
  rw [inner_sub_left, inner_axis]
  refine add_le_add (mul_le_mul_right (deficit (b := t*q.im) ?_ ?_) _)
    (mul_le_mul_right (deficit ?_ hj) _)
  · exact ENNReal.ofReal_le_ofReal (sub_le_sub_right le_sup_right _)
  · exact le_iInf fun _ => le_iInf fun _ => h.profile_g ht (Reading.valid_digit ..) q
  · exact ENNReal.ofReal_le_ofReal (sub_le_sub_right le_sup_right _)

lemma pay_record [LocalScene.RecordIncrement] [Activation] [RectangleSave]
    (h : G.Run c ap s g j d) (hv : G.Valid) (v : Plane) :
    Pays s (c.D.record (ap.site v) id)
      (G.bill (reach g v) (reach j v) (reach d v) - G.bill g j d) := by
  rw [h.bill_sub (h.record v) hv]
  cases hv.regime with
  | active e hs hM y hsep hr =>
    exact pay_active h hv v e hs hM y hsep hr
  | box hM σ e m L hp y hbox hinj hcard hr =>
    rw [dwt_zero, zero_mul, add_zero]
    exact pay_box h hv v hM σ e m L hp y hbox hinj hcard hr
  | heat hr =>
    have hw : G.r.weight = 0 := by rw [hr]; exact Nat.cast_zero
    rw [wt, hw, dwt_zero, sub_zero, sub_zero, zero_mul, zero_mul, add_zero, add_zero]
    exact h.sites.pay hv v

end Run
end Game
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
