module

public import OAI.NumberTheory.Langlands.BlochKato.Pump.Carousel
public import OAI.NumberTheory.Langlands.BlochKato.Shade
public import OAI.NumberTheory.Langlands.BlochKato.ReplicaAPI
import OAI.NumberTheory.Langlands.BlochKato.Eye.Readings
import OAI.NumberTheory.Langlands.BlochKato.Doubling

/-!
# Film

Squared eye distances under replication. For swappable pairs,
blink cost cannot increase (RMS, against any weight) under replication.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Pump

open EN Lab _root_.MeasureTheory MeasurableSpace _root_.Filter
open scoped _root_.Topology

variable {A : Lab finiteKit} {X : Geo finiteKit} {Ω : Type} [MeasurableSpace Ω]
  {μ : Measure Ω} {e : Eye X Ω} {d : PosReal} {t : ℝ}

lemma blink_meas (he : e.Law μ) (t) (x y : State X A) :
    AEMeasurable (blink e t x y) μ := by
  unfold blink
  simp only [he.δ_eq]
  exact ((he.meas_D ..).div_const t).pow_const _

variable [IsCone X]

lemma blink_bdd (he : e.Law μ) (ht : 0 < t) (x y : State X A) (ω) :
    |blink e t x y ω| ≤ dist x y ^ 2 := by
  rw [blink, abs_of_nonneg (sq_nonneg _)]
  apply pow_le_pow_left₀ (div_nonneg (he.δ_nonneg ..) ht.le)
  rw [div_le_iff₀ ht, mul_comm]
  exact he.δ_le x y ht.le ω

lemma blink_int (he : e.Law μ) (ht : 0 < t) (x y : State X A)
    {w : Ω → ℝ} (h : Integrable w μ) :
    Integrable (fun ω => w ω * blink e t x y ω) μ :=
  h.mul_bdd (blink_meas he t x y).aestronglyMeasurable
    (.of_forall (blink_bdd he ht x y))

lemma blink_double (he : e.Law μ) (p : e.Prismatic) {x y : State X A}
    (g : Gate A A) (hx : push g x = y) (hy : push g y = x) (t ω) :
    blink e t (x ⊗ₑ x) (y ⊗ₑ y) ω ≤ 2 * blink e t x y ω := by
  let a := x ⊗ₑ x
  let b := x ⊗ₑ y
  let c := y ⊗ₑ x
  let l := y ⊗ₑ y
  have eq : e.δ b c t ω = e.δ a l t ω := by
    rw [← he.δ_gate ((Gate.refl A).prod g) a l]
    simp [push_prod, a, b, c, l, hx, hy]
  have h := (he.law ω).quad (dilate t a) (dilate t b) (dilate t c) (dilate t l)
  simp only [← he.δ_eq, eq] at h
  unfold a b c l at h
  rw [he.δ_prism p, he.δ_prism p, he.δ_prism' p, he.δ_prism' p] at h
  rw [blink, blink, div_pow, div_pow, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  linarith only [h]

lemma blink_further (he : e.Law μ) (p : e.Prismatic) {n m : ℕ}
    {x y : State X (rep n A)} (g : Gate A A)
    (hx : push ((rep n).gate g) x = y) (hy : push ((rep n).gate g) y = x)
    (hm : n ≤ m) (d : PosReal) (t ω) :
    repScale d m ^ 2 * blink e t (repFurther x m) (repFurther y m) ω ≤
      repScale d n ^ 2 * blink e t x y ω := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [repFurther_succ x hm, repFurther_succ y hm]
    refine le_trans (mul_le_mul_of_nonneg_left (blink_double (A := rep m A)
      he p ((rep m).gate g) ?_ ?_ t ω) (sq_nonneg _)) ?_
    · rw [← repFurther_push _ _ hm, hx]
    · rw [← repFurther_push _ _ hm, hy]

    · rw [repScale_succ_sq, ← mul_assoc, div_mul_cancel₀ _ (by norm_num)]
      exact ih

lemma blink_int_scaled (he : e.Law μ) (ht : 0 < t) (x y : State X A)
    {w : Ω → ℝ} (h : Integrable w μ) (s : ℝ) :
    Integrable (fun ω => w ω * (s * blink e t x y ω)) μ := by
  simpa only [mul_left_comm s] using (blink_int he ht x y h).const_mul s

variable [RepEyeAPI] [CountablyGenerated Ω] [SigmaFinite μ] [NeZero μ]

lemma blink_weak (he : e.Law μ) {u v : RepSeq X A} {x y : State (replica d X) A}
    (hu : RepTo u x) (hv : RepTo v y) (t) :
    Weakly μ UFrame.omega.f
      (fun n ω => repScale d n ^ 2 * blink e t (u n) (v n) ω)
      (blink (e.repl μ d) t x y) := by
  intro w h
  simpa only [blink, div_pow, ← mul_div_assoc, integral_div] using
    ((RepEyeAPI.repLaw he d).weak_δ hu hv t w h).div_const (t^2)

lemma blink_embed [ReplicaAPI] (he : e.Law μ) (p : e.Prismatic)
    {n} {x y : State X (rep n A)} (g : Gate A A)
    (hx : push ((rep n).gate g) x = y) (hy : push ((rep n).gate g) y = x)
    {w : Ω → ℝ} (hn : 0 ≤ w) (hw : Integrable w μ) (d : PosReal) (ht : 0 < t) :
    (∫ ω, w ω * blink (e.repl μ d) t (repEmbed d x) (repEmbed d y) ω ∂μ) ≤
      ∫ ω, w ω * (repScale d n ^ 2 * blink e t x y ω) ∂μ := by
  apply le_of_tendsto (blink_weak he (repTo_further d x) (repTo_further d y) t w hw)
  filter_upwards [(eventually_ge_atTop n).filter_mono UFrame.omega_le_atTop] with m h
  exact integral_mono (blink_int_scaled he ht _ _ hw _) (blink_int_scaled he ht _ _ hw _)
    (fun ω => mul_le_mul_of_nonneg_left (blink_further he p g hx hy h d t ω) (hn ω))

end OAI.NumberTheory.Langlands.BlochKato.Pump

namespace OAI.NumberTheory.Langlands.BlochKato.Pump

open Section Section.Fam Mark Lab EN _root_.MeasureTheory _root_.Filter
open scoped _root_.Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {B : Surface G}
  {F : Fam B.D} [Scene F] [Gates F] {A A' : Lab finiteKit}

namespace Carousel

variable (R : Carousel F) {n : ℕ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {e : Eye R.X Ω} {t : ℝ}

def printSq (e : Eye R.X Ω) (t) (x y : State (R.Y n) A) ω :=
  R.u n ^ 2 * blink e t (R.wind x) (R.wind y) ω

lemma print_meas (he : e.Law μ) (t) (x y : State (R.Y n) A) :
    AEMeasurable (R.printSq e t x y) μ :=
  (blink_meas he t _ _).const_mul _

variable [RackAPI]

lemma print_bdd (he : e.Law μ) (ht : 0 < t) (x y : State (R.Y n) A) (ω) :
    |R.printSq e t x y ω| ≤ dist x y ^ 2 := by
  have := R.cone
  rw [printSq, abs_mul, abs_of_nonneg (sq_nonneg _), ← R.dist_wind, mul_pow]
  exact mul_le_mul_of_nonneg_left (blink_bdd he ht ..) (sq_nonneg _)

lemma print_int (he : e.Law μ) (ht : 0 < t) (x y : State (R.Y n) A)
    {w : Ω → ℝ} (hw : Integrable w μ) :
    Integrable (fun ω => w ω * R.printSq e t x y ω) μ := by
  have := R.cone
  exact blink_int_scaled he ht _ _ hw _

lemma print_shift (he : e.Law μ) (ht : 0 < t) (x y z w : State (R.Y n) A) (ω) :
    R.printSq e t x y ω ≤ R.printSq e t z w ω +
      (dist x y + dist z w) * (dist x z + dist y w) := by
  have := R.cone
  let D (a b : State (R.Y n) A) := R.u n * e.δ (R.wind a) (R.wind b) t ω / t
  have nn a b : 0 ≤ D a b :=
    div_nonneg (mul_nonneg (R.pos n).le (he.δ_nonneg ..)) ht.le
  have le a b : D a b ≤ dist a b := by
    rw [← R.dist_wind]
    apply (div_le_iff₀ ht).2
    rw [mul_assoc, mul_comm (dist ..)]
    exact mul_le_mul_of_nonneg_left (he.δ_le _ _ ht.le _) (R.pos n).le
  have tri a b c : D a c ≤ D a b + D b c := by
    unfold D
    rw [← add_div, ← mul_add]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (he.δ_triangle ..) (R.pos n).le) ht.le
  have h : D x y - D z w ≤ dist x z + dist y w := by
    rw [dist_comm y]
    linarith only [tri x z y, tri z w y, le x z, le w y]
  have hsq a b : R.printSq e t a b ω = D a b ^ 2 := by
    unfold printSq D blink
    rw [mul_div_assoc, mul_pow]
  rw [hsq, hsq, ← sub_le_iff_le_add', sq_sub_sq]
  exact mul_le_mul_of_nonneg (add_le_add (le ..) (le ..)) h (add_nonneg (nn ..) (nn ..)) (by positivity)

omit [MeasurableSpace Ω] in
lemma print_eq {W : Type} [Lattice W] {S : Ω → Scope F.Generic W}
    (he : R.K.Sees e S) (ht : 0 < t) (x y : State (R.Y n) A) (ω) :
    R.printSq e t x y ω = (R.deck n).flash (S ω) (R.plot x) (R.plot y) t := by
  rw [printSq, blink, ← he.δ (R.pin n A).p, wind, wind, R.good.cart.draw_dilate, R.good.cart.draw_dilate,
    ← R.plot_eq, ← R.plot_eq]
  simp only [dilate_dilate _ ht.le (inv_nonneg.mpr (R.pos n).le), mul_comm t (R.u n)⁻¹]
  let v := (R.u n)⁻¹ * t
  let d := dist (sunspot (S ω) (R.plot x) v) (sunspot (S ω) (R.plot y) v)
  change R.u n ^ 2 * (d/t)^2 = (d / ((R.u n)⁻¹ * t))^2
  rw [div_mul_eq_div_div, div_inv_eq_mul, mul_comm d, mul_div_assoc, mul_pow]

variable [RepEyeAPI] [MeasurableSpace.CountablyGenerated Ω] [SigmaFinite μ] [NeZero μ]

lemma replica_law (he : e.Law μ) : (e.repl μ R.d).Law μ := by
  have := R.cone
  exact (RepEyeAPI.repLaw he R.d).law

variable [ReplicaAPI]

lemma print_weak (he : e.Law μ) (x y : State R.Z A) (t) :
    Weakly μ UFrame.omega.f
      (fun m => R.printSq e t (R.near x m) (R.near y m))
      (blink (e.repl μ R.d) t x y) := by
  have := R.cone
  exact blink_weak he (u := fun m => R.wind (R.near x m)) (v := fun m => R.wind (R.near y m))
    (R.converges x) (R.converges y) t

lemma push_weak (he : e.Law μ) (x y : State R.Z A) (t) (g : Gate A A) :
    Weakly μ UFrame.omega.f
      (fun m => R.printSq e t (R.near x m) (push g (R.near y m)))
      (blink (e.repl μ R.d) t x (push g y)) := by
  have := R.cone
  have p : RepTo (fun m => R.wind (R.near y m)) y := R.converges y
  unfold printSq
  simp only [R.wind_push]
  exact blink_weak he (u := fun m => R.wind (R.near x m)) (R.converges x) (p.push g) t

lemma print_release (he : e.Law μ) (p : e.Prismatic) (ht : 0 < t)
    {x y : State (R.Y n) A}
    (h : ∃ g : Gate A A, push g x = y ∧ push g y = x)
    {w : Ω → ℝ} (hn : 0 ≤ w) (hw : Integrable w μ) :
    (∫ ω, w ω * blink (e.repl μ R.d) t (R.insert n x) (R.insert n y) ω ∂μ) ≤
      ∫ ω, w ω * R.printSq e t x y ω ∂μ := by
  have := R.cone
  obtain ⟨g, hx, hy⟩ := h
  exact blink_embed he p (x := R.wind x) (y := R.wind y) g
    (by rw [← R.wind_push, hx]) (by rw [← R.wind_push, hy]) hn hw R.d ht

end Carousel
end OAI.NumberTheory.Langlands.BlochKato.Pump
