module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave.Filament
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Symbol.Formula

/-!
# Optical response calibration
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open ZoomCalc
open scoped Matrix

open Place Elastic.Symbol MvPolynomial

variable [Zoom]

namespace Fiber

lemma priceMul {x y : K} (h : Price 0 x) (g : Price 0 y) : Price 0 (x*y) := by
  simpa only [zero_add] using h.mul g

/-- Carries estimates through the tree. -/
def rules (d : K) (h : Price 0 d) : EE.Rel (Unit → K) (Unit → K) where
  r n x _ := Price 0 (d^n * x ())
  mono hx le := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [add_comm _ k, pow_add, mul_assoc]
    exact priceMul (by simpa only [mul_zero] using h.pow k) hx
  add hx hy := by rw [Pi.add_apply, mul_add]; exact hx.add hy
  mul hx hy := by rw [pow_add, Pi.mul_apply, mul_mul_mul_comm]; exact priceMul hx hy
  neg hx := by rw [Pi.neg_apply, mul_neg]; exact hx.neg
  zero := by rw [Pi.zero_apply, mul_zero]; exact .zero
  one := by rw [pow_zero, one_mul, Pi.one_apply]; exact .one
  half := by
    rw [pow_zero, one_mul]
    convert Price.real EE.half
    rw [EE.map_half]
    rfl

variable {L : Type} {s : Sample L K} (hs : ∀ i, Price 0 (s i))
include hs

lemma pricePoly (f : Poly L) : Price 0 (aeval s f) := by
  induction f using MvPolynomial.induction_on with
  | C r => rw [aeval_C]; exact Price.real _
  | add _ _ h g => rw [map_add]; exact h.add g
  | mul_X _ i h => rw [map_mul, aeval_X]; exact priceMul h (hs i)

lemma quotient (d f : Poly L) (h : f ∣ d) : Price 0 (aeval s d * (aeval s f)⁻¹) := by
  by_cases he : aeval s f = 0
  · rw [he, inv_zero, mul_zero]; exact .zero
  · obtain ⟨q,rfl⟩ := h
    rw [map_mul, mul_right_comm, mul_inv_cancel₀ he, one_mul]
    exact pricePoly hs q

open SW.Rosen

-- Compare Elastic.Symbol.Formula

omit hs in
lemma eval_co (i : L) (m : Fin 2) (a : Fin 4) :
    aeval s (co 1 1 ((indets L).velocity i) m a) =
      co 1 1 (s.velocity i) m a := by
  fin_cases a <;>
    simp [co, vec, Matrix.one_apply, dotProduct, (maps_indets s).velocity]

lemma price_basis (w : Gen.Word L) (i : L) (a b : Fin 4) :
    Price 0 (Gen.basis 1 1 s.velocity w i a b) := by
  convert pricePoly hs (SW.pols (co 1 1 ((indets L).velocity i)) (w i) a b)
  unfold Gen.basis Gen.pol SW.pols
  split <;> simp [EE.sym, Matrix.vecMulVec, eval_co]

omit hs in
lemma price_ray (a : Fin 4) : Price 0 (gauge (1 : K) a) := by
  rw [← map_gauge K.real]; exact Price.real _

variable [DecidableEq L] (H : Finset L)

lemma price_den : Price 0 (s.denOptic H) := by
  rw [← (maps_indets s).denOptic]; exact pricePoly hs _

omit [Zoom] hs in
lemma dvd_square (I : Finset L) (hi : I ⊆ H) (hn : 2 ≤ I.card) :
    (indets L).square I ∣ (indets L).denOptic H :=
  dvd_mul_of_dvd_left
    (Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hi, hn⟩)) _

omit [Zoom] hs in
lemma dvd_long (I : Finset L) (hi : I ⊂ H) (hn : 2 ≤ I.card) :
    (indets L).long I ∣ (indets L).denOptic H :=
  dvd_mul_of_dvd_right
    (Finset.dvd_prod_of_mem _
      (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hi.1, hn, ne_of_lt hi⟩)) _

lemma stripped [Fintype L] [Tree.Theory] (h : 2 ≤ H.card) :
    Price 0 (s.denOptic H ^ Tree.fee H * s.optic H 0) := by
  have d := price_den hs H
  have cheap {x} (h : Price 0 x) : Price 0 (s.denOptic H ^ 1 * x) := by
    rw [pow_one]; exact priceMul d h
  let g : Unit → _ := fun _ => metric (R := K) 1
  let p := fun _ : Unit => Gen.momenta 1 s.velocity s.w
  have ha : Tree.Across (rules _ d) H g g p p := by
    constructor
    · intro a b
      apply cheap
      dsimp only [g]
      rw [rosen_metric, ← map_eta K.real]
      exact Price.real _
    · apply cheap
      dsimp only [g]
      rw [rosen_metric, ← map_det K.real _ _ (map_eta _), ← map_inv₀]
      exact Price.real _
    · unfold g
      rw [rosen_metric]
      change Price 0 (_ ^ 0 * _)
      rw [← map_det K.real _ _ (map_eta _), ← map_inv₀, ← map_mul, pow_zero, one_mul]
      exact Price.real _
    · intro i _ a
      apply cheap
      dsimp only [p]
      rw [s.momenta, Pi.smul_apply, smul_eq_mul, ← (maps_indets s).p, ← (maps_indets s).w,
        ← map_mul]
      exact pricePoly hs _
  let y := fun _ : Unit => Gen.basis 1 1 s.velocity 0
  let u := fun _ : Unit => gauge (1 : K)
  refine ha.acrossOptic (h := y) (h' := y) ?_ ?_ (u := u) (u' := u) ?_ ?_ h
  · intro i _ a b
    exact cheap (price_basis hs 0 i a b)
  · intro I hi _ hn
    change Price 0 (_ ^ 1 * (Tree.sq _ _)⁻¹)
    rw [pow_one, s.momenta_sq, ← (maps_indets s).denOptic, ← (maps_indets s).square]
    exact quotient hs _ _ (dvd_square H I hi hn)
  · intro a
    exact cheap (price_ray _)
  · intro I _ hi hn a
    change Price 0 (_ ^ 1 * Tree.ray _ _ _ a)
    rw [s.momenta_ray, Pi.smul_apply, smul_eq_mul, pow_one, ← mul_assoc,
      ← (maps_indets s).denOptic, ← (maps_indets s).long]
    exact priceMul (quotient hs _ _ (dvd_long H I hi hn)) (price_ray _)

section
omit [Zoom] hs

open Elastic.Symbol.Sample

lemma pair {R : Type} [CommRing R] [Algebra ℚ R] (t : Sample L R) (i j : L) (h : i ≠ j) :
    t.long {i} ∣ t.square {i,j} := by
  have e : t.p j ⬝ᵥ t.k j = 0 := by
    simp [dotProduct, Fin.sum_univ_four, p, k, cost]
    have HH : 2 * (EE.half : R) = 1 := by
      simpa only [EE.half, map_mul, map_ofNat, map_one] using
        congrArg (algebraMap ℚ R) (show 2 * 2⁻¹ = (1 : ℚ) by norm_num)
    linear_combination -(t.z j ^ 2 + t.x j ^ 2) * HH
  rw [long, Finset.sum_singleton, square, moment,
    Finset.sum_insert (by simpa using h), Finset.sum_singleton]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, eta_p,
    add_dotProduct, smul_dotProduct, dotProduct_add, dotProduct_smul, smul_eq_mul, e, mul_zero, add_zero]
  exact dvd_add (dvd_mul_right ..) (dvd_mul_of_dvd_right (dvd_mul_right ..) _)

lemma dvd_tiny (h : 2 ≤ H.card) (I : Finset L) (hi : I ⊂ H) (hn : 1 ≤ I.card) :
    (indets L).long I ∣ (indets L).denOptic H := by
  rcases hn.eq_or_lt with e|e
  · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp e.symm
    have hm := Finset.singleton_subset_iff.mp hi.1
    obtain ⟨j,hj⟩ := (Finset.card_pos (s := H.erase i)).mp (by rw [Finset.card_erase_of_mem hm]; omega)
    obtain ⟨hne,hj'⟩ := Finset.mem_erase.mp hj
    exact (pair _ i j hne.symm).trans (dvd_square H {i,j}
      (by simp [Finset.insert_subset_iff, hm,hj']) (by simp [hne.symm]))
  · exact dvd_long H I hi e

end

variable [Fintype L]

structure Lit (s : Sample L K) (H : Finset L) (p : ℝ) : Prop where
  voltage : Price (-p) (s.optic H 0) ∧ Low p (s.optic H 0)
  tiny (I) (hi : I ⊂ H) (hn : 1 ≤ I.card) : Low p (s.long I)
  sq (I) (hi : I ⊆ H) (hn : 2 ≤ I.card) : Low p (s.square I)

omit hs in
lemma low_factor {p : ℝ} {x y : K} (h : Low p (x*y)) (g : Price 0 y) : Low p x :=
  fun e => h (by simpa only [add_zero] using e.mul_price g)

lemma light [Tree.Theory] [Quill] (h : 2 ≤ H.card) {p : ℝ}
    (test : Low p (aeval s (Quill.optic H 0))) : Lit s H p := by
  rw [Quill.eval_optic s H _ h, pow_mul, sq, mul_assoc] at test
  have strip := stripped hs H h
  have den := low_factor test strip
  have factor (f : Poly L) (hf : f ∣ (indets L).denOptic H) : Low p (aeval s f) := by
    obtain ⟨g,e⟩ := dvd_pow hf (show Tree.fee H ≠ 0 by unfold Tree.fee; positivity)
    rw [← (maps_indets s).denOptic, ← map_pow, e, map_mul] at den
    exact low_factor den (pricePoly hs g)
  constructor
  · constructor
    · simpa only [zero_sub, mul_div_cancel_left₀ _ den.ne_zero] using strip.div den
    · rw [← mul_assoc, mul_comm] at test
      have dp : Price 0 (s.denOptic H ^ Tree.fee H) := by
        simpa only [mul_zero] using (price_den hs H).pow (Tree.fee H)
      exact low_factor test (priceMul dp dp)
  · intro I hi hn
    rw [← (maps_indets s).long]
    exact factor _ (dvd_tiny H h I hi hn)
  · intro I hi hn
    rw [← (maps_indets s).square]
    exact factor _ (dvd_square H I hi hn)

end Fiber

variable [Request] [Design] [Forecast] {b : Book}

omit [Request] [Design] [Forecast] [Zoom] in
public theorem side_size (e : Dim) (k : Fin 2) : 2 ≤ (side e k).card := by
  have := e.big
  rw [side]
  split
  · rw [Dim.card_half]
    omega
  · rw [Finset.card_compl, Dim.card_half]
    simp only [Dim.Part, ZMod.card]
    omega

variable [FrameTheory] {a : Atlas b} {c : a.Cell} {d : Date b.page} {p : Pixel b.page}

public theorem flock_price {r} {s : Sprite b r} {o tests}
    (hr : a.Record s o tests) (hn : 0 ≤ b.narrow)
    (hw : a.works c (.star d p)) (i) : Price 0 (flock a c d p i) := by
  rcases i with ⟨j,i⟩
  let v := (Node.root (Job.star d p)).ray j
  have t := (hr.turf hw).line (r := v) rfl
  fin_cases i
  · exact t.x
  · exact t.z.mono hn
  · exact (hr.line v hw).pilot

variable [Quill] [TestLaw]

lemma test {r} {s : Sprite b r} {o tests}
    (hr : a.Record s o tests) (ho : o.star = slide)
    (hw : a.works c (.star d p)) (k) :
    Low (b.i 9) (aeval (flock a c d p) (Quill.optic (side dims k) 0)) := by
  have t : o.star.Tuned b (flock a c d p) := (hr.prepared (.root (.star d p)) hw).tuned
  rw [ho] at t
  have h := TestLaw.low _ _ t k
  rw [slide, eval_map] at h
  exact h

public theorem calibrated [Tree.Theory] {r} {s : Sprite b r} {o tests}
    (hr : a.Record s o tests) (ho : o.star = slide)
    (hn : 0 ≤ b.narrow) (hw : a.works c (.star d p)) : Filament a c d p :=
  let lamps k := Fiber.light (flock_price hr hn hw) _ (side_size _ k) (test hr ho hw k)
  ⟨fun k => (lamps k).voltage, fun k I pos sub => (lamps k).tiny I sub pos,
    fun k I pos sub => (lamps k).sq I sub pos⟩

variable (d p)

omit [FrameTheory] [Quill] [TestLaw] in
public theorem flock_lifts (h : a.Readable) (i) : Lifts (fun c => flock a c d p i) := by
  rcases i with ⟨j,i⟩
  let v := (Node.root (Job.star d p)).ray j
  fin_cases i
  · exact h.vX.apply v
  · exact h.vZ.apply v
  · exact h.pilot.apply v

public theorem spark_lifts {r} {s : Sprite b r} {o tests}
    (hr : a.Record s o tests) (ho : o.star = slide) (k) :
    LiftsOn (fun c => spark a c d p k) {c | a.works c (.star d p)} := by
  let H := side dims k
  let D := (indets Part).denOptic H ^ (Tree.fee H * 2)
  let E := Quill.optic H 0
  let ev (c) := aeval (R := ℝ) (flock a c d p)
  have lift (f : Poly Part) :
      LiftsOn (fun c => ev c f) {c | a.works c (.star d p)} := by
    unfold ev
    induction f using MvPolynomial.induction_on with
    | C x => simp only [aeval_C]; exact .const _
    | add _ _ h g => simp only [map_add]; exact h.add g
    | mul_X _ i h =>
      simp only [map_mul, aeval_X]
      exact h.mul ((flock_lifts d p hr.read i).mono (Set.subset_univ _))
  have eqn (c) : ev c E = ev c D * spark a c d p k := by
    unfold D E ev
    rw [map_pow, (maps_indets _).denOptic, Quill.eval_optic _ _ _ (side_size _ _)]
    rfl
  have good (c) (hw : a.works c (.star d p)) : ev c D ≠ 0 := by
    have h : ev c E ≠ 0 := (test hr ho hw k).ne_zero
    rw [eqn] at h
    exact left_ne_zero_of_mul h
  exact ((lift E).div (lift D) good).congr fun c hw =>
    (div_eq_iff (good c hw)).mpr ((eqn c).trans (mul_comm ..))

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave
