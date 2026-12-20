module
public import OAI.NumberTheory.BSD.RADCOM.C04.Search.Gauss
public import OAI.NumberTheory.HeckeWeil.M.Gauss.Reader

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Find

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.HeckeWeil.M.Gauss OAI.NumberTheory.ShaFiniteness Set MeasureTheory

universe u
section
variable {Y : Type u} [Flags Y] {K : Type*}

/-- Interpreting cut expressions as events. -/
inductive Reads (G : K → Y) (q : Set K) : Obj Y → Set (Sample K) → Prop
  | bot : Reads G q ⊥ ∅
  | top : Reads G q ⊤ univ
  | inf {U V s t} : Reads G q U s → Reads G q V t → Reads G q (U ⊓ V) (s ∩ t)
  | sup {U V s t} : Reads G q U s → Reads G q V t → Reads G q (U ⊔ V) (s ∪ t)
  | cut {x} (hx : x ∈ q) (t : ℝ) : Reads G q (OAI.NumberTheory.HeckeWeil.AR.cut (G x) t) {ω | t ≤ ω x}

/-- Gaussian model of lift scores on a set of keys.
Lives on the product space indexed by all possible keys,
but with covariance and mass formulas required only on the given ones. -/
structure Plane (G : K → Y) extends Model K where
  keys : Set K
  cov {x y} : x ∈ keys → y ∈ keys → toModel.c (coord x) (coord y) = pair (G x) (G y)
  mass {U s} : Reads G keys U s → len U = P.real s

variable {G : K → Y} {q : Set K}

lemma Reads.meas {U s} (r : Reads G q U s) : MeasurableSet s := by
  induction r with
  | bot => exact .empty
  | top => exact .univ
  | inf _ _ a b => exact a.inter b
  | sup _ _ a b => exact a.union b
  | cut => exact measurableSet_le measurable_const (measurable_pi_apply _)

lemma Plane.exists_eq [CutAPI.{u}] [ScoreAPI.{u}] (one : total (Obj Y) = 1)
    (f : ConeFlat (G '' q))
    (g : ∀ x t, len (cut (G x) t) =
      (ProbabilityTheory.gaussianReal 0 (size (G x) ^ 2).toNNReal).real (Ici t)) :
    ∃ W : Plane G, W.keys = q := by
  classical
  obtain ⟨R, sub, m⟩ := f.exists_max
  obtain ⟨μ, L⟩ := m.scores
  have := L.finite
  have : IsProbabilityMeasure μ :=
    ⟨by simpa [← total_obj, one] using congrArg ENNReal.ofReal L.mass⟩
  have ac : ∀ {x}, x ∈ q → G x ∈ R := fun {x} hx => sub ⟨x, hx, rfl⟩
  -- Coordinates off `q` use a key lifting to zero.
  obtain ⟨z, hz, hz'⟩ := f.zero_mem
  let p x := if x ∈ q then x else z
  have into x : p x ∈ q := by by_cases h : x ∈ q <;> simp [p, h, hz]
  have fix x (hx : x ∈ q) : p x = x := ite_eq_left hx
  let r (ω : Sample Y) x := ω (G (p x))
  have mr : Measurable r := by unfold r; fun_prop
  have read : ∀ {U s}, Reads G q U s → ind U ∈ R ∧ seen U =ᵐ[μ] r ⁻¹' s := by
    intro _ _ h
    induction h with
    | bot => exact ⟨m.patch.bot_mem, L.seen_bot⟩
    | top => exact ⟨m.patch.top_mem, L.seen_top⟩
    | inf _ _ a b =>
      exact ⟨m.patch.inf_mem a.1 b.1, (L.seen_inf a.1 b.1).trans (a.2.inter b.2)⟩
    | sup _ _ a b =>
      exact ⟨m.patch.sup_mem a.1 b.1, (L.seen_sup a.1 b.1).trans (a.2.union b.2)⟩
    | @cut x hx t =>
      refine ⟨m.cut_mem (ac hx) t, ?_⟩
      change _ =ᵐ[μ] {ω | t ≤ ω (G (p x))}
      rw [fix x hx]; exact L.seen_cut (ac hx) _
  let P := μ.map r
  have : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (Measure.map _ _))
  have mass : ∀ {U s}, Reads G q U s → len U = P.real s := by
    intro U s h
    have a := L.measure_seen (read h).1
    rw [measureReal_congr (read h).2, one_mul] at a
    rw [← a]
    simp [P, Measure.real, Measure.map_apply mr h.meas]
  -- Joint Gaussian.
  have normal : ∀ X : RV K, Centered P X := by
    refine Model.cone ?_ ⟨z, ?_⟩ ?_ ?_
    · intro i
      refine Centered.of_law (v := (size (G (p i)) ^ 2).toNNReal)
        ⟨(measurable_pi_apply i).aemeasurable, ?_⟩
      apply Measure.ext_of_Ici
      intro t
      rw [Measure.map_apply (measurable_pi_apply i) measurableSet_Ici]
      have e : len (OAI.NumberTheory.HeckeWeil.AR.cut (G (p i)) t) = P.real {ω | t ≤ ω i} := by
        rw [mass (.cut (into i) t)]
        simp only [P, Measure.real, Measure.map_apply mr
          (measurableSet_le measurable_const (measurable_pi_apply _))]
        change _ = (μ {ω | t ≤ ω (G (p i))}).toReal
        simp [preimage, r, fix _ (into i)]
      rw [g] at e
      simpa using! congrArg ENNReal.ofReal e.symm
    · apply (ae_map_iff mr.aemeasurable
        (measurableSet_eq_fun (measurable_pi_apply _) measurable_const)).mpr
      simpa only [r, fix _ hz, hz'] using L.ae_zero
    · intro i j
      obtain ⟨k, hk, hk'⟩ := f.cadd_mem (mem_image_of_mem _ (into i)) (mem_image_of_mem _ (into j))
      refine ⟨k, ?_⟩
      rw [show P = μ.map r from rfl, ae_map_iff mr.aemeasurable
        (measurableSet_eq_fun (by fun_prop) (by fun_prop))]
      simp only [r, fix k hk, hk']
      exact L.ae_cadd (ac (into i)) (ac (into j))
    · intro i t ht
      obtain ⟨k, hk, hk'⟩ := f.dil_mem (mem_image_of_mem _ (into i)) t
      refine ⟨k, ?_⟩
      rw [show P = μ.map r from rfl, ae_map_iff mr.aemeasurable
        (measurableSet_eq_fun (by fun_prop) (by fun_prop))]
      simp only [r, fix k hk, hk']
      exact L.ae_dil (ac (into i)) ht
  let M : Model K := ⟨P, inferInstance, normal⟩
  refine ⟨⟨M, q, ?_, mass⟩, rfl⟩
  intro x y hx hy
  rw [← Model.moment_eq]
  change (∫ ω, ω x * ω y ∂(μ.map r)) = _
  rw [integral_map mr.aemeasurable (by fun_prop)]
  simp only [r, fix x hx, fix y hy]
  rw [L.integral_mul (ac hx) (ac hy), one_mul]

variable (W : Plane G)

/-- Transfer event probabilities on shared keys. -/
lemma Plane.agree (V : Plane G) {s} (hw : q ⊆ W.keys) (hv : q ⊆ V.keys)
    (m : MeasurableSet[fields q] s) : W.P.real s = V.P.real s :=
  W.toModel.agree V.toModel (fun i : q => coord i.val)
    (fun i j => (W.cov (hw i.2) (hw j.2)).trans (V.cov (hv i.2) (hv j.2)).symm) m

lemma Reads.fsup {ι : Type*} (s : Finset ι) (U : ι → Obj Y) (a : ι → Set (Sample K))
    (h : ∀ i ∈ s, Reads G q (U i) (a i)) :
    Reads G q (s.sup U) (⋃ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (show Reads G q ⊥ ∅ from .bot)
  | @insert i s _ ih =>
    rw [Finset.sup_insert, Finset.set_biUnion_insert]
    exact .sup (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

lemma Plane.gap_mass {U V s t} (a : Reads G W.keys U s) (b : Reads G W.keys V t) :
    gap U V = W.P.real (s \ t) := by
  rw [gap_eq, W.mass a, W.mass (.inf a b)]
  exact (sub_eq_iff_eq_add').mpr (measureReal_inter_add_sdiff b.meas).symm

/-- Variance uses square norm. -/
lemma Plane.var {x} (hx : x ∈ W.keys) :
    W.c (coord x) (coord x) = size (G x) ^ 2 := by rw [W.cov hx hx, pair_self]

lemma Plane.dist_sq {x y} (hx : x ∈ W.keys) (hy : y ∈ W.keys) :
    W.c (coord x - coord y) (coord x - coord y) = dist (G x) (G y) ^ 2 := by
  rw [Model.c_sub_left, Model.c_sub_right, Model.c_sub_right, W.cov hx hx,
    W.cov hx hy, W.cov hy hx, W.cov hy hy, OAI.NumberTheory.HeckeWeil.AR.pair_comm (G y) (G x),
    pair_self, pair_self, dist_sq_eq]
  ring

variable {ι : Type*} [Finite ι]

lemma Reads.iSup {U : ι → Obj Y} {s : ι → Set (Sample K)}
    (h : ∀ i, Reads G q (U i) (s i)) : Reads G q (⨆ i, U i) (⋃ i, s i) := by
  let := Fintype.ofFinite ι
  simpa [Finset.sup_univ_eq_iSup] using Reads.fsup Finset.univ U s (fun i _ => h i)

lemma Plane.hit {x : ι → K} (hx : ∀ i, x i ∈ W.keys) (t : ι → ℝ) :
    len (⨆ i, cut (G (x i)) (t i)) = W.P.real {ω | ∃ i, t i ≤ ω (x i)} := by
  rw [ofPred_exists]
  exact W.mass (.iSup fun i => .cut (hx i) (t i))

lemma Plane.hit_eq {x : ι → K} (hx : ∀ i, x i ∈ W.keys) (t : ι → ℝ)
    {κ : Type*} (M : Model κ) (X : ι → RV κ)
    (c : ∀ i j, M.c (X i) (X j) = pair (G (x i)) (G (x j))) :
    len (⨆ i, cut (G (x i)) (t i)) = M.P.real {ω | ∃ i, t i ≤ X i ω} := by
  have m : MeasurableSet {z : ι → ℝ | ∃ i, t i ≤ z i} := by
    rw [ofPred_exists]
    exact .iUnion fun i => measurableSet_le measurable_const (measurable_pi_apply i)
  rw [W.hit hx]
  exact congrArg ENNReal.toReal ((W.families M (coord <| x ·) X
    (fun i j => by rw [W.cov (hx i) (hx j), c])).measure_mem_eq m)

end

variable [FlagTheory.{u}] {L R : Type u} [RankLat L] [RankLat R]

namespace IsGauss

variable {G : F L → F R} (h : IsGauss G) {s : Set (F L)}
include h

lemma plane (f : ConeFlat s) : ∃ W : Plane G, W.keys = s :=
  Plane.exists_eq h.two (f.image h.zero h.sim)
    (fun x t => by rw [h.tail, h.map_size])

lemma plane_two (x y) : ∃ W : Plane G, x ∈ W.keys ∧ y ∈ W.keys := by
  obtain ⟨s, f, hx, hy⟩ := exists_maxFlat_pair x y
  obtain ⟨W, rfl⟩ := h.plane f.flat
  exact ⟨W, hx, hy⟩

lemma cov (W : Plane G) {x y} (hx : x ∈ W.keys) (hy : y ∈ W.keys) :
    W.c (coord x) (coord y) = pair x y := by rw [W.cov hx hy, h.map_pair]

lemma hit_eq (f : ConeFlat s)
    {ι : Type*} [Finite ι] {x : ι → F L} (hx : ∀ i, x i ∈ s) (t : ι → ℝ)
    {κ : Type*} (M : Model κ) (X : ι → RV κ)
    (c : ∀ i j, M.c (X i) (X j) = pair (x i) (x j)) :
    len (⨆ i, cut (G (x i)) (t i)) = M.P.real {ω | ∃ i, t i ≤ X i ω} := by
  obtain ⟨W, rfl⟩ := h.plane f
  exact W.hit_eq hx t M X (fun i j => (c i j).trans (h.map_pair _ _).symm)

end IsGauss

namespace Tape

open scoped BigOperators

variable {ι : Type*} [Fintype ι] (T : Tape L R ι)

lemma size_sq (x) : size (T.lift x) ^ 2 = 𝔼 i, size (x i) ^ 2 := by
  simpa only [T.zero, Pi.zero_apply, dist_origin] using T.metric x 0

lemma map_pair (x y) : pair (T.lift x) (T.lift y) = 𝔼 i, pair (x i) (y i) := by
  simp only [pair, T.metric, T.size_sq, ← Finset.expect_div,
    Finset.expect_sub_distrib, Finset.expect_add_distrib]

lemma map_cadd (x y : ι → F L) :
    T.lift (fun i => cadd (x i) (y i)) = cadd (T.lift x) (T.lift y) := by
  apply eq_cadd
  apply le_of_eq
  simp only [T.map_pair, T.size_sq, Finset.mul_expect, ← Finset.expect_add_distrib]
  refine Finset.expect_congr rfl fun i _ => ?_
  rw [size_sq_cadd, OAI.NumberTheory.HeckeWeil.AR.pair_comm (x i) (cadd _ _), pair_cadd_left,
    OAI.NumberTheory.HeckeWeil.AR.pair_comm (y i) (cadd _ _), pair_cadd_right]
  ring

lemma map_dil (x : ι → F L) (t) : T.lift (fun i => dil t (x i)) = dil t (T.lift x) := by
  rcases le_total t 0 with h|h
  · simp only [dil_nonpos h]
    exact T.zero
  apply eq_of_pair <;>
    simp only [size_dil h, mul_pow, T.size_sq, pair_dil_right h, T.map_pair, pair_dil_left h,
      pair_self, Finset.mul_expect, ← mul_assoc, ← sq, le_refl]

lemma plane (one : total R = 1) {s : ι → Set (F L)} (f : ∀ i, ConeFlat (s i)) :
    ∃ W : Plane T.lift, W.keys = {x | ∀ i, x i ∈ s i} := by
  refine Plane.exists_eq one ?_ T.tail
  constructor
  · exact ⟨0, fun i => (f i).zero_mem, T.zero⟩
  · rintro _ ⟨x, hx, rfl⟩ t
    exact ⟨_, fun i => (f i).dil_mem (hx i) t, T.map_dil x t⟩
  · rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨_, fun i => (f i).cadd_mem (hx i) (hy i), T.map_cadd x y⟩
  · rintro _ _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ⟨z, hz, rfl⟩
    rw [← T.map_cadd, T.map_pair, T.map_pair, T.map_pair, ← Finset.expect_add_distrib]
    exact Finset.expect_congr rfl fun i _ => (f i).linear (hx i) (hy i) (hz i)

lemma cov (W : Plane T.lift) {x y} (hx : x ∈ W.keys) (hy : y ∈ W.keys) :
    W.c (coord x) (coord y) = 𝔼 i, pair (x i) (y i) := by rw [W.cov hx hy, T.map_pair]

end Tape

end OAI.NumberTheory.BSD.RADCOM.Find
