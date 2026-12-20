module
public import OAI.NumberTheory.BSD.C04.G.S.Lift
public import OAI.NumberTheory.HeckeWeil.M.Gauss.Reader

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C04.G

open ShaFiniteness HeckeWeil.AR HeckeWeil.M.Gauss MeasureTheory ProbabilityTheory Set

variable {L J : Type*} [RankLat L] [RankLat J]

section
variable {K : Type*}

/-- Interpreting cut expressions as events. -/
inductive Reads (G : K → F J) (q : Set K) : J → Set (Sample K) → Prop
  | bot : Reads G q ⊥ ∅
  | top : Reads G q ⊤ univ
  | inf {U V s t} : Reads G q U s → Reads G q V t → Reads G q (U ⊓ V) (s ∩ t)
  | sup {U V s t} : Reads G q U s → Reads G q V t → Reads G q (U ⊔ V) (s ∪ t)
  | cut {x} (hx : x ∈ q) (t : ℝ) : Reads G q (HeckeWeil.AR.cut (G x) t) {ω | t ≤ ω x}

/-- Gaussian model of lift scores. The model
lives on the product space indexed by all parameters but we ask for covariance
and mass formulas only on the specified set `q` of keys. -/
structure Plane (G : K → F J) (q : Set K) extends Model K where
  cov {x y} : x ∈ q → y ∈ q → toModel.c (coord x) (coord y) = pair (G x) (G y)
  mass {U s} : Reads G q U s → len U = P.real s

variable {G : K → F J} {q : Set K}

lemma Reads.meas {U s} (r : Reads G q U s) : MeasurableSet s := by
  induction r with
  | bot => exact .empty
  | top => exact .univ
  | inf _ _ a b => exact a.inter b
  | sup _ _ a b => exact a.union b
  | cut => exact measurableSet_le measurable_const (measurable_pi_apply _)

/-- Build a plane for any assignment of Gaussian scores forming a cone flat. -/
lemma Plane.nonempty (rank : total J = 1) (f : ConeFlat (G '' q))
    (normal : ∀ x ∈ q, ∀ t, len (cut (G x) t) =
      (gaussianReal 0 (Real.toNNReal (size (G x) ^ 2))).real (Ici t)) :
    Nonempty (Plane G q) := by
  classical
  obtain ⟨R, sub, m⟩ := f.exists_max
  obtain ⟨μ, L⟩ := m.scores
  have := L.finite
  have : IsProbabilityMeasure μ :=
    ⟨by simpa [rate_F, rank] using congrArg ENNReal.ofReal L.mass⟩
  have ac : ∀ {x}, x ∈ q → G x ∈ R := fun {x} hx => sub ⟨x, hx, rfl⟩
  -- Coordinates off `q` use a zero key.
  obtain ⟨z, hz, hz'⟩ := f.zero_mem
  let p x := if x ∈ q then x else z
  have into x : p x ∈ q := by by_cases h : x ∈ q <;> simp [p, h, hz]
  have fix x (hx : x ∈ q) : p x = x := ite_eq_left hx
  let r (ω : Sample (F J)) x := ω (G (p x))
  have mr : Measurable r := by unfold r; fun_prop
  have read : ∀ {U s}, Reads G q U s → indic U ∈ R ∧ seen (X := F J) U =ᵐ[μ] r ⁻¹' s := by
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
  have : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff mr.aemeasurable).mpr inferInstance
  have mass : ∀ {U s}, Reads G q U s → len U = P.real s := by
    intro U s h
    have a := L.measure_seen (read h).1
    rw [measureReal_congr (read h).2, one_mul] at a
    rw [← a]
    simp [P, Measure.real, Measure.map_apply mr h.meas]
  -- Joint Gaussian.
  have joint : ∀ X : RV K, Centered P X := by
    refine Model.cone ?_ ⟨z, ?_⟩ ?_ ?_
    · intro i
      refine Centered.of_law (v := (size (G (p i)) ^ 2).toNNReal)
        ⟨(measurable_pi_apply i).aemeasurable, ?_⟩
      apply Measure.ext_of_Ici
      intro t
      rw [Measure.map_apply (measurable_pi_apply i) measurableSet_Ici]
      have e : len (HeckeWeil.AR.cut (G (p i)) t) = P.real {ω | t ≤ ω i} := by
        rw [mass (.cut (into i) t)]
        simp only [P, Measure.real, Measure.map_apply mr
          (measurableSet_le measurable_const (measurable_pi_apply _))]
        change _ = (μ {ω | t ≤ ω (G (p i))}).toReal
        simp [preimage, r, fix _ (into i)]
      rw [normal _ (into i)] at e
      simpa using! congrArg ENNReal.ofReal e.symm
    · apply (ae_map_iff mr.aemeasurable
        (measurableSet_eq_fun (measurable_pi_apply _) measurable_const)).mpr
      simpa only [r, fix _ hz, hz'] using L.ae_zero
    · intro i j
      obtain ⟨x, hx, hx'⟩ := f.cadd_mem ⟨p i, into i, rfl⟩ ⟨p j, into j, rfl⟩
      refine ⟨x, ?_⟩
      rw [show P = μ.map r from rfl, ae_map_iff mr.aemeasurable
        (measurableSet_eq_fun (by fun_prop) (by fun_prop))]
      simp only [r, fix _ hx, hx']
      exact L.ae_cadd (ac (into i)) (ac (into j))
    · intro i t ht
      obtain ⟨x, hx, hx'⟩ := f.dil_mem ⟨p i, into i, rfl⟩ t
      refine ⟨x, ?_⟩
      rw [show P = μ.map r from rfl, ae_map_iff mr.aemeasurable
        (measurableSet_eq_fun (by fun_prop) (by fun_prop))]
      simp only [r, fix _ hx, hx']
      exact L.ae_dil (ac (into i)) ht
  let M : Model K := ⟨P, inferInstance, joint⟩
  refine ⟨⟨M, ?_, mass⟩⟩
  intro x y hx hy
  rw [← Model.moment_eq]
  change (∫ ω, ω x * ω y ∂(μ.map r)) = _
  rw [integral_map mr.aemeasurable (by fun_prop)]
  simp only [r, fix x hx, fix y hy]
  rw [L.integral_mul (ac hx) (ac hy), one_mul]

variable (W : Plane G q)

/-- Transfer event probabilities on shared keys. -/
lemma Plane.agree {q' d : Set K} (V : Plane G q') {s} (hw : d ⊆ q) (hv : d ⊆ q')
    (m : MeasurableSet[fields d] s) : W.P.real s = V.P.real s :=
  W.toModel.agree V.toModel (fun i : d => coord i.val)
    (fun i j => (W.cov (hw i.2) (hw j.2)).trans (V.cov (hv i.2) (hv j.2)).symm) m

lemma Reads.fsup {ι : Type*} (s : Finset ι) (U : ι → J) (a : ι → Set (Sample K))
    (h : ∀ i ∈ s, Reads G q (U i) (a i)) :
    Reads G q (s.sup U) (⋃ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (show Reads G q ⊥ ∅ from .bot)
  | @insert i s _ ih =>
    rw [Finset.sup_insert, Finset.set_biUnion_insert]
    exact .sup (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

lemma Plane.gap_mass {U V s t} (a : Reads G q U s) (b : Reads G q V t) :
    gap U V = W.P.real (s \ t) := by
  rw [gap_eq, W.mass a, W.mass (.inf a b)]
  exact (sub_eq_iff_eq_add').mpr (measureReal_inter_add_sdiff b.meas).symm

/-- Variance uses square norm. -/
lemma Plane.var {x} (hx : x ∈ q) :
    W.c (coord x) (coord x) = size (G x) ^ 2 := by rw [W.cov hx hx, pair_self]

lemma Plane.dist_sq {x y} (hx : x ∈ q) (hy : y ∈ q) :
    W.c (coord x - coord y) (coord x - coord y) = dist (G x) (G y) ^ 2 := by
  rw [Model.c_sub_left, Model.c_sub_right, Model.c_sub_right, W.cov hx hx,
    W.cov hx hy, W.cov hy hx, W.cov hy hy, HeckeWeil.AR.pair_comm (G y) (G x),
    pair_self, pair_self, dist_sq_eq]
  ring

end

section
variable {G : F L → F J} {q : Set (F L)}

lemma IsoGauss.plane (h : IsoGauss G) (hq : ConeFlat q) : Nonempty (Plane G q) :=
  Plane.nonempty h.rank (hq.image h.zero h.sim)
    (fun _ _ _ => by rw [h.size_eq, h.tail])

lemma IsoGauss.two (h : IsoGauss G) (x y) :
    ∃ q, x ∈ q ∧ y ∈ q ∧ Nonempty (Plane G q) := by
  obtain ⟨q, f, hx, hy⟩ := exists_maxFlat_pair x y
  exact ⟨q, hx, hy, h.plane f.flat⟩

lemma Plane.cov_simple (W : Plane G q) (h : IsoGauss G) {x y} (hx : x ∈ q) (hy : y ∈ q) :
    W.c (coord x) (coord y) = pair x y := by
  rw [W.cov hx hy, h.pair_eq]

lemma Plane.var_simple (W : Plane G q) (h : IsoGauss G) {x} (hx : x ∈ q) :
    W.c (coord x) (coord x) = size x ^ 2 := by
  rw [W.var hx, h.size_eq]

lemma Plane.dist_sq_simple (W : Plane G q) (h : IsoGauss G)
    {x y} (hx : x ∈ q) (hy : y ∈ q) :
    W.c (coord x - coord y) (coord x - coord y) = dist x y ^ 2 := by
  rw [W.dist_sq hx hy, h.dist_eq]

end

section
variable {r : ℕ} {G : (Fin r → F L) → F J}

lemma IsoGaussPi.plane (h : IsoGaussPi G) {q : Fin r → Set (F L)} (hq : ∀ i, ConeFlat (q i)) :
    Nonempty (Plane G {x | ∀ i, x i ∈ q i}) :=
  Plane.nonempty h.rank (h.cone hq)
    (fun _ _ _ => by rw [h.size_sq, h.tail])

lemma Plane.cov_pi {q} (W : Plane G q) (h : IsoGaussPi G)
    {x y} (hx : x ∈ q) (hy : y ∈ q) :
    W.c (coord x) (coord y) = (∑ i, pair (x i) (y i)) / r := by
  rw [W.cov hx hy, h.pair_eq]

end

end OAI.NumberTheory.BSD.C04.G
