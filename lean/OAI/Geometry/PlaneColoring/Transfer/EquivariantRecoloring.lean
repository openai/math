module

public import OAI.Geometry.PlaneColoring.Transfer.AvailableColors
public import OAI.Geometry.PlaneColoring.StationaryLaw

/-!
An equivariant recolouring sweep. At each stage we have an open region
and a colour to avoid; regions avoid unit pairs and are periodic for
the stationarity lattice; each colour's regions cover the plane.
-/

@[expose] public section

noncomputable section
open _root_.MeasureTheory Filter _root_.Topology Set

namespace OAI.Geometry.PlaneColoring.Transfer

open EuclideanFiveColor (spatialSupport)

open TopologicalSpace
open scoped Classical

def listPair : ℕ → ℂ × Fin 6 := denseSeq _
def target (n : ℕ) := (listPair n).2

def zone (n : ℕ) : Set ℂ :=
  ⋃ z : Site, Metric.ball ((listPair n).1 + Site.vec z) (1/2)

lemma zone_open (n) : IsOpen (zone n) := isOpen_iUnion fun _ => Metric.isOpen_ball

lemma zone_period (n : ℕ) (x : ℂ) (z : Site) :
    x + Site.vec z ∈ zone n ↔ x ∈ zone n := by
  simp only [zone, mem_iUnion, Metric.mem_ball]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w - z, ?_⟩
    rwa [map_sub, ← add_sub_assoc, ← dist_add_right _ _ (Site.vec z), sub_add_cancel]
  · rintro ⟨w, hw⟩
    refine ⟨w + z, ?_⟩
    rwa [map_add, ← add_assoc, dist_add_right]

lemma zone_cover (x : ℂ) (i : Fin 6) : ∃ n, x ∈ zone n ∧ target n = i := by
  have ho : IsOpen (Metric.ball x (1/2) ×ˢ {i}) :=
    Metric.isOpen_ball.prod (isOpen_discrete _)
  obtain ⟨_, ⟨hx, hi⟩, n, rfl⟩ := (denseRange_denseSeq _).inter_open_nonempty _ ho
    ⟨(x,i), Metric.mem_ball_self (by norm_num), rfl⟩
  refine ⟨n, mem_iUnion.mpr ⟨0, ?_⟩, hi⟩
  rw [map_zero, add_zero, Metric.mem_ball, dist_comm]
  exact hx

lemma zone_avoids {n : ℕ} {x y : ℂ} (hx : x ∈ zone n) (hy : y ∈ zone n) :
    dist x y ≠ 1 := by
  obtain ⟨z, hz⟩ := mem_iUnion.mp hx
  obtain ⟨w, hw⟩ := mem_iUnion.mp hy
  rw [Metric.mem_ball] at hz hw
  intro e
  by_cases h : z = w
  · subst w
    linarith [dist_triangle_right x y ((listPair n).1 + Site.vec z)]
  · have ht := dist_triangle4 ((listPair n).1 + Site.vec z) x y
      ((listPair n).1 + Site.vec w)
    rw [dist_add_left, dist_comm _ x] at ht
    linarith [Site.dist_vec_lower h]

private def select (i j : Fin 6) (p : Fin 6 → Prop) : Fin 6 :=
  if h : ∃ k, i ≠ k ∧ p k then h.choose else j

/-- Try to avoid colour target n on zone n. -/
@[no_expose] def recolour (n : ℕ) (c : ℂ → Fin 6) (x : ℂ) : Fin 6 :=
  if x ∈ zone n then select (target n) (c x) (fun k => Available c k x) else c x

variable {c : ℂ → Fin 6} {n : ℕ} {x : ℂ}

lemma recolour_off (hx : x ∉ zone n) : recolour n c x = c x := ite_eq_right hx

lemma recolour_alt (hx : x ∈ zone n) (ha : Alternative c (target n) x) :
    target n ≠ recolour n c x := by
  unfold Alternative at ha
  rw [recolour, ite_eq_left hx, select, dite_eq_left ha]
  exact ha.choose_spec.1

lemma recolour_available (n : ℕ) (ha : Available c (c x) x) :
    Available c (recolour n c x) x := by
  unfold recolour select
  split_ifs with _ h
  · exact h.choose_spec.2
  · exact ha
  · exact ha

variable {A : Type*} [MeasurableSpace A] {C : A → ℂ → Fin 6}

lemma measurable_recolour (hC : Measurable (Function.uncurry C)) (n : ℕ) :
    Measurable (Function.uncurry fun a => recolour n (C a)) := by
  apply Measurable.ite ((zone_open n).measurableSet.preimage measurable_snd) _ hC
  have hm : Measurable (fun q : A × ℂ => fun i => Available (C q.1) i q.2) :=
    measurable_pi_iff.mpr fun i => measurableSet_setOfPred.mp
      (measurableSet_available (C := fun q : A × ℂ => C q.1)
        (hC.comp (measurable_fst.fst.prodMk measurable_snd)) measurable_snd i)
  exact (measurable_of_countable (Function.uncurry (select (target n)))).comp
    (hC.prodMk hm)

lemma measurable_recolour' (hc : Measurable c) (n : ℕ) : Measurable (recolour n c) :=
  (measurable_recolour (C := fun _ : ℂ => c) (hc.comp measurable_snd) n).comp
    (measurable_id.prodMk measurable_id)

lemma recolour_support (hc : Measurable c) (hw : Weak c) (n : ℕ) (i : Fin 6) :
    spatialSupport (recolour n c) i ⊆ spatialSupport c i :=
  spatialSupport_subset_of_ae_mem (measurable_recolour' hc n) (isClosed_spatialSupport c i)
    ((available_self_ae hc hw).mono fun _ ha hi => hi ▸ (recolour_available n ha).1)

lemma recolour_weak (hc : Measurable c) (hw : Weak c) (n : ℕ) : Weak (recolour n c) := by
  have h : ∀ᵐ p ∂edgeMeasure, recolour n c p.1 ≠ c (p.1 + step p.2) :=
    (Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun ((measurable_recolour' hc n).comp measurable_fst)
        (hc.comp edge_end.measurable)).compl).mpr
      ((available_self_ae hc hw).mono fun _ ha => (recolour_available n ha).2)
  filter_upwards [h, edge_flip.quasiMeasurePreserving.ae h] with p hp hp'
  by_cases hx : p.1 ∈ zone n
  · have hy : p.1 + step p.2 ∉ zone n :=
      fun hy => zone_avoids hx hy (by simp)
    rwa [recolour_off hy]
  · rw [recolour_off hx]
    simpa only [step_add_pi, ← sub_eq_add_neg, add_sub_cancel_right] using hp'.symm

lemma recolour_kills (hc : Measurable c) (hw : Weak c) (hx : x ∈ zone n) {t : ℝ}
    (ht : x + step t ∈ interior (spatialSupport c (target n))) :
    x ∉ spatialSupport (recolour n c) (target n) := by
  let U := zone n ∩ {y | y + step t ∈ interior (spatialSupport c (target n))}
  have hu : IsOpen U := (zone_open n).inter
    (isOpen_interior.preimage (continuous_id.add continuous_const))
  exact fun hx' => spatialSupport_subset_of_ae_mem (measurable_recolour' hc n) hu.isClosed_compl
    ((alternative_if_hits hc hw (target n)).mono fun _ ha he hy =>
      recolour_alt hy.1 (ha t hy.2) he.symm)
    hx' ⟨hx, ht⟩

section Shift

variable {d : ℂ → Fin 6} {v : ℂ}

private lemma support_shift_imp (hc : Measurable c) (hd : Measurable d)
    (h : ∀ x, d x = c (x+v)) (i : Fin 6) :
    spatialSupport d i ⊆ {x | x + v ∈ spatialSupport c i} :=
  spatialSupport_subset_of_ae_mem hd ((isClosed_spatialSupport c i).preimage (continuous_id.add continuous_const))
    (((measurePreserving_add_right volume v).quasiMeasurePreserving.ae
      (ae_mem_spatialSupport hc)).mono fun x hx hi => by
      rw [h x] at hi
      exact hi ▸ hx)

lemma support_shift (hc : Measurable c) (hd : Measurable d)
    (h : ∀ x, d x = c (x+v)) (i : Fin 6) (x : ℂ) :
    x ∈ spatialSupport d i ↔ x + v ∈ spatialSupport c i := by
  refine ⟨fun hx => support_shift_imp hc hd h i hx, fun hx => ?_⟩
  have h' (x) : c x = d (x + -v) := by simp [h]
  have : x + v + -v ∈ spatialSupport d i := support_shift_imp hd hc h' i hx
  simpa using this

lemma recolour_shift (hc : Measurable c) (hd : Measurable d) {z : Site}
    (h : ∀ x, d x = c (x + Site.vec z)) (n : ℕ) (x : ℂ) :
    recolour n d x = recolour n c (x + Site.vec z) := by
  simp only [recolour, zone_period, Available, support_shift hc hd h, h,
    add_right_comm _ _ (Site.vec z)]

end Shift

def after (c : ℂ → Fin 6) : ℕ → ℂ → Fin 6
  | 0 => c
  | n+1 => recolour n (after c n)

lemma measurable_after (hC : Measurable (Function.uncurry C)) (n : ℕ) :
    Measurable (Function.uncurry fun a => after (C a) n) := by
  induction n with
  | zero => exact hC
  | succ n ih => exact measurable_recolour ih n

lemma measurable_after' (hc : Measurable c) (n : ℕ) : Measurable (after c n) := by
  induction n with
  | zero => exact hc
  | succ n ih => exact measurable_recolour' ih n

lemma after_weak (hc : Measurable c) (hw : Weak c) (n : ℕ) : Weak (after c n) := by
  induction n with
  | zero => exact hw
  | succ n ih => exact recolour_weak (measurable_after' hc n) ih n

lemma after_shift (hc : Measurable c) {d : ℂ → Fin 6} (hd : Measurable d) {z : Site}
    (h : ∀ x, d x = c (x + Site.vec z)) (n : ℕ) :
    ∀ x, after d n x = after c n (x + Site.vec z) := by
  induction n with
  | zero => exact h
  | succ n ih => exact recolour_shift (measurable_after' hc n) (measurable_after' hd n) ih n

def K (c : ℂ → Fin 6) (i : Fin 6) : Set ℂ :=
  ⋂ n, spatialSupport (after c n) i

lemma K_closed (c : ℂ → Fin 6) (i : Fin 6) : IsClosed (K c i) :=
  isClosed_iInter fun _ => isClosed_spatialSupport _ _

lemma K_cover (hc : Measurable c) (hw : Weak c) (x : ℂ) :
    ∃ i, x ∈ K c i := by
  have h : ∃ᶠ n in atTop, ∃ i, x ∈ spatialSupport (after c n) i :=
    (Eventually.of_forall fun n => exists_mem_spatialSupport (measurable_after' hc n) x).frequently
  obtain ⟨i, hi⟩ := frequently_exists.mp h
  have hm : Antitone fun n => spatialSupport (after c n) i :=
    antitone_nat_of_succ_le fun n =>
      recolour_support (measurable_after' hc n) (after_weak hc hw n) n i
  refine ⟨i, mem_iInter.mpr fun n => ?_⟩
  obtain ⟨m, hx, hnm⟩ := (hi.and_eventually (eventually_ge_atTop n)).exists
  exact hm hnm hx

lemma K_proper (hc : Measurable c) (hw : Weak c)
    {y : ℂ} {i : Fin 6} (hx : x ∈ K c i) (hy : y ∈ interior (K c i)) :
    dist x y ≠ 1 := by
  intro he
  obtain ⟨n, hz, rfl⟩ := zone_cover x i
  have hs : K c (target n) ⊆ spatialSupport (after c n) (target n) := iInter_subset _ n
  have hy' : x + step (y-x).arg ∈ interior (spatialSupport (after c n) (target n)) := by
    rw [step_arg (by rwa [← dist_eq_norm, dist_comm]), add_sub_cancel]
    exact interior_mono hs hy
  exact recolour_kills (measurable_after' hc n) (after_weak hc hw n) hz hy'
    (mem_iInter.mp hx (n+1))

lemma K_shift (hc : Measurable c) {d : ℂ → Fin 6} (hd : Measurable d) {z : Site}
    (h : ∀ x, d x = c (x + Site.vec z)) (i : Fin 6) (x : ℂ) :
    x ∈ K d i ↔ x + Site.vec z ∈ K c i := by
  simp only [K, mem_iInter]
  exact forall_congr' fun n =>
    support_shift (measurable_after' hc n) (measurable_after' hd n) (after_shift hc hd h n) i x

lemma measurableSet_K (hC : Measurable (Function.uncurry C)) (x : ℂ) (i : Fin 6) :
    MeasurableSet {a | x ∈ K (C a) i} := by
  simp only [K, mem_iInter, ofPred_forall]
  exact MeasurableSet.iInter fun n => measurableSet_spatialSupport (measurable_after hC n) measurable_const i

end OAI.Geometry.PlaneColoring.Transfer
