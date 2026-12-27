module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Shape

/-!
Time geometry on each finite face.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket
open Stars Real Set Filter
open scoped Topology

/-!
### Relative time topology
-/

variable {s s' : Finset ℝ} {t t' u : ℝ → ℝ} {δ ε i : ℝ}
variable {T U S : Shape} {v : ℝ → Window}

/-- The pairwise lag coordinates on this face move by less than the radius. -/
def Near (s : Finset ℝ) (t : ℝ → ℝ) (ε : ℝ) (t' : ℝ → ℝ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, |(t' i - t' j) - (t i - t j)| < ε

/-- An open pulled back from the face's relative time space. -/
def Open (s : Finset ℝ) (P : (ℝ → ℝ) → Prop) : Prop :=
  ∀ t, P t → ∃ ε > 0, ∀ t', Near s t ε t' → P t'

lemma Near.refl (h : 0 < ε) : Near s t ε t := by
  intro _ _ _ _
  simpa

lemma Near.symm (h : Near s t ε t') : Near s t' ε t := by
  intro i hi j hj
  rw [abs_sub_comm]
  exact h i hi j hj

lemma Near.trans (h : Near s t ε t') (g : Near s t' δ u) : Near s t (ε + δ) u := by
  intro i hi j hj
  have a := abs_lt.mp (h i hi j hj)
  have b := abs_lt.mp (g i hi j hj)
  rw [abs_lt]
  constructor <;> linarith

lemma Near.mono (h : Near s t ε t') (he : ε ≤ δ) : Near s t δ t' :=
  fun i hi j hj => (h i hi j hj).trans_le he

lemma Near.sub (h : Near s t ε t') (hs : s' ⊆ s) : Near s' t ε t' :=
  fun i hi j hj => h i (hs hi) j (hs hj)

lemma Open.mono {P : (ℝ → ℝ) → Prop} (h : Open s P) (hs : s ⊆ s') : Open s' P := by
  intro t ht
  obtain ⟨r, r0, H⟩ := h t ht
  exact ⟨r, r0, fun u hu => H u (hu.sub hs)⟩

/-- Neighborhoods for the relative-time topology on a given face. -/
def lagFilter (s : Finset ℝ) (t : ℝ → ℝ) : Filter (ℝ → ℝ) where
  sets := {a | ∃ ε > 0, ∀ u, Near s t ε u → u ∈ a}
  univ_sets := ⟨1, one_pos, fun _ _ => trivial⟩
  sets_of_superset := fun ⟨r, r0, h⟩ sub => ⟨r, r0, fun u hu => sub (h u hu)⟩
  inter_sets := fun ⟨r, r0, h⟩ ⟨q, q0, g⟩ =>
    ⟨min r q, lt_min r0 q0, fun u hu =>
      ⟨h u (hu.mono (min_le_left ..)), g u (hu.mono (min_le_right ..))⟩⟩

variable {P : (ℝ → ℝ) → Prop}

lemma lagFilter_iff :
    (∀ᶠ u in lagFilter s t, P u) ↔ ∃ ε > 0, ∀ u, Near s t ε u → P u := Iff.rfl

lemma eventually_near (h : 0 < ε) : ∀ᶠ u in lagFilter s t, Near s t ε u :=
  ⟨ε, h, fun _ hu => hu⟩

lemma lagFilter_self (h : ∀ᶠ u in lagFilter s t, P u) : P t := by
  obtain ⟨r, r0, g⟩ := h
  exact g t (Near.refl r0)

lemma lagFilter_mono (h : s ⊆ s') : lagFilter s' t ≤ lagFilter s t :=
  fun _ ⟨r, r0, g⟩ => ⟨r, r0, fun u hu => g u (hu.sub h)⟩

lemma eventually_lagFilter (h : ∀ᶠ u in lagFilter s t, P u) :
    ∀ᶠ u in lagFilter s t, ∀ᶠ u' in lagFilter s u, P u' := by
  obtain ⟨r, r0, g⟩ := h
  exact ⟨r / 2, half_pos r0, fun _ hu =>
    ⟨r / 2, half_pos r0, fun _ hv => g _ ((hu.trans hv).mono (by linarith))⟩⟩

lemma Open.eventually (h : Open s P) (ht : P t) :
    ∀ᶠ u in lagFilter s t, P u := h t ht

lemma open_of_lagFilter (h : ∀ t, P t → ∀ᶠ u in lagFilter s t, P u) : Open s P := h

lemma tendsto_lag {i j} (hi : i ∈ s) (hj : j ∈ s) :
    Tendsto (fun u => u i - u j) (lagFilter s t) (𝓝 (t i - t j)) := by
  refine Metric.tendsto_nhds.mpr fun r hr => ?_
  refine (eventually_near hr).mono ?_
  intro u hu
  rw [Real.dist_eq]
  exact hu i hi j hj

lemma nhds_le_lagFilter : 𝓝 t ≤ lagFilter s t := by
  rintro a ⟨ε, hε, ha⟩
  refine mem_of_superset (x := {u | Near s t ε u}) ?_ (fun u hu => ha u hu)
  change ∀ᶠ u in 𝓝 t, Near s t ε u
  refine (eventually_all_finset s).mpr fun i hi =>
    (eventually_all_finset s).mpr fun j hj => ?_
  simpa only [Real.dist_eq, Pi.sub_apply] using Metric.tendsto_nhds.mp
    (((continuous_apply i).sub (continuous_apply j)).tendsto t) ε hε

lemma Open.and {Q : (ℝ → ℝ) → Prop} (h : Open s P) (g : Open s Q) :
    Open s (fun t => P t ∧ Q t) :=
  open_of_lagFilter fun _ ht => (h.eventually ht.1).and (g.eventually ht.2)

lemma Open.or {Q : (ℝ → ℝ) → Prop} (h : Open s P) (g : Open s Q) :
    Open s (fun t => P t ∨ Q t) :=
  open_of_lagFilter fun _ ht => ht.elim
    (fun hp => (h.eventually hp).mono fun _ => Or.inl)
    (fun hq => (g.eventually hq).mono fun _ => Or.inr)

lemma open_exists {ι : Sort*} {Q : ι → (ℝ → ℝ) → Prop} (h : ∀ i, Open s (Q i)) :
    Open s (fun t => ∃ i, Q i t) :=
  open_of_lagFilter fun _ ⟨i, hi⟩ => ((h i).eventually hi).mono fun _ hu => ⟨i, hu⟩

lemma open_forall_finset {ι : Type*} {p : Finset ι} {Q : ι → (ℝ → ℝ) → Prop}
    (h : ∀ i ∈ p, Open s (Q i)) : Open s (fun t => ∀ i ∈ p, Q i t) :=
  open_of_lagFilter fun _ ht => (eventually_all_finset p).mpr fun i hi =>
    (h i hi).eventually (ht i hi)

/-!
### Positive and closed rectangles
-/

namespace Shape

/-- Rectangle of lags, including boundary. -/
def Foot (T : Shape) (t : ℝ → ℝ) : Prop :=
  ∀ i ∈ T.leaves, t i - t T.root ∈ tsupport (T.w i)

lemma Pos.foot (h : T.Pos t) : T.Foot t :=
  fun i hi => subset_closure (h i hi).ne'

lemma lagFilter_not_foot (r : T.root ∈ T.face) (h : ¬ T.Foot t) :
    ∀ᶠ u in lagFilter T.face t, ¬ T.Foot u := by
  unfold Foot at h
  push Not at h
  obtain ⟨i, hi, h⟩ := h
  have hi' := (Finset.mem_erase.mp hi).2
  filter_upwards [(tendsto_lag hi' r).eventually <|
    (isClosed_tsupport (T.w i)).isOpen_compl.mem_nhds h]
  exact fun _ hh hu => hh (hu i hi)

/-- Positive locus in the lag ball. To enclose the closed rectangle too,
enlarge the radius a little: `Tight.mono_foot`. -/
def Tight (T : Shape) (t : ℝ → ℝ) (ε : ℝ) : Prop :=
  ∀ u, T.Pos u → Near T.face t ε u

lemma Tight.mono (h : T.Tight t ε) (le : ε ≤ δ) : T.Tight t δ :=
  fun u hu => (h u hu).mono le

lemma near_of_leaves (hε : 0 < ε)
    (h : ∀ i ∈ T.leaves,
      |(u i - u T.root) - (t i - t T.root)| < ε / 2) :
    Near T.face t ε u := by
  have h' (i) (hi : i ∈ T.face) :
      |(u i - u T.root) - (t i - t T.root)| < ε / 2 := by
    obtain rfl | ne := eq_or_ne i T.root
    · simpa using half_pos hε
    exact h i (Finset.mem_erase.mpr ⟨ne, hi⟩)
  intro i hi j hj
  obtain ⟨_, _⟩ := abs_lt.mp (h' i hi)
  obtain ⟨_, _⟩ := abs_lt.mp (h' j hj)
  rw [abs_lt]; constructor <;> linarith

lemma Foot.approx (h : T.Foot t) (hε : 0 < ε) :
    ∃ u, T.Pos u ∧ Near T.face t ε u := by
  choose! u hu hne using fun i hi => Metric.mem_closure_iff.mp (h i hi)
    (ε / 2) (half_pos hε)
  let v i := if i = T.root then 0 else u i
  have lag i (hi : i ∈ T.leaves) : v i - v T.root = u i := by
    simp [v, (Finset.mem_erase.mp hi).1]
  refine ⟨v, fun i hi => ?_, near_of_leaves hε (fun i hi => ?_)⟩
  · rw [Shape.lag, lag i hi]
    exact ((T.w i).nonneg _).lt_of_ne (hu i hi).symm
  · rw [lag i hi, abs_sub_comm, ← Real.dist_eq]
    exact hne i hi

lemma Tight.mono_foot (h : T.Tight t ε) (lt : ε < δ) (hu : T.Foot u) :
    Near T.face t δ u := by
  obtain ⟨z, hz, g⟩ := hu.approx (sub_pos.mpr lt)
  exact ((h z hz).trans g.symm).mono (by linarith)

/-!
### Paying paths
-/

/-- Pointwise path payment: on receiver positivity mask, each old edge
dominates the cost along receiver edges between its ends. -/
def Route (T U : Shape) (t : ℝ → ℝ) : Prop :=
  U.Pos t → ∀ i ∈ T.leaves, U.high t T.root + U.high t i ≤ T.height t i

lemma Route.pos (r : T.root ∈ T.face) (f : T.face ⊆ U.face)
    (h : Route T U t) (u : U.Pos t) : T.Pos t := by
  intro i hi
  obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hi
  have k : 0 < T.height t i := by
    refine lt_of_lt_of_le ?_ (h u i hi)
    obtain eq | het := eq_or_ne T.root U.root
    · exact add_pos_of_nonneg_of_pos (U.high_nonneg _ _)
        (u.high_pos (Finset.mem_erase.mpr ⟨eq ▸ ne, f mem⟩))
    exact add_pos_of_pos_of_nonneg
      (u.high_pos (Finset.mem_erase.mpr ⟨het, f r⟩)) (U.high_nonneg _ _)
  exact pos_of_mul_pos_right k (exp_pos _).le

lemma foot_of_route (r : T.root ∈ T.face) (f : T.face ⊆ U.face)
    (h : ∀ᶠ z in lagFilter U.face t, Route T U z) (u : U.Foot t) :
    T.Foot t := by
  by_contra n
  obtain ⟨ε, hε, g⟩ := h.and ((lagFilter_not_foot r n).filter_mono (lagFilter_mono f))
  obtain ⟨z, hz, ne⟩ := u.approx hε
  exact (g z ne).2 ((g z ne).1.pos r f hz).foot

lemma Path.foot (r : T.root ∈ T.face) (h : Path T U) (u : U.Foot t) : T.Foot t :=
  foot_of_route r h.1 (.of_forall h.2) u

lemma Route.trans (r : T.root ∈ T.face) (q : U.root ∈ U.face)
    (f : T.face ⊆ U.face) (g : U.face ⊆ S.face)
    (h : Route T U t) (k : Route U S t) :
    Route T S t := by
  intro pos i hi
  refine le_trans ?_ (h (k.pos q g pos) i hi)
  obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hi
  obtain e | er := eq_or_ne T.root U.root
  · rw [e, high_root, zero_add, U.high_eq (e ▸ ne)]
    exact k pos i (Finset.mem_erase.mpr ⟨e ▸ ne, f mem⟩)
  have a := k pos T.root (Finset.mem_erase.mpr ⟨er, f r⟩)
  rw [U.high_eq er]
  obtain rfl | ei := eq_or_ne i U.root
  · rw [high_root, add_zero, add_comm]
    exact a
  rw [U.high_eq ei]
  linarith [k pos i (Finset.mem_erase.mpr ⟨ei, f mem⟩), S.high_nonneg t U.root]

lemma route_of_same (e : U.root = T.root)
    (le : ∀ i ∈ T.leaves, U.w i (t i - t T.root) ≤ T.w i (t i - t T.root)) :
    Route T U t := by
  intro _ i hi
  rw [← e, high_root, zero_add, high_eq (e.symm ▸ leaf_ne hi)]
  unfold height lag
  rw [e]
  exact mul_le_mul_of_nonneg_left (le i hi) (exp_pos _).le

lemma Over.path (le : T.Over v) : Path T (T.atW v) :=
  .shrink le

lemma Over.pos (le : T.Over v) (h : (T.atW v).Pos t) : T.Pos t :=
  fun i hi => (h i hi).trans_le (le i hi _)

lemma Over.foot (le : T.Over v) (h : (T.atW v).Foot t) : T.Foot t := by
  intro i hi
  refine closure_mono ?_ (h i hi)
  intro x hx
  exact ne_of_gt (((v i).nonneg _).lt_of_ne hx.symm |>.trans_le (le i hi x))

/-!
### Compactness
-/

/-- Slice of the footprint, normalizing root and inactive times to zero. -/
def box (T : Shape) : Set (ℝ → ℝ) :=
  {t | ∀ i, t i ∈ if i ∈ T.leaves then tsupport (T.w i) else {0}}

lemma compact_box (T : Shape) : IsCompact T.box :=
  isCompact_pi_infinite fun i => by
    split
    · exact (T.w i).compact
    · exact isCompact_singleton

lemma foot_of_box (h : t ∈ T.box) : T.Foot t := by
  have hr : t T.root = 0 := by simpa [leaves] using h T.root
  intro i hi
  simpa [hi, hr] using h i

lemma Foot.in_box (h : T.Foot t) :
    ∃ u ∈ T.box, u T.root = 0 ∧ ∀ i ∈ T.face, u i = t i - t T.root := by
  refine ⟨fun i => if i ∈ T.leaves then t i - t T.root else 0, ?_, by simp [leaves], ?_⟩
  · intro i
    dsimp only
    split
    · exact h i ‹_›
    · exact rfl
  · intro i hi
    obtain rfl | ne := eq_or_ne i T.root
    · simp
    · exact _root_.ite_eq_left (Finset.mem_erase.mpr ⟨ne, hi⟩)

/-- Lebesgue number on a closed footprint. -/
lemma uniform_foot (s : (ℝ → ℝ) → ℝ) (hs : ∀ t, T.Foot t → 0 < s t) :
    ∃ δ > 0, ∀ t, T.Foot t → ∃ u, T.Foot u ∧ ∀ z, Near T.face t δ z → Near T.face u (s u) z := by
  obtain ⟨p, hp, cov⟩ := T.compact_box.elim_nhds_subcover
    (fun u => {z | Near T.face u (s u / 2) z})
    (fun u hu => nhds_le_lagFilter (eventually_near (half_pos (hs u (foot_of_box hu)))))
  have hδ : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ u ∈ p, δ < s u / 2 :=
    (eventually_all_finset p).mpr fun u hu => mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (half_pos (hs u (foot_of_box (hp u hu)))))
  obtain ⟨δ, hδ, hd⟩ := (hδ.and self_mem_nhdsWithin).exists
  refine ⟨δ, hd, fun t ht => ?_⟩
  obtain ⟨v, hv, -, ev⟩ := ht.in_box
  obtain ⟨u, hu, near⟩ := mem_iUnion₂.mp (cov hv)
  refine ⟨u, foot_of_box (hp u hu), fun z hz => ?_⟩
  have n : Near T.face u (s u / 2) t := by
    intro i hi j hj
    rw [← show v i - v j = t i - t j by rw [ev i hi, ev j hj]; ring]
    exact near i hi j hj
  exact (n.trans hz).mono (by linarith [hδ u hu])

lemma bound_diff (T : Shape) (i j : ℝ) (hi : i ∈ T.face) (hj : j ∈ T.face) :
    ∃ M : ℝ, ∀ t, T.Foot t → |t i - t j| ≤ M := by
  obtain ⟨M, hM⟩ := (T.compact_box.image
    (((continuous_apply i).sub (continuous_apply j)).abs)).bddAbove
  refine ⟨M, fun t ht => hM ?_⟩
  obtain ⟨v, hv, -, ev⟩ := ht.in_box
  exact ⟨v, hv, by simp [ev i hi, ev j hj]⟩

/-!
### Sufficiently large source
-/

lemma exists_source_one (T U : Shape) (r : T.root ∈ T.face) (f : T.face ⊆ U.face) :
    ∃ v, Path (T.atW v) U := by
  have pick (i) (hi : i ∈ T.leaves) : ∃ w : Window, ∀ t, U.Pos t →
      U.high t T.root + U.high t i ≤ exp (t i) * w (t i - t T.root) := by
    obtain ⟨M, hM⟩ := U.bound_diff i T.root (f (Finset.mem_erase.mp hi).2) (f r)
    have bound j : ∃ a : ℝ, 0 ≤ a ∧ ∀ t, U.high t j ≤ exp (t j) * a := by
      obtain ⟨a, ha⟩ := (U.w j).upper_bound
      have nn := ((U.w j).nonneg 0).trans (ha 0)
      refine ⟨a, nn, fun t => ?_⟩
      unfold high; split
      · positivity
      · exact mul_le_mul_of_nonneg_left (ha _) (exp_pos _).le
    obtain ⟨a, na, ha⟩ := bound T.root
    obtain ⟨b, -, hb⟩ := bound i
    obtain ⟨w, hw, -⟩ := Window.exists_dominant (-M) M zero_lt_one (exp M * a + b)
    refine ⟨w, fun t h => (add_le_add (ha t) (hb t)).trans ?_⟩
    obtain ⟨lo, hi'⟩ := abs_le.mp (hM t h.foot)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hw _ ⟨lo, hi'⟩) (exp_pos _).le)
    rw [mul_add, ← mul_assoc, ← exp_add]
    gcongr
    linarith
  choose! v hv using pick
  exact ⟨v, f, fun t h i hi => hv i hi t h⟩

/-- Simultaneous source for finitely many shapes on possibly larger faces. -/
lemma exists_source (T : Shape) (r : T.root ∈ T.face) {D : Set Shape}
    (d : D.Finite) (f : ∀ U ∈ D, T.face ⊆ U.face) :
    ∃ v, ∀ U ∈ D, Path (T.atW v) U := by
  choose! v hv using fun U h => exists_source_one T U r (f U h)
  let w := fun i => ∑ U ∈ d.toFinset, v U i
  refine ⟨w, fun U h => Path.trans (T := T.atW w) (U := T.atW (v U))
    ?_ (hv U h) r r⟩
  refine Over.path (T := T.atW w) (v := v U) ?_
  exact fun i _ => Finset.single_le_sum (f := fun U => v U i)
    (fun _ _ => Window.zero_le _) (d.mem_toFinset.mpr h)

/-!
### Plateaus
-/

/-- A common system of cutoff multipliers around a lag, suitable for
simultaneously localizing windows (even an entire grid). -/
structure Aperture (s : Finset ℝ) (r : ℝ) (t : ℝ → ℝ) (ε : ℝ) (q : ℝ → Window) :
    Prop where
  bound : ∀ i x, q i x ≤ 1
  tight : (Shape.mk s r q).Tight t ε
  plateau : ∀ᶠ u in lagFilter s t, ∀ i ∈ s.erase r, q i (u i - u r) = 1

lemma aperture {r} (hr : r ∈ s) (t : ℝ → ℝ) (hε : 0 < ε) :
    ∃ q, Aperture s r t ε q := by
  let d := ε / 8
  have hd : 0 < d := by unfold d; positivity
  let lag i := t i - t r
  refine ⟨fun i => Window.plateau (lag i - d) (lag i + d) d,
    (fun _ _ => Window.plateau_le_one ..), fun u hu => ?_, ?_⟩
  · refine near_of_leaves hε (fun i hi => ?_)
    obtain ⟨lo, hi⟩ := (Window.plateau_pos hd).mp (hu i hi)
    simp only [Shape.lag, lag, d] at lo hi
    rw [abs_lt]
    dsimp
    constructor <;> linarith
  · refine (eventually_near hd).mono fun u hu i hi => Window.plateau_one hd ?_
    obtain ⟨lo, hi⟩ := abs_lt.mp (hu i (Finset.mem_erase.mp hi).2 r hr)
    unfold lag
    constructor <;> linarith

def Flat (s : Finset ℝ) (r : ℝ) (q : ℝ → Window) (t : ℝ → ℝ) : Prop :=
  ∀ i ∈ s.erase r, q i (t i - t r) = 1

variable {q : ℝ → Window}

lemma Flat.route (h : Flat T.face T.root q u) :
    (T.atW (T.w * q)).Route T u := by
  refine route_of_same rfl (fun i hi => ?_)
  simp [h i hi]

lemma Aperture.over (h : Aperture T.face T.root t ε q) :
    T.Over (T.w * q) :=
  fun _ _ _ => mul_le_of_le_one_right ((T.w _).nonneg _) (h.bound ..)

lemma Aperture.tighten (h : Aperture T.face T.root t ε q) :
    (T.atW (T.w * q)).Tight t ε :=
  fun u hu => h.tight u fun i hi =>
    pos_of_mul_pos_right (hu i hi) ((T.w i).nonneg _)

lemma Aperture.route (h : Aperture T.face T.root t ε q) :
    ∀ᶠ u in lagFilter T.face t, (T.atW (T.w * q)).Route T u :=
  h.plateau.mono fun _ => Flat.route

/-- Shrink all windows to focus near t; the shrunk shape also reads the original locally. -/
lemma focus (r : T.root ∈ T.face) (t : ℝ → ℝ) (hε : 0 < ε) :
    ∃ v, T.Over v ∧ (T.atW v).Tight t ε ∧
      ∀ᶠ u in lagFilter T.face t, Route (T.atW v) T u :=
  let ⟨_, p⟩ := aperture r t hε
  ⟨_, p.over, p.tighten, p.route⟩

end Shape
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket
