module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.KernelIdentification
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BarInduction

/-!
# Borel masks via rectangles; arbitrary profiles via finite levels

Complements `KernelIdentification` with approximation side lemmas.
The rectangular masks determine all Borel masks by continuity;
finite unions of rectangles approximate arbitrarily well.
Also, finite-level profiles approximate any profile on a box.

Here as there we allocate endpoints as half-open on the left
(`Ioc`). Nothing depends on this null set, by rank continuity.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Box

open TimeGroup _root_.MeasureTheory Filter Set
open scoped Topology symmDiff

variable {L : ℝ}
variable {G : Type} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]

/-- Finite joins of bars in B. -/
inductive Display (B : Box L) : Profile G → Prop
| bar {C : Box L} (le : C ≤ B) {s : Set G} (hs : MeasurableSet s) : Display B (C.bar hs)
| sup {f g : Profile G} : Display B f → Display B g → Display B (f ⊔ g)

/-- Finite union of measurable rectangles from subbands of B. -/
inductive Mosaic (B : Box L) : Set (TimeGroup G) → Prop
| rect {I : FBand L} (le : I ≤ B.band) {s : Set G} (hs : MeasurableSet s) :
    Mosaic B (TimeGroup.rect I.lo I.hi s)
| union {s s'} : Mosaic B s → Mosaic B s' → Mosaic B (s ∪ s')

variable {B : Box L} {f : Profile G}

lemma Display.fit (d : Display B f) : f ≤ B.profile := by
  induction d with
  | bar le hs => exact (bar_le_profile hs).trans (profile_mono le)
  | sup _ _ ih ih' => exact sup_le ih ih'

lemma Display.levels (d : Display B f) :
    ∃ levels : Finset (Box L), (∀ C ∈ levels, C.band = B.band) ∧
      (∀ C ∈ levels, C.age ≤ B.age) ∧
      ∀ z, 0 < f z → ∃ C ∈ levels, f z = C.age := by
  classical
  induction d with
  | @bar C le s hs =>
      refine ⟨{C.withBand B.band}, by simp [withBand],
        by simpa [withBand] using le.2, fun z hz => ⟨_,Finset.mem_singleton_self _,?_⟩⟩
      exact C.bar_mem _ ((C.bar_pos_iff _).mp hz)
  | @sup f g _ _ ih ih' =>
      obtain ⟨s,e,a,c⟩ := ih
      obtain ⟨s',e',a',c'⟩ := ih'
      refine ⟨s ∪ s', Finset.forall_mem_union.mpr ⟨e,e'⟩,
        Finset.forall_mem_union.mpr ⟨a,a'⟩, fun z hz => ?_⟩
      change 0 < max (f z) (g z) at hz
      change ∃ C ∈ s ∪ s', max (f z) (g z) = C.age
      rcases le_total (g z) (f z) with h|h
      · rw [max_eq_left h] at hz ⊢
        obtain ⟨C,m,k⟩ := c z hz
        exact ⟨C,Finset.mem_union_left _ m,k⟩
      · rw [max_eq_right h] at hz ⊢
        obtain ⟨C,m,k⟩ := c' z hz
        exact ⟨C,Finset.mem_union_right _ m,k⟩

lemma Display.level_set (d : Display B f) {a : ℝ} (ha : 0 ≤ a) :
    Mosaic B {z | a < f z} := by
  induction d with
  | @bar C le s hs =>
      by_cases lt : a < C.age
      · convert Mosaic.rect le.1 hs using 1
        ext z
        exact ⟨fun hz => (C.bar_pos_iff _).mp (ha.trans_lt hz),
          fun hz => lt.trans_eq (C.bar_mem hs hz).symm⟩
      convert Mosaic.rect le.1 (MeasurableSet.empty (α := G)) using 1
      ext z
      refine ⟨fun hz => (lt ?_).elim, fun hz => hz.2.elim⟩
      exact LT.lt.trans_eq hz (C.bar_mem _ ((C.bar_pos_iff _).mp (ha.trans_lt hz)))
  | @sup f g _ _ ih ih' =>
      convert ih.union ih' using 1
      ext z
      change a < max (f z) (g z) ↔ _
      exact lt_max_iff

variable [Group G] [IsTopologicalGroup G] [BorelSpace G]

lemma approx_display (fit : f ≤ B.profile) :
    ∃ g : ℕ → Profile G, (∀ n, Display B (g n)) ∧ Tendsto g atTop (𝓝 f) := by
  apply mem_closure_iff_seq_limit.mp
  apply bar_induction _ _ _ fit
  · exact isClosed_closure.preimage (continuous_id.inf continuous_const)
  · intro _ le _ hs
    exact subset_closure (.bar le hs)
  · intro _ _ _ _ _ u v
    exact map_mem_closure₂ (continuous_fst.sup continuous_snd) u v
      (fun _ a _ b => Display.sup a b)

/-- Symmetric difference area on this band. -/
noncomputable def areaDiff (B : Box L) (s s' : Set (TimeGroup G)) : ℝ :=
  (kappa G).real (rect B.band.lo B.band.hi univ ∩ (s ∆ s'))

variable {s s' : Set (TimeGroup G)} (hs : MeasurableSet s) (hs' : MeasurableSet s')

lemma areaDiff_finite (B : Box L) :
    kappa G (rect B.band.lo B.band.hi univ ∩ (s ∆ s')) < ⊤ := by
  refine (measure_mono inter_subset_left).trans_lt ?_
  rw [kappa_rect]
  simp

lemma areaDiff_compl (B : Box L) :
    B.areaDiff sᶜ s'ᶜ = B.areaDiff s s' := by
  have eq : sᶜ ∆ s'ᶜ = s ∆ s' := by ext; simp [mem_symmDiff]
  rw [areaDiff,eq]
  rfl

lemma dist_restrict (B : Box L) :
    dist (B.profile.restrict hs) (B.profile.restrict hs') = B.areaDiff s s' * B.age := by
  rw [areaDiff,← smul_eq_mul,← setIntegral_const,← integral_indicator
    ((measurableSet_rect .univ).inter (hs.symmDiff hs')),Profile.dist_eq]
  congr 1
  funext z
  by_cases hz : z ∈ rect B.band.lo B.band.hi (univ : Set G)
  · by_cases m : z ∈ s <;> by_cases m' : z ∈ s' <;>
      simp [indicator,hz,mem_symmDiff,m,m',profile,B.bar_mem _ hz,abs_of_pos B.pos]
  simp [indicator,hz,profile,B.bar_notMem _ hz]

omit [BorelSpace G] [IsTopologicalGroup G] [Group G] in
lemma restrict_fit (B : Box L) :
    B.profile.restrict hs ≤ B.profile := by
  intro z
  simp only [Profile.coe_restrict,indicator]
  split
  · rfl
  · exact Profile.nonneg_apply ..

include hs in
lemma approx_mosaic (B : Box L) {ε : ℝ} (pos : 0 < ε) :
    ∃ s', MeasurableSet s' ∧ Mosaic B s' ∧ B.areaDiff s s' < ε := by
  let a := B.age/2
  obtain ⟨g,d,lim⟩ := approx_display (B.restrict_fit hs)
  obtain ⟨n,hn⟩ := (lim.eventually (Metric.ball_mem_nhds _
    (half_pos (mul_pos pos B.pos)))).exists
  rw [dist_comm] at hn
  let s' := {z | a < g n z}
  have ms : MeasurableSet s' := measurableSet_lt measurable_const (g n).measurable
  refine ⟨s',ms,(d n).level_set (half_pos B.pos).le, ?_⟩
  apply (mul_lt_mul_iff_of_pos_right B.pos).mp
  rw [← B.dist_restrict hs ms]
  refine lt_of_le_of_lt ?_ (show 2 * _ < _ from (lt_div_iff₀' (by norm_num)).mp hn)
  rw [Profile.dist_eq,Profile.dist_eq,← integral_const_mul]
  refine integral_mono ((Profile.integrable _).sub (Profile.integrable _)).norm
    (((Profile.integrable _).sub (Profile.integrable _)).norm.const_mul _) ?_
  intro z
  simp only [Profile.coe_restrict,Real.norm_eq_abs]
  by_cases hz : z ∈ rect B.band.lo B.band.hi (univ : Set G)
  · simp only [indicator,s',mem_ofPred,a,profile,B.bar_mem _ hz]
    split <;> split <;> grind [abs_of_pos, B.pos]
  simp [indicator,profile,B.bar_notMem _ hz]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Box

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [Group G] [IsTopologicalGroup G] [BorelSpace G]

lemma mask_rdist [LengthComplete R.G] {l : t.Label G} (hl : l.Valid) (ht : t.Valid)
    (B w) {s s' : Set (TimeGroup G)} (hs : MeasurableSet s) (hs' : MeasurableSet s') :
    rdist (l.mask B w s) (l.mask B w s') = t.mult * (B.areaDiff s s' * B.age) := by
  rw [mask_of _ _ _ hs,mask_of _ _ _ hs',
    (hl.slot_laws ht ..).rdist_eq_fit (B.restrict_fit _) (B.restrict_fit _),
    Box.dist_restrict, Box.areaDiff_compl]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid
