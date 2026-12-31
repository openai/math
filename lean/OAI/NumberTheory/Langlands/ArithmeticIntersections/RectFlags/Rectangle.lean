module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BarInduction
public import OAI.NumberTheory.Langlands.RankedBasic
import OAI.NumberTheory.Langlands.RankedLimit

/-!
# Kernels on a box from rectangular conditions

We construct the profile kernel using the rectangular criterion: call a cut
a candidate if, on each rectangle, its projected rank is at most the
(uncovered mass on the rectangle) times the multiplier.

* With a fixed cut, candidacy is a closed condition on profiles, stable by
  pasting along primitive cuts in time or in label: split the test rectangle
  accordingly. Thus stable by all measurable pasting; hence also by max.
* Call a candidate for a profile located if any other candidate (for any profile)
  is below it up to the error from uncovered mass. Rectangles have located cuts
  by definition of candidacy (and easy pairwise checks). Existence of a located
  cut propagates to all profiles by disjoint unions and closure.

Thus location characterizes the greatest candidate, with the expected calculus
of meets, joins and ranks. In particular, for any method of constructing such
kernels that preserves rectangles, meets and rank, we have agreement by the
criterion.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Set Profile Filter
open scoped Topology

variable {G : Type*} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [Group G] [BorelSpace G] [IsTopologicalGroup G]
variable {L : ℝ} {α : Type*} [Lattice α] [BoundedOrder α] [Ranked α]

/-- Flags in age, with independent conditions for disjoint rectangles. -/
structure RectFlags (G : Type*) [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
    [Group G] [BorelSpace G] [IsTopologicalGroup G]
    (α : Type*) [Lattice α] [BoundedOrder α] [Ranked α] (B : Box L) (m : ℝ) where
  test : Box L → Set G → α
  nonneg : 0 ≤ m
  anti {C D : Box L} {s t} : C ≤ D → D ≤ B → MeasurableSet s → MeasurableSet t → s ⊆ t →
    test D t ≤ test C s
  rank {C : Box L} (h : C ≤ B) {s} (hs : MeasurableSet s) :
    rk (⊤ : α) - rk (test C s) = m * (C.bar hs).mass
  sep {C D : Box L} : C ≤ B → D ≤ B → Disjoint C.band.region D.band.region →
    test C univ ⊔ test D univ = ⊤
  compl {s} : MeasurableSet s → test B s ⊔ test B sᶜ = ⊤

namespace RectFlags

variable {B : Box L} {m : ℝ} (r : RectFlags G α B m)
  {C D : Box L} {s t : Set G} {x y : α} {f g : Profile G}

/-- Candidate lower bound for the profile kernel. -/
def Cand (f : Profile G) (x : α) : Prop :=
  ∀ C : Box L, C ≤ B → ∀ (s : Set G) (hs : MeasurableSet s),
    gap x (r.test C s) ≤ m * (C.bar hs - f).mass

/-- Located cut: a candidate with the universal gap bound. -/
structure Located (f : Profile G) (x : α) : Prop where
  cand : r.Cand f x
  bound {g : Profile G} {y : α} : r.Cand g y → gap y x ≤ m * (f - g).mass

lemma located_test (hC : C ≤ B) (hs : MeasurableSet s) :
    r.Located (C.bar hs) (r.test C s) := by
  refine ⟨?_, fun H ↦ H C hC s hs⟩
  intro D hD t ht
  rw [gap_eq, mass_sub]
  rcases Box.bar_inf ht hs D C with he | ⟨E,hD',hC',he⟩
  · rw [he, mass_zero, sub_zero, ← r.rank hD ht]
    exact sub_le_sub (rk_mono le_top) le_rfl
  rw [he, mul_sub, ← r.rank hD ht, ← r.rank (hD'.trans hD) (ht.inter hs)]
  have : r.test C s ⊔ r.test D t ≤ r.test E (t ∩ s) :=
    sup_le (r.anti hC' hC (ht.inter hs) hs inter_subset_right)
      (r.anti hD' hD (ht.inter hs) ht inter_subset_left)
  linarith only [rk_mono this]

lemma independent (hC : C ≤ B) (hD : D ≤ B) (hs : MeasurableSet s) (ht : MeasurableSet t)
    (h : Disjoint (C.bar hs) (D.bar ht)) :
    r.test C s ⊔ r.test D t = ⊤ := by
  apply top_unique
  rcases Box.disjoint_bar hs ht h with h|h
  · rw [← r.sep hC hD h]
    exact sup_le_sup (r.anti le_rfl hC hs .univ (subset_univ _))
      (r.anti le_rfl hD ht .univ (subset_univ _))
  rw [← r.compl hs]
  exact sup_le_sup (r.anti hC le_rfl hs hs subset_rfl)
    (r.anti hD le_rfl ht hs.compl (subset_compl_iff_disjoint_right.mpr h.symm))

omit [BoundedOrder α] in
private lemma gap_inf (x y z : α) : gap x (y ⊓ z) ≤ gap x y + gap x z := by
  have h := gap_sup_add_gap_inf x x y z
  rw [sup_idem, inf_idem] at h
  exact (le_add_of_nonneg_left (gap_nonneg ..)).trans h

private lemma paste_aux (k : Profile G) (f g) {u} (hu : MeasurableSet u) :
    k.mass = (k.restrict hu).mass + (k.restrict hu.compl).mass ∧
    Disjoint (k.restrict hu) (k.restrict hu.compl) ∧
    (k - paste f g hu).mass =
      (k.restrict hu - f).mass + (k.restrict hu.compl - g).mass := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← mass_add]
    congr 1
    ext z
    by_cases hz : z ∈ u <;> simp [hz]
  · rw [disjoint_iff_inf_le]
    intro z
    change _ ≤ (0 : ℝ)
    by_cases hz : z ∈ u <;> simp [hz]
  · rw [← mass_add]
    congr 1
    ext z
    by_cases hz : z ∈ u <;> simp [hz, paste]

private lemma paste_cand {u} (hu : IsPrimitive u) :
    PasteClosed (fun f ↦ r.Cand f x) u := by
  intro f g hf hg hm C hC s hs
  obtain ⟨C₁,h₁,s₁,h₁',hs₁,e₁⟩ := C.bar_restrict hs hm (.inl hu)
  obtain ⟨C₂,h₂,s₂,h₂',hs₂,e₂⟩ := C.bar_restrict hs hm.compl (.inr (by rwa [compl_compl]))
  have aux := paste_aux (C.bar hs) f g hm
  rw [e₁,e₂] at aux
  have split : r.test C s = r.test C₁ s₁ ⊓ r.test C₂ s₂ := by
    refine eq_of_le_of_rk_ge (le_inf (r.anti h₁ hC hs₁ hs h₁') (r.anti h₂ hC hs₂ hs h₂')) ?_
    have rke := rk_sup_add_rk_inf (r.test C₁ s₁) (r.test C₂ s₂)
    rw [r.independent (h₁.trans hC) (h₂.trans hC) hs₁ hs₂ aux.2.1] at rke
    have req := r.rank hC hs
    rw [aux.1, mul_add, ← r.rank (h₁.trans hC) hs₁, ← r.rank (h₂.trans hC) hs₂] at req
    linarith only [rke, req]
  rw [split, aux.2.2, mul_add]
  exact (gap_inf ..).trans (add_le_add (hf _ (h₁.trans hC) _ hs₁) (hg _ (h₂.trans hC) _ hs₂))

lemma cand_clip : r.Cand (f ⊓ B.profile) x ↔ r.Cand f x := by
  unfold Cand
  refine forall_congr' fun C => forall_congr' fun h => forall_congr' fun s =>
    forall_congr' fun hs => ?_
  rw [mass_sub, mass_sub, ← inf_assoc, inf_eq_left.mpr
    (inf_le_left.trans ((Box.bar_le_profile hs).trans (Box.profile_mono h)))]

variable {r}

lemma Cand.mono (h : r.Cand f x) (le : y ≤ x) : r.Cand f y :=
  fun C hc s hs => (gap_mono_left le _).trans (h C hc s hs)

lemma Cand.sup (h : r.Cand f x) (h' : r.Cand g x) : r.Cand (f ⊔ g) x := by
  have hc : IsClosed {f | r.Cand f x} := by
    simp only [Cand, ofPred_forall]
    refine isClosed_iInter fun C => isClosed_iInter fun _ => isClosed_iInter fun s =>
      isClosed_iInter fun hs => isClosed_le continuous_const ?_
    exact continuous_const.mul (continuous_mass.comp (continuous_const.sub continuous_id'))
  have hm := measurableSet_le g.measurable f.measurable
  have e : f ⊔ g = f.paste g hm := by
    ext z
    by_cases hz : g z ≤ f z
    · rw [sup_apply, sup_eq_left.mpr hz, paste_mem _ _ _ hz]
    rw [sup_apply, sup_eq_right.mpr (not_le.mp hz).le, paste_notMem _ _ _ hz]
  rw [e]
  exact pasteClosed_of_primitive hc (fun _ => r.paste_cand) h h' hm

lemma Located.greatest (h : r.Located f x) : IsGreatest {y | r.Cand f y} x :=
  ⟨h.cand, fun y hy => gap_nonpos.mp (by simpa using h.bound hy)⟩

lemma Located.rdist_le (h : r.Located f x) (h' : r.Located g y) :
    rdist x y ≤ m * dist f g := by
  rw [dist_comm, dist_eq_mass_sub_add, mul_add]
  exact add_le_add (h'.bound h.cand) (h.bound h'.cand)

private lemma Located.sup_disjoint (h : r.Located f x) (h' : r.Located g y)
    (d : Disjoint f g) : r.Located (f ⊔ g) (x ⊓ y) := by
  refine ⟨(h.cand.mono inf_le_left).sup (h'.cand.mono inf_le_right), ?_⟩
  intro k z hz
  have e : (f ⊔ g) - k = (f - k) + (g - k) := by
    ext a
    have da : (f a ⊓ g a) ≤ 0 := d.eq_bot.le a
    rcases inf_le_iff.mp da with hf|hg
    · simp [le_antisymm hf (f.nonneg_apply a)]
    · simp [le_antisymm hg (g.nonneg_apply a)]
  rw [e, mass_add, mul_add]
  exact (gap_inf ..).trans (add_le_add (h.bound hz) (h'.bound hz))

variable [RankCC α] (r)

private lemma closed : IsClosed {f | ∃ x, r.Located f x} := by
  let := Ranked.metricSpace α
  have := RankMetric.topologicalLattice α
  have : CompleteSpace α := by
    rw [completeSpace_iff_isComplete_univ, show (univ : Set α) = Icc ⊥ ⊤ by ext; simp]
    exact RankCC.complete _ _
  apply IsSeqClosed.isClosed
  intro u f hu hf
  change ∀ n, ∃ x, r.Located (u n) x at hu
  choose v hv using hu
  have cv : CauchySeq v := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    have tc := (cauchySeq_iff_tendsto_dist_atTop_0.mp hf.cauchySeq).const_mul m
    rw [mul_zero] at tc
    exact squeeze_zero (fun _ => dist_nonneg)
      (fun _ => (hv _).rdist_le (hv _)) tc
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete cv
  refine ⟨x, ?_, ?_⟩
  · intro C hc s hs
    refine le_of_tendsto_of_tendsto' (b := atTop) ?_ ?_ (fun n => (hv n).cand C hc s hs)
    · exact (continuous_rk.continuousAt.tendsto.comp hx).sub
        (continuous_rk.continuousAt.tendsto.comp (hx.inf_nhds tendsto_const_nhds))
    · exact (continuous_mass.continuousAt.tendsto.comp
        (tendsto_const_nhds.sub hf)).const_mul _
  · intro g y hy
    refine le_of_tendsto_of_tendsto' (b := atTop) ?_ ?_ (fun n => (hv n).bound hy)
    · exact tendsto_const_nhds.sub
        (continuous_rk.continuousAt.tendsto.comp (tendsto_const_nhds.inf_nhds hx))
    · exact (continuous_mass.continuousAt.tendsto.comp
        (hf.sub tendsto_const_nhds)).const_mul _

theorem exists_located (f : Profile G) : ∃ x, r.Located f x := by
  have : ∃ x, r.Located (f ⊓ B.profile) x := by
    refine Box.bar_induction (P := fun g => ∃ x, r.Located g x) ?_ ?_ ?_ inf_le_right
    · exact r.closed.preimage (continuous_id'.inf continuous_const)
    · exact fun _ h _ hs => ⟨_,r.located_test h hs⟩
    · rintro _ _ _ _ hd ⟨_,hx⟩ ⟨_,hy⟩
      exact ⟨_,hx.sup_disjoint hy hd⟩
  obtain ⟨x,hx⟩ := this
  refine ⟨x,r.cand_clip.mp hx.cand,fun hy => (hx.bound hy).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (mass_le_mass (tsub_le_tsub_right inf_le_left _)) r.nonneg

variable {r}

lemma Located.clip (h : r.Located f x) : r.Located (f ⊓ B.profile) x := by
  obtain ⟨y,hy⟩ := r.exists_located (f ⊓ B.profile)
  have e := le_antisymm (hy.greatest.2 (r.cand_clip.mpr h.cand))
    (h.greatest.2 (r.cand_clip.mp hy.cand))
  rwa [e]

lemma Located.rank (h : r.Located f x) :
    rk (⊤ : α) - rk x = m * (f ⊓ B.profile).mass := by
  have c : r.Cand 0 ⊤ := by
    intro C hc s hs
    rw [gap, top_inf_eq, tsub_zero, r.rank hc hs]
  have upper := h.clip.bound c
  rw [gap, top_inf_eq, tsub_zero] at upper
  refine le_antisymm upper ?_
  have lo := h.cand B le_rfl _ .univ
  rw [gap_eq, mass_sub, mul_sub, ← r.rank le_rfl .univ, inf_comm, ← Box.profile] at lo
  linarith only [lo, rk_mono (show x ≤ x ⊔ r.test B univ from le_sup_left)]

end RectFlags
end OAI.NumberTheory.Langlands.ArithmeticIntersections
