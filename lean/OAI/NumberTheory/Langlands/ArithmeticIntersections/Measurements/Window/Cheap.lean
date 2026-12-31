module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.TestBasics
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.BookLemmas

/-!
# The cheap-purchase filter on states

Auxiliary device for taking limits of costs. Used in the activation argument.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

namespace Window
open Filter
open scoped Topology

variable {p : ℕ} [Fact p.Prime] {N L : Type} [Finite L]
variable (w : Window p N) {I : Type*} {l : Filter I}

/-- Along `w.cheap S l`, the parameter is sampled according to `l` and
we extend `S` to a state already containing specified auxiliaries.
We can ask for any finite number of cheap purchases at once. -/
def cheap (S : w.State L) (l : Filter I) : Filter (I × w.State L) where
  sets := {s | ∃ U : I → w.State L,
    Tendsto (fun i => w.gap S (U i)) l (𝓝 0) ∧
    ∀ᶠ i in l, ∀ T, w.Free T (U i) → (i,T) ∈ s}
  univ_sets := ⟨fun _ => S, by simp [gap, tendsto_const_nhds], by simp⟩
  sets_of_superset := by
    rintro _ _ ⟨U,hU,h⟩ hs
    exact ⟨U,hU,h.mono fun _ hi T hT => hs (hi T hT)⟩
  inter_sets := by
    rintro _ _ ⟨U,hU,h⟩ ⟨V,hV,h'⟩
    refine ⟨fun i => U i ⊔ V i, ?_, ?_⟩
    · apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (show Tendsto (fun i => w.gap S (U i) + w.gap S (V i)) l _ by simpa using hU.add hV)
        (fun _ => bot_le)
      intro i
      simpa only [sup_idem] using State.gapLim_sup_le w.U S (U i) S (V i)
    · filter_upwards [h,h'] with i hi hi' T hT
      rw [w.free_sup] at hT
      exact ⟨hi T hT.1, hi' T hT.2⟩

variable {S : w.State L}

lemma cheap_param {P : I → Prop} (h : ∀ᶠ i in l, P i) (S : w.State L) :
    ∀ᶠ z in w.cheap S l, P z.1 :=
  ⟨fun _ => S, by simp [gap, tendsto_const_nhds], h.mono fun _ hp _ _ => hp⟩

lemma cheap_free {U : I → w.State L}
    (h : Tendsto (fun i => w.gap S (U i)) l (𝓝 0)) :
    ∀ᶠ z in w.cheap S l, w.Free z.2 (U z.1) :=
  ⟨U,h,Eventually.of_forall fun _ _ h' => h'⟩

/-- A fixed goal which becomes free after cheap purchases is already free. -/
lemma free_of_cheap [l.NeBot] {U : w.State L}
    (h : ∀ᶠ z in w.cheap S l, w.Free z.2 U) :
    w.Free S U := by
  obtain ⟨V,hV,h⟩ := h
  apply nonpos_iff_eq_zero.mp
  apply ge_of_tendsto hV
  filter_upwards [h] with i hi
  have hfree : w.Free (V i) U := hi _ (.refl ..)
  exact hfree.gapLim_right S

variable {X : Type} [Finite X] {x : L → X}

lemma held_of_cheap [l.NeBot] {v}
    (h : ∀ᶠ z in w.cheap S l, w.Held z.2 v x) :
    w.Held S v x :=
  w.held_iff.mpr (w.free_of_cheap (h.mono fun _ => w.held_iff.mp))

variable [Nonempty L]

lemma move_gap {u} (hx : w.Held S u x) (v) :
    w.gap S (w.record v x) ≤ ENNReal.ofReal (Book.distE u v * Real.log (Nat.card X)) := by
  classical
  obtain ⟨m⟩ := ‹Nonempty L›
  let : Nonempty X := ⟨x m⟩
  refine ((w.held_iff.mp hx).gapLim_left _).trans (State.gapLim_le ?_)
  refine Eventually.of_forall fun i => Probe.gap_le_ofReal ?_
  have h := (w.c i).D.records_cost (Finset.mem_insert_self u {v}) x
  rw [(w.c i).bookLaw.width_pair] at h
  exact (State.val_mono ((w.c i).D.record_mem (by simp) x)).trans h

lemma cheap_held {a : Apt N} {t : ℝ} {u : Plane} {v : I → Plane}
    (hx : w.Held S (a.atTime t u) x) (hv : Tendsto v l (𝓝 u)) :
    ∀ᶠ z in w.cheap S l, w.Held z.2 (a.atTime t (v z.1)) x := by
  simp only [w.held_iff]
  refine w.cheap_free (U := fun i => w.record (a.atTime t (v i)) x) ?_
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _
    (fun _ => bot_le) (fun i => w.move_gap hx (a.atTime t (v i)))
  have hd (v' : Plane) : Book.distE (a.atTime t u) (a.atTime t v') = dist u v' := by
    rw [← a.distE_site]
    simp [Apt.atTime, Book.distE, Apt.site]
  simp only [hd]
  change Tendsto _ _ (𝓝 (0 : ENNReal))
  have h : Tendsto (fun i => dist u (v i)) l (𝓝 0) := by
    simpa only [dist_self] using (tendsto_const_nhds (x := u)).dist hv
  simpa only [zero_mul, ENNReal.ofReal_zero] using
    ENNReal.tendsto_ofReal (h.mul_const (Real.log (Nat.card X)))

open MeasureTheory

variable [VerticalSystem] [TestAPI] [Nontrivial N]

/-- Asymptotically supplied tests. -/
lemma cheap_profile [l.IsCountablyGenerated]
    {t} (hx : w.Held S (0,t) x) (a : Apt N)
    {r : Reading p X} (hr : r.Valid) (hw : r.weight = 1)
    {f : I → Plane → ℝ} (hf : ∀ i, IsDepth (f i))
    {g : Plane → ℝ} (hg : Integrable g (Λ Plane))
    (hb : ∀ᶠ i in l, ∀ q, f i q ≤ g q)
    (hl : ∀ᵐ q ∂Λ Plane, ∃ y : ℝ, Tendsto (fun i => f i q) l (𝓝 y) ∧
      ENNReal.ofReal y ≤ (w.spectrum S).profile a t x r q) :
    ∀ᶠ z in w.cheap S l, ∀ q, q ≠ 0 →
      ENNReal.ofReal (f z.1 q) ≤ (w.spectrum z.2).profile a t x r q := by
  suffices h : Tendsto (fun i => w.gap S (w.pull x (w.test a t r (f i)))) l (𝓝 0) from
    (w.cheap_free h).mono fun z hz => (w.accepts_test hr (hf z.1) hz).2

  let d := (w.spectrum S).profile a t x r
  have hd : Measurable d := ((w.spectrum S).profile_lsc a t x hr).measurable
  have hcost : Tendsto (fun i => ∫⁻ q, ENNReal.ofReal (f i q) - d q ∂Λ Plane) l (𝓝 0) := by
    rw [← lintegral_zero (μ := Λ Plane)]
    refine tendsto_lintegral_filter_of_dominated_convergence _
      (Eventually.of_forall fun i => (hf i).measurable_ofReal.sub hd) ?_
      hg.lintegral_lt_top.ne ?_
    · exact hb.mono fun i hi => Eventually.of_forall fun q =>
        tsub_le_self.trans (ENNReal.ofReal_le_ofReal (hi q))
    · filter_upwards [hl] with q hq
      obtain ⟨y,hy,h⟩ := hq
      rw [← tsub_eq_zero_of_le h]
      exact ENNReal.Tendsto.sub (ENNReal.tendsto_ofReal hy) tendsto_const_nhds
        (.inl ENNReal.ofReal_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcost
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hb] with i hi
  have hfi : Integrable (fun q => (f i q)⁺) (Λ Plane) :=
    (hg.sup (integrable_zero ..)).mono_nonneg (hf i).measurable_posPart.aestronglyMeasurable
      (Eventually.of_forall fun _ => posPart_nonneg _)
      (Eventually.of_forall fun q => max_le_max (hi q) le_rfl)
  simpa only [hw, ENNReal.ofReal_one, one_mul] using
    w.test_cost hx hr (hf i) (w.affordable_of_integrable hx hfi)

end Window
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
