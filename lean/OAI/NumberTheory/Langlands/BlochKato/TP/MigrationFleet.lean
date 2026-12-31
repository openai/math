module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.HD
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Transfer.DC

/-!
# Fleet: batch transfer a family of frames

This is on total cochains (`A`) of a Fabric, as in `Point.Transfer.DC`. The W's for
all hyper twists correspond to the batch of W's at any drawn twists.
And denominators of finite cuts can likewise be read off. See also the
corresponding bridge on the slot complexes and their cohomology.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Filter Scale Studio
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {I : ℕ → Type}
variable {c l : Set (HD I K)} {c' l' : RowSeq I (Set (Paint K))}
variable {d e : HD I K} {d' e' : RowSeq I (Paint K)}


namespace Studio

/-- Rowwise evaluation of a cut set via the standard representatives. -/
def dropCuts (c : Set (HD I K)) : RowSeq I (Set (Paint K)) :=
  fun n i => (fun d => reps d n i) '' c

/-- Drawing a finite cut set. It doesn't track multiplicity; that's OK for
slot identification. For cut regularity watch out for collisions. -/
structure Cart (c : Set (HD I K)) (c' : RowSeq I (Set (Paint K))) : Prop where
  finite : c.Finite
  nonneg : ∀ d ∈ c, 0 ≤ d
  eventually : ∀ᶠ n in uf.f, ∀ i, dropCuts c n i = c' n i

lemma Cart.drop (hc : c.Finite) (hn : ∀ d ∈ c, 0 ≤ d) : Cart c (dropCuts c) :=
  ⟨hc, hn, .of_forall fun _ _ => rfl⟩

lemma Cart.subset (h : Cart c c') (k : Cart l l') (a : c ⊆ l) :
    ∀ᶠ n in uf.f, ∀ i, c' n i ⊆ l' n i := by
  filter_upwards [h.eventually, k.eventually] with n h k i
  rw [← h, ← k]
  exact Set.image_mono a

lemma Cart.eq (h : Cart c c') (k : Cart c l') : ∀ᶠ n in uf.f, ∀ i, c' n i = l' n i := by
  filter_upwards [h.eventually, k.eventually] with n h k i
  rw [← h, ← k]

lemma Cart.mem (h : Cart c c') (hd : Draw d d') (a : d ∈ c) :
    ∀ᶠ n in uf.f, ∀ i, d' n i ∈ c' n i := by
  filter_upwards [h.eventually, hd.eventually] with n h hd i
  rw [← hd, ← h]
  exact Set.mem_image_of_mem _ a

lemma Cart.empty : Cart (∅ : Set (HD I K)) (fun _ _ => ∅) :=
  ⟨Set.finite_empty, by simp, by simp [dropCuts]⟩

lemma Cart.insert (h : Cart c c') (hd : Draw d d') (hp : 0 ≤ d) :
    Cart (insert d c) (fun n i => insert (d' n i) (c' n i)) := by
  refine ⟨h.finite.insert _, by simpa using And.intro hp h.nonneg, ?_⟩
  filter_upwards [hd.eventually, h.eventually] with n e he i
  rw [← e, ← he]
  simp [dropCuts, Set.image_insert_eq]

lemma Cart.singleton (hd : Draw d d') (hp : 0 ≤ d) :
    Cart {d} (fun n i => {d' n i}) := by simpa using Cart.empty.insert hd hp

end Studio

namespace Point.Transfer

variable {E : ℕ → Point} {s : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
  (T : Point.Transfer E uf.ultra s κ)
  (F : ∀ n, I n → Fabric (E n).R (Paint K))

/-- Fleet. `A` has underlying module definitionally `T.lanes` of the `A` family. -/
abbrev fleet : Fabric T.target.R (HD I K) where
  A := T.dc (fun n i => (F n i).A)
  w d := T.dcSub (fun n i => (F n i).w (reps d n i))
  mono := by
    intro d e h
    apply T.dcSub_mono
    filter_upwards [((draw d).le (draw e)).mp h] with n h i
    exact (F n i).mono (h i)

lemma fleet_w (hd : Draw d d') : ((T.fleet F).w d).space =
    T.lane (fun n i => ((F n i).w (d' n i)).space) := by
  change T.lane _ = _
  apply T.lane_congr
  filter_upwards [hd.eventually] with n h i
  rw [h]

lemma fleet_W (hd : Draw d d') : (T.fleet F).W d =
    T.lane (fun n i => (F n i).W (d' n i)) := by
  simp only [Fabric.W]
  rw [fleet_w T F hd, lane_inf]
  congr 1
  exact T.dc_cycles _ _

private lemma fleet_den_drop (hc : c.Finite) (hn : ∀ a ∈ c, 0 ≤ a) (hd : Draw d d') :
    ((T.fleet F).den c d).space =
    T.lane (fun n i => ((F n i).den (dropCuts c n i) (d' n i)).space) := by
  induction c, hc using Set.Finite.induction_on with
  | empty => simp [dropCuts, lane_bot]
  | @insert a c _ _ ih =>
    have ha := hn a (Set.mem_insert _ _)
    rw [Fabric.den_insert _ ha, DC.Sub.sup_space,
      T.fleet_w F (hd.sub (draw a)), ih (fun z hz => hn _ (.inr hz)), ← lane_sup]
    apply T.lane_congr
    filter_upwards [(draw_zero.le (draw a)).mp ha] with n h i
    simp only [dropCuts, Set.image_insert_eq]
    rw [Fabric.den_insert _ (h i), DC.Sub.sup_space]

lemma fleet_den (hc : Cart c c') (hd : Draw d d') :
    ((T.fleet F).den c d).space =
    T.lane (fun n i => ((F n i).den (c' n i) (d' n i)).space) := by
  rw [T.fleet_den_drop F hc.finite hc.nonneg hd]
  apply T.lane_congr
  filter_upwards [hc.eventually] with n e i
  rw [e]

end Point.Transfer
end OAI.NumberTheory.Langlands.BlochKato.TP
