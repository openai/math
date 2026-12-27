module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra.Std
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.DiagonalPanel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wire.Marker
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Tracks

/-!
# Ultralimit of sheets

Boundedness (required for the rank ultralimit with finite lengths) needs to
hold one index at a time, not uniformly over the index semilattice. In
particular one can use diagrams clipped to tops which tend to infinity.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

namespace BSD.P2.Sheet
open _root_.CategoryTheory CategoryTheory SharedCat Filter

variable {I J : Type*} {C : I → Type*} [∀ i, Category* (C i)] [∀ i, Abelian (C i)]
  [SemilatticeInf J] (U : Ultra C) (S : ∀ i, Sheet J (C i))
  (hb : ∀ j, U.Bounded (fun i => (S i).obj j))

@[instance_reducible]
def ultra (hb : ∀ j, U.Bounded (fun i => (S i).obj j)) : Sheet J U.UL :=
  ofIncl
    (fun j => ⟨_,hb j⟩)
    (fun h => U.arrow _ _ (fun i => (S i).incl h))
    (by
      intro j
      rw [← U.arrow_id]
      exact U.arrow_congr _ _ (.of_forall fun i => (S i).incl_refl _))
    (by
      intro j k l h g
      rw [U.arrow_comp_arrow]
      exact U.arrow_congr _ _ (.of_forall fun i => (S i).incl_trans h g))
    (by
      intro j k h
      apply U.mono_arrow
      exact .of_forall fun i => inferInstanceAs (Mono ((S i).incl h)))
    (by
      intro j k l h g
      rw [← U.cut_image, ← U.cut_image, ← U.cut_image, ← U.cut_inf]
      exact U.cut_congr _ (.of_forall fun i => (S i).meet h g))

lemma ultra_obj (j) : (ultra U S hb).obj j = ⟨_,hb j⟩ := rfl

@[simp] lemma ultra_obj_rep (j) :
    ((ultra U S hb).obj j).rep = fun i => (S i).obj j := rfl

lemma ultra_incl {j k} (h : j ≤ k) :
    (ultra U S hb).incl h = U.arrow _ _ (fun i => (S i).incl h) := rfl

lemma ultra_cut {j k} (h : j ≤ k) :
    (ultra U S hb).cut h = U.cut _ (fun i => (S i).cut h) :=
  (U.cut_image _ _ _).symm

lemma ultra_clipCut (j k) :
    (ultra U S hb).clipCut j k = U.cut _ (fun i => (S i).clipCut j k) :=
  ultra_cut ..

lemma reindex_ultra {K : Type*} [SemilatticeInf K] (f : K → J)
    (hf : ∀ a b, f (a ⊓ b) = f a ⊓ f b) :
    (ultra U S hb).reindex f hf =
      ultra U (fun i => (S i).reindex f hf) (fun k => hb (f k)) := rfl

end BSD.P2.Sheet

end

/-!
# Standard rank ultralimits with stationary score laws

If all levels have stationary lengths, a score on an ultralimit object
can be constructed by *exact* level-wise ultralimit. Compatibility with
score operations (for stationary term laws) follows using `Tracks`.

In particular, a wire varying in the family may display reference laws
at each top eventually. We get displays everywhere in the limit, compatibly
with restrictions.
-/

@[expose] public noncomputable section

namespace BSD.P2

open _root_.CategoryTheory CategoryTheory SharedCat Filter
open scoped Topology

namespace Score

lemma valid_of_same_size {L K : Type*} [CompleteLattice L] [MetricSpace L] [LengthLattice L]
    [CompleteLattice K] [MetricSpace K] [LengthLattice K] [CompleteSpace K]
    (g : Score K) (f : ℝ → L) (hf : Antitone f)
    (ht : size (⊤ : L) = size (⊤ : K)) (hs : ∀ t, size (f t) = size (g.level t)) :
    Valid f where
  left a := by
    apply eq_of_le_of_size_le (le_iInf₂ fun _ h => hf h.le)
    rw [hs]
    apply ge_of_tendsto ((continuous_size.tendsto _).comp (g.tendsto_level_left a))
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [Function.comp_apply, ← hs]
    exact size_mono (iInf₂_le t ht)
  exhaustive := by
    apply eq_of_le_of_size_le le_top
    rw [ht]
    apply le_of_tendsto ((continuous_size.tendsto _).comp g.tendsto_level_atBot)
    exact .of_forall fun t => (hs t).ge.trans (size_mono (le_iSup _ _))
  separates := by
    symm
    apply eq_of_le_of_size_le bot_le
    rw [size_bot, ← @size_bot K]
    apply ge_of_tendsto ((continuous_size.tendsto _).comp g.tendsto_level_atTop)
    exact .of_forall fun t => (size_mono (iInf_le _ t)).trans (hs t).le

lemma Tracks.of_exact {I : Type*} {L : I → Type*} {K : Type*}
    [∀ i, CompleteLattice (L i)] [CompleteLattice K]
    {φ : BoundedLatticeHom (∀ i, L i) K}
    {f : ∀ i, Score (L i)} {F : Score K}
    (h : ∀ t, F.level t = φ (fun i => (f i).level t)) :
    Tracks φ f F := by
  apply Tracks.of_level
  intro a
  simpa only [← h] using F.left a

end Score

variable {I : Type*} {C : I → Type*} [∀ i, Category* (C i)] [∀ i, Abelian (C i)]
  [∀ i, Length (C i)] [∀ i, Length.Complete (C i)] {v : Ultrafilter I}
  [Length.Complete (Ultra.std C v).UL]

namespace Score

variable (X : (Ultra.std C v).UL)
variable (f : ∀ i, Score (Subobject (X.rep i))) {d : ℝ} {s : ℝ → ℝ}

/-- Stationary score law gives a level-wise exact ultralimit. -/
lemma exists_level_std
    (hl : ∀ᶠ i in v, len (X.rep i) = d)
    (hs : ∀ᶠ i in v, ∀ t, size ((f i).level t) = s t) :
    ∃ F : Score (Subobject X), ∀ t,
      F.level t = (Ultra.std C v).cut X (fun i => (f i).level t) := by
  let l t := (Ultra.std C v).cut X (fun i => (f i).level t)
  suffices Valid l from ⟨ofValid l this, fun _ => rfl⟩
  obtain ⟨i₀,hl₀,hs₀⟩ := (hl.and hs).exists
  apply valid_of_same_size (f i₀)
  · exact fun _ _ h => (Ultra.std C v).cut_mono X (fun i => (f i).antitone h)
  · simp only [size_top, hl₀]
    exact tendsto_nhds_unique (Ultra.std_tendsto_len X)
      (tendsto_const_nhds.congr' (hl.mono fun _ h => h.symm))
  · intro t
    rw [hs₀]
    exact tendsto_nhds_unique (Ultra.std_tendsto_size X _)
      (tendsto_const_nhds.congr' (hs.mono fun _ h => (h t).symm))

variable {X f} {F : Score (Subobject X)}

lemma Tracks.level_std (h : Tracks ((Ultra.std C v).cutHom X) f F)
    (hl : ∀ᶠ i in v, len (X.rep i) = d)
    (hs : ∀ᶠ i in v, ∀ t, size ((f i).level t) = s t) (t) :
    F.level t = (Ultra.std C v).cut X (fun i => (f i).level t) := by
  obtain ⟨G,hG⟩ := exists_level_std X f hl hs
  rw [h.unique (Tracks.of_exact hG)]
  exact hG _

lemma Tracks.size_std (h : Tracks ((Ultra.std C v).cutHom X) f F)
    (hl : ∀ᶠ i in v, len (X.rep i) = d)
    (hs : ∀ᶠ i in v, ∀ t, size ((f i).level t) = s t) (t) :
    size (F.level t) = s t := by
  rw [h.level_std hl hs]
  exact tendsto_nhds_unique (Ultra.std_tendsto_size X _)
    (tendsto_const_nhds.congr' (hs.mono fun _ h => (h t).symm))

end Score

namespace Wire

variable (W : ∀ i, Wire (C i))
  (hb : ∀ p, (Ultra.std C v).Bounded (fun i => (W i).obj p)) {r : ℝ}

omit [∀ i, Length.Complete (C i)] [Length.Complete (Ultra.std C v).UL] in
lemma bounded_ultra_of_local
    (hl : ∀ p, ∀ᶠ i in v, (W i).HasLengthsBelow r p) :
    ∀ p, (Ultra.std C v).Bounded (fun i => (W i).obj p) :=
  fun p => Ultra.std_bounded ((hl p).mono fun _ h => (h p le_rfl).le)

omit [∀ i, Length.Complete (C i)] [Length.Complete (Ultra.std C v).UL] in
lemma lengths_ultra_below {p}
    (hl : ∀ᶠ i in v, (W i).HasLengthsBelow r p) :
    HasLengthsBelow (Sheet.ultra (Ultra.std C v) W hb) r p :=
  fun q h => tendsto_nhds_unique (Ultra.std_tendsto_len _)
    (tendsto_const_nhds.congr' (hl.mono fun _ hi => (hi q h).symm))

omit [∀ i, Length.Complete (C i)] [Length.Complete (Ultra.std C v).UL] in
lemma lengths_ultra
    (hl : ∀ p, ∀ᶠ i in v, (W i).HasLengthsBelow r p) :
    HasLengths (Sheet.ultra (Ultra.std C v) W hb) r :=
  fun p => lengths_ultra_below W hb (hl p) p le_rfl

/-- Exact transport of depth levels; the length factors need not be constant. -/
lemma depth_ultra (U : Ultra C) [Length.Complete U.UL]
    (hb : ∀ p, U.Bounded (fun i => (W i).obj p)) {p}
    (hl : ∀ᶠ i in U.u, ∃ c, (W i).HasLengthsBelow c p)
    (h : HasLengthsBelow (Sheet.ultra U W hb) r p) (d : Pole) (t : ℝ) :
    (depth (Sheet.ultra U W hb) p d).level t =
      U.cut _ (fun i => ((W i).depth p d).level t) := by
  by_cases hd : 0 < d
  · rw [h.depth_level hd, Sheet.ultra_cut]
    apply U.cut_congr
    filter_upwards [hl] with i hi
    obtain ⟨_,hi⟩ := hi
    exact (hi.depth_level hd t).symm
  · simp only [depth_of_not_pos _ _ hd, Score.level_zero]
    by_cases ht : t ≤ 0
    · simp [ht]
    · simp [ht]

variable {κ : Type} {P : κ → Pencil} {p : Pole} {a : κ → ℚ} {u : Factorial}

/-- Jets and reference law at one top. -/
lemma exists_display_ultra
    (j : ∀ i k, (P k).Point → Score (Subobject ((W i).obj p)))
    (hl : ∀ᶠ i in v, (W i).HasLengthsBelow r p)
    (hd : ∀ᶠ i in v, (W i).Displays P p (j i) u a r) :
    ∃ J,
      Displays (Sheet.ultra (Ultra.std C v) W hb) P p J u a r ∧
      ∀ k x t, (J k x).level t =
        (Ultra.std C v).cut _ (fun i => (j i k x).level t) := by
  let V : Wire _ := Sheet.ultra (Ultra.std C v) W hb
  have len' : ∀ᶠ i in v, len ((V.obj p).rep i) = r * p.width⁺ :=
    hl.mono fun _ hi => hi p le_rfl
  have sizes (e : Term (Marker P)) :
      ∀ᶠ i in v, ∀ t, size ((e.eval ((W i).mark P p (j i))).level t) =
        r * reference u P a p.width e t :=
    hd.mono fun _ hi => hi e
  choose J hJ using fun k x =>
    Score.exists_level_std (V.obj p) (fun i => j i k x) len' (sizes (.atom (.jet k x)))
  refine ⟨J, ?_, hJ⟩
  have tracks (m) :
      Score.Tracks ((Ultra.std C v).cutHom (V.obj p))
        (fun i => (W i).mark P p (j i) m) (V.mark P p J m) := by
    cases m with
    | jet k x => exact Score.Tracks.of_exact (hJ k x)
    | pin d =>
      by_cases hp : d.IsPin
      · simp only [mark_pin _ _ _ _ hp]
        exact Score.Tracks.of_exact (depth_ultra W (Ultra.std C v) hb
          (hl.mono fun _ hi => ⟨_,hi⟩) (lengths_ultra_below W hb hl) d)
      · simp only [mark_pin_of_neg _ _ _ _ (fun h => hp h.1)]
        exact .zero
  intro e t
  exact (Score.Tracks.eval tracks e).size_std len' (sizes e) t

/-- Wires displaying stationary laws (one top at a time) give an
ultralimit wire displaying the laws everywhere. -/
lemma exists_jets_ultra
    (j : ∀ i, (W i).Jets P)
    (hl : ∀ p, ∀ᶠ i in v, (W i).HasLengthsBelow r p)
    (hc : ∀ i, JetsCompat (j i))
    (hd : ∀ p, ∀ᶠ i in v, (W i).Displays P p (j i p) u a r) :
    ∃ J : Jets (Sheet.ultra (Ultra.std C v) W hb) P, JetsCompat J ∧
      (∀ p, Displays (Sheet.ultra (Ultra.std C v) W hb) P p (J p) u a r) ∧
      ∀ p k x t, (J p k x).level t =
        (Ultra.std C v).cut _ (fun i => (j i p k x).level t) := by
  choose J hJ h using fun p =>
    exists_display_ultra W hb (fun i => j i p) (hl p) (hd p)
  refine ⟨J, ?_, hJ, h⟩
  intro p q hp k x t
  rw [h, h, Sheet.ultra_incl, ← Ultra.cut_pull]
  exact Ultra.cut_congr _ _ (.of_forall fun i => hc i hp k x t)

end Wire
end BSD.P2

end
end OAI.NumberTheory.BirchSwinnertonDyer
