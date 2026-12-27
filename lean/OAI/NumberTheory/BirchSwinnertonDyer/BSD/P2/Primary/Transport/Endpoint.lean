module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Transport.Realized
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Transport.Boost
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Mask

/-!
# Cut matching and boosted laws

Conveniences for using recovery. Corresponding levels of recovered
tests give a partial bijection primary→secondary that preserves
sizes and meets.

A `Pair` specifies a strict correspondence (primary threshold is
reached also before taking limits). A `Lever` is like this with
complements along, so that boost applies on the corresponding cuts.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology Set

namespace BSD.P2.Primary.Transport
open SharedCat Score

variable {u : Ultrafilter ℕ} {X : ℕ → Type*}
    [∀ n, CompleteLattice (X n)] [∀ n, MetricSpace (X n)]
    [∀ n, LengthLattice (X n)] [∀ n, CompleteSpace (X n)]
    {Y : Type*} [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y] [CompleteSpace Y]
    {tr : Transport u X Y}
    {x x' : ∀ n, X n} {y y' : Y} {f : ∀ n, Score (X n)} {a : ℝ}

/-- A match between limit lattices by recovered score level. -/
def Mark (tr : Transport u X Y) (z : tr.Z) (y : Y) :=
  ∃ f, tr.Rec f ∧ (tr.bar f).level 0 = z ∧ (tr.send f).level 0 = y

lemma Rec.mark (hf : tr.Rec f) (a) :
    tr.Mark ((tr.bar f).level a) ((tr.send f).level a) := by
  refine ⟨_,hf.shift (-a),?_,?_⟩
  · simp [tr.bar_shift hf.uniform]
  · simp [tr.send_shift hf.uniform]

namespace Mark
variable {z z' : tr.Z}

lemma size_eq (h : tr.Mark z y) : size y = size z := by
  obtain ⟨_,hf,rfl,rfl⟩ := h
  exact hf.size_level _

lemma inf (h : tr.Mark z y) (h' : tr.Mark z' y') : tr.Mark (z ⊓ z') (y ⊓ y') := by
  obtain ⟨_,hf,rfl,rfl⟩ := h
  obtain ⟨_,hg,rfl,rfl⟩ := h'
  exact ⟨_,hf.inf hg, by rw [tr.bar_inf hf.uniform hg.uniform]; rfl,
    by rw [tr.send_inf hf hg]; rfl⟩

lemma le (h : tr.Mark z y) (h' : tr.Mark z' y') (hz : z ≤ z') : y ≤ y' := by
  apply inf_eq_left.mp
  apply eq_of_le_of_size_eq inf_le_left
  rw [(h.inf h').size_eq,h.size_eq,inf_eq_left.mpr hz]

end Mark

lemma Pair.mark (h : tr.Pair x y) : tr.Mark (tr.cut x) y := by
  obtain ⟨_,hf,_,e,rfl⟩ := h
  exact ⟨_,hf,e,rfl⟩

lemma Pair.tendsto (h : tr.Pair x y) : Tendsto (fun n => size (x n)) ↑u (𝓝 (size y)) :=
  h.mark.size_eq.symm ▸ tr.tendsto x

lemma Pair.size_eq (h : tr.Pair x y) {b} (hb : ∀ᶠ n in u, size (x n) = b) :
    size y = b :=
  tendsto_nhds_unique h.tendsto
    (tendsto_const_nhds.congr' (hb.mono fun _ => Eq.symm))

lemma Pair.le (h : tr.Pair x y) (h' : tr.Pair x' y')
    (hx : ∀ᶠ n in u, x n ≤ x' n) : y ≤ y' :=
  h.mark.le h'.mark (tr.cut_mono hx)

lemma Pair.eq (h : tr.Pair x y) (h' : tr.Pair x' y')
    (hx : ∀ᶠ n in u, x n = x' n) : y = y' :=
  le_antisymm (h.le h' (hx.mono fun _ => Eq.le)) (h'.le h (hx.mono fun _ => Eq.ge))

lemma Pair.congr (h : tr.Pair x y) (hx : ∀ᶠ n in u, x n = x' n) : tr.Pair x' y := by
  obtain ⟨_,hf,e,E,rfl⟩ := h
  refine ⟨_,hf,?_,E.trans (tr.cut_congr hx),rfl⟩
  filter_upwards [hx,e] with n hn
  rw [hn]
  exact id

lemma Pair.inf (h : tr.Pair x y) (h' : tr.Pair x' y') :
    tr.Pair (fun n => x n ⊓ x' n) (y ⊓ y') := by
  obtain ⟨_,hf,e,E,rfl⟩ := h
  obtain ⟨_,hg,d,D,rfl⟩ := h'
  refine ⟨_,hf.inf hg,?_,?_,by rw [tr.send_inf hf hg]; rfl⟩
  · filter_upwards [e,d] with n hn hn'
    exact ⟨inf_le_of_left_le hn.1,by rw [level_inf,hn.2,hn'.2]⟩
  · rw [tr.bar_inf hf.uniform hg.uniform,level_inf,E,D,tr.cut_inf]

def Lever (tr : Transport u X Y) (x : ∀ n, X n) (y : Y) :=
  ∃ f, tr.Rec f ∧
    (∀ᶠ n in u, (f n).Split) ∧
    (∀ᶠ n in u, f n ≤ 0 ∧ (f n).level 0 = x n) ∧
    (tr.bar f).level 0 = tr.cut x ∧
    (tr.send f).level 0 = y

lemma Lever.pair (h : tr.Lever x y) : tr.Pair x y := by
  obtain ⟨_,hf,_,h⟩ := h; exact ⟨_,hf,h⟩

lemma Rec.lever (hf : tr.Rec f)
    (hs : ∀ᶠ n in u, (f n).Split)
    (m : ℝ → ℝ) (hm : ∀ᶠ n in u, ∀ t, size ((f n).level t) = m t)
    (hx : ∀ᶠ n in u, (f n).level a = x n) :
    tr.Lever x ((tr.send f).level a) := by
  refine ⟨_, (hf.shift (-a)).inf (.zero tr), ?_, ?_, ?_, ?_⟩
  · filter_upwards [hs] with n hn t
    rcases le_or_gt t 0 with h|h
    · simp [h]; exact hn _
    · simp [h.not_ge]; exact ⟨_,isCompl_bot_top⟩
  · filter_upwards [hx] with n hn
    exact ⟨inf_le_right,by simpa⟩
  · rw [tr.bar_inf (hf.uniform.shift _) .zero]
    simp [tr.bar_shift hf.uniform]
    exact (tr.level_bar_stable hf.uniform m hm a).1.symm.trans (tr.cut_congr hx)
  · rw [tr.send_inf (hf.shift _) (.zero tr)]
    simp [tr.send_shift hf.uniform]

lemma Pair.bot (tr : Transport u X Y) : tr.Pair (fun _ => ⊥) ⊥ := by
  refine ⟨_,.const tr (-1),.of_forall fun _ => ⟨const_mono (by norm_num), by simp⟩,
    by simp [tr.cut_bot], by simp⟩

lemma Pair.top (tr : Transport u X Y) : tr.Pair (fun _ => ⊤) ⊤ :=
  ⟨_,.zero tr,.of_forall fun _ => ⟨le_rfl,by simp⟩,by simp [tr.cut_top], by simp⟩

lemma Lever.top (tr : Transport u X Y) : tr.Lever (fun _ => ⊤) ⊤ :=
  ⟨_, .zero tr, .of_forall fun _ _ => by
      rw [level_zero]; split
      · exact ⟨_, isCompl_top_bot⟩
      · exact ⟨_, isCompl_bot_top⟩,
    .of_forall fun _ => ⟨le_rfl, by simp⟩, by simp [tr.cut_top], by simp⟩

variable {M : Type*}

private lemma rank_mask (F : Option M → Score Y)
    (hb : ∀ i, (F i).Bounded) (hg : (F none).level 0 ⊓ y = y')
    (e : Term M) (b) :
    Tendsto (fun k => size (((Term.maskWith (.atom none) (fun i => .atom (some i)) e k).eval
      (fun i => (F i).restrict y)).level b)) atTop
      (𝓝 (size ((e.eval (fun i => (F (some i)).restrict y')).level b))) := by
  have hle : y' ≤ y := hg ▸ inf_le_right
  let φ : Iic y' → Iic y := fun x => ⟨x, le_trans x.prop hle⟩
  have enc : IsEnlargement φ := ⟨rfl, fun _ _ => rfl, fun _ _ => rfl,
    (show Isometry φ from fun _ _ => rfl).continuous⟩
  exact (continuous_size.tendsto _).comp ((e.masked_maskWith enc
    (w := fun i => (F i).restrict y) (Z := .atom none)
    (k := fun i => .atom (some i))
    (Subtype.ext hg)
    (fun i _ => (hb (some i)).map (isMap_restrict _))
    (fun i _ t => Subtype.ext (show ((F (some i)).level t ⊓ y) ⊓ y' = _ by
      rw [inf_assoc, inf_eq_right.mpr hle]; rfl))).tendsto b)

private lemma Lever.rank (h : tr.Lever x y)
    (z : M → ∀ n, Score (X n)) (hz : ∀ i, tr.Rec (z i))
    (hs : ∀ e : Term M, ∀ᶠ n in u,
      (e.eval (fun i => (z i n).restrict (x n))).Split)
    (e : Term M) (b) :
    size ((e.eval (fun i => (tr.send (z i)).restrict y)).level b) =
      size ((e.eval (fun i => (tr.bar (z i)).restrict (tr.cut x))).level b) := by
  obtain ⟨R, hR, hs', hr, hp, rfl⟩ := h
  rw [← hp]
  refine (tr.boost R hR (hr.mono fun _ => And.left) hs'
    ((tr.cut_congr (hr.mono fun _ => And.right)).trans hp.symm)
    z hz ?_ e e).1 b
  intro e
  filter_upwards [hr, hs e] with n hn hn'
  rwa [hn.2]

/-- Boosted law after a further prior (`x'`, cut out on `x` by atom none).
All generators on `x'` lift to recovered tests on the whole tape. It
suffices to have complements for expressions in the lifts (including
the gate) already on `x`, and rank stabilization on `x'`. -/
theorem Lever.law {r : Term M → ℝ → ℝ} (h : tr.Lever x y)
    (z : Option M → ∀ n, Score (X n))
    (hz : ∀ i, tr.Rec (z i))
    (hs : ∀ e : Term (Option M), ∀ᶠ n in u,
      (e.eval (fun i => (z i n).restrict (x n))).Split)
    (gate : (tr.bar (z none)).level 0 ⊓ tr.cut x = tr.cut x')
    (hp : tr.Pair x' y')
    (g : ∀ n, M → Score (Iic (x' n)))
    (hr : ∀ e : Term M, ∀ᶠ n in u, ∀ a, size ((e.eval (g n)).level a) = r e a)
    (hl : ∀ i, ∀ᶠ n in u, (z (some i) n).restrict (x' n) = g n i)
    {d : M → ℝ → Y}
    (hd : ∀ i a, tr.Pair (fun n => (g n i).level a) (d i a)) :
    Law r y' d := by
  have gate' : (tr.send (z none)).level 0 ⊓ y = y' := by
    have q := ((hz none).mark 0).inf h.pair.mark
    exact le_antisymm (q.le hp.mark gate.le) (hp.mark.le q gate.ge)
  let F i := (tr.send (z (some i))).restrict y'
  have rank (e : Term M) (a) : size ((e.eval F).level a) = r e a := by
    refine (tendsto_nhds_unique
      (rank_mask _ (fun i => tr.send_bounded (hz i).uniform) gate' e a)
      ((rank_mask _ (fun i => tr.bar_bounded (hz i).uniform) gate e a).congr
        (fun k => (h.rank z hz hs _ _).symm))).trans ?_
    refine (stable_of_tracks
      (Tracks.eval (fun i => (tr.tracks (hz (some i)).uniform).restrict x') e)
      (fun v => tr.tendsto (fun n => (v n).1)) _ ?_ a).2
    filter_upwards [eventually_all.mpr (fun i : e.vars => hl i), hr e] with n hn hn'
    rwa [e.eval_congr (fun i hi => hn ⟨i,hi⟩)]
  refine ⟨F, fun i a => ?_, rank⟩
  symm
  apply eq_of_le_of_size_eq
  · have hq := (hd i a).mark
    apply le_inf
    · refine hq.le ((hz (some i)).mark a)
        (le_trans ?_ (tr.cut_le_level_bar (hz (some i)).uniform a))
      apply tr.cut_mono
      filter_upwards [hl i] with n hn
      rw [← hn]; exact inf_le_left
    · exact hq.le hp.mark (tr.cut_mono (.of_forall fun n => ((g n i).level a).2))
  · rw [← size_Iic]
    exact ((hd i a).size_eq ((hr (.atom i)).mono fun _ hn => hn a)).trans
      (rank (.atom i) a).symm

end BSD.P2.Primary.Transport

end OAI.NumberTheory.BirchSwinnertonDyer
