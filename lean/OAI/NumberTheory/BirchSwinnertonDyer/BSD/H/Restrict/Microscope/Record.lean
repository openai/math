module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Rank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Path
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Grade
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Distance

/-!
# The limiting sample

Given a lift on score spaces and a sharp microscope, build a record
score in the limiting lattice from sampling any uniformly bounded
primary test. The lower-tail loss and the cross estimate imply the
record exists with the same bounds. It is superadditive (because
restriction is); thus shift-equivariant, and monotone up from
tests with complemented levels (via paths from P2).
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set Filter Topology
namespace BSD.H.Restrict.Microscope
open SharedCat P2 P2.Score P2.Primary

section
variable {L : Type} [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]
  {f : Score L}

private lemma trace_low (hf : f.L1) (a : ℝ) :
    (f ⊓ const a).trace - a * size (⊤ : L) = (f.shift (-a) ⊓ 0).trace := by
  simpa [shift_inf, sub_eq_add_neg, zero_eq] using
    (trace_shift (hf.inf (.const a)) (-a)).symm

private lemma low_gap (hf : f.L1) {a s : ℝ} (hs : s < a) :
    (a-s) * (size (⊤ : L) - size (f.level s)) ≤ - (f.shift (-a) ⊓ 0).trace := by
  have h := (div_le_iff₀' (sub_pos.mpr hs)).mp ((call_slope_bounds hf hs).2.trans
    (size_mono (f.strict_le_level _)))
  rw [call_via_inf hf, call_via_inf hf] at h
  have h' := trace_mono (hf.inf (.const s)) (.const s) inf_le_right
  rw [trace_const] at h'
  rw [← trace_low hf]
  linarith only [h,h']

private lemma high_gap (g : Score L) (hg : g.L1) {a b s : ℝ} (hs : b < s) :
    b * size (⊤ : L) + (s-b) * size (f.level s) ≤
      (((g ⊔ const a) ⊓ const b).trace +
        (((f ⊔ const b) ⊓ const s).shift (-b)).trace) +
        - (g.shift (-b) ⊓ 0).trace := by
  have h₁ := trace_mono (hg.inf (.const b)) ((hg.sup (.const a)).inf (.const b))
    (inf_le_inf le_sup_left le_rfl)
  let c := (f ⊔ const b) ⊓ const s
  have lo : const b ≤ c := le_inf le_sup_right (const_mono hs.le)
  have hi : c ≤ const s := inf_le_right
  have hc : c.Bounded := ⟨_,_,lo,hi⟩
  have h₂ := (le_div_iff₀' (sub_pos.mpr hs)).mp (call_slope_bounds hc.l1 hs).1
  have he : c.level s = f.level s := by simp [c,hs.not_ge]
  rw [call_low lo, call_high hi, he] at h₂
  rw [trace_shift hc.l1, ← trace_low hg]
  linarith only [h₁,h₂]

end

section
variable {I : Type} {X : I → Type} [∀ i, CompleteLattice (X i)]

@[expose] def Box (f : ∀ i, Score (X i)) (a b : ℝ) : Prop :=
  ∀ i, const a ≤ f i ∧ f i ≤ const b

variable {f : ∀ i, Score (X i)} {a b : ℝ}

lemma Box.const {t} (ha : a ≤ t) (hb : t ≤ b) :
    Box (X := X) (fun _ => Score.const t) a b := fun _ => ⟨const_mono ha, const_mono hb⟩

lemma Box.mono (h : Box f a b) {a' b'} (ha : a' ≤ a) (hb : b ≤ b') : Box f a' b' :=
  fun i => ⟨(const_mono ha).trans (h i).1, (h i).2.trans (const_mono hb)⟩

lemma Box.bounded (h : Box f a b) (i) : (f i).Bounded := ⟨_,_,h i⟩

lemma patch {l : Filter I} (hab : a ≤ b)
    (h : ∀ᶠ i in l, const a ≤ f i ∧ f i ≤ const b) :
    ∃ g, (∀ᶠ i in l, f i = g i) ∧ Box g a b := by
  classical
  let P (i) := const a ≤ f i ∧ f i ≤ const b
  refine ⟨fun i => if P i then f i else const a,
    h.mono (fun _ hi => (_root_.ite_eq_left hi).symm),fun i => ?_⟩
  dsimp; split
  · assumption
  · exact ⟨le_rfl,const_mono hab⟩
end

section
variable {X : ℕ → Type} [∀ n, CompleteLattice (X n)]
  {u : Ultrafilter ℕ} {f : ∀ n, Score (X n)}

lemma Box.uniform {a b} (h : Box f a b) : Uniform u f :=
  ⟨_,_,.of_forall h⟩

lemma uniform_bounded (h : Uniform u f) : ∀ᶠ n in u, (f n).Bounded :=
  let ⟨_,_,h⟩ := h
  h.mono fun _ hn => ⟨_,_,hn⟩

lemma uniform_patch (h : Uniform u f) :
    ∃ g A, (∀ᶠ n in u, f n = g n) ∧ 0 ≤ A ∧ Box g (-A) A := by
  obtain ⟨a,b,h⟩ := h
  let A := max 0 (max (-a) b)
  have hA : 0 ≤ A := le_max_left ..
  have h₁ : -A ≤ a := neg_le.mp ((le_max_left ..).trans (le_max_right ..))
  have h₂ : b ≤ A := (le_max_right ..).trans (le_max_right ..)
  obtain ⟨g,he,hg⟩ := patch ((neg_nonpos.mpr hA).trans hA) (h.mono fun _ hn =>
    ⟨(const_mono h₁).trans hn.1, hn.2.trans (const_mono h₂)⟩)
  exact ⟨_,_,he,hA,hg⟩
end

variable {X : ℕ → Type} [∀ n, CompleteLattice (X n)] [∀ n, MetricSpace (X n)]
  [∀ n, LengthLattice (X n)] [∀ n, CompleteSpace (X n)]
variable {Y : ℕ → Type} [∀ n, CompleteLattice (Y n)] [∀ n, MetricSpace (Y n)]
  [∀ n, LengthLattice (Y n)] [∀ n, CompleteSpace (Y n)]

structure IsLift (G : ∀ n, Score (X n) → Score (Y n)) : Prop where
  l2 : ∀ n {f}, f.Bounded → (G n f).L2
  add : ∀ n {f g}, f.Bounded → g.Bounded → G n (f + g) = G n f + G n g
  scale : ∀ n {f}, f.Bounded → ∀ a, G n (f.scale a) = (G n f).scale a

variable {u : Ultrafilter ℕ} {π : Plate u}

structure Frame (M : Microscope Y π)
    (G : ∀ n, Score (X n) → Score (Y n)) (k : ∀ n, Y n → WithTop ℝ) extends Film M where
  lift : IsLift G
  sharp : M.Sharp (size (⊤ : T)) G k
  rank : Tendsto (fun n => size (⊤ : X n)) ↑u (𝓝 (size (⊤ : T)))

namespace Frame

variable {M : Microscope Y π}
  {G : ∀ n, Score (X n) → Score (Y n)} {k : ∀ n, Y n → WithTop ℝ}
variable (F : M.Frame G k)
  {f g : ∀ n, Score (X n)} {a b : ℝ}

theorem make (hu : ↑u ≤ (atTop : Filter ℕ)) {W : ℝ}
    (hr : Tendsto (fun n => size (⊤ : X n)) ↑u (𝓝 W))
    (hl : IsLift G) (hs : M.Sharp W G k) :
    Nonempty (M.Frame G k) := by
  obtain ⟨F⟩ := M.film hu hs.rank
  obtain rfl := tendsto_nhds_unique hs.rank F.mass
  exact ⟨⟨F,hl,hs,hr⟩⟩

/-- Sample family. -/
abbrev raw (_ : M.Frame G k) (f : ∀ n, Score (X n)) :
    ∀ i : π.I, Score (M.Piece i) :=
  fun i => (M.row i).sample (G _ (f (π.n i)))

lemma raw_l2 (i) (h : (f (π.n i)).Bounded) :
    (F.raw f i).L2 :=
  ((F.lift.l2 _ h).scale _).restrict _

lemma raw_congr (h : ∀ᶠ n in u, f n = g n) :
    ∀ᶠ i in π.v, F.raw f i = F.raw g i := by
  filter_upwards [π.tendsto.eventually h] with i hi
  exact congrArg (fun x => (M.row i).sample (G _ x)) hi
open MeasureTheory in
lemma negative_sq {L : Type} [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]
    (q : Score L) (x : ℝ) :
    (q.shift (-x) ⊓ 0).d₂ 0 ^ 2 = ∫ t, (max (x - t) 0)^2 ∂q.law := by
  rw [d₂_zero_sq, inner_self, zero_eq, law_inf_const,
    integral_map (by fun_prop) (by fun_prop), law_shift,
    integral_map (by fun_prop) (by fun_prop)]
  refine integral_congr_ae (.of_forall fun t => ?_)
  dsimp only
  rw [← neg_sq]
  congr 1
  rcases le_total x t with h | h
  · rw [min_eq_right (by linarith),max_eq_right (by linarith),neg_zero]
  · rw [min_eq_left (by linarith),max_eq_left (by linarith)]
    abel

lemma loss_limit (hab : a ≤ b) (h : Box f a b) :
    Tendsto (fun i => (M.row i).w * -(((F.raw f i).shift (-a) ⊓ 0).trace))
      ↑π.v (𝓝 0) := by
  let q i := (F.raw f i).shift (-a) ⊓ 0
  have hp i : (q i).L2 := ((F.raw_l2 i (h.bounded _)).shift _).inf .zero
  have eq i : (q i).d₁ 0 = -(q i).trace := by
    rw [d₁_of_le (hp i).l1 .zero inf_le_right,trace_zero,zero_sub]
  have t := (F.mass.mul (F.sharp.loss _ _ _ hab h)).sqrt
  rw [mul_zero,Real.sqrt_zero] at t
  refine squeeze_zero (fun i => mul_nonneg (M.row i).w_pos.le
    ((d₁_nonneg (q i) 0).trans (eq i).le)) (fun i => ?_) t
  apply Real.le_sqrt_of_sq_le
  rw [← eq i, mul_pow]
  refine (mul_le_mul_of_nonneg_left (d₁_sq_le (hp i) .zero) (sq_nonneg _)).trans ?_

  rw [Lens.loss, ← negative_sq]
  change _ ≤ ((M.row i).w * size (⊤ : M.Piece i)) * (_ * (q i).d₂ 0 ^ 2)
  exact le_of_eq (by ring)

omit [∀ n, CompleteSpace (Y n)] in
lemma rank_eq (i) : (M.row i).rank = (M.row i).w * size (⊤ : M.Piece i) := rfl

private lemma low (h : ∀ᶠ n in u, const a ≤ f n ∧ f n ≤ const b) {s} (hs : s < a) :
    F.q (fun i => (F.raw f i).level s) = ⊤ := by
  obtain ⟨g,he,hg⟩ := patch (le_max_left a b) (h.mono fun _ hn =>
    ⟨hn.1,hn.2.trans (const_mono (le_max_right ..))⟩)
  refine (F.congr ((F.raw_congr he).mono fun i hi => congrArg (level · s) hi)).trans ?_
  let x i := (F.raw g i).level s
  suffices (a-s) * (size (⊤ : F.T) - size (F.q x)) ≤ 0 by
    apply eq_of_le_of_size_le le_top
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right this (sub_pos.mpr hs))
  apply le_of_tendsto_of_tendsto' ((F.mass.sub (F.size_limit x)).const_mul _)
    (F.loss_limit (le_max_left ..) hg)
  intro i
  rw [rank_eq, ← mul_sub, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (low_gap (F.raw_l2 _ (hg.bounded _)).l1 hs)
    (M.row i).w_pos.le

private lemma high (h : ∀ᶠ n in u, const a ≤ f n ∧ f n ≤ const b) {s} (hs : b < s) :
    F.q (fun i => (F.raw f i).level s) = ⊥ := by
  let d := min a b
  have hd : d ≤ b := min_le_right ..
  obtain ⟨g,he,hg⟩ := patch hd (h.mono fun _ hn =>
    ⟨(const_mono (min_le_left ..)).trans hn.1, hn.2⟩)
  refine (F.congr ((F.raw_congr he).mono fun i hi => congrArg (level · s) hi)).trans ?_
  let x i := (F.raw g i).level s
  let k' : ∀ n, Score (X n) := fun _ => const b
  have hk : Box k' b b := .const le_rfl le_rfl
  suffices b * size (⊤ : F.T) + (s-b) * size (F.q x) ≤ b * size (⊤ : F.T) by
    symm
    apply eq_of_le_of_size_le bot_le
    rw [size_bot]
    exact nonpos_of_mul_nonpos_right (by linarith only [this]) (sub_pos.mpr hs)
  apply le_of_forall_pos_le_add
  intro ε hε
  rw [← add_zero (_ + ε)]
  apply le_of_tendsto_of_tendsto
    ((F.mass.const_mul b).add ((F.size_limit x).const_mul _))
    ((((F.rank.comp π.tendsto).const_mul b).add_const ε).add (F.loss_limit le_rfl hk))
  filter_upwards [F.sharp.cross k' g _ _ _ hd hs.le (hk.mono hd hs.le)
    (hg.mono le_rfl hs.le) ε hε] with n hn
  rw [sup_eq_left.mpr (hg (π.n n)).2] at hn
  rw [show k' (π.n n) = const b from rfl, trace_const] at hn
  refine le_trans ?_ (add_le_add hn le_rfl)
  rw [rank_eq, mul_left_comm, mul_left_comm (s-b), ← mul_add, Lens.cross, ← mul_add]
  exact mul_le_mul_of_nonneg_left (high_gap _ (F.raw_l2 _ (hk.bounded _)).l1 hs)
    (M.row n).w_pos.le

private lemma exists_record (hf : Uniform u f) : ∃ r, Tracks F.q (F.raw f) r :=
  let ⟨a,b,h⟩ := hf
  let ⟨_,hs⟩ := exists_lt a
  let ⟨_,ht⟩ := exists_gt b
  Tracks.exists_of_empty_tails (F.low h hs) (F.high h ht)

/-- Limit of samples (on uniformly bounded tests). -/
def record (f : ∀ n, Score (X n)) : Score F.T := by
  classical
  exact if h : Uniform u f then (F.exists_record h).choose else 0

lemma tracks (hf : Uniform u f) : Tracks F.q (F.raw f) (F.record f) := by
  unfold record; rw [_root_.dite_eq_left hf]
  exact (F.exists_record hf).choose_spec

lemma record_bounds (h : ∀ᶠ n in u, const a ≤ f n ∧ f n ≤ const b) :
    const a ≤ F.record f ∧ F.record f ≤ const b := by
  have tr := F.tracks (show Uniform u f from ⟨_,_,h⟩)
  constructor
  · rw [const_le_iff, tr.level]
    exact top_unique (le_iInf₂ fun _ hs => (F.low h hs).ge)
  · intro s
    rcases le_or_gt s b with hs | hs
    · simp [hs]
    obtain ⟨_,ht,hs⟩ := exists_between hs
    exact (tr.level_le hs).trans ((F.high h ht).le.trans bot_le)

lemma bounds (h : Box f a b) : const a ≤ F.record f ∧ F.record f ≤ const b :=
  F.record_bounds (.of_forall h)

lemma bounded (h : Uniform u f) : (F.record f).Bounded :=
  let ⟨_,_,h⟩ := h
  ⟨_,_,F.record_bounds h⟩

@[simp] lemma record_const (c) : F.record (fun _ => const c) = const c :=
  have h := F.bounds (.const (le_refl c) (le_refl c))
  le_antisymm h.2 h.1

@[simp] lemma record_zero : F.record (fun _ => 0) = 0 := F.record_const 0

lemma tracks_le {p q : ∀ i, Score (M.Piece i)} {P Q}
    (hp : Tracks F.q p P) (hq : Tracks F.q q Q)
    (h : ∀ᶠ i in π.v, p i ≤ q i) : P ≤ Q :=
  hp.le_of_levels hq fun t => F.mono (h.mono fun _ hi => hi t)

lemma tracks_eq {p q : ∀ i, Score (M.Piece i)} {P Q}
    (hp : Tracks F.q p P) (hq : Tracks F.q q Q)
    (h : ∀ᶠ i in π.v, p i = q i) : P = Q :=
  le_antisymm (F.tracks_le hp hq (h.mono fun _ => Eq.le))
    (F.tracks_le hq hp (h.mono fun _ => Eq.ge))

lemma record_congr (h : ∀ᶠ n in u, f n = g n) : F.record f = F.record g := by
  by_cases hf : Uniform u f
  · exact F.tracks_eq (F.tracks hf) (F.tracks (hf.congr h)) (F.raw_congr h)
  · have hg : ¬ Uniform u g := fun hg => hf (hg.congr (h.mono fun _ => Eq.symm))
    unfold record
    rw [_root_.dite_eq_right hf,_root_.dite_eq_right hg]

lemma scale_swap {L : Type} [CompleteLattice L] (p : Score L) (c d) :
    (p.scale c).scale d = (p.scale d).scale c := by
  rcases le_or_gt c 0 with h | h
  · simp [scale_of_nonpos _ h]
  rcases le_or_gt d 0 with k | k
  · simp [scale_of_nonpos _ k]
  exact ext fun _ => by simp only [level_scale _ h, level_scale _ k]; ring_nf

lemma shift_cancel {L : Type} [CompleteLattice L] (p : Score L) (c) :
    (p.shift c).shift (-c) = p :=
  ext fun _ => by simp

lemma record_scale (hf : Uniform u f) (c) :
    F.record (fun n => (f n).scale c) = (F.record f).scale c := by
  apply F.tracks_eq (F.tracks (hf.scale c)) ((F.tracks hf).scale c)
  filter_upwards [π.tendsto.eventually (uniform_bounded hf)] with i hi
  simp only [raw, Lens.sample, Lens.zoom, F.lift.scale _ hi]
  rw [scale_swap]
  exact map_scale ..

lemma record_add (hf : Uniform u f) (hg : Uniform u g) :
    F.record f + F.record g ≤ F.record (fun n => f n + g n) := by
  apply F.tracks_le ((F.tracks hf).add (F.tracks hg)) (F.tracks (hf.add hg))
  filter_upwards [π.tendsto.eventually (uniform_bounded hf),
    π.tendsto.eventually (uniform_bounded hg)] with i hi hj
  simp only [raw, Lens.sample, Lens.zoom, F.lift.add _ hi hj, scale_add]
  exact restrict_add_ge _ _ (M.row i).C

lemma record_shift (hf : Uniform u f) (c) :
    F.record (fun n => (f n).shift c) = (F.record f).shift c := by
  apply le_antisymm
  · rw [← shift_le_shift _ _ (-c), shift_cancel]
    simpa only [record_const, add_const, shift_cancel] using
      F.record_add (hf.shift c) (.const (-c))
  · simpa only [record_const, add_const] using F.record_add hf (.const c)

private lemma select {Z : ℕ → Type} (z : ∀ n, Z n) {P : ∀ n, Z n → Prop}
    (h : ∀ᶠ n in u, ∃ x, P n x) :
    ∃ x : ∀ n, Z n, ∀ᶠ n in u, P n (x n) := by
  classical
  refine ⟨fun n => if hn : ∃ x, P n x then hn.choose else z n,?_⟩
  filter_upwards [h] with n hn
  rw [_root_.dite_eq_left hn]; exact hn.choose_spec

lemma record_mono (hf : Uniform u f) (hg : Uniform u g)
    (hs : ∀ᶠ n in u, (f n).HasOpp) (h : ∀ᶠ n in u, f n ≤ g n) :
    F.record f ≤ F.record g := by
  suffices ∀ δ, 0 < δ → F.record f ≤ (F.record g).shift δ by
    intro t
    rw [(F.record g).left]
    refine le_iInf₂ fun s hst => ?_
    simpa using this (t-s) (sub_pos.mpr hst) t
  intro δ hδ
  rw [← F.record_shift hg]
  obtain ⟨a,_,hf⟩ := hf
  obtain ⟨_,b,hg⟩ := hg
  obtain ⟨m,hm⟩ := exists_nat_gt ((b+δ-a)/δ)
  have hm' := (div_lt_iff₀ hδ).mp hm
  have hp : ∀ᶠ n in u, ∃ k p : ℕ → Score (X n),
      k 0 = f n ∧ k m = (g n).shift δ ∧ ∀ i,
        (const a ≤ k i ∧ k i ≤ const (b+δ)) ∧
        (const 0 ≤ p i ∧ p i ≤ const δ) ∧
        k i + p i = k (i+1) := by
    filter_upwards [hs,h,hf,hg] with n hs h hf hg
    obtain ⟨k,p,hk,he,hb,hp⟩ := exists_path hs h m hf.1 hg.2 hδ.le
      (by linarith only [hm'])
    rw [← shift_const]
    exact ⟨k,p,hk,he,fun i => ⟨⟨hf.1.trans (hb i).1,
      (hb i).2.trans (shift_mono hg.2 le_rfl)⟩,⟨(hp i).1,(hp i).2.1⟩,(hp i).2.2⟩⟩
  obtain ⟨k,hk⟩ := select 0 hp
  obtain ⟨p,hp⟩ := select 0 hk
  rw [← F.record_congr (hp.mono fun _ hn => hn.1),
    ← F.record_congr (hp.mono fun _ hn => hn.2.1)]
  suffices Monotone (fun i => F.record (fun n => k n i)) from this (Nat.zero_le _)
  apply monotone_nat_of_le_succ
  intro i
  have hk : Uniform u (fun n => k n i) := ⟨_,_,hp.mono fun _ hn => (hn.2.2 i).1⟩
  have hb : ∀ᶠ n in u, const 0 ≤ p n i ∧ p n i ≤ const δ :=
    hp.mono fun _ hn => (hn.2.2 i).2.1
  rw [← F.record_congr (hp.mono fun _ hn => (hn.2.2 i).2.2)]
  refine le_trans ?_ (F.record_add hk ⟨_,_,hb⟩)
  simpa using add_mono (le_refl (F.record (fun n => k n i)))
    (show 0 ≤ _ from (F.record_bounds hb).1)

/-- Point evaluation, rescaled. -/
abbrev eval (M : Microscope Y π) (i : π.I) : (π.I → ℝ) →ₗ[ℝ] ℝ :=
  (M.row i).w • (LinearMap.proj i)

omit [∀ n, CompleteLattice (Y n)] [∀ n, MetricSpace (Y n)]
    [∀ n, LengthLattice (Y n)] [∀ n, CompleteSpace (Y n)] in
lemma eval_mono (M : Microscope Y π) (i) : Monotone (eval M i) :=
  fun _ _ h => mul_le_mul_of_nonneg_left (h i) (M.row i).w_pos.le

end Frame

lemma Film.trace_limit {M : Microscope Y π} (F : M.Film) {a b : ℝ} {p : ∀ i, Score (M.Piece i)} {P}
    (hp : Tracks F.q p P) (hb : Box p a b) :
    Tendsto (fun i => (M.row i).w * (p i).trace) ↑π.v (𝓝 P.trace) :=
  hp.tendsto_linear_trace (Frame.eval M) (.of_forall (Frame.eval_mono M)) F.size_limit hb

namespace Frame
variable {M : Microscope Y π}
  {G : ∀ n, Score (X n) → Score (Y n)} {k : ∀ n, Y n → WithTop ℝ}
variable (F : M.Frame G k)
  {f g : ∀ n, Score (X n)} {a b : ℝ}

lemma cross_limit (hf : Box f a b) (hg : Box g a b) {t} (ha : a ≤ t) (hb : t ≤ b) :
    Tendsto (fun n => (M.row n).cross (G _ (f (π.n n))) (G _ (g (π.n n))) a t b) ↑π.v
      (𝓝 ((F.record f ⊓ const t).trace +
        ((F.record g ⊔ const t).trace - t * size (⊤ : F.T)))) := by
  let p i := (F.raw f i ⊔ const a) ⊓ const t
  let r i := (F.raw g i ⊔ const t) ⊓ const b
  have h₁ := ((F.tracks hf.uniform).sup (.const a)).inf (.const t)
  have h₂ := ((F.tracks hg.uniform).sup (.const t)).inf (.const b)
  rw [sup_eq_left.mpr (F.bounds hf).1] at h₁
  rw [inf_eq_left.mpr (sup_le (F.bounds hg).2 (const_mono hb))] at h₂
  have hp : Box p a t := fun _ => ⟨le_inf le_sup_right (const_mono ha),inf_le_right⟩
  have hr : Box r t b := fun _ => ⟨le_inf le_sup_right (const_mono hb),inf_le_right⟩
  refine ((F.trace_limit h₁ hp).add
    ((F.trace_limit h₂ hr).sub (F.mass.const_mul t))).congr (fun n => ?_)
  rw [rank_eq, mul_left_comm, ← mul_sub, ← mul_add, Lens.cross]
  change _ = _ * (_ + ((r n).shift (-t)).trace)
  rw [trace_shift (hr.bounded n).l1,neg_mul]; rfl

end Frame
end BSD.H.Restrict.Microscope

end OAI.NumberTheory.BirchSwinnertonDyer
