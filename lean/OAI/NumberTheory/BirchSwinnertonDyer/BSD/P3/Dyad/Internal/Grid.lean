module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Growth
public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Subarrays of the dyadic array
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal

open Filter
open scoped ENNReal Topology

structure Grid where
  keep : ℕ → ℕ → Prop
  start : ℕ → ℕ := id

namespace Grid

variable (G : Grid)

structure I (G : Grid) where
  row : ℕ
  n : ℕ

/-- Eventuality on retained cells (late column, arbitrary row). -/
def F : Filter G.I where
  sets := {s | ∀ᶠ n in atTop, ∀ r, G.keep r n → I.mk r n ∈ s}
  univ_sets := Eventually.of_forall fun _ _ _ => trivial
  sets_of_superset h le := Eventually.mono h fun _ hn r hr => le (hn r hr)
  inter_sets h k := (Eventually.and h k).mono fun _ hk r hr => ⟨hk.1 r hr,hk.2 r hr⟩

theorem eventually {p : G.I → Prop} :
    (∀ᶠ i in G.F, p i) ↔ ∀ᶠ n in atTop, ∀ r, G.keep r n → p ⟨r,n⟩ := Iff.rfl

theorem retained : ∀ᶠ i in G.F, G.keep i.row i.n :=
  G.eventually.mpr (Eventually.of_forall fun _ _ h => h)

theorem tendsto_n : Tendsto I.n G.F atTop := fun _ h =>
  G.eventually.mpr (Eventually.mono h fun _ hn _ _ => hn)

variable {G}

def I.T (i : G.I) : ℝ := 2 ^ i.n
theorem I.one_le_T (i : G.I) : 1 ≤ i.T := one_le_pow₀ (by norm_num)
theorem I.T_pos (i : G.I) : 0 < i.T := zero_lt_one.trans_le i.one_le_T

theorem tendsto_T (G : Grid) : Tendsto I.T G.F atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp G.tendsto_n

def Small (f : G.I → ℝ≥0∞) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ r (s : Finset ℕ),
    (∀ n ∈ s, N ≤ n ∧ G.keep r n) → ∑ n ∈ s, f ⟨r,n⟩ ≤ ε

namespace Small
variable {f g : G.I → ℝ≥0∞}

theorem zero : Small (fun _ : G.I => 0) := fun _ _ => ⟨0,fun _ _ _ => by simp⟩

theorem mono (hf : Small f) (h : ∀ᶠ i in G.F, g i ≤ f i) : Small g := by
  intro ε he
  obtain ⟨m,hm⟩ := hf ε he
  obtain ⟨k,hk⟩ := eventually_atTop.1 (G.eventually.mp h)
  refine ⟨max m k,fun r s hs => ?_⟩
  simp only [max_le_iff] at hs
  refine le_trans ?_ (hm r s (fun n hn => ⟨(hs n hn).1.1, (hs n hn).2⟩))
  exact Finset.sum_le_sum fun n hn => hk n (hs n hn).1.2 r (hs n hn).2

theorem add (hf : Small f) (hg : Small g) : Small (fun i => f i + g i) := by
  intro ε he
  obtain ⟨m,hm⟩ := hf (ε/2) (ENNReal.div_pos he.ne' (by simp))
  obtain ⟨k,hk⟩ := hg (ε/2) (ENNReal.div_pos he.ne' (by simp))
  refine ⟨max m k,fun r s hs => ?_⟩
  rw [Finset.sum_add_distrib, ← ENNReal.add_halves ε]
  exact add_le_add (hm r s (by grind)) (hk r s (by grind))

theorem tendsto (hf : Small f) : Tendsto f G.F (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun x hx => (not_lt_bot hx).elim, fun ε he => ?_⟩
  obtain ⟨δ,hd,lt⟩ := exists_between he
  obtain ⟨N,h⟩ := hf δ hd
  rw [G.eventually]
  filter_upwards [eventually_ge_atTop N] with n hn r hr
  exact lt_of_le_of_lt (by simpa using h r {n} (by simp [hn,hr])) lt

theorem finite (hf : Small f) : ∀ᶠ i in G.F, f i ≠ ⊤ := hf.tendsto.eventually_ne (by simp)

end Small

/-! ## Telescoping -/

private theorem drop_bound {s : Finset ℕ} {f v : ℕ → ℝ≥0∞} {N : ℕ}
    (hv : ∀ k ≥ N, v (k+1) ≤ v k)
    (hs : ∀ n ∈ s, N ≤ n)
    (h : ∀ n ∈ s, f n + v (n+1) ≤ v n) : ∑ n ∈ s, f n ≤ v N := by
  have w (k : ℕ) (hk : N ≤ k) : ∑ n ∈ s with n < k, f n + v k ≤ v N := by
    induction k, hk using Nat.le_induction with
    | base =>
      rw [Finset.filter_false_of_mem (by grind)]
      simp
    | succ k hk ih =>
      refine le_trans ?_ ih
      by_cases he : k ∈ s
      · rw [show s.filter (· < k+1) = insert k (s.filter (· < k)) by ext; simp; grind,
          Finset.sum_insert (by simp), add_comm (f k), add_assoc]
        exact add_le_add le_rfl (h k he)
      · rw [show s.filter (· < k+1) = s.filter (· < k) by ext; simp; grind]
        exact add_le_add le_rfl (hv k hk)
  specialize w (N + s.sup id + 1) (by omega)
  rw [Finset.filter_true_of_mem ?_] at w
  · exact le_trans le_self_add w
  · intro n hn; have : n ≤ s.sup id := Finset.le_sup (f := id) hn; omega

theorem small_of_drop {f : G.I → ℝ≥0∞} (v : ℕ → ℕ → ℝ≥0∞)
    (hu : ∀ ε > 0, ∀ᶠ n in atTop, ∀ r, v r n ≤ ε)
    (hv : ∀ᶠ n in atTop, ∀ r, v r (n+1) ≤ v r n)
    (h : ∀ᶠ i in G.F, f i + v i.row (i.n+1) ≤ v i.row i.n) : Small f := by
  intro ε he
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((hu ε he).and (hv.and (G.eventually.mp h)))
  refine ⟨N,fun r s hs => le_trans ?_ ((hN N le_rfl).1 r)⟩
  exact drop_bound (fun k hk => (hN k hk).2.1 r) (fun n hn => (hs n hn).1)
    (fun n hn => (hN n (hs n hn).1).2.2 r (hs n hn).2)

theorem small_kdrop (u : ℕ → ℕ → ℝ≥0∞)
    (hu : ∀ ε > 0, ∀ᶠ n in atTop, ∀ r, u r n ≤ ε)
    (hm : ∀ r, Antitone (u r)) (k : ℕ) :
    Small (fun i : G.I => u i.row i.n - u i.row (i.n+k)) := by
  induction k with
  | zero => simp [Small.zero]
  | succ k ih =>
    have s : Small (fun i : G.I => u i.row (i.n+k) - u i.row (i.n+k.succ)) := by
      refine small_of_drop (fun r n => u r (n+k)) ?_ (Eventually.of_forall fun _ r => hm r (by omega)) (Eventually.of_forall fun i => ?_)
      · exact fun ε he => (tendsto_add_atTop_nat k).eventually (hu ε he)
      · rw [show i.n+1+k = i.n + k.succ by omega, tsub_add_cancel_of_le (hm _ (by omega))]
    refine (ih.add s).mono (Eventually.of_forall fun i => tsub_le_iff_right.mpr ?_)
    rw [add_assoc, tsub_add_cancel_of_le (hm _ (by omega)), tsub_add_cancel_of_le (hm _ (by omega))]

/-- Bounded overlap of log-radius bands against dyadic precision.
Gap may decrease down each row. -/
theorem small_of_band_drop {f : G.I → ℝ≥0∞} (u : G.I → ℝ → ℝ≥0∞)
    (hm : ∀ i, Antitone (u i))
    (hr : ∀ r, Antitone (fun n => u ⟨r,n⟩))
    (hu : ∀ ε > 0, ∃ t, ∀ i, u i t ≤ ε)
    {a b : ℝ} (ha : 0 < a)
    (h : ∀ᶠ i in G.F, f i + u i (b*i.T) ≤ u i (a*i.T)) : Small f := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (b/a) (show (1 : ℝ) < 2 by norm_num)
  let v (r n : ℕ) := u ⟨r,n⟩ (a*2^n)
  have vm : ∀ r, Antitone (v r) := fun r x y hxy =>
    le_trans (hr r hxy _) (hm _ (by gcongr; norm_num))
  have vt (ε : ℝ≥0∞) (he : 0 < ε) : ∀ᶠ n in atTop, ∀ r, v r n ≤ ε := by
    obtain ⟨x,hx⟩ := hu ε he
    filter_upwards [((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_mul_atTop
      ha).eventually (eventually_ge_atTop x)] with n hn r
    exact (hm _ hn).trans (hx _)
  refine (small_kdrop v vt vm k).mono ?_
  filter_upwards [h,G.tendsto_n.eventually (vt 1 zero_lt_one)] with i hi he
  refine ENNReal.le_sub_of_add_le_right
    (ne_top_of_le_ne_top ENNReal.one_ne_top ((vm _ (by omega)).trans (he i.row))) ?_
  refine le_trans (add_le_add le_rfl ?_) hi
  refine le_trans (hr i.row (Nat.le_add_right i.n k) _) (hm i ?_)
  change b * 2^i.n ≤ a * 2^(i.n+k)
  rw [add_comm i.n, pow_add, ← mul_assoc]
  gcongr
  simpa [mul_comm] using ((div_lt_iff₀ ha).mp hk).le

theorem small_drop (f v : ℕ → ℝ≥0∞)
    (t : Tendsto v atTop (𝓝 0)) (h : ∀ᶠ n in atTop, f n + v (n+1) ≤ v n) :
    Small (fun i : G.I => f i.n) :=
  small_of_drop (fun _ => v)
    (fun _ he => (t.eventually (ge_mem_nhds he)).mono fun _ h _ => h)
    (h.mono fun _ h _ => le_trans le_add_self h)
    (G.tendsto_n.eventually h)

private def disc (c : ℝ) (n : ℕ) := ENNReal.ofReal (c/2^n)
private theorem tendsto_disc (c : ℝ) : Tendsto (disc c) atTop (𝓝 0) := by
  simpa using! (ENNReal.continuous_ofReal.tendsto _).comp
    (tendsto_const_nhds (x := c) |>.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))

private theorem drop_disc {c : ℝ} (hc : 0 ≤ c) (n : ℕ) :
    disc c n + disc (2*c) (n+1) ≤ disc (2*c) n := by
  unfold disc
  rw [pow_succ, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact le_of_eq (congrArg ENNReal.ofReal (by field_simp; ring))

theorem small_div (G : Grid) {c : ℝ} (hc : 0 ≤ c) :
    Small (fun i : G.I => ENNReal.ofReal (c/i.T)) :=
  small_drop _ _ (tendsto_disc _) (Eventually.of_forall (drop_disc hc))

/-- Choosing diagonals to impose increasingly strong bounds. -/
theorem slow (p : ℕ → ℕ → Prop) (h : ∀ k, ∀ᶠ r in atTop, p k r) :
    ∃ k, Tendsto k atTop atTop ∧ ∀ᶠ r in atTop, p (k r) r := by
  classical
  refine ⟨fun r => Nat.findGreatest (p · r) r, tendsto_atTop.2 fun k => ?_, ?_⟩
  · filter_upwards [h k, eventually_ge_atTop k] with r hr le
    exact Nat.le_findGreatest le hr
  · filter_upwards [h 0] with r hr
    exact Nat.findGreatest_spec (P := (p · r)) (Nat.zero_le _) hr

theorem diagonal {f : ℕ → G.I → ℝ≥0∞} (h : ∀ k, Small (f k)) :
    ∃ k, Tendsto k G.F atTop ∧ Small fun i => f (k i) i := by
  choose N hN using fun k => h k (disc 1 k) (by unfold disc; positivity)
  obtain ⟨k,hk,he⟩ := slow (fun k n => N k ≤ n) (fun _ => eventually_ge_atTop _)
  refine ⟨_,hk.comp G.tendsto_n,fun ε hε => ?_⟩
  obtain ⟨K,hK⟩ := ((tendsto_disc (2*1)).eventually (ge_mem_nhds hε)).exists
  obtain ⟨M,hM⟩ := eventually_atTop.mp (he.and (hk.eventually (eventually_ge_atTop K)))
  refine ⟨M,fun r s hs => ?_⟩
  rw [← Finset.sum_fiberwise_of_maps_to (fun n hn => Finset.mem_image_of_mem k hn)]
  refine le_trans (b := ∑ j ∈ s.image k, disc 1 j) (Finset.sum_le_sum fun j _ => ?_) ?_
  · refine le_trans ?_ (hN j r (s.filter (k · = j)) (fun n hn => ?_))
    · refine (Finset.sum_congr rfl fun n hn => ?_).le
      rw [← (Finset.mem_filter.mp hn).2]; rfl
    · obtain ⟨hn0,rfl⟩ := Finset.mem_filter.mp hn
      exact ⟨(hM n (hs n hn0).1).1, (hs n hn0).2⟩
  · refine le_trans (drop_bound (fun j _ => le_trans le_add_self (drop_disc zero_le_one j))
      ?_ (fun j _ => drop_disc zero_le_one j)) hK
    intro j hj
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hj
    exact (hM n (hs n hn).1).2

def full : Grid := ⟨fun _ _ => True,id⟩

class Sparse (G : Grid) : Prop where
  keep (r n) : G.keep r n ↔ n = G.start r
  go : Tendsto G.start atTop atTop

def sparse (k : ℕ → ℕ) (_h : Tendsto k atTop atTop) : Grid := ⟨fun r n => n = k r,k⟩

instance (k : ℕ → ℕ) (h) : (sparse k h).Sparse := ⟨fun _ _ => Iff.rfl,h⟩

abbrev standard := sparse id tendsto_id

variable (G) [G.Sparse]

theorem go : Tendsto G.start atTop atTop := Sparse.go

theorem eventually_sparse {p : G.I → Prop} :
    (∀ᶠ i in G.F, p i) ↔ ∀ᶠ r in atTop, p ⟨r, G.start r⟩ := by
  simp only [G.eventually, Sparse.keep]
  constructor
  · exact fun h => (G.go.eventually h).mono fun r hr => hr r rfl
  rintro h
  obtain ⟨m,hm⟩ := eventually_atTop.mp h
  filter_upwards [eventually_gt_atTop ((Finset.range m).sup G.start)] with n hn r e
  rw [e]
  refine hm r (le_of_not_gt fun lt => (show G.start r ≤ _ from
    Finset.le_sup (f := G.start) (Finset.mem_range.mpr lt)).not_gt ?_)
  rwa [← e]

theorem tendsto_row : Tendsto I.row G.F atTop := fun _ h => G.eventually_sparse.mpr h

theorem small_sparse {f : G.I → ℝ≥0∞} :
    Small f ↔ Tendsto (fun r => f ⟨r,G.start r⟩) atTop (𝓝 0) := by
  refine ⟨fun h _ ht => G.eventually_sparse.mp (h.tendsto.eventually ht), fun h ε he => ?_⟩
  have e : ∀ᶠ i in G.F, f i ≤ ε := G.eventually_sparse.mpr (h.eventually (ge_mem_nhds he))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (G.eventually.mp e)
  refine ⟨N,fun r s hs => ?_⟩
  rcases s.eq_empty_or_nonempty with rfl | ⟨n,hn⟩
  · simp
  refine le_trans ?_ (hN n (hs n hn).1 r (hs n hn).2)
  simp only [Sparse.keep] at hs
  rw [Finset.sum_eq_single_of_mem n hn]
  grind

end Grid

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal
