module

public import OAI.NumberTheory.BSD.Prob.Degree.Basic
import OAI.NumberTheory.BSD.Prob.Degree.Opt

/-!
# Nested compactness for degree superlevels

A sequence of *different* closed degrees whose (nonempty) superlevels
nest gives a common point of all those superlevels. We need not nest
the score functions on the nose, just nest the indicated superlevels.
-/

public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.Degree

variable {L : Type*} [RankLat L]

private theorem nested_of_sup (s : ℕ → Set L) (h : Antitone s)
    (hc : ∀ n, IsClosed (s n))
    (hex : ∀ n, ∃ x ∈ s n, ∀ y ∈ s n, x ⊔ y ∈ s n) :
    ∃ z, ∀ n, z ∈ s n := by
  choose x hx hsup using hex
  -- Each finite join starting at n lands in the n'th set.
  let part (n k : ℕ) := (Finset.Icc n k).sup x
  have hpart (n k : ℕ) (hn : n ≤ k) : part n k ∈ s n := by
    induction hn using Nat.decreasingInduction with
    | self => simpa [part] using hx k
    | @of_succ n hn ih =>
      have e : Finset.Icc n k = insert n (Finset.Icc (n + 1) k) := by
        ext i
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      simp only [part, e, Finset.sup_insert]
      exact hsup n _ (h (Nat.le_succ n) ih)
  -- Thus also the full tail join, by closure and order convergence.
  let tail (n : ℕ) := ⨆ k, part n k
  have ht (n) : tail n ∈ s n := by
    have hm : Monotone (part n) := fun k k' hk =>
      Finset.sup_mono (Finset.Icc_subset_Icc_right hk)
    exact (hc n).mem_of_tendsto (tendsto_atTop_iSup hm)
      (eventually_atTop.2 ⟨n, fun k => hpart n k⟩)
  -- Pass to the infimum.
  have hm : Antitone tail := fun n n' hn => iSup_mono fun k =>
    Finset.sup_mono (Finset.Icc_subset_Icc_left hn)
  exact ⟨⨅ n, tail n, fun n => (hc n).mem_of_tendsto (tendsto_atTop_iInf hm)
    (eventually_atTop.2 ⟨n, fun m hnm => h hnm (ht m)⟩)⟩

/-- Strike version on a fixed lower interval. -/
theorem nested_compact_on_strike (D : ℕ → Degree L) (h : ∀ n, (D n).Closed)
    (b : L) (s c : ℕ → ℝ)
    (hmono : ∀ {n m}, n ≤ m → ∀ x, x ≤ b → (D m).reg x →
      c m ≤ (D m).d x - s m * len x →
      (D n).reg x ∧ c n ≤ (D n).d x - s n * len x)
    (hcall : ∀ n, c n ≤ (D n).callOn b (s n)) :
    ∃ x, x ≤ b ∧ ∀ n, (D n).reg x ∧ c n ≤ (D n).d x - s n * len x := by
  let E (n) := (D n).shift (-s n)
  have eq {n x} (hx : (D n).reg x) : (E n).d x = (D n).d x - s n * len x := by
    unfold E
    rw [(D n).d_shift hx, neg_mul, sub_eq_add_neg]
  let S (n) : Set L := Set.Iic b ∩ {x | (E n).reg x ∧ c n ≤ (E n).d x}
  have hanti : Antitone S := by
    rintro n m hnm x ⟨hb, hx, hxm⟩
    rw [eq hx] at hxm
    obtain ⟨hr, hle⟩ := hmono hnm _ hb hx hxm
    exact ⟨hb, hr, by rw [eq hr]; exact hle⟩
  have hc (n) : IsClosed (S n) :=
    isClosed_Iic.inter (((h n).shift _).level _)
  have hex (n) : ∃ x ∈ S n, ∀ y ∈ S n, x ⊔ y ∈ S n := by
    let x := (D n).weakOn b (s n)
    have hx : (D n).OptOn b (s n) x := (h n).opt_weakOn ..
    have he : (E n).d x = (D n).callOn b (s n) := (eq hx.reg).trans hx.eqOn
    refine ⟨x, ⟨hx.hi, hx.reg, by rw [he]; exact hcall n⟩, ?_⟩
    rintro y ⟨hyb, hy, hy'⟩
    have hu : (E n).d (x ⊓ y) ≤ (E n).d x := by
      have hxy := (D n).reg_inf hx.reg hy
      rw [he, eq hxy]
      exact (D n).le_callOn hxy (le_trans inf_le_left hx.hi) _
    exact ⟨sup_le hx.hi hyb, (E n).reg_sup hx.reg hy,
      hy'.trans <| le_of_add_le_add_left <|
        ((E n).supermod hx.reg hy).trans (add_le_add hu le_rfl)⟩
  obtain ⟨x, hx⟩ := nested_of_sup S hanti hc hex
  exact ⟨x, (hx 0).1, fun n => ⟨(hx n).2.1, (hx n).2.2.trans_eq (eq (hx n).2.1)⟩⟩

theorem nested_compact_on (D : ℕ → Degree L) (h : ∀ n, (D n).Closed)
    (b : L) (c : ℕ → ℝ)
    (hmono : ∀ {n m}, n ≤ m → ∀ x, x ≤ b → (D m).reg x → c m ≤ (D m).d x →
      (D n).reg x ∧ c n ≤ (D n).d x)
    (hcall : ∀ n, c n ≤ (D n).callOn b 0) :
    ∃ x, x ≤ b ∧ ∀ n, (D n).reg x ∧ c n ≤ (D n).d x := by
  simpa using nested_compact_on_strike D h b (fun _ => 0) c
    (by simpa using @hmono) hcall

/-- Nested compactness for degree superlevels.

A decreasing sequence of nonempty closed-degree superlevels has
nonempty intersection. Although the degrees can be unrelated,
supermodularity of each degree furnishes a pivot in its superlevel,
namely a maximizer: joining with that pivot preserves membership. -/
theorem nested_compact (D : ℕ → Degree L) (h : ∀ n, (D n).Closed)
    (c : ℕ → ℝ)
    (hmono : ∀ {n m}, n ≤ m → ∀ x, (D m).reg x → c m ≤ (D m).d x →
      (D n).reg x ∧ c n ≤ (D n).d x)
    (hcall : ∀ n, c n ≤ (D n).call 0) :
    ∃ x, ∀ n, (D n).reg x ∧ c n ≤ (D n).d x := by
  simpa using nested_compact_on D h ⊤ c (fun hnm x _ => hmono hnm x) hcall

private theorem callOn_le_extd {D E : Degree L} (h : D.extd ≤ E.extd)
    (b : L) (t : ℝ) : D.callOn b t ≤ E.callOn b t := by
  apply D.callOn_le
  intro x hx hxb
  obtain ⟨hy, hxy⟩ := E.coe_le_extd.mp (((D.extd_eq hx).symm).trans_le (h x))
  exact (sub_le_sub hxy le_rfl).trans (E.le_callOn hy hxb _)

theorem tendsto_callOn_of_antitone_extd (D : ℕ → Degree L) (E : Degree L)
    (hc : ∀ n, (D n).Closed) (ha : Antitone fun n => (D n).extd)
    (ht : ∀ x, IsGLB (Set.range fun n => (D n).extd x) (E.extd x))
    (b : L) (t : ℝ) :
    Tendsto (fun n => (D n).callOn b t) atTop (𝓝 (E.callOn b t)) := by
  apply tendsto_order.2
  constructor
  · intro c h
    refine Eventually.of_forall fun n => h.trans_le (callOn_le_extd (fun x => ?_) b t)
    exact (ht x).1 (Set.mem_range_self n)
  · intro c h
    suffices ∃ n, (D n).callOn b t < c by
      obtain ⟨n, hn⟩ := this
      exact eventually_atTop.mpr ⟨n, fun _ hm => (callOn_le_extd (ha hm) b t).trans_lt hn⟩
    by_contra! hall
    have hmono : ∀ {n m}, n ≤ m → ∀ x, x ≤ b → (D m).reg x →
        c ≤ (D m).d x - t * len x → (D n).reg x ∧ c ≤ (D n).d x - t * len x := by
      intro n m hnm x _ hx hxm
      rw [le_sub_iff_add_le, ← coe_le_extd]
      exact ((D m).coe_le_extd.mpr ⟨hx, le_sub_iff_add_le.mp hxm⟩).trans (ha hnm x)
    obtain ⟨x, hxb, hx⟩ := nested_compact_on_strike D hc b (fun _ => t) (fun _ => c) hmono hall
    have he : ↑(c + t * len x) ≤ E.extd x := by
      apply (ht x).2
      rintro _ ⟨n, rfl⟩
      exact (D n).coe_le_extd.mpr ⟨(hx n).1, le_sub_iff_add_le.mp (hx n).2⟩
    obtain ⟨hr, hle⟩ := E.coe_le_extd.mp he
    exact h.not_ge ((le_sub_iff_add_le.mpr hle).trans (E.le_callOn hr hxb t))

theorem tendsto_call_of_antitone_extd (D : ℕ → Degree L) (E : Degree L)
    (hc : ∀ n, (D n).Closed) (ha : Antitone fun n => (D n).extd)
    (ht : ∀ x, IsGLB (Set.range fun n => (D n).extd x) (E.extd x))
    (t : ℝ) :
    Tendsto (fun n => (D n).call t) atTop (𝓝 (E.call t)) :=
  tendsto_callOn_of_antitone_extd D E hc ha ht ⊤ t

end OAI.NumberTheory.BSD.Degree
