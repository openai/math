module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.ALimit.Receipt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.ArithBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Exact

/-!
# Arithmetic category limit: diagonal strictification of slope tails
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.ALimit
open SharedCat P2.H
open _root_.CategoryTheory CategoryTheory Limits
open Filter Topology

section

variable {B : Arith} {X Y : B.C}

/-- Tail control on a pair of bundles (when one is obtained from the
other by an isogeny). -/
structure Linked (X Y : B.C) : Prop where
  mass_eq : mass X = mass Y
  h0 (a : ℝ) : dist (H0 X a) (H0 Y a) ≤ dist (deg X) (deg Y)
  h1 (a : ℝ) : dist (H1 X a) (H1 Y a) ≤ dist (deg X) (deg Y)

lemma Linked.symm (h : Linked X Y) : Linked Y X :=
  ⟨h.mass_eq.symm, fun a => by rw [dist_comm, dist_comm (deg _)]; exact h.h0 _,
    fun a => by rw [dist_comm, dist_comm (deg _)]; exact h.h1 _⟩

lemma linked_of_iso [Bundle X] (f : X ⟶ Y) [IsIso (B.η.map f)] :
    Linked X Y := by
  have hm : mass X = mass Y := len_iso (asIso (B.η.map f))
  have := (mono_generic_iff f).mp inferInstance
  refine ⟨hm, fun a => ?_, fun a => ?_⟩
  · rw [dist_comm, dist_comm (deg _), Real.dist_eq, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr (H0_le_of_mono f a))]
    linarith only [H0_le_add_deg_sub f a, le_abs_self (deg Y - deg X)]
  · rw [dist_comm (deg _), Real.dist_eq, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr (H1_le_of_genEpi f a)), H1, H1, chi, chi, hm]
    linarith only [H0_le_of_mono f a, le_abs_self (deg Y - deg X)]

end

universe v

private lemma small {I : Type v} {u : Filter I} [u.NeBot] {s : ℕ → ℝ} {d : ℝ}
    (hs : Tendsto s atTop (𝓝 d)) {S : ℕ → I → ℝ → ℝ} {t : ℕ → ℝ → ℝ}
    (tail : ∀ n, Tail u (S n))
    (lim : ∀ n a, Tendsto (fun i => S n i a) u (𝓝 (t n a)))
    (bound : ∀ n m, n ≤ m → ∀ a, dist (t n a) (t m a) ≤ dist (s n) (s m))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a, ∀ᶠ m in atTop, t m a < ε := by
  obtain ⟨n, h⟩ := Metric.cauchySeq_iff.mp hs.cauchySeq _ (half_pos hε)
  obtain ⟨a, ha⟩ := tail n _ (half_pos hε)
  have ht := le_of_tendsto (lim n a) (ha.mono fun _ => le_of_lt)
  refine ⟨a, (eventually_ge_atTop n).mono fun m hm => ?_⟩
  have hb := (bound n m hm a).trans_lt (h n le_rfl m hm)
  rw [Real.dist_eq, abs_lt] at hb
  linarith only [hb, ht]

variable {I : Type v} {A : I → Arith.{v}} {u : Ultrafilter I}

private lemma select [CountablyIncomplete u] (p : ℕ → I → ℕ → Prop)
    (hp : ∀ k, ∀ᶠ n in atTop, ∀ᶠ i in u, p k i n) :
    ∃ m : I → ℕ, ∀ k, ∀ᶠ i in u, p k i (m i) := by
  apply CountablyIncomplete.realize
  intro k
  obtain ⟨n, hn⟩ := ((eventually_all_finite (Set.finite_Iic k)).mpr fun j _ => hp j).exists
  exact ((eventually_all_finite (Set.finite_Iic k)).mpr hn).mono fun i hi => ⟨n, hi⟩

structure Diagonal (X : ℕ → Fam A u) where
  m : I → ℕ
  large : Tendsto m u atTop
  mass_bound : ∃ M, ∀ᶠ i in u, mass ((X (m i)).rep i) ≤ M
  h0 : Tail u (fun i => H0 ((X (m i)).rep i))
  h1 : Tail u (fun i => H1 ((X (m i)).rep i))

@[instance_reducible] def Diagonal.obj {X : ℕ → Fam A u} (D : Diagonal X) : Fam A u where
  rep i := (X (D.m i)).rep i
  bundle _ := inferInstance
  bound := D.mass_bound
  h0 := D.h0
  h1 := D.h1

/-- Given bundles with converging degrees, pairwise linked, we can take a
diagonal preserving the limiting degree (and satisfying an extra asymptotic
vanishing test). -/
lemma Receipt.diagonal [CountablyIncomplete u] [∀ i, FrameCompat (A i)]
    (r : Receipt A u) (X : ℕ → Fam A u)
    (h : ∀ n m, n ≤ m → Linked (r.F.obj (X n)) (r.F.obj (X m)))
    {d : ℝ} (hd : Tendsto (fun n => deg (r.F.obj (X n))) atTop (𝓝 d))
    (w : ℕ → I → ℝ) (hw : ∀ n, Tendsto (w n) u (𝓝 0)) :
    ∃ D : Diagonal X, deg (r.F.obj D.obj) = d ∧ Tendsto (fun i => w (D.m i) i) u (𝓝 0) := by
  obtain ⟨δ, hpos, hδ⟩ : ∃ δ : ℕ → ℝ, (∀ k, 0 < δ k) ∧ (∀ ε > 0, ∃ k, δ k ≤ ε) := by
    obtain ⟨δ, _, hp, ht⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one' ℝ)
    exact ⟨δ, fun k => (hp k).1, fun _ hε => (ht.eventually (ge_mem_nhds hε)).exists⟩
  choose a ha using fun k => small hd (fun n => (X n).h0) (fun n => r.tendsto_H0 _)
    (fun _ _ hle => (h _ _ hle).h0) (hpos k)
  choose b hb using fun k => small hd (fun n => (X n).h1) (fun n => r.tendsto_H1 _)
    (fun _ _ hle => (h _ _ hle).h1) (hpos k)
  obtain ⟨M, hM⟩ := exists_gt (mass (r.F.obj (X 0)))
  let p (k : ℕ) (i : I) (n : ℕ) :=
    k ≤ n ∧ mass ((X n).rep i) ≤ M ∧ H0 ((X n).rep i) (a k) < δ k ∧
    H1 ((X n).rep i) (b k) < δ k ∧
    dist (deg ((X n).rep i)) d < δ k ∧ dist (w n i) 0 < δ k
  obtain ⟨m, hm⟩ := select p (fun k => by
    filter_upwards [eventually_ge_atTop k, ha k, hb k,
      Metric.tendsto_nhds.mp hd _ (hpos k)] with n hn ha hb hd
    rw [(h 0 n (Nat.zero_le _)).mass_eq] at hM
    filter_upwards [(r.tendsto_mass (X n)).eventually (ge_mem_nhds hM),
      (r.tendsto_H0 _ _).eventually (gt_mem_nhds ha), (r.tendsto_H1 _ _).eventually (gt_mem_nhds hb),
      (r.tendsto_deg _).eventually (Metric.isOpen_ball.mem_nhds hd),
      Metric.tendsto_nhds.mp (hw n) _ (hpos k)] with i hi a' b' d' w'
    exact ⟨hn, hi, a', b', d', w'⟩)
  let D : Diagonal X := {
    m := m
    large := tendsto_atTop.2 fun k => (hm k).mono fun _ hi => hi.1
    mass_bound := ⟨M, (hm 0).mono fun _ hi => hi.2.1⟩
    h0 := by
      intro ε hε
      obtain ⟨k, hk⟩ := hδ _ hε
      exact ⟨a k, (hm k).mono fun _ hi => hi.2.2.1.trans_le hk⟩
    h1 := by
      intro ε hε
      obtain ⟨k, hk⟩ := hδ _ hε
      exact ⟨b k, (hm k).mono fun _ hi => hi.2.2.2.1.trans_le hk⟩ }
  refine ⟨D, tendsto_nhds_unique (r.tendsto_deg _) (Metric.tendsto_nhds.mpr ?_),
    Metric.tendsto_nhds.mpr ?_⟩
  · intro ε hε
    obtain ⟨k, hk⟩ := hδ _ hε
    exact (hm k).mono fun _ hi => hi.2.2.2.2.1.trans_le hk
  · intro ε hε
    obtain ⟨k, hk⟩ := hδ _ hε
    exact (hm k).mono fun _ hi => hi.2.2.2.2.2.trans_le hk

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.ALimit
