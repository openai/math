module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Frames
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Wave

@[expose] public section
noncomputable section

/-!
Local averaging of bills.

Frame-dependent data need not start out measurable. To bound the mean of
the **upper semicontinuous envelope** of a bounded function G on frames,
say that for every short interval of source parameters x we have a
single promise:

- a fixed shift of frame such that, for each frame u and x in the
  interval, G is bounded on some neighbourhood of the shifted frame
  by the source cost at (u,x). Also allow finite positive combinations
  (several shifts each with their own source cost, paying attention to
  the cost in aggregate).

This gives a receipt: the Haar mean that can be claimed from the source
cost on that interval. Receipts add over different promises. Once we
know the source cost has bounded mean over x at each frame, we have
controlled the claim.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet

open Filter Topology MeasureTheory

/-- A bounded function on frames. Use its USC envelope to take means. -/
structure Hood where
  f : Frame → ℝ
  cap : ℝ
  nonneg : ∀ u, 0 ≤ f u
  bounded : ∀ u, f u ≤ cap

namespace Hood
variable (g : Hood)

def env (u) := limsup g.f (𝓝 u)

lemma bdd (u) : (𝓝 u).IsBoundedUnder (· ≤ ·) g.f :=
  ⟨g.cap,eventually_map.mpr (.of_forall g.bounded)⟩

lemma le_env (u) : g.f u ≤ g.env u :=
  le_limsup_of_frequently_le (fun h => h.self_of_nhds le_rfl) (g.bdd u)

lemma env_le {u b} (h : ∀ᶠ v in 𝓝 u, g.f v ≤ b) : g.env u ≤ b :=
  limsup_le_of_le (IsBoundedUnder.isCoboundedUnder_le
    ⟨0,eventually_map.mpr (.of_forall g.nonneg)⟩) h

lemma usc : UpperSemicontinuous g.env := by
  intro u b h
  obtain ⟨a,l,r⟩ := exists_between h
  have low := eventually_lt_of_limsup_lt l (g.bdd u)
  filter_upwards [low.eventually_nhds] with v hv
  exact (g.env_le (hv.mono (fun _ => le_of_lt))).trans_lt r

lemma integrable : Integrable g.env haar :=
  (integrable_const g.cap).mono' g.usc.measurable.aestronglyMeasurable
    (.of_forall fun u => (Real.norm_of_nonneg ((g.nonneg u).trans (g.le_env u))).trans_le
      (g.env_le (.of_forall g.bounded)))

def mean := ∫ u, g.env u ∂haar

end Hood

/-- Ability to claim Haar mean m on any parameter value in the set. -/
def Receipt (X : Set ℝ) (m : ℝ) (F : Frame → ℝ → ℝ) : Prop :=
  ∃ h : Frame → ℝ, Integrable h haar ∧ (∫ u, h u ∂haar) = m ∧
    ∀ u, ∀ x ∈ X, h u ≤ F u x

namespace Receipt
variable {X : Set ℝ} {m : ℝ} {F : Frame → ℝ → ℝ}

lemma shift (g : Hood) (s : Frame) (fee : ℝ)
    (h : ∀ u, ∀ x ∈ X, ∀ᶠ v in 𝓝 (u*s), g.f v ≤ F u x + fee) :
    Receipt X (g.mean - fee) F := by
  have i : Integrable (fun u => g.env (u*s)) haar := (measurePreserving_mul_right haar s).integrable_comp_of_integrable g.integrable
  refine ⟨fun u => g.env (u*s) - fee, i.sub (integrable_const _), ?_, ?_⟩
  · rw [integral_sub i (integrable_const _),integral_mul_right_eq_self,integral_const]
    simp [Hood.mean]
  · exact fun u x hx => sub_le_iff_le_add.mpr (g.env_le (h u x hx))

lemma mono (r : Receipt X m F) {G} (h : ∀ u, ∀ x ∈ X, F u x ≤ G u x) :
    Receipt X m G := by
  obtain ⟨f,i,e,l⟩ := r
  exact ⟨f,i,e,fun u x hx => (l u x hx).trans (h u x hx)⟩

lemma scale (r : Receipt X m F) {a : ℝ} (ha : 0 ≤ a) :
    Receipt X (a*m) (fun u x => a * F u x) := by
  obtain ⟨f,i,rfl,l⟩ := r
  exact ⟨_,i.const_mul a,integral_const_mul ..,fun u x hx =>
    mul_le_mul_of_nonneg_left (l u x hx) ha⟩

lemma sums {ι : Type} [Fintype ι] {m : ι → ℝ} {F : ι → Frame → ℝ → ℝ}
    (h : ∀ i, Receipt X (m i) (F i)) :
    Receipt X (∑ i, m i) (fun u x => ∑ i, F i u x) := by
  choose f a e l using h
  refine ⟨fun u => ∑ i, f i u, integrable_finsetSum _ (fun i _ => a i), ?_, ?_⟩
  · rw [integral_finsetSum _ (fun i _ => a i)]
    simp_rw [e]
  · exact fun u x hx => Finset.sum_le_sum (fun i _ => l i u x hx)

lemma weighted {ι : Type} [Fintype ι] {F : ι → Frame → ℝ → ℝ}
    (h : ∀ i, Receipt X m (F i)) {w : ι → ℝ} (nn : ∀ i, 0 ≤ w i) (one : ∑ i, w i = 1) :
    Receipt X m (fun u x => ∑ i, w i * F i u x) := by
  simpa only [← Finset.sum_mul,one,one_mul] using
    sums (fun i => (h i).scale (nn i))

lemma fin {k} {F : Fin k → Frame → ℝ → ℝ} (h : ∀ i, Receipt X m (F i)) :
    Receipt X (k*m) (fun u x => ∑ i, F i u x) := by
  simpa using sums h

lemma average {b δ : ℝ} (hd : 0 < δ)
    (claims : ∀ a t, 0 ≤ a → a ≤ t → t ≤ 1 → t ≤ a+δ → Receipt (Set.Icc a t) m F)
    (bound : ∀ u, ∃ f : ℝ → ℝ,
      IntervalIntegrable f volume 0 1 ∧
      (∫ x in (0:ℝ)..1, f x) ≤ b ∧ (∀ x ∈ Set.Icc 0 1, F u x ≤ f x)) :
    m ≤ b := by
  choose f i w p using bound
  have int u {a t} (ha : 0 ≤ a) (h : a ≤ t) (ht : t ≤ 1) :
      IntervalIntegrable (f u) volume a t :=
    (i u).mono_set (by
      rw [Set.uIcc_of_le h,Set.uIcc_of_le zero_le_one]
      exact Set.Icc_subset_Icc ha ht)
  have all (n : ℕ) {t} (ht : 0 ≤ t) (ht1 : t ≤ 1) (htn : t ≤ n*δ) :
      ∃ h : Frame → ℝ, Integrable h haar ∧ (∫ u, h u ∂haar) = t*m ∧
        ∀ u, h u ≤ ∫ x in (0:ℝ)..t, f u x := by
    induction n generalizing t with
    | zero =>
      simp only [Nat.cast_zero,zero_mul] at htn
      rw [le_antisymm htn ht]
      exact ⟨fun _ => 0,integrable_const _,by simp,by simp⟩
    | succ n ih =>
      let a := min t (n*δ)
      have l : 0 ≤ a := le_min ht (by positivity)
      have r : a ≤ t := min_le_left ..
      obtain ⟨h,hi,he,hp⟩ := ih l (r.trans ht1) (min_le_right ..)
      push_cast at htn
      obtain ⟨g,gi,ge,gp⟩ := claims a t l r ht1 (by
        rw [← sub_le_iff_le_add]; exact le_min (by linarith) (by linarith))
      refine ⟨fun u => h u + (t-a)*g u, hi.add (gi.const_mul _), ?_, fun u => ?_⟩
      · rw [integral_add hi (gi.const_mul _),he,integral_const_mul,ge]
        ring
      · have jt := int u l r ht1
        rw [← intervalIntegral.integral_add_adjacent_intervals (int u le_rfl l (r.trans ht1)) jt]
        refine add_le_add (hp u) ?_
        have claim := intervalIntegral.integral_mono_on r intervalIntegrable_const jt
          (fun x hx => (gp u x hx).trans (p u x ⟨l.trans hx.1, hx.2.trans ht1⟩))
        simpa using claim
  obtain ⟨h,hi,e,hp⟩ := all ⌈1/δ⌉₊ zero_le_one le_rfl ((div_le_iff₀ hd).mp (Nat.le_ceil _))
  have t := integral_mono hi (integrable_const _) (fun u => (hp u).trans (w u))
  rw [e,one_mul] at t
  simpa using t

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Receipt
