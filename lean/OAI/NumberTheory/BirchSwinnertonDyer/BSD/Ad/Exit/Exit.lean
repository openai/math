module

public import Mathlib.Analysis.Complex.Harmonic.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-!
## Exit envelope principle

Used for Ad F.6 and F.13. Rather than growing Brownian paths on
an elliptic curve, use the maximum principle for a separately
subharmonic envelope. The log barrier handles excursions.

Fix a start in ℂ^X and holes of radius exp(-10k) around each
point of the lattice, working coordinate-by-coordinate.
At any state z we have multiple options y with various prices for
the object sought. Prices are convex and upper semicontinuous
and satisfy a disk interpolation inequality.
At states z where every coordinate has hit a hole, we have an
option whose price is bounded by

    C(1 + avg |z|² / k).

Then we have an option of bounded price at the start (of size
O(√k)). Constants here are uniform, independent of X.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Exit

open Filter InnerProductSpace Metric Set Topology
open scoped unitInterval

/-- Hole radius. -/
@[expose] def hole (k : ℝ) := Real.exp (-10*k)

theorem log_hole (k : ℝ) : Real.log (hole k) = -10*k := Real.log_exp _

theorem hole_pos (k : ℝ) : 0 < hole k := Real.exp_pos _

theorem hole_le_one {k : ℝ} (hk : 0 ≤ k) : hole k ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  linarith


variable {X : Type*}

def Arena (k : ℝ) (Λ : Set ℂ) (start : X → ℂ) : Set (X → ℂ) :=
  {z | ∀ x, if infDist (start x) Λ < hole k
    then z x = start x else hole k ≤ infDist (z x) Λ}

@[simp] lemma mem_arena {k : ℝ} {Λ : Set ℂ} {s z : X → ℂ} :
    z ∈ Arena k Λ s ↔ ∀ x, if infDist (s x) Λ < hole k
    then z x = s x else hole k ≤ infDist (z x) Λ :=
  Iff.rfl

lemma start_mem (k : ℝ) (Λ : Set ℂ) (s : X → ℂ) : s ∈ Arena k Λ s :=
  fun _ => by split_ifs with h; rfl; exact not_lt.mp h

lemma isClosed_arena (k : ℝ) (Λ : Set ℂ) (s : X → ℂ) :
    IsClosed (Arena k Λ s) := by
  simp_rw [Arena, _root_.Set.ofPred_forall]
  apply isClosed_iInter
  intro x
  split_ifs
  · apply isClosed_eq (continuous_apply x) continuous_const
  · exact isClosed_le continuous_const ((continuous_infDist_pt _).comp (continuous_apply x))

open Classical in
/-- Move coordinate x by ζ. -/
def move (z : X → ℂ) (x : X) (ζ : ℂ) : X → ℂ :=
  fun i => z i + if i = x then ζ else 0

lemma move_eq (z : X → ℂ) (x : X) (ζ : ℂ) :
    move z x ζ x = z x + ζ := by simp [move]

lemma move_ne (z : X → ℂ) {x i : X} (h : i ≠ x) (ζ : ℂ) :
    move z x ζ i = z i := by simp [move, h]

@[simp] lemma move_zero (z : X → ℂ) (x : X) : move z x 0 = z := by
  funext i
  simp [move]

@[fun_prop] lemma differentiable_move_apply (z : X → ℂ) (x i : X) :
    Differentiable ℂ (fun ζ => move z x ζ i) := by
  by_cases h : i = x
  · simp only [h, move_eq]; fun_prop
  · simp only [move_ne _ h]; fun_prop

@[fun_prop] lemma continuous_move (z : X → ℂ) (x : X) :
    Continuous (move z x) := continuous_pi (fun _ => (differentiable_move_apply _ _ _).continuous)

variable {Y : Type*} [TopologicalSpace Y]

abbrev Disk := closedBall (0:ℂ) 1
abbrev Edge := sphere (0:ℂ) 1

/-- Convexity and subharmonicity conditions on the price relation.
We ask the latter for sufficiently small disks in a coordinate. -/
structure Regular (S : Set (X → ℂ)) (ok : (X → ℂ) → Y → ℝ → Prop) : Prop where
  feasible : ∀ z ∈ S, ∃ b y, ok z y b
  nonneg {z y b} : ok z y b → 0 ≤ b
  mono {z y a b} : ok z y a → a ≤ b → ok z y b
  convex : ∃ mix : I → Y → Y → Y,
    Continuous (fun v : I × Y × Y => mix v.1 v.2.1 v.2.2) ∧
    (∀ p q, mix 0 p q = p) ∧ (∀ p q, mix 1 p q = q) ∧
    ∀ t {z b p q}, ok z p b → ok z q b → ok z (mix t p q) b
  usc : ∀ z ∈ S, ∀ y a b, ok z y a → a < b → ∀ᶠ w in 𝓝[S] z, ok w y b
  disk : ∀ z ∈ S, ∀ x : X, ∀ᶠ r : ℝ in 𝓝[>] 0,
    (∀ ζ ∈ Disk, move z x (r * ζ) ∈ S) →
    ∀ q, HarmonicOnNhd q Disk →
    ∀ y : Edge → Y, Continuous y →
    (∀ ζ : Edge, ok (move z x (r * (ζ:ℂ))) (y ζ) (q ζ)) →
    ∃ p, ok z p (q 0)

/-! ### Continuous selection -/

/-- Glue local selections by geodesic tents. -/
theorem exists_selection {K : Type*} [PseudoMetricSpace K] [CompactSpace K]
    [Nonempty Y] (P : K → Y → Prop)
    (h : ∀ x, ∃ p, ∀ᶠ w in 𝓝 x, P w p)
    (mix : I → Y → Y → Y)
    (hc : Continuous (fun v : I × Y × Y => mix v.1 v.2.1 v.2.2))
    (h₀ : ∀ p q, mix 0 p q = p)
    (h₁ : ∀ p q, mix 1 p q = q)
    (hmix : ∀ (t) {x p q}, P x p → P x q → P x (mix t p q)) :
    ∃ f : K → Y, Continuous f ∧ ∀ x, P x (f x) := by
  let Q (s : Set K) := ∀ (f : K → Y), Continuous f →
    ∃ g, Continuous g ∧ ∀ x, x ∈ s ∨ P x (f x) → P x (g x)
  suffices Q univ by
    obtain ⟨g,hg,hg'⟩ := this (fun _ => Classical.ofNonempty) continuous_const
    exact ⟨g,hg,fun x => hg' x (.inl trivial)⟩
  refine isCompact_univ.induction_on (p := Q) ?_ ?_ ?_ ?_
  · exact fun f hf => ⟨f,hf,by simp⟩
  · intro s t hst ht f hf
    obtain ⟨g,hg,hg'⟩ := ht f hf
    exact ⟨g,hg, fun x hx => hg' x (hx.imp_left (fun h => hst h))⟩
  · intro s t hs ht f hf
    obtain ⟨g,hg,hg'⟩ := hs f hf
    obtain ⟨k,hk,hk'⟩ := ht g hg
    refine ⟨k,hk,fun x hx => hk' x ?_⟩
    rcases hx with (h|h)|h
    · exact .inr (hg' x (.inl h))
    · exact .inl h
    · exact .inr (hg' x (.inr h))
  · intro x _
    obtain ⟨p,hp⟩ := h x
    obtain ⟨r,hr,hpr⟩ := Metric.mem_nhds_iff.mp hp
    refine ⟨ball x (r/2), mem_nhdsWithin_of_mem_nhds
      (ball_mem_nhds _ (by positivity)), ?_⟩
    let t (w : K) : I := projIcc 0 1 zero_le_one ((2*r - 2*dist w x) / r)
    intro f hf
    refine ⟨(fun w => mix (t w) (f w) p),
      hc.comp (show Continuous fun w => (t w,f w,p) from by unfold t; fun_prop), ?_⟩
    intro w hw
    dsimp only
    rcases hw with hw|hw
    · have hdist := mem_ball.mp hw
      have : t w = 1 := projIcc_of_right_le _ ((le_div_iff₀ hr).mpr (by linarith))
      rw [this, h₁]
      exact hpr (mem_ball.mpr (by linarith))
    by_cases hg : dist w x < r
    · exact hmix _ hw (hpr hg)
    have : t w = 0 := projIcc_of_le_left _ ((div_le_iff₀ hr).mpr (by linarith))
    rwa [this, h₀]


/-! ### Envelope -/

def price (ok : (X → ℂ) → Y → ℝ → Prop) (z) :=
  sInf {b | ∃ y, ok z y b}

section
variable {S : Set (X → ℂ)} {ok : (X → ℂ) → Y → ℝ → Prop}
  (h : Regular S ok)
include h

theorem Regular.price_le {z y b} (hb : ok z y b) : price ok z ≤ b :=
  csInf_le ⟨0, fun _ ⟨_,hw⟩ => h.nonneg hw⟩ ⟨y,hb⟩

theorem Regular.exists_lt {z b} (hz : z ∈ S) (hb : price ok z < b) :
    ∃ a < b, ∃ y, ok z y a := by
  obtain ⟨a,hay,ha⟩ := exists_lt_of_csInf_lt (h.feasible z hz) hb
  exact ⟨a,ha,hay⟩

theorem Regular.price_usc : UpperSemicontinuousOn (price ok) S := by
  intro z hz b hb
  obtain ⟨a,ha,y,hy⟩ := h.exists_lt hz hb
  obtain ⟨c,hac,hcb⟩ := exists_between ha
  filter_upwards [h.usc z hz y a c hy hac] with w hw
  exact (h.price_le hw).trans_lt hcb

theorem Regular.price_disk {z} (hz : z ∈ S) (x : X) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
    (∀ ζ ∈ Disk, move z x (r * ζ) ∈ S) →
    ∀ q, HarmonicOnNhd q Disk →
    (∀ ζ ∈ Edge, price ok (move z x (r * ζ)) < q ζ) →
    price ok z ≤ q 0 := by
  filter_upwards [h.disk z hz x] with r hr
  intro hS q hq he
  let m : Edge → (X → ℂ) := fun ζ => move z x (r * (ζ:ℂ))
  have hm : Continuous m := by unfold m; fun_prop
  have hmem (ζ : Edge) : m ζ ∈ S := hS _ (sphere_subset_closedBall ζ.property)
  have hc : Continuous (fun ζ : Edge => q ζ) :=
    (hq.continuousOn.mono sphere_subset_closedBall).domRestrict
  have : Nonempty Y := by obtain ⟨_,y,_⟩ := h.feasible z hz; exact ⟨y⟩
  obtain ⟨mix,hc',h₀,h₁,hconv⟩ := h.convex
  have hloc (ζ : Edge) : ∃ y, ∀ᶠ w in 𝓝 ζ, ok (m w) y (q w) := by
    obtain ⟨a,ha,y,hy⟩ := h.exists_lt (hmem ζ) (he _ ζ.property)
    obtain ⟨b,hab,hb⟩ := exists_between ha
    have ht := tendsto_nhdsWithin_iff.mpr ⟨hm.tendsto ζ, Eventually.of_forall hmem⟩
    refine ⟨y,?_⟩
    filter_upwards [ht.eventually (h.usc _ (hmem ζ) y a b hy hab),
      (hc.tendsto ζ).eventually (lt_mem_nhds hb)] with w hw hbw
    exact h.mono hw (le_of_lt hbw)
  obtain ⟨y,hcy,hy⟩ := exists_selection (fun ζ y => ok (m ζ) y (q ζ))
    hloc mix hc' h₀ h₁ (fun t _ _ _ => hconv t)
  obtain ⟨p,hp⟩ := hr hS q hq y hcy hy
  exact h.price_le hp

end


/-! ### Barrier -/

private def penalty (L k t : ℝ) :=
    16 * L^2 * (Real.log t + 10*k) - 2*t^2 + 2*L^2

private lemma penalty_mono {L k x y : ℝ}
    (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 2*L) :
    penalty L k x ≤ penalty L k y := by
  have hy' := hx.trans_le hxy
  have hl : 0 ≤ Real.log y - Real.log x := sub_nonneg.mpr (Real.log_le_log hx hxy)
  have h := Real.log_le_sub_one_of_pos (by positivity : 0 < x^2 / y^2)
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    le_sub_iff_add_le, le_div_iff₀ (by positivity)] at h
  norm_num at h
  have h' := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy'.le hy 2) hl
  unfold penalty
  linarith

private def pot (L k : ℝ) (Λ : Set ℂ) (z : ℂ) :=
    ‖z‖^2 + penalty L k (max (hole k) (infDist z Λ))

private lemma pot_continuous {L k : ℝ} {Λ : Set ℂ} :
    Continuous (pot L k Λ) := by
  have h := continuous_infDist_pt Λ
  unfold pot penalty
  fun_prop (disch := exact fun _ => ne_of_gt ((hole_pos k).trans_le (le_max_left ..)))


structure Net (Λ : Set ℂ) (L : ℝ) : Prop where
  one_le : 1 ≤ L
  nonempty : Λ.Nonempty
  closed : IsClosed Λ
  bound (z : ℂ) : infDist z Λ ≤ L

section
variable {L k : ℝ} {Λ : Set ℂ}

private lemma pot_bounds (hΛ : Net Λ L) (hk : 1 ≤ k) (z : ℂ) :
    ‖z‖^2 ≤ pot L k Λ z ∧
    pot L k Λ z ≤ ‖z‖^2 + 16 * L^2 * (Real.log L + 10) * k := by
  have hL := hΛ.one_le
  have hh := (hole_le_one (by linarith : 0 ≤ k)).trans hL
  have ht := max_le hh (hΛ.bound z)
  unfold pot
  constructor
  · apply le_add_of_nonneg_right
    apply le_trans _ (penalty_mono (hole_pos k) (le_max_left ..)
      (ht.trans (by linarith)))
    rw [penalty, log_hole]
    nlinarith [pow_le_pow_left₀ (hole_pos k).le hh 2]
  · gcongr
    apply le_trans (penalty_mono ((hole_pos k).trans_le (le_max_left ..)) ht (by linarith))
    rw [penalty, mul_assoc (16*_) (_ + 10) k]
    simp only [sub_add_cancel]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith [Real.log_nonneg hL]


open scoped ComplexConjugate

private lemma expand (v w : ℂ) :
    ‖v + w‖^2 = ‖v‖^2 + ‖w‖^2 + (2 * conj v * w).re := by
  simp [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

private lemma pot_disk (hΛ : Net Λ L) (z : ℂ) (hz : hole k < infDist z Λ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      (∀ ζ ∈ Disk, hole k < infDist (z + r * ζ) Λ) ∧
      ∃ q, HarmonicOnNhd q Disk ∧ q 0 < 0 ∧
        ∀ ζ ∈ Edge, pot L k Λ (z + r * ζ) - pot L k Λ z < q ζ := by
  obtain ⟨p, hp, he⟩ := hΛ.closed.exists_infDist_eq_dist hΛ.nonempty z
  rw [dist_eq_norm] at he
  have hev : ∀ᶠ v in 𝓝 z, hole k < infDist v Λ ∧ ‖v - p‖ < 2*L := by
    have hzp : ‖z - p‖ < 2*L := by linarith [hΛ.bound z, hΛ.one_le]
    exact (((continuous_infDist_pt _).tendsto z).eventually (lt_mem_nhds hz)).and
      ((((continuous_id.sub continuous_const).norm).tendsto z).eventually (gt_mem_nhds hzp))
  obtain ⟨R,hR,hR'⟩ := Metric.mem_nhds_iff.mp hev
  filter_upwards [Ioo_mem_nhdsGT hR] with r hr
  have hball (ζ) (hζ : ζ ∈ Disk) : z + r * ζ ∈ ball z R := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hr.1.le]
    exact (mul_le_of_le_one_right hr.1.le (mem_closedBall_zero_iff.mp hζ)).trans_lt hr.2
  have hfar (ζ) (hζ : ζ ∈ Disk) : hole k < infDist (z + r * ζ) Λ :=
    (hR' (hball ζ hζ)).1
  have hd (ζ : ℂ) : infDist (z + r * ζ) Λ ≤ ‖z - p + r * ζ‖ := by
    rw [show z - p + r * ζ = z + r * ζ - p by ring, ← dist_eq_norm]
    exact infDist_le_dist_of_mem hp
  let q := fun ζ : ℂ =>
    (2 * conj z * (r * ζ)).re - 2 * (2 * conj (z-p) * (r * ζ)).re +
      16 * L^2 * (Real.log ‖z - p + r * ζ‖ - Real.log ‖z - p‖) - r^2/2
  have hr2 := sq_pos_of_pos hr.1
  refine ⟨hfar,q,?_,?_,?_⟩
  · intro ζ hζ
    have hpz := norm_pos_iff.mp (((hole_pos k).trans (hfar ζ hζ)).trans_le (hd ζ))
    have hlin (a : ℂ) := AnalyticAt.harmonicAt_re
      (show AnalyticAt ℂ (fun t : ℂ => a * (r * t)) ζ by fun_prop)
    have hlog := (show AnalyticAt ℂ (fun t : ℂ => z - p + r * t) ζ by fun_prop)
      |>.harmonicAt_log_norm hpz
    exact (((hlin _).sub ((hlin _).const_smul (c := 2))).add
      ((hlog.sub (harmonicAt_const _)).const_smul (c := 16 * L^2))).sub (harmonicAt_const _)
  · simpa [q]
  · intro ζ hζ
    have hD := sphere_subset_closedBall hζ
    have hf := hfar ζ hD
    have hb : ‖z - p + r * ζ‖ ≤ 2*L := by
      rw [show z - p + r * ζ = z + r * ζ - p by ring]
      exact (hR' (hball ζ hD)).2.le
    have hn : ‖(r : ℂ) * ζ‖ = r := by
      rw [norm_mul, mem_sphere_zero_iff_norm.mp hζ, mul_one,
        Complex.norm_real, Real.norm_of_nonneg hr.1.le]
    have hm := penalty_mono (k := k) ((hole_pos k).trans hf) (hd ζ) hb
    unfold pot q
    rw [max_eq_right hz.le, he, max_eq_right hf.le]
    unfold penalty at hm ⊢
    rw [expand, hn]
    rw [expand, hn] at hm
    linarith only [hm, hr2]

end


private theorem max_hit {k L : ℝ} {Λ : Set ℂ} {start : X → ℂ}
    {ok : (X → ℂ) → Y → ℝ → Prop} [Fintype X]
    (hΛ : Net Λ L)
    (h : Regular (Arena k Λ start) ok)
    {z : X → ℂ} (hz : z ∈ Arena k Λ start) (a : ℝ) (ha : 0 < a)
    (hm : IsMaxOn (fun w => price ok w - a * ∑ i, pot L k Λ (w i))
      (Arena k Λ start) z) :
    ∀ x, infDist (z x) Λ ≤ hole k := by
  intro x
  by_contra! hx
  obtain ⟨r, ⟨hD,q,hq,h0,hq'⟩, hr⟩ :=
    ((pot_disk hΛ (z x) hx).and (h.price_disk hz x)).exists
  have hmem (ζ) (hζ : ζ ∈ Disk) : move z x (r * ζ) ∈ Arena k Λ start := by
    intro i
    by_cases hi : i = x
    · subst i
      rw [move_eq]
      have hz' := hz x
      split_ifs at hz' ⊢ with h'
      · rw [← hz'] at h'; exact (not_lt_of_ge hx.le h').elim
      exact (hD ζ hζ).le
    · rw [move_ne _ hi]
      exact hz i
  let b ζ := price ok z + a * q ζ
  have hb : HarmonicOnNhd b Disk :=
    fun ζ hζ => (harmonicAt_const _).add ((hq ζ hζ).const_smul (c := a))
  have hlt : b 0 < price ok z := by
    exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg ha h0)
  apply (not_le_of_gt hlt)
  apply hr hmem b hb
  intro ζ hζ
  have hs : (∑ i, pot L k Λ (move z x (r * ζ) i)) -
      (∑ i, pot L k Λ (z i)) < q ζ := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single x]
    · rw [move_eq]; exact hq' ζ hζ
    · intro i _ hi
      rw [move_ne _ hi, sub_self]
    · simp
  have hmx := hm (hmem ζ (sphere_subset_closedBall hζ))
  simp only [_root_.Set.mem_ofPred] at hmx
  unfold b
  linarith only [hmx, mul_lt_mul_of_pos_left hs ha]

private theorem barrier_bound
    {k L : ℝ} {Λ : Set ℂ} {s : X → ℂ}
    {ok : (X → ℂ) → Y → ℝ → Prop} [Fintype X]
    (hk : 1 ≤ k) (hΛ : Net Λ L)
    (h : Regular (Arena k Λ s) ok)
    {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (grow : ∃ A : ℝ, 0 ≤ A ∧ ∀ z ∈ Arena k Λ s, price ok z ≤ A * (1 + ‖z‖))
    (hit : ∀ z ∈ Arena k Λ s, (∀ x, infDist (z x) Λ ≤ hole k) →
      price ok z ≤ C + a * ∑ i, ‖z i‖^2) :
    price ok s ≤ C + a * ∑ i, pot L k Λ (s i) := by
  let f z := price ok z - a * ∑ i, pot L k Λ (z i)
  rw [← sub_le_iff_le_add]
  change f s ≤ C
  by_contra! hs
  have hu : UpperSemicontinuousOn f (Arena k Λ s) := by
    simp only [f, sub_eq_add_neg]
    exact h.price_usc.add (continuous_const.mul (continuous_finsetSum _
      (fun _ _ => pot_continuous.comp (continuous_apply _)))).neg.continuousOn.upperSemicontinuousOn
  obtain ⟨A,hA,hgrow⟩ := grow
  let R := max 1 (2*A/a)
  have hpot (z : X → ℂ) :
      (∑ i, ‖z i‖^2) ≤ ∑ i, pot L k Λ (z i) :=
    Finset.sum_le_sum fun _ _ => (pot_bounds hΛ hk _).1
  have hR (w) (hw : w ∈ Arena k Λ s) (hw' : C < f w) : w ∈ closedBall 0 R := by
    rw [mem_closedBall_zero_iff]
    by_contra! hnorm
    have h1 := lt_of_le_of_lt (le_max_left ..) hnorm
    have h2 := (div_lt_iff₀ ha).mp (lt_of_le_of_lt (le_max_right ..) hnorm)
    have hsq : ‖w‖^2 ≤ ∑ i, ‖w i‖^2 := by
      apply (Real.le_sqrt (by positivity) (by positivity)).mp
      apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
      intro i
      exact Real.le_sqrt_of_sq_le (Finset.single_le_sum
        (f := fun j => ‖w j‖^2) (fun _ _ => by positivity) (Finset.mem_univ i))
    unfold f at hw'
    have hp := mul_le_mul_of_nonneg_left (hsq.trans (hpot w)) ha.le
    linarith only [hp, hgrow w hw, hw', hC, mul_le_mul_of_nonneg_left h1.le hA,
      mul_le_mul_of_nonneg_left h2.le (norm_nonneg w)]
  have hc := (isCompact_closedBall 0 R).inter_left (isClosed_arena k Λ s)
  have hs' := start_mem k Λ s
  have hsR := hR s hs' hs
  obtain ⟨z,hz,hm⟩ := (hu.mono inter_subset_left).exists_isMaxOn (by exact ⟨s,hs',hsR⟩) hc
  have hm' := isMaxOn_iff.mp hm
  have hz' := hs.trans_le (hm' s ⟨hs',hsR⟩)
  have hmz : IsMaxOn f (Arena k Λ s) z := by
    refine isMaxOn_iff.mpr (fun w hw => ?_)
    rcases lt_or_ge C (f w) with ht|ht
    · exact hm' w ⟨hw,hR w hw ht⟩
    exact ht.trans hz'.le
  have he := max_hit hΛ h hz.1 a ha hmz
  apply (not_le_of_gt hz')
  apply sub_le_iff_le_add.mpr
  exact (hit z hz.1 he).trans (by gcongr 2; apply hpot)


/-- Exit envelope bound at the start. -/
def budget (L B C : ℝ) :=
  1 + C * (1 + B + 16 * L^2 * (Real.log L + 10))

theorem budget_nonneg {L B C : ℝ} (hL : 1 ≤ L) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    0 ≤ budget L B C := by
  have := Real.log_nonneg hL
  unfold budget
  positivity

theorem exists_ok [Fintype X] [Nonempty X] {k L B C : ℝ} {Λ : Set ℂ} {s : X → ℂ}
    {ok : (X → ℂ) → Y → ℝ → Prop}
    (hk : 1 ≤ k) (hΛ : Net Λ L)
    (hs : ∀ x, ‖s x‖^2 ≤ B * k) (hC : 0 < C)
    (h : Regular (Arena k Λ s) ok)
    (grow : ∃ A : ℝ, 0 ≤ A ∧ ∀ z ∈ Arena k Λ s, ∃ y, ok z y (A * (1 + ‖z‖)))
    (hit : ∀ z ∈ Arena k Λ s, (∀ x, infDist (z x) Λ ≤ hole k) →
      ∃ y, ok z y (C * (1 + ((∑ i, ‖z i‖^2) / Fintype.card X) / k))) :
    ∃ y, ok s y (budget L B C) := by
  suffices hp : price ok s < budget L B C by
    obtain ⟨a,ha,y,hy⟩ := h.exists_lt (start_mem k Λ s) hp
    exact ⟨y,h.mono hy ha.le⟩
  let n : ℝ := Fintype.card X
  have hn : 0 < n := by unfold n; positivity
  have hk' : 0 < k := by linarith
  have ha : 0 < C / n / k := by positivity
  refine (barrier_bound hk hΛ h ha hC.le ?_ ?_).trans_lt ?_
  · obtain ⟨A,hA,hA'⟩ := grow
    refine ⟨A,hA,fun z hz => ?_⟩
    obtain ⟨y,hy⟩ := hA' z hz
    exact h.price_le hy
  · intro z hz he
    obtain ⟨y,hy⟩ := hit z hz he
    refine (h.price_le hy).trans_eq ?_
    unfold n; ring
  · let D := 16 * L^2 * (Real.log L + 10)
    have hs' : (∑ i, pot L k Λ (s i)) ≤ n * ((B+D)*k) := by
      rw [show n * ((B+D)*k) = ∑ _i : X, (B+D)*k by simp [n]]
      apply Finset.sum_le_sum
      intro i _
      apply (pot_bounds hΛ hk _).2.trans
      rw [add_mul]
      gcongr
      apply hs
    apply lt_of_le_of_lt (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs' ha.le))
    rw [show C + C / n / k * (n * ((B + D)*k)) = C * (1+B+D) by field_simp; ring]
    exact lt_add_of_pos_left _ zero_lt_one

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Exit
