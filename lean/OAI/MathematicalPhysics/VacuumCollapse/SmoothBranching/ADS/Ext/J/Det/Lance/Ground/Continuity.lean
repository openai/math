module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Lance.Ground.Regular
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Lance.Shear

/-!
# Continuity of the ground interaction

Weighted dominated convergence for the zero-section integral,
and application to sending the daughter charge to zero.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Lance.Ground

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Mode Mode.Ladder
open scoped Matrix ComplexConjugate

variable [Zoom]

theorem exp_lim {t : K} (ht : 0 ≤ t) :
    Limited (K.exp (-t)) ∧ Limited (t * K.exp (-t)) := by
  have h := neg_nonpos.mpr ht
  have ok := ExpOK.of_nonpos h
  have pos := K.exp_nonneg ok
  have e (r : ℝ) : r * Real.exp (-r) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp r]
  exact ⟨Limited.one.of_le pos (by simpa using K.exp_le_exp .zero h),
    Limited.one.of_le (mul_nonneg ht pos)
      (((Reads.rep t).mul ((Reads.rep t).neg.exp ok)).le .one (.of_forall (e _)))⟩

theorem exp_weight {x t a : K} (ht : 0 ≤ t) (ha : Limited a)
    (h : x ^ 2 = a * t) (n : ℕ) :
    Limited (K.exp (-t) * wt x ^ n) := by
  induction n generalizing t a with
  | zero => simpa using (exp_lim ht).1
  | succ n ih =>
    have p : 0 ≤ t / 2 := by positivity
    have r : x ^ 2 = 2 * a * (t / 2) := by rw [h]; ring
    have b := (Shadows.ofNat 2).limited.mul ha
    have ok := ExpOK.of_nonpos (neg_nonpos.mpr p)
    rw [show -t = -(t / 2) + -(t / 2) by ring, K.exp_add ok ok]
    convert (ih p b r).mul ((exp_lim p).1.add (b.mul (exp_lim p).2)) using 1
    unfold wt; rw [r]; ring

theorem weighted [GenericTheory] {μ : MeasureZ K} [μ.Finite] [μ.Pos]
    (ne : μ.set.Nonempty)
    {f w : K → K} (a : LiftsOn f μ.set) (b : LiftsOn w μ.set)
    (pos : ∀ x, 0 < w x) (lim : Limited (integralZ μ w))
    (sh : ∀ x ∈ μ.set, Shadows (f x / w x) 0) :
    Shadows (integralZ μ f) 0 := by
  obtain ⟨y, hy, H⟩ := μ.compact_set.exists_isMaxOn ne (a.div b (fun x _ => (pos x).ne')).abs
  let m := |f y / w y|
  have t : Shadows m 0 := by simpa only [m, abs_zero] using (sh y hy).abs
  have q : Shadows (m * integralZ μ w) 0 :=
    by simpa only [zero_mul] using t.mul lim.choose_spec
  apply q.of_abs_le
  refine (abs_integralZ_le_integralZ_abs a.integrableZ).trans ?_
  rw [← smul_eq_mul, ← integralZ_smul]
  apply integralZ_mono a.abs.integrableZ ((LiftsOn.const m).mul b).integrableZ
  intro x hx
  rw [← div_le_iff₀ (pos x), ← abs_of_pos (pos x), ← abs_div]
  exact H hx

def weight (x : K) := (wt x * K.sqrt (wt x))⁻¹

theorem wt_lifts : Lifts wt := (LiftsOn.const 1).add (LiftsOn.id.pow 2)

theorem root_pos (x : K) : 0 < K.sqrt (wt x) := K.sqrt_pos.mpr (wt_pos _)

theorem weight_lifts : Lifts weight :=
  (wt_lifts.mul wt_lifts.sqrt).inv fun _ _ => (mul_pos (wt_pos _) (root_pos _)).ne'

theorem weight_pos (x : K) : 0 < weight x := inv_pos.mpr (mul_pos (wt_pos _) (root_pos _))

theorem weight_lim [IntegrationTheory] [ElemTheory] (a b : K) :
    Limited (integralZ (boxZ a b) weight) := by
  let F x := x / K.sqrt (wt x)
  have l : Lifts F := LiftsOn.id.div wt_lifts.sqrt (fun _ _ => (root_pos _).ne')
  have h x := K.sq_sqrt (wt_pos x).le
  have lim x : Limited (F x) := Limited.one.of_abs_le (by
    unfold F
    rw [abs_one, abs_div, abs_of_pos (root_pos x), div_le_one (root_pos x)]
    rw [abs_le]
    apply abs_le_of_sq_le_sq' _ (root_pos x).le
    rw [h, wt]
    linarith)
  have d (x : K) : HasDifZ F x 1 (weight x) := by
    have i := HasDifZ.id (x := x) (v := 1)
    have w : HasDifZ wt x 1 (2 * x) := by
      convert! (HasDifZ.const 1).add (i.pow 2) using 1
      ring
    convert! i.div (w.sqrt (wt_pos x)) (root_pos x).ne' using 1
    have := wt_pos x; have := root_pos x
    rw [h, weight]
    field_simp
    rw [h, wt]
    ring
  rw [integralZ_eq_sub (l.mono (Set.subset_univ _)) (weight_lifts.mono (Set.subset_univ _)) (fun x _ => d x)]
  exact (lim _).sub (lim _)

structure Gentle (f : K → K) : Prop where
  lifts : Lifts f
  sh : ∀ p, Shadows p 0 → Shadows (f p - f 0) 0

theorem pave_gentle [IntegrationTheory] [GenericTheory] [ElemTheory] {f : RF}
    (a : Lifts (fun z : K × K4 => f z.1 z.2))
    (b : ∃ r, ∀ p X, f p X ≠ 0 → Price r (X 2))
    (d : ∀ p, Shadows p 0 → ∀ x s, Limited s →
      Shadows ((f p (section4 x s) - f 0 (section4 x s)) / weight x) 0) :
    Gentle (fun p => pave (f p)) := by
  obtain ⟨r, b⟩ := b
  let R := mon (r - 1)
  have le : -R ≤ R := neg_le_self (mon_pos _).le
  let F p s x := f p (section4 x (2 * K.pi * s))
  have L : Lifts (fun z : (K × K) × K => F z.1.1 z.1.2 z.2) := by
    refine a.comp (f := fun z : (K × K) × K => (z.1.1, section4 z.2 (2 * K.pi * z.1.2))) ?_ (fun _ _ => trivial)
    refine LiftsOn.id.fst.fst.pair (LiftsOn.pi ?_)
    intro i; fin_cases i
    · exact .const _
    · exact .const _
    · exact LiftsOn.id.snd
    · exact (LiftsOn.const _).mul LiftsOn.id.fst.snd
  have l p s : Lifts (F p s) :=
    L.comp ((LiftsOn.const (p, s)).pair LiftsOn.id) (fun _ _ => trivial)
  let I p s := integralZ (boxZ (-R) R) (F p s)
  have eq p : pave (f p) = integralZ unitZ (I p) := by
    unfold pave; congr 1
    funext s
    refine volumeZ_eq_boxZ (l p s) (fun _ => le) (fun x n => ?_)
    rw [boxZ_set_k, Set.uIcc_of_le le]
    exact abs_le.mp (price_mon_all_iff.mp (b p _ n) _ (by linarith)).le
  have H : Lifts (fun z : K × K => I z.1 z.2) :=
    LiftsOn.integralZ_finite (L.mono (Set.subset_univ _))
  have h p : LiftsOn (I p) unitZ.set :=
    H.comp ((LiftsOn.const p).pair LiftsOn.id) (fun _ _ => trivial)
  simp only [eq]
  refine ⟨LiftsOn.integralZ_finite (H.mono (Set.subset_univ _)), fun p hp => ?_⟩
  rw [← integralZ_sub]
  refine weighted (by rw [unitZ_set_k]; exact Set.nonempty_Icc.mpr zero_le_one)
    ((h p).sub (h 0)) (.const 1) (fun _ => zero_lt_one) ?_ ?_
  · rw [integralZ_const, unitZ_mass, one_smul]; exact Limited.one
  intro s hs
  unfold I
  rw [div_one, ← integralZ_sub]
  have : (boxZ (-R) R).Pos := boxZ_pos_of_le (fun _ => le)
  refine weighted (by rw [boxZ_set_k]; exact ⟨_, Set.left_mem_uIcc⟩)
    (((l p s).sub (l 0 s)).mono (Set.subset_univ _))
    (weight_lifts.mono (Set.subset_univ _)) weight_pos (weight_lim ..) (fun x _ => d p hp x _ ?_)
  rw [unitZ_set_k] at hs
  exact Plane.shadows_two_pi.limited.mul (Limited.one.of_le hs.1 hs.2)

def strip (z : Plane) (σ : K) : MF := fun X => Matrix.of fun i j =>
  skin z (X 3) * KC.phase (arg z σ 1 0 X) * kernel z σ 1 0 X i j

def gau (z : Plane) (X : K4) := K.exp (decay z 1 0 X)

theorem strip_sweet [ElemTheory] {z : Plane} (b : Base z) {σ} (a : Limited σ) (i j) :
    Sweet 0 (fun _ X => strip z σ X i j) :=
  ((b.sk.ofK.mul (b.arg_good (u := fun _ => 1) (v := fun _ => 0) .one .zero (.const a)).phase).mul
    (b.kernel_sweet .one .zero (.const a) i j)).down.down

theorem split_parent (z : Plane) (σ : K) (X : K4) (Y) :
    (EE.pair (parent z σ X) Y).re = gau z X * (EE.pair (strip z σ X) Y).re := by
  rw [← show ∀ a : KC, (gau z X * a).re = gau z X * a.re from fun _ => by simp]
  congr 1
  simp only [EE.pair, parent, G, envelope, gau, strip, Matrix.of_apply, KC.ofK_mul, Finset.mul_sum]
  ring_nf

theorem gau_lim {z : Plane} (b : Base z) (x s : K) (n : ℕ) :
    Limited (gau z (section4 x s) / weight x * wt x ^ n) := by
  have h : Limited (gau z (section4 x s) * wt x ^ (n + 2)) := by
    apply exp_weight _ ((Shadows.ofNat 2).limited.mul ((b.r s).limited.pow 2))
    · change x ^ 2 = _ * (1 / 2 * ((z.ρ s)⁻¹ * (1 * x - 0 * z.ξ s)) ^ 2)
      have := (b.r s).ne
      field_simp
      ring
    · positivity
  have w : 1 ≤ K.sqrt (wt x) := by
    nlinarith [K.sq_sqrt (wt_pos x).le, root_pos x, wt_one x]
  have l := Limited.one.of_le (inv_nonneg.mpr (root_pos x).le) (inv_le_one_of_one_le₀ w)
  unfold weight
  convert h.mul l using 1
  have := root_pos x
  rw [pow_add]
  field_simp
  rw [K.sq_sqrt (wt_pos _).le]
  ring

def sound (z : Plane) (σ B p : K) : MF :=
  z.rest.D2 (bar (sister z σ B p)) (child z B p)

theorem sound_sweet [ElemTheory] {z : Plane} (b : Base z) {w} (g : z.Geometry w)
    {σ B} (a : Limited σ) (k : Limited B) : ∀ i j, Sweet 0 (fun p X => sound z σ B p X i j) := by
  have r : Good 2 (fun p _ => R p) :=
    Good.parameter _ (((LiftsOn.const 1).add (LiftsOn.id.pow 2)).sqrt)
      fun _ h => ⟨_, (Shadows.one.add (h.pow 2)).sqrt, (Shadows.one.add (Shadows.zero.pow 2)).sqrt⟩
  have t : Good 2 (fun p _ => p) := Good.parameter _ .id (fun _ h => ⟨_, h, .zero⟩)
  unfold sound
  apply sweet_D2 g b
  · exact fun i j => (b.sweet r (t.mul (.const k)) (.const a) i j).star
  · exact b.sweet t (r.mul (.const k)) Good.one.neg

section
variable [ElemTheory] [PlaneTheory] [LightTheory] [Request] [Design] [Forecast]
  {s : Stage} (hs : s.Valid) {σ B : K}
include hs

theorem parent_short (hσ : σ = 1 ∨ σ = -1) : Short (parent s.toPlane σ) := by
  rw [parent, wave (p := s.toPlane) _ _ hs.frame.plane zero_lt_one]
  obtain ⟨r, h⟩ := (Resonance.onShell hs (Shear.unit_test hσ)).prof.short
  exact ⟨r, fun X n => h X (fun e => n (by simp [e]))⟩

variable [IntegrationTheory] [GenericTheory] [ArcTheory] [FilterTheory] [TransferTheory]

theorem gentle (hσ : σ = 1 ∨ σ = -1) (k : Limited B) :
    Gentle (D s.toPlane σ B) := by
  have a : Limited σ := hσ.elim (fun e => e.symm ▸ Limited.one) (fun e => e.symm ▸ Limited.one.neg)
  let z := s.toPlane
  have b : Base z := base hs.frame.plane
  have mild {u : MF} (h : ∀ i j, Sweet 0 (fun _ X => u X i j)) :
      Mild (fun p X => (EE.pair (u X) (sound z σ B p X)).re) := by
    apply Sweet.re (n := 0)
    apply Sweet.sum; intro i
    apply Sweet.sum; intro j
    exact (h i j).mul (sound_sweet b (PlaneTheory.geometry hs.frame.plane) a k i j)
  have P := mild (u := parent z σ) (fun i j => (b.sweet .one .zero (.const a) i j).down.down)
  change Gentle (fun p => (pave (fun X => EE.pair (parent z σ X) (sound z σ B p X))).re)
  simp only [re_pave]
  apply pave_gentle P.lifts
  · obtain ⟨r, h⟩ := parent_short hs hσ
    change ∀ X, parent z σ X ≠ 0 → _ at h
    exact ⟨r, fun p X n => h X (fun e => n (by simp [e, EE.pair]))⟩
  · intro p hp x y hy
    rw [split_parent, split_parent, ← mul_sub, mul_div_right_comm]
    exact ((mild (strip_sweet b a)).pair p hp x y hy).absorb (gau_lim b x y)
end

def NearRatio (P : K → Prop) := ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
  ∀ p, 0 ≤ p → p ^ 2 < K.real t → P p

theorem Gentle.threshold [GenericTheory] [IntegrationTheory]
    {f : K → K} (h : Gentle f) (h0 : ¬ Shadows (f 0) 0) :
    NearRatio (fun p => Low 0 (f p)) := by
  let F x := x ^ 2 + |f x|
  have cp : CompactZ (Set.Icc (0 : K) 1) := unitZ_set_k ▸ unitZ.compact_set
  obtain ⟨x, hx, m⟩ := cp.exists_isMinOn (f := F) (Set.nonempty_Icc.mpr zero_le_one)
    ((LiftsOn.id.pow 2).add (h.lifts.abs.mono (Set.subset_univ _)))
  have n : ¬ Shadows (F x) 0 := by
    intro sh
    obtain ⟨r, a⟩ := Limited.one.of_le hx.1 hx.2
    have b := (a.pow 2).le sh (le_add_of_nonneg_right (abs_nonneg _))
    have : r = 0 := by nlinarith
    subst r
    have c : Shadows (f x) 0 := sh.of_abs_le (le_add_of_nonneg_left (sq_nonneg _))
    exact h0 (by simpa using c.sub (h.sh x a))
  rw [shadows_zero_iff] at n
  push Not at n
  obtain ⟨ε, e, l⟩ := n
  rw [abs_of_nonneg (show 0 ≤ F x by unfold F; positivity)] at l
  refine ⟨min 1 (ε / 2), by positivity, min_le_left .., fun p hp b high => ?_⟩
  have mono : Monotone (K.real : ℝ → K) :=
    StrictMono.monotone fun _ _ h => (Shadows.real _).lt (Shadows.real _) h
  have mp := b.trans_le (mono (min_le_left ..))
  rw [map_one] at mp
  have p1 : p ≤ 1 := by nlinarith
  have u : K.real ε ≤ p ^ 2 + |f p| := l.trans (m ⟨hp, p1⟩)
  have q := add_lt_add (b.trans_le (mono (min_le_right ..)))
    (shadows_zero_iff.mp high.shadows _ (half_pos e))
  rw [← map_add, add_halves] at q
  exact q.not_ge u

theorem both {a : K} {P : K → K → Prop} (h : NearRatio (P a)) (k : NearRatio (P (-a))) :
    NearRatio (fun p => ∀ b, b = a ∨ b = -a → P b p) := by
  obtain ⟨t, h0, h1, h⟩ := h
  obtain ⟨s, k0, _, k⟩ := k
  have mono : Monotone (K.real : ℝ → K) :=
    StrictMono.monotone fun _ _ h => (Shadows.real _).lt (Shadows.real _) h
  refine ⟨min t s, by positivity, min_le_of_left_le h1, fun p hp l => ?_⟩
  rintro b (rfl | rfl)
  · exact h p hp (l.trans_le (mono (min_le_left ..)))
  · exact k p hp (l.trans_le (mono (min_le_right ..)))

variable [ElemTheory] [PlaneTheory] [LightTheory] [Request] [Design] [Forecast]
  [IntegrationTheory] [GenericTheory] [ArcTheory] [FilterTheory] [TransferTheory]
  [ProfileTheory] [GaugeTheory] [ModeTheory]

def offset (s : Plane) := K.sqrt (s.κ / (-s.c))

theorem threshold {s : Stage} (hs : s.Valid) :
    NearRatio (fun p => ∀ B, B = offset s.toPlane ∨ B = - offset s.toPlane →
      ∀ σ, σ = 1 ∨ σ = -1 → Low 0 (D s.toPlane σ B p)) := by
  have b : s.toPlane.Bounds := PlaneTheory.bounds hs.frame.plane
  have pos := div_pos b.κ_pos (neg_pos.mpr b.c_neg)
  obtain ⟨_, u, _⟩ := b.κ
  obtain ⟨_, v, n⟩ := b.c
  have l : Limited (offset s.toPlane) := (u.div v.neg (neg_ne_zero.mpr n)).sqrt.limited
  have sq : offset s.toPlane ^ 2 = _ := K.sq_sqrt pos.le
  have one {B} (h : Limited B) (q : B ^ 2 = s.κ / (-s.c)) :
      NearRatio (fun p => ∀ σ, σ = 1 ∨ σ = -1 → Low 0 (D s.toPlane σ B p)) :=
    both ((gentle hs (.inl rfl) h).threshold (D_zero hs (.inl rfl) q))
      ((gentle hs (.inr rfl) h).threshold (D_zero hs (.inr rfl) q))
  exact both (one l sq) (one l.neg (by rw [neg_sq]; exact sq))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Lance.Ground
