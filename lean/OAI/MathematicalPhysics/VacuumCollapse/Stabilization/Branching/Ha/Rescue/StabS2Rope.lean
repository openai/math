module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Rescue.StabS2Base
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabS2Past
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Green.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierPeriodic
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Rescue

open scoped Names

open_stabilization_methods

/-!
# Chain decay, compactness and spectrum

Choose a mask and sufficiently high (but standard) smoothing cutoff.
The mask is chosen for the reference seam, from transport hypotheses;
we record also when it acts trivially, including a halo variant.

The high-frequency estimate comes on the torus, by He renewal. We use
two versions: for the paradifferential proxy at high regularity
(also in strictly periodic settings), and for low-level true flows
with a near-wave hypothesis. Both are transferred by the same argument.

Then:
* upgrade a para solution at a periodic machine, by the reset inverse;
* the true perturbed evolutions at high regularity inherit a rejection
  estimate on the past (if standard part vanishes). Provider of `PastAPI`.
* Green spectral decomposition with bounds on the projection and stable
  part even from a low norm on regular data, using the decomposition of
  `monoMap` as high-passed proxy plus smoothing.
* approximate ancient histories at low regularity. Propagate a rough
  component by free high-pass; reference evolution for a smooth state
  deals with the compensation for low frequencies and delayed feedback.

For Ha2-4.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Ha

open Set Filter Branching.Micro SmoothBranching.Micro Branching.Ground SmoothBranching.Ground Branching.Ultra SmoothBranching.Ultra Machine
open SmoothBranching.Green (weight w_nn w_pos)

open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {I : Type} [Fintype I]
  {l : Machine I} {c : Shop} {P s α β : ℝ}

section

/-! ## Chained maps -/

abbrev fitted (c : Shop) (x : X I) := (c.state 20 0).mem x

abbrev Maps (I : Type) := ℤ → Module.End ℝ (X I)

/-- All slots for a chain are usable. -/
def Path (Z : Set ℤ) (i : ℤ) (n : ℕ) : Prop := ∀ k : ℕ, k < n → i + k ∈ Z

/-- Preservation of fitted states and phase estimates for all chains. -/
structure Decay (c : Shop) (s r K : ℝ) (Z : Set ℤ) (H : Maps I) : Prop where
  preserve {i : ℤ} {x} : i ∈ Z → fitted c x → fitted c (H i x)
  estimate {x : ℕ → X I} {i : ℤ} {n : ℕ} {A : ℝ} :
    Path Z i n → fitted c (x 0) → Phase.gauge s (x 0) A →
    (∀ k : ℕ, k < n → x (k + 1) = H (i + k) (x k)) →
    Phase.gauge s (x n) (K * weight r n * A)

def Cools (c : Shop) (s r : ℝ) (Z : Hy (Set ℤ)) (H : Hy (Maps I)) : Prop :=
  ∃ b < r, ∃ K > (0:ℝ), Ev (Decay c s b K Z H)

/-- Finite chain. -/
def track (H : Maps I) (i : ℤ) (x : X I) : ℕ → X I :=
  Nat.rec x (fun n y => H (i + n) y)

variable {r b K : ℝ}

section
variable {Z : Set ℤ} {H : Maps I} {x : X I} {i : ℤ} {n : ℕ}

omit [Fintype I] in
theorem Path.short {k : ℕ} (h : Path Z i n) (hk : k ≤ n) : Path Z i k :=
  fun _ h' => h _ (h'.trans_le hk)

namespace Decay

variable (h : Decay c s r K Z H)
include h

theorem mem (hi : Path Z i n) (hx : fitted c x) : fitted c (track H i x n) := by
  induction n with
  | zero => exact hx
  | succ n ih => exact h.preserve (hi _ (by omega)) (ih (hi.short (by omega)))

theorem price (hi : Path Z i n) (hx : fitted c x) {A : ℝ} (ha : Phase.gauge s x A) :
    Phase.gauge s (track H i x n) (K * weight r n * A) :=
  h.estimate hi hx ha (fun _ _ => rfl)

theorem one (hi : i ∈ Z) (hx : fitted c x) {A : ℝ} (ha : Phase.gauge s x A) :
    Phase.gauge s (H i x) (K * weight r 1 * A) := by
  have hp : Path Z i 1 := by
    rintro (_|k) hk
    · simpa using hi
    · omega
  have he : track H i x 1 = H i x := by change H (i + 0) x = _; rw [add_zero]
  simpa only [he, Nat.cast_one] using h.price hp hx ha

theorem weaken (hK : 0 ≤ K) (hr : r ≤ b) : Decay c s b K Z H where
  preserve := h.preserve
  estimate hi hx ha he := Phase.gauge_valid.mono (h.estimate hi hx ha he)
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Green.w_future hr (by omega)) hK)
      (Phase.gauge_valid.nonneg ha))

end Decay

end

variable {Z : Hy (Set ℤ)} {H : Hy (Maps I)}

theorem tails_price {j : ℤ} {x : Hy (X I)} (hb : b < r) (M K : ℝ)
    (h : ∀ n : ℕ, ∃ y : Hy (X I), Close s x y ∧
      Ev (Phase.gauge s y (K * weight b n * (M * weight r (j - n))))) :
    x ≺₀g[Phase.gauge s] 1 := by
  have ht : Tendsto (fun n : ℕ => weight (b - r) n) atTop (𝓝 0) := by
    simp only [weight, Int.cast_natCast]
    exact Real.tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg
      (sub_neg.mpr hb))
  refine vx.little_one.mpr (fun ε hp => ?_)
  obtain ⟨n, hn⟩ := ((ht.const_mul (K * M * weight r j)).eventually
    (gt_mem_nhds (show K * M * weight r j * 0 < ε / 2 by rw [mul_zero]; positivity))).exists
  obtain ⟨y, he, hy⟩ := h n
  filter_upwards [hy, vx.little_one.mp he (ε / 2) (by positivity)] with _ hy he
  rw [← sub_add_cancel x y]
  apply Phase.gauge_valid.mono (Phase.gauge_valid.add he hy)
  have hw : weight (b - r) n = weight b n * weight r (-(n : ℤ)) := by
    rw [sub_eq_add_neg, ← Green.w_mul]
    simp only [weight, Int.cast_neg, mul_neg, neg_mul]
  change K * M * weight r j * weight (b - r) n < ε / 2 at hn
  rw [hw] at hn
  rw [sub_eq_add_neg, Green.w_add]
  linarith only [hn]

/-- The finite-length path lies in `Z`. -/
theorem path_before {j : ℤ} (hz : ∀ i < j, Ev (i ∈ Z)) (i : ℤ) (n : ℕ) (h : i + n ≤ j) :
    Ev (Path Z i n) := ev_lt fun k hk => hz _ (by omega)

theorem Cools.tails {M : ℝ} {x : Hy (ℤ → X I)} {j : ℤ}
    (h : Cools c s r Z H)
    (hx : ∀ i ≤ j, Ev (fitted c (x i) ∧ Phase.gauge s (x i) (M * weight r i)))
    (hd : ∀ i < j, Ev (i ∈ Z) ∧ Close s (x (i + 1)) (H i (x i))) :
    x j ≺₀g[Phase.gauge s] 1 := by
  obtain ⟨b, hb, K, -, hh⟩ := h
  have hc (i : ℤ) (n : ℕ) (hi : i + n ≤ j) : Close s (x (i + n)) (track H i (x i) n) := by
    induction n with
    | zero =>
      rw [Nat.cast_zero, add_zero]
      exact Close.refl _
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc]
      obtain ⟨hz, he⟩ := hd (i + n) (by omega)
      refine he.trans ?_
      obtain ⟨A, ha, hb⟩ := ih (by omega)
      refine ⟨K * weight b 1 * A, ?_, ?_⟩
      · filter_upwards [hh, ha, hz, hx (i + n) (by omega), hx i (by omega),
          path_before (fun i hi => (hd i hi).1) i n (by omega)] with _ hh ha hz hxn hxi hp
        change Phase.gauge s (_ - H _ (track H i (x i) n)) _
        rw [← map_sub]
        exact hh.one hz (Shop.state_valid.sub_mem hxn.1 (hh.mem hp hxi.1)) ha
      · simpa only [one_mul] using GRel.mul_right (.const (K * weight b 1)) hb
  refine tails_price (j := j) hb M K (fun n => ?_)
  specialize hc (j - n) n (by omega)
  rw [sub_add_cancel] at hc
  refine ⟨_, hc, ?_⟩
  filter_upwards [hh, hx (j - n) (by omega),
    path_before (fun i hi => (hd i hi).1) (j - n) n (by omega)] with _ hh hx hp
  exact hh.price hp hx.1 hx.2

/-! ## Mask at a seam -/

structure HaloAt (c : Shop) (c' : Hy Shop) (t : Hy ℝ) : Prop where
  fixed : Ev (c'.erase = c.erase)
  inner : ∀ x ∈ c.inner 0, ∀ y : Hy (V 3), Near (𝓝 x) y → Ev (y ∈ c'.inner t)

structure Collar (c : Shop) (χ : V 3 → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  per : TPer χ
  one : ∀ᶠ y in 𝓝ˢ (closure c.out \ c.inner 0), χ y = 1

variable {χ : V 3 → ℝ}

theorem erase_ok {c' : Shop} {t : ℝ} {x : X I}
    (he : c'.erase = c.erase) (hx : (c'.state 20 t).mem x) : ok c x := by
  unfold ok
  rw [← he]
  exact Shop.state_mem_erase (t := t) hx

namespace Collar
open SmoothBranching.Ultra.Extensions

variable [TransferAPI] (g : Collar c χ)
include g

theorem fixed_at {c' : Hy Shop} {t : Hy ℝ}
    (hc : c.erase.Good) (h : HaloAt c c' t)
    {x : Hy (X I)} (hx : Ev ((c'.state 20 t).mem x)) :
    Ev (c.mask χ x = x) := by
  suffices Ev (∀ y ∈ c.out, χ y ≠ 1 → x.1 y = 0 ∧ x.2 y = 0) by
    filter_upwards [this, h.fixed, hx] with _ hh he hx
    exact TransferAPI.mask_fixed (c := c.erase) g.smooth g.per hc (erase_ok he hx) hh
  refine ev_forall.mpr (fun y => ev_imp.mpr fun hy => ev_imp.mpr fun hz => ?_)
  obtain ⟨k, hk⟩ := ev_exists.mp (.of_forall (exists_grid_Icc 0 y))
  obtain ⟨a, -, ha⟩ := isCompact_Icc.exists_near hk
  have hi : a ∈ c.inner 0 := by
    have ho := ha.closed (s := closure c.out) isClosed_closure (hy.mono fun hy =>
      subset_closure ((hc.out.torOpen.shift _ _).mpr hy))
    by_contra hn
    have hm : a ∈ closure c.out \ c.inner 0 := ⟨ho, hn⟩
    obtain ⟨_, hz, he⟩ := (hz.and ((ha.mono (nhds_le_nhdsSet hm)).ev g.one)).exists
    exact hz ((g.per _ _).symm.trans he)
  filter_upwards [hx, h.inner a hi _ ha] with _ hx hi
  obtain ⟨_, ⟨hf, hf'⟩, hp : TorBall .., hp' : TorBall ..⟩ := hx
  exact ⟨(hp.per _ _).symm.trans (hf.2 _ hi), (hp'.per _ _).symm.trans (hf'.2 _ hi)⟩

theorem fixed (hc : c.Good) {x : X I} (hx : fitted c x) : c.mask χ x = x := by
  refine TransferAPI.mask_fixed g.smooth g.per hc hx (fun y hy hn => ?_)
  have hi : y ∈ c.inner 0 := by
    by_contra hlo
    exact hn (subset_of_mem_nhdsSet g.one ⟨subset_closure hy, hlo⟩)
  obtain ⟨_, ⟨ha, hb⟩, -⟩ := hx
  exact ⟨ha.2 _ hi, hb.2 _ hi⟩

theorem mask_mem (hc : c.erase.Good) {x : X I} (hx : ok c x) :
    ok c (c.mask χ x) := by
  obtain ⟨_, -, hm⟩ := TransferAPI.mask I c.erase.st (show (1:ℝ) ≤ 20 by norm_num) g.smooth g.per
  exact ⟨_, hm hc rfl hx hx.choose_spec.2⟩

theorem close_mask (hs : 1 ≤ s) (hc : c.erase.Good)
    {x y : Hy (X I)} (hx : Ev (ok c x)) (hy : Ev (ok c y)) (h : Close s x y) :
    Close s (c.mask χ x) (c.mask χ y) := by
  obtain ⟨K, -, hm⟩ := TransferAPI.mask I c.erase.st hs g.smooth g.per
  obtain ⟨A, h, ha⟩ := h
  refine ⟨K * A, ?_, by simpa only [one_mul] using GRel.mul_right (.const K) ha⟩
  filter_upwards [hx, hy, h] with _ hx hy h
  rw [← map_sub]
  exact (hm hc rfl (Shop.state_valid.sub_mem hx hy) h).2

end Collar

/-! ## Transfer decay to chamber flows -/

section

abbrev Series (I : Type) := ℤ → Machine I

abbrev drums (D : Drum) (c : Shop) (F : Series I) : Maps I :=
  fun i => D.step (F i) c

abbrev masked (D : Drum) (c : Shop) (χ : V 3 → ℝ) (F : Series I) : Maps I :=
  fun i => D.masked (F i) c χ

abbrev tor (D : Drum) (χ : V 3 → ℝ) (s : ℝ) (F : Series I) (i : ℤ) (m : ℕ) :=
  He.chain (fun j => D.torStep (F (i + j)) s χ) 0 m

def Budgeted (D : Drum) (χ : V 3 → ℝ) (s β : ℝ)
    (F : Series I) (Z : Set ℤ) (C : ℝ) : Prop :=
  ∀ i m, Path Z i m →
    Bd (waveWt s) (waveWt s) (tor D χ s F i m) (C * Real.exp (β * (m * D.period)))

def Free (F : Series I) (c : Shop) (P s : ℝ) (Z : Set ℤ) : Prop :=
  ∀ i ∈ Z, (F i).NoDelay ∧ (F i).Can c s (slab P)

variable {F : Hy (Series I)} {D : Drum}

theorem pick_tor (D : ℕ → Drum)
    (h : ∀ n : Hy ℕ, 1 ≺[.base] dyad n →
      ∀ i : Hy ℤ, ∀ m : Hy ℕ, Ev (Path Z i m) →
        OBd .base (waveWt s) (waveWt s) (tor (D n) χ s F i m)
          (Real.exp (β * (m * (D n).period)))) :
    ∀ᶠ n in atTop, ∃ C > (0:ℝ), Ev (Budgeted (D n) χ s β F Z C) := by
  obtain ⟨n₀, hn₀, hb⟩ := He.pick_dyad .base
    (fun n C => Budgeted (D n) χ s β F Z C) (by
      intro n hn
      obtain ⟨C, hc, -, he⟩ := (opGauge_evValid (waveWt s) (waveWt s)).uniform
        (fun z : ℤ × ℕ => Path Z z.1 z.2)
        (fun z => tor (D n) χ s F z.1 z.2)
        (fun z => Real.exp (β * (z.2 * (D n).period)))
        (fun z => h n hn z.1 z.2)
      refine ⟨C, hc, he.mono fun he i m hp => ?_⟩
      simpa only [Real.abs_exp] using! he (i,m) hp)
  obtain ⟨N, he⟩ := He.fixed_of_dyad_le hn₀
  refine (eventually_ge_atTop N).mono fun n hn => ⟨dyad N, dyad_pos _, ?_⟩
  filter_upwards [hb, he] with _ hb he i m hp
  rw [he] at hb
  obtain ⟨_, hc, hb⟩ := hb n hn
  exact (hb i m hp).mono
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hc) (Real.exp_pos _).le)

theorem weight_nat (b P : ℝ) (n : ℕ) : weight (b * P) n = Real.exp (b * (n * P)) := by
  rw [weight, Int.cast_natCast, mul_left_comm]

theorem state_period (hp : c.Periodic P) :
    c.state (E := I → ℝ) s P = c.state s 0 := by simpa using hp.state (E := I → ℝ) s 0

variable [RunAPI] [StateAPI]

theorem step_mem (hp : c.Periodic D.period) (hd : D.Good c)
    (h : l.Ready c r (slab D.period)) {x : X I} (hx : fitted c x) :
    fitted c (D.step l c x) := by
  rw [fitted, ← state_period hp]
  exact h.cycle_mem hd.period aligned_zero (hd.high_mem h.shop hx)

variable [TransferAPI]

theorem transfer (hs : 1 ≤ s) (hc : c.erase.Good) (hd : D.Good c.erase) (hg : Collar c χ)
    (hf : Ev (Free F c.erase D.period s Z))
    (hβ : β < α) (hb : ∃ C > (0:ℝ), Ev (Budgeted D χ s β F Z C)) :
    Cools c.erase s (α * D.period) Z (masked D c χ F) := by
  obtain ⟨C, hC, hb⟩ := hb
  obtain ⟨K, hK, hk⟩ := TransferAPI.chain I c.st hs le_rfl
  refine ⟨_, mul_lt_mul_of_pos_right hβ hd.period, _, mul_pos hK hC, ?_⟩
  filter_upwards [hf, hb] with _ hf hb
  constructor
  · intro i x hi hx
    have hm := step_mem Shop.periodic_erase hd (hf _ hi).2.ready hx
    exact hg.mask_mem hc hm
  · intro x i n A hp hx ha he
    rw [weight_nat, mul_assoc K]
    exact hk (c := c) (l := fun j => F (i + j)) hc rfl hd
      (fun k hk => hf _ (hp k hk)) hg.smooth hg.per (hb _ _ hp) hx ha he

theorem drop_mask (hp : c.Periodic D.period) (hd : D.Good c) (hg : Collar c χ)
    (hf : Ev (Free F c D.period s Z))
    (h : Cools c.erase s r Z (masked D c χ F)) :
    Cools c s r Z (drums D c F) := by
  obtain ⟨b, hb, K, hK, he⟩ := h
  refine ⟨b, hb, K, hK, ?_⟩
  filter_upwards [hf, he] with _ hf he
  refine ⟨fun hi => step_mem hp hd (hf _ hi).2.ready, ?_⟩
  intro x i n A hi hx ha h
  have hm (k : ℕ) (hk : k ≤ n) : fitted c (x k) := by
    induction k with
    | zero => exact hx
    | succ k ih =>
      rw [h k hk]
      exact step_mem hp hd (hf _ (hi k hk)).2.ready (ih (by omega))
  refine he.estimate hi (Shop.state_mem_erase hx) ha (fun k hk => ?_)
  rw [← hg.fixed (hf _ (hi k hk)).2.shop (hm _ hk), h k hk]
  rfl
end

/-! ## Activating the cold-chain result -/

/-- Large averaging length; then sufficiently high pass. -/
def large (P : ℝ) (st : Stencil 3) : Filter Drum :=
  (atTop : Filter ℕ).bind fun len => atTop.map (fun n => ⟨P, st, n, len⟩)

variable {st : Stencil 3} {F : Hy (Series I)}

instance : (large P st).NeBot := by
  constructor
  intro h
  have hh : ∀ᶠ _ in large P st, False := by rw [h]; simp
  simp only [large, eventually_bind, eventually_map] at hh
  exact hh.exists.choose_spec.exists.choose_spec

theorem parameters (P : ℝ) (st : Stencil 3) :
    ∀ᶠ D in large P st, D.period = P ∧ D.stencil = st := by
  simp [large, eventually_bind]

def Connects (P : ℝ) (Z : Set ℤ) (F : Series I) : Prop :=
  ∀ i ∈ Z, i + 1 ∈ Z → He.Match P (F i).w (F (i + 1)).w

omit [Fintype I] in
theorem match_self (hp : l.Periodic P) : He.Match P l.w l.w := by
  unfold He.Match w
  rw [show l.lc P = l.lc 0 by simpa using hp.lc 0]

omit [Fintype I] in
theorem Connects.chain {Z : Set ℤ} {F : Series I} (h : Connects P Z F)
    {i : ℤ} {m : ℕ} (hi : Path Z i m) :
    He.Matches P m (fun j => (F (i + j)).w) := by
  intro j hj
  have he : i + ((j + 1 : ℕ):ℤ) = i + j + 1 := by omega
  dsimp only
  rw [he]
  exact h _ (hi j (by omega)) (he ▸ hi (j + 1) hj)

section
variable [DecidableEq I] [He.RenewalAPI] [RunAPI] [StateAPI] [TransferAPI]

/-- Select a cutoff. The torus input is used in two different regularity regimes. -/
theorem activate (hs : 1 ≤ s) (hp : 1 ≤ P) (hw : He.Regular P l.w)
    (hc : l.Cold c P s α) (hg : c.erase.Good) (hst : st.Inward c.out)
    (hf : Ev (Free F c.erase P s Z))
    (ht : ∀ β ε, l.Cold c P s (β - ε) →
      ∃ V, IsOpen V ∧ c.active ⊆ V ∧
      ∀ χ, He.Fence V χ →
        ∀ len, He.Design st len (Real.exp (ε * P)) →
        ∀ n : Hy ℕ, 1 ≺[.base] dyad n →
        ∀ i : Hy ℤ, ∀ m : Hy ℕ, Ev (Path Z i m) →
          OBd .base (waveWt s) (waveWt s) (tor ⟨P, st, n, len⟩ χ s F i m)
            (Real.exp (β * (m * P)))) :
    ∀ᶠ D in large P st, ∃ χ, Collar c χ ∧
      Cools c.erase s (α * P) Z (masked D c χ F) := by
  obtain ⟨γ, hγ, hc'⟩ := He.RenewalAPI.strict hp hw hc
  obtain ⟨β, hβ, hβα⟩ := exists_between hγ
  obtain ⟨V, ho, hv, ht⟩ := ht β (β - γ) (by rwa [sub_sub_cancel])
  obtain ⟨χ, hχ, he⟩ := He.exists_fence_inflate hc.compact.isClosed ho hv
  have g : Collar c χ := ⟨hχ.smooth, hχ.per, he⟩
  have hp' : 0 < P := zero_lt_one.trans_le hp
  have hm : 1 < Real.exp ((β - γ) * P) := Real.one_lt_exp_iff.mpr (mul_pos (sub_pos.mpr hβ) hp')
  simp only [large, eventually_bind, eventually_map]
  filter_upwards [He.RenewalAPI.design st hm] with len hl
  have hsel := pick_tor (β := β) (fun n => ⟨P, st, n, len⟩) (ht χ hχ len hl)
  filter_upwards [hsel] with n hn
  exact ⟨χ, g, transfer hs hg ⟨hp', hst, Shop.inward_empty _⟩ g hf hβα hn⟩

theorem activate_para (hs : 1 ≤ s) (hp : 1 ≤ P) (hw : He.Regular P l.w)
    (hc : l.Cold c P s α) (hg : c.erase.Good) (hst : st.Inward c.out)
    (hf : Ev (Free F c.erase P s Z)) (hm : Ev (Connects P Z F))
    {a : WaveChoice 3}
    (ha : Ev (∀ i, (F i).onTorus = He.wave a 0 0 (F i).w))
    (hb : ∀ i : Hy ℤ, Ev (i ∈ Z) →
      He.Prepared .base P l.w (F i).w 0 0 a) :
    ∀ᶠ D in large P st, ∃ χ, Collar c χ ∧
      Cools c.erase s (α * P) Z (masked D c χ F) := by
  apply activate hs hp hw hc hg hst hf
  intro β ε hc
  obtain ⟨V, ho, hv, ht⟩ := He.RenewalAPI.cold_chain hp hw hc
  refine ⟨V, ho, hv, fun χ hχ len hl n hn i m hi => ?_⟩
  have hmatch := (hm.and hi).mono fun h => h.1.chain h.2
  have bound := ht (.inl rfl) (.no_damp _)
    (fun j hj => hb (i + j) ((hi.and hj).mono fun h => h.1 _ h.2))
    hmatch hχ (.hp hl hn)
  refine GBound.congr bound ?_
  filter_upwards [ha] with _ ha
  simp only [tor, Drum.torStep, ha]

/-- High-regularity regime. On valid slots we have the regular perturbation
data of a single slab. Use the proxy on each such slab; insert the mask
because there are no support assumptions at this stage. -/
theorem strong_rope
    (h : Post l c P r) (hs : 1 ≤ s) (hc : l.Cold c P s α)
    (hu : ∀ i : Hy ℤ, Ev (i ∈ Z) → Strong l c P r s (F i))
    (hm : Ev (Connects P Z F)) :
    ∃ D : Drum, D.period = P ∧ D.Good c.erase ∧
      ∃ χ, Collar c χ ∧ Cools c.erase s (α * P) Z
        (masked D c χ (fun i => proxy c.st (F i))) := by
  have hg := h.ready.erase.shop
  have st := h.ready.shop.out
  have ha : c.erase.Accepts c.st := ⟨st, fun _ => Shop.inward_empty _⟩
  have hf : Ev (Free (fun i => proxy c.st (F i)) c.erase P s Z) :=
    ev_forall.mpr fun i => ev_imp.mpr fun hi =>
      (hu i hi).wallet.ready.mono fun hr =>
        ⟨proxy_para.2, (proxy_ready ha hr).can (.inr proxy_para)⟩
  have hb := activate_para hs h.period h.regular hc hg st hf hm
    (a := flag c.st) (.of_forall fun _ => rfl)
    (fun i hi => ⟨(hu i hi).medium, .para_const _ _ rfl, .inl rfl⟩)
  obtain ⟨D, ⟨hp, he⟩, hb⟩ := ((parameters P c.st).and hb).exists
  exact ⟨D, hp, ⟨by rw [hp]; exact h.stationary.pos, by rw [he]; exact st,
    Shop.inward_empty _⟩, hb⟩

/-- Low-regularity regime. True free evolution is used rather than a proxy.
Slots fitted, no need to mask in the final bound. -/
theorem light_rope [He.NearAPI]
    (h : Post l c P threshold) (ht : c.Tight) (hc : l.Cold c P 1 α)
    (hl : ∀ i : Hy ℤ, Ev (i ∈ Z) → Light l c P (F i)) :
    ∃ D : Drum, D.period = P ∧ D.Good c ∧ Cools c 1 (α * P) Z
      (drums D c (fun i => (F i).free)) := by
  obtain ⟨st, ho, hi⟩ := ht
  have hf : Ev (Free (fun i => (F i).free) c P 1 Z) :=
    ev_forall.mpr fun i => ev_imp.mpr fun hi =>
      (hl i hi).ready.mono fun hr =>
        ⟨free_noDelay, hr.free.can20.of_le (by norm_num)⟩
  have hb := activate le_rfl h.period h.regular hc h.ready.erase.shop ho
    (F := fun i => (F i).free)
    (hf.mono fun hf i hi => ⟨(hf i hi).1, (hf i hi).2.erase⟩)
    (by
      intro β ε hc
      obtain ⟨V, ho, hv, ht⟩ := He.NearAPI.cold_chain h.period h.regular
        (match_self h.periodic) hc
      exact ⟨V, ho, hv, fun χ hχ len hlen n hn i m hi =>
        ht (fun j hj => (hl (i + j) ((hi.and hj).mono fun h => h.1 _ h.2)).near)
          hχ (.hp hlen hn)⟩)
  obtain ⟨D, ⟨hp, he⟩, χ, g, hb'⟩ := ((parameters P st).and hb).exists
  subst P st
  have hd : D.Good c := ⟨h.stationary.pos, ho, hi⟩
  exact ⟨D, rfl, hd, drop_mask h.periodic_shop hd g hf hb'⟩

end

/-! ## Stationary paradifferential case -/

theorem pure_para (hp : l.Para) (h : l.Ready c threshold univ) :
    (∃ st, c.Accepts st) ∧
    He.Allowed .base P l.w l.choice := by
  obtain ⟨_, h⟩ := h
  cases he : l.choice with
  | actual => exact (hp.1 he).elim
  | para g p =>
    exact ⟨⟨_,(h.stencil _ _ he).1⟩, .para_const g p (show (WaveChoice.para g p).Good from
      he ▸ h.choice)⟩

variable [DecidableEq I] [He.RenewalAPI] [RunAPI] [StateAPI] [TransferAPI]

theorem pure_rope
    (h : l.Stationary c P) (hp : 1 ≤ P) (hw : He.Regular P l.w)
    (hn : l.Para) (hk : l.k = 0)
    (hs : 1 ≤ s) (hc : l.Cold c P s α) (hst : c.Accepts st) :
    ∀ᶠ D in large P st, D.period = P ∧ D.Open l c ∧
      ∃ b < α, ∃ K, D.Decay l c s s b K := by
  have hf : Free (fun _ => l) c P s univ :=
    fun _ _ => ⟨hn.2, (h.basic.mono (subset_univ _)).can (.inr hn)⟩
  have hb := activate_para hs hp hw hc h.basic.erase.shop hst.out
    (F := fun _ => l) (Z := univ)
    (.of_forall fun i hi => ⟨hn.2, (hf i hi).2.erase⟩)
    (.of_forall fun _ _ _ => match_self h.periodic) (a := l.choice)
    (.of_forall fun _ => by rw [onTorus, hk, He.wave_off, He.wave_off])
    (fun _ _ => ⟨He.RenewalAPI.stationary hw _, (pure_para hn h.basic).2, .inl rfl⟩)
  filter_upwards [parameters P st, hb] with D he hb'
  obtain ⟨hP, hd⟩ := he
  subst P st
  have ho : D.Open l c :=
    ⟨hn, h.basic, ⟨h.pos, hst.out, hst.inner _⟩, h.periodic, h.periodic_shop⟩
  obtain ⟨χ, g, cools⟩ := hb'
  obtain ⟨b, hlt, K, -, he⟩ := drop_mask ho.period_shop ho.good g (.of_forall hf) cools
  refine ⟨rfl, ho, _, (div_lt_iff₀ h.pos).mpr hlt, K, ?_⟩
  intro n x A hx ha
  rw [← weight_nat, div_mul_cancel₀ _ h.pos.ne']
  have hm := he.exists.choose_spec
  have path : Path univ 0 n := fun _ _ => trivial
  refine hm.estimate (x := fun n => (D.step l c ^ n) x) path ?_ ?_ ?_
  · rwa [pow_zero]
  · rwa [pow_zero]
  · intro k _
    rw [pow_succ']
    rfl

theorem upgrade_para [ResponseAPI]
    (h : l.Stationary c P) (hp : 1 ≤ P)
    (hn : l.Para) (hk : l.k = 0) (hw : He.Regular P l.w)
    {t : ℝ} (hs : 20 ≤ s) (hst : s ≤ t)
    (h₁ : l.Cold c P s 0) (h₂ : l.Cold c P t 0)
    {u f} (hu : l.Sol c s univ f u) (hf : (c.force t univ).mem f) :
    l.Sol c t univ f u := by
  obtain ⟨st, ha⟩ := (pure_para (P := P) hn h.basic).1
  obtain ⟨D, ⟨-, ho, hd⟩, -, -, hd'⟩ :=
    ((pure_rope h hp hw hn hk ((by norm_num : (1:ℝ) ≤ 20).trans hs) h₁ ha).and
      (pure_rope h hp hw hn hk (by linarith) h₂ ha)).exists
  exact ho.restore hs (hs.trans hst) le_rfl ⟨s, hd⟩ hd' hu (Shop.force_mem_erase hf)

end

/-! ## Ancient histories -/

variable {r : ℝ}

theorem to_state {x : X I} {A : ℝ} (hx : fitted c x) (ha : Phase.gauge s x A) :
    c.state s 0 x A := ⟨hx.choose_spec.1, ha⟩

theorem tiny_state {x : Hy (X I)} (hx : Ev (fitted c x)) (ha : x ≺₀g[Phase.gauge s] 1) :
    x ≺₀g[c.state s 0] 1 := by
  apply ha.map
  filter_upwards [hx] with _ hx _ ha using to_state hx ha

theorem Close.eq [StateAPI] {x y : X I} (h : Close s x y) : x = y := by
  apply sub_eq_zero.mp
  exact StateAPI.phase_separated (Phase.gauge_valid.closed
    (fun ε he => (vx.little_one.mp h ε he).exists.choose_spec))

omit [Fintype I] in
theorem halo_zero (hc : c.Good) : HaloAt c c 0 where
  fixed := .of_forall rfl
  inner _ hx _ hy :=
    hy.open (hc.inner 0).choose_spec.torOpen.isOpen hx

section

variable [DecidableEq I]

structure Book (l : Machine I) (c : Shop) (P r s α : ℝ) : Prop where
  ref : l.Post c P r
  high : 22 ≤ s
  level : s ≤ r + 1
  cold : l.Cold c P s α

structure Stations (l : Machine I) (c : Shop) (P r s α : ℝ)
    (Z : Hy (Set ℤ)) (F : Hy (Series I)) : Prop extends Book l c P r s α where
  strong : ∀ i : Hy ℤ, Ev (i ∈ Z) → Strong l c P r s (F i)
  matchesSlots : Ev (Connects P Z F)

namespace Book

variable (h : Book l c P r s α)
include h

theorem one : 1 ≤ s := le_trans (by norm_num) h.high
theorem twenty : 20 ≤ s := le_trans (by norm_num) h.high
theorem pos : 0 < P := h.ref.stationary.pos
theorem shop : c.Good := h.ref.ready.shop

theorem fitted {x : X I} {A : ℝ} (hx : c.state s 0 x A) :
    Rescue.fitted c x := ⟨_, Shop.state_of_le hx h.twenty⟩

theorem self [He.RenewalAPI] : Stations l c P r s α univ (fun _ => l) where
  toBook := h
  strong _ _ := Rescue.strong h.ref (h.ref.upper_self ..)
  matchesSlots := .of_forall (fun _ _ _ => match_self h.ref.periodic)

theorem bound [RunAPI] :
    ((c.state s 0).op (c.state s 0)).mem ⇑(l.monoMap c P) := by
  obtain ⟨K, he⟩ := ((h.ref.ready.mono (subset_univ _)).can (.inl h.level)).estimate
    h.pos aligned_zero h.one
  refine ⟨K, he.nonneg, fun x A hx => ?_⟩
  have hm := h.fitted hx
  exact to_state (h.ref.stationary.map_mem hm) (h.ref.stationary.map_bound he hm hx.2)

end Book

/-- A history with controlled growth. The indices used for the estimates
are standard, though we impose a uniform-in-parameters condition on the
one-step maps (through `Stations`). -/
structure Route (c : Shop) (P s α : ℝ) (Z : Hy (Set ℤ)) (F : Hy (Series I))
    (c' : Hy Shop) (t : Hy (ℤ → ℝ)) (U : Set ℤ) (M : ℝ) (x : Hy (ℤ → X I)) : Prop where
  halo : ∀ i ∈ U, HaloAt c c' (t i)
  mem : ∀ i ∈ U, Ev (c'.state s (t i) (x i) (M * weight (α * P) i))
  defect : ∀ i ∈ U, i + 1 ∈ U →
    Ev (i ∈ Z) ∧ Close s (x (i + 1)) ((F i).monoMap c P (x i))

variable {Z : Hy (Set ℤ)} {F : Hy (Series I)}
  {c' : Hy Shop} {t : Hy (ℤ → ℝ)} {U : Set ℤ} {M : ℝ} {x : Hy (ℤ → X I)}

namespace Stations

variable (h : Stations l c P r s α Z F) (v : Route c P s α Z F c' t U M x)
include h v

theorem mem {i : ℤ} (hi : i ∈ U) : Ev ((c'.state 20 (t i)).mem (x i)) :=
  (v.mem i hi).mono fun hx => ⟨_, Shop.state_of_le hx h.twenty⟩

theorem okay {i : ℤ} (hi : i ∈ U) : Ev (ok c (x i)) := by
  filter_upwards [(v.halo i hi).fixed, h.mem v hi] with _ he hx using erase_ok he hx

variable [RunAPI] [DelayAPI] [StateAPI] [BoxAPI] [RegAPI]

/-- Take standard parts. Convergence in the lower norms; at top norm
we keep the bounds. -/
theorem shadow [TorBoxAPI] :
    ∃ y : ℤ → X I,
      (∀ i ∈ U, c.state s 0 (y i) (M * weight (α * P) i)) ∧
      (∀ i ∈ U, i + 1 ∈ U → y (i + 1) = l.monoMap c P (y i)) ∧
      (∀ i ∈ U, Close (s - 1) (x i) (y i)) := by
  have hy (i : ℤ) (hi : i ∈ U) : ∃ y : X I,
      c.state s 0 y (M * weight (α * P) i) ∧ Close (s - 1) (x i) y := by
    have hh := v.halo i hi
    obtain ⟨y, hy, he⟩ := StateAPI.state_limit h.shop h.twenty hh.fixed
      (fun x hx => hh.inner x hx _ (.const _)) (v.mem i hi)
    exact ⟨y, hy, he _ (sub_lt_self _ zero_lt_one)⟩
  choose! y hy he using hy
  refine ⟨y, hy, fun i hi hj => ?_, he⟩
  obtain ⟨hz, hd⟩ := v.defect i hi hj
  refine ((he _ hj).symm.trans ((hd.of_le (sub_le_self _ zero_le_one)).trans ?_)).eq
  exact ((h.strong i hz).bond h.ref h.high h.level).cycle h.high le_rfl h.level
    (h.okay v hi) (.of_forall (Shop.state_mem_erase (h.fitted (hy i hi))))
    ⟨_, .of_forall (hy i hi).2, .const _⟩ (he i hi)

/-- On a whole past, weakly tiny implies strongly tiny: compare with the
decaying chain. One-step errors are smoothing so small even in top norm. -/
theorem zero [WaveRegAPI] [TransferAPI] [He.RenewalAPI]
    (hu : Iic 0 ⊆ U) (hw : ∀ i ≤ 0, x i ≺₀g[Phase.gauge (s - 1)] 1) :
    ∀ i ≤ 0, x i ≺₀g[Phase.gauge s] 1 := by
  obtain ⟨D, hp, hd, χ, g, cools⟩ := strong_rope h.ref h.one h.cold h.strong h.matchesSlots
  have hc := h.shop.erase
  have st : c.erase.Accepts c.st := ⟨hc.out, fun _ => Shop.inward_empty _⟩
  subst P
  intro j hj
  refine cools.tails (M := M) ?_ (fun i hi => ?_)
  · intro i hi
    have hi := hu (hi.trans hj)
    exact ((h.okay v hi).and (v.mem i hi)).mono fun hx => ⟨hx.1, hx.2.2⟩
  have hi' : i ≤ 0 := hi.le.trans hj
  have hi := hu (show i + 1 ≤ 0 from le_trans hi hj)
  obtain ⟨hz, he⟩ := v.defect i (hu hi') hi
  have hx := h.okay v (hu hi')
  have w := (h.strong i hz).wallet
  have hm := g.fixed_at hc (v.halo _ hi) (h.mem v hi)
  refine ⟨hz, .trans (.of_ev (hm.mono fun h => h.symm)) ?_⟩
  refine g.close_mask h.one hc (h.okay v hi) ?_ (he.trans ?_)
  · filter_upwards [w.ready, hx] with _ hr hx
    exact step_mem Shop.periodic_erase hd (proxy_ready st hr) hx
  · exact w.gain st hd rfl (by linarith only [h.high]) h.twenty h.level
      (sub_le_self _ zero_le_one) (by linarith) hx (hw i hi')

end Stations

variable [RunAPI] [DelayAPI] [StateAPI] [BoxAPI] [TransferAPI]
  [RegAPI] [TorBoxAPI] [WaveRegAPI] [He.RenewalAPI]

theorem Book.clean (h : Book l c P r s α) :
    Green.Clean (c.state s 0) (c.state s 0) (l.monoMap c P) (α * P) := by
  refine ⟨Shop.state_valid, Shop.state_valid, Shop.state_sep,
    StateAPI.state_complete h.shop h.twenty, ⟨1, zero_le_one, fun _ _ h => by rwa [one_mul]⟩,
    h.bound, h.bound, fun x hx hd => ?_⟩
  obtain ⟨M, -, hx⟩ := (Green.past_valid Shop.state_valid _).evValid.bound_one.mp hx
  have v : Route c P s α univ (fun _ => l) c 0 (Iic 0) M x := {
    halo _ _ := halo_zero h.shop
    mem i hi := hx.mono fun hx => hx.2 i hi
    defect i _ hi := by
      obtain ⟨d, hd, ht⟩ := hd
      refine ⟨.of_forall trivial, d * weight (α * P) (i + 1), ?_, ?_⟩
      · exact hd.mono fun hd => by
          simpa only [Green.defect_succ] using (hd.2 _ hi).2
      · simpa only [mul_one] using GRel.mul_left ht (.const (weight (α * P) (i + 1)))
  }
  -- Subtract the shadow, obtaining a weakly tiny history.
  obtain ⟨y, hy, he, hw⟩ := h.self.shadow v
  have v' : Route c P s α univ (fun _ => l) c 0 (Iic 0) (M + M) (x - y) := {
    halo := v.halo
    mem i hi := (v.mem i hi).mono fun hx => by
      rw [add_mul]
      exact Shop.state_valid.sub hx (hy i hi)
    defect i hi hj := by
      refine ⟨.of_forall trivial, ?_⟩
      simp only [Close, Pi.sub_apply, map_sub, he i hi hj, sub_sub_sub_cancel_right]
      exact (v.defect i hi hj).2
  }
  exact ⟨y 0, ⟨_, hy _ self_mem_Iic⟩, tiny_state (h.self.mem v' self_mem_Iic)
    (h.self.zero v' (subset_refl _) hw _ le_rfl)⟩

end

theorem makePastAPI [RunAPI] [DelayAPI] [StateAPI] [BoxAPI] [TransferAPI]
    [RegAPI] [TorBoxAPI] [WaveRegAPI] [He.RenewalAPI] : PastAPI where
  clean h hs hr hc := Book.clean ⟨h, hs, hr, hc⟩
  plan h hu := (strong h hu).wallet.plan
  shadow {_} _ _ {l c P r s α M F Z U x} h hs hr hc hu hm hx hd := by
    have g : Stations l c P r s α Z F :=
      ⟨⟨h, hs, hr, hc⟩, fun i hi => strong h (hu i hi), hm⟩
    have v : Route c P s α Z F c 0 U M x := ⟨fun _ _ => halo_zero g.shop, hx, hd⟩
    obtain ⟨y, hy, he, hw⟩ := g.shadow v
    refine ⟨y, hy, he, fun i hi => tiny_state ?_ (hw i hi), ?_⟩
    · exact (g.mem v hi).mono fun hx => Shop.state_valid.sub_mem hx (g.fitted (hy i hi))
    · intro hu hz i hi
      refine tiny_state (g.mem v (hu hi)) (g.zero v hu (fun j hj => Close.zero.mp ?_) i hi)
      simpa only [hz j hj] using hw j (hu hj)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Ha.Rescue.makePastAPI

/-! ## Spectral conclusions at low level

Estimate the decomposition coming from an impulse. Abstract setup with
high gauge `p` (where we have the splitting at rate `r`) and low gauge `q`.
`A` is the full one-step map, `H` is the high-pass proxy step. All data
are regular (`p.mem`); only the size in the low norm enters.
-/

section
open SmoothBranching.Green (Stable Past)

variable {E : Type} [AddCommGroup E] [Module ℝ E]
  {p q : Gauge E} {A H : Module.End ℝ E} {M L K : ℝ}

variable
    (vp : p.Valid) (vq : q.Valid) (down : ∀ ⦃y d⦄, p y d → q y d)
    (split : Green.Split p p A r M)
    (high : ∀ ⦃x⦄, p.mem x → x ∈ Stable p H r)
    (hl : 0 ≤ L) (hk : 0 ≤ K)
    (low : ∀ ⦃x d⦄, p.mem x → q x d → ∀ n : ℕ, q ((H^n) x) (L * weight r n * d))
    (gain : ∀ ⦃x d⦄, p.mem x → q x d → p (A x - H x) (K * d))

include vp vq down split high hl hk low gain

theorem impulse_quantitative :
    let J := K * L * weight r (-1)
    ∀ ⦃x d⦄, p.mem x → q x d →
      p (Green.proj p A r x) (M * J * d) ∧
      ∀ n : ℕ, q ((A^n) (x - Green.proj p A r x)) ((L + M * J) * weight r n * d) := by
  intro J
  exact fun x d hx ha => by
    let y (n : ℕ) := (H^n) x
    obtain ⟨B, hb⟩ := (Green.mem_stable vp).mp (high hx)
    have hlo := low hx ha
    -- The high-pass response y started at x needs correction z. Its
    -- forcing for this correction is cheap even at high level.
    let f (i : ℤ) :=
      if i ≤ 0 then 0 else A (y (i - 1).toNat) - H (y (i - 1).toNat)
    have fs (n : ℕ) : f (n + 1) = A (y n) - H (y n) := by
      simp only [f, ite_eq_right (by omega : ¬(n:ℤ) + 1 ≤ 0), add_sub_cancel_right,
        Int.toNat_natCast]
    have hd : 0 ≤ J * d :=
      mul_nonneg (mul_nonneg (mul_nonneg hk hl) (w_nn ..)) (vq.nonneg ha)
    have hf : Green.full p r f (J * d) := by
      refine ⟨hd, fun i _ => ?_⟩
      rcases le_or_gt i 0 with hi | hi
      · rw [show f i = 0 from ite_eq_left hi]
        exact vp.mono vp.zero (mul_nonneg hd (w_nn ..))
      obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = n + 1 := ⟨_, show i = (i - 1).toNat + 1 by omega⟩
      rw [fs]
      have he : weight r n = weight r (-1) * weight r (n + 1) := by
        rw [← Green.w_add, show (-1:ℤ) + (n + 1) = n by omega]
      refine vp.mono (gain ⟨_, hb n⟩ (hlo n)) (le_of_eq ?_)
      rw [he]; unfold J; ring
    let z := Green.green p A r f
    obtain ⟨hz, he⟩ := split.green_eq hf
    have recn (n : ℕ) : (A^n) (x + z 0) = y n + z n := by
      induction n with
      | zero => simp [y]
      | succ n ih =>
        have h : z (n + 1) - A (z n) = A (y n) - H (y n) := by
          rw [← Green.defect_succ]
          exact (congrFun he _).trans (fs n)
        have hy : y (n + 1) = H (y n) := by unfold y; rw [pow_succ']; rfl
        rw [pow_succ', Module.End.mul_apply, ih, map_add, Nat.cast_succ,
          sub_eq_iff_eq_add.mp h, hy]
        abel
    have pos : x + z 0 ∈ Stable p A r := by
      refine (Green.mem_stable vp).mpr ⟨B + M * (J * d), fun n => ?_⟩
      rw [recn, add_mul]
      exact vp.add (hb n) (Green.full_at hz _)
    have neg : z 0 ∈ Past p A r := by
      have reci (i : ℤ) (hi : i < 0) : z (i + 1) = A (z i) := by
        rw [← sub_eq_zero, ← Green.defect_succ]
        exact (congrFun he _).trans (ite_eq_left (by omega))
      obtain ⟨u, hu, hg⟩ := extend_past reci
      refine (Green.mem_past vp).mpr ⟨u, ⟨_, hz.1, fun i hi => ?_⟩, hg, hu _ le_rfl⟩
      rw [hu _ hi]
      exact Green.full_at hz _
    have eq := split.projects.kill pos
    rw [map_add, split.projects.fixes neg] at eq
    rw [eq_neg_of_add_eq_zero_left eq]
    refine ⟨vp.neg ?_, fun n => ?_⟩
    · simpa only [Green.w_zero, mul_one, mul_assoc] using Green.full_at hz 0
    · rw [sub_neg_eq_add, recn]
      exact vq.mono (vq.add (hlo n) (down (Green.full_at hz n))) (le_of_eq (by ring))

theorem impulse :
    (∃ C, ∀ ⦃x d⦄, p.mem x → q x d → p (Green.proj p A r x) (C * d)) ∧
    (∃ C, ∀ (n : ℕ) ⦃x d⦄, x ∈ Stable p A r → q x d → q ((A^n) x) (C * weight r n * d)) := by
  let J := K * L * weight r (-1)
  have both := impulse_quantitative vp vq down split high hl hk low gain
  refine ⟨⟨_, fun _ _ hx ha => (both hx ha).1⟩, L + M * J, fun n x d hx ha => ?_⟩
  obtain ⟨_, hb⟩ := (Green.mem_stable vp).mp hx
  have hm : p.mem x := by
    simpa using (show p.mem ((A^0) x) from ⟨_, hb 0⟩)
  simpa only [split.projects.kill hx, sub_zero] using (both hm ha).2 n

end

/-- Internalize a price. -/
theorem tariff {E : Type} [AddCommGroup E] [Module ℝ E]
    {p : Gauge E} (hp : p.Valid)
    {ι : Type} [Nonempty ι]
    (Q : Hy (ι → Prop)) (f : Hy (ι → E)) (d : Hy (ι → ℝ))
    (h : ∀ i : Hy ι, Ev (Q i) → Ev (0 ≤ d i) ∧ f i ≲g[p] d i) :
    ∃ C > (0:ℝ), Ev (∀ i, Q i → p (f i) (C * d i)) := by
  have hd : Ev (∀ i, Q i → 0 ≤ d i) :=
    ev_forall.mpr fun i => ev_imp.mpr fun hi => (h i hi).1
  obtain ⟨K, hk, -, hb⟩ := hp.evValid.uniform Q f d (fun i hi => (h i hi).2)
  obtain ⟨C, hC, he⟩ := Budget.bound_base.mp hk
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb, he, hd] with _ hb he hd i hi
  specialize hb i hi
  specialize hd i hi
  rw [abs_one, mul_one] at he
  rw [abs_of_nonneg hd] at hb
  exact hp.mono hb (mul_le_mul_of_nonneg_right ((le_abs_self _).trans he) hd)

theorem drum_estimate {D : Drum} {K : ℝ}
    (h : D.Decay l c s s α K)
    (hr : α * D.period ≤ r) {x : X I} {A : ℝ}
    (hx : fitted c x) (ha : Phase.gauge s x A) (n : ℕ) :
    Phase.gauge s ((D.step l c ^ n) x) (K * weight r n * A) := by
  apply Phase.gauge_valid.mono (h n hx ha)
  rw [← weight_nat]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Green.w_future hr (by omega)) h.nonneg)
    (Phase.gauge_valid.nonneg ha)

section
variable [RunAPI] [StateAPI]

theorem power_mem {D : Drum} (h : D.Open l c)
    {x : X I} (hx : fitted c x) (n : ℕ) :
    fitted c ((D.step l c ^ n) x) := by
  induction n with
  | zero => rwa [pow_zero]
  | succ n ih =>
    rw [pow_succ']
    exact step_mem h.period_shop h.good (h.ready.mono (subset_univ _)) ih

variable [DelayAPI] [RegAPI] [BoxAPI] [WaveRegAPI]

theorem gain_ref {st : Stencil 3} {D : Drum}
    (h : Post l c D.period threshold)
    (hst : c.Accepts st) (hd : D.Open (proxy st l) c) :
    ∃ K > 0, ∀ ⦃x : X I⦄ ⦃A⦄, fitted c x → Phase.gauge 1 x A →
      c.state 32 0 (l.monoMap c D.period x - D.step (proxy st l) c x) (K * A) := by
  obtain ⟨K, hk, he⟩ := tariff (Phase.gauge_valid (s := 32))
    (fun z : X I × ℝ => fitted c z.1 ∧ Phase.gauge 1 z.1 z.2)
    (fun z => l.monoMap c D.period z.1 - D.step (proxy st l) c z.1) Prod.snd
    (fun z hz =>
      ⟨hz.mono fun h => Phase.gauge_valid.nonneg h.2,
        (reserve h).gain hst.erase hd.good.erase rfl le_rfl (by norm_num)
          (by norm_num [threshold]) (by norm_num) (by norm_num)
          (hz.mono fun h => Shop.state_mem_erase h.1) ⟨_, hz.mono And.right, .refl _⟩⟩)
  refine ⟨K, hk, fun x A hx ha => to_state ?_ (he.exists.choose_spec (x,A) ⟨hx, ha⟩)⟩
  exact Shop.state_valid.sub_mem (h.stationary.map_mem hx)
    (step_mem hd.period_shop hd.good (hd.ready.mono (subset_univ _)) hx)

theorem spectrum [DecidableEq I] [TorBoxAPI] [TransferAPI] [He.RenewalAPI] [Green.Dichotomy]
    (h : Post l c P threshold) (hst : ∃ st, c.Accepts st)
    (h₁ : l.Cold c P 1 α) (h₂ : l.Cold c P 32 α) :
    Spectrum l c P α := by
  have g : Book l c P threshold 32 α := ⟨h, by norm_num, by norm_num [threshold], h₂⟩
  have clean := g.clean
  obtain ⟨st, ha⟩ := hst
  have hp : Stationary (proxy st l) c P :=
    ⟨g.pos, ⟨h.periodic.lc, fun _ => rfl, Delay.periodic_off⟩, h.periodic_shop,
      proxy_ready ha h.ready⟩
  obtain ⟨D, ⟨he, ho, b₁, hb₁, L, hL⟩, -, -, b₂, hb₂, B, hB⟩ :=
    ((pure_rope hp h.period h.regular proxy_para rfl le_rfl h₁ ha).and
     (pure_rope hp h.period h.regular proxy_para rfl (by norm_num) h₂ ha)).exists
  subst P
  obtain ⟨K, hK, gain⟩ := gain_ref h ha ho
  have main (r : ℝ) (hr : α * D.period < r)
      (hg : Green.Gap (c.state 32 0) (l.monoMap c D.period) r) :=
    (clean.split hr hg).choose_spec
  have high (r : ℝ) (hr : b₂ * D.period ≤ r) {x : X I} (hx : (c.state 32 0).mem x) :
      x ∈ Green.Stable (c.state 32 0) (D.step (proxy st l) c) r := by
    obtain ⟨A, hx⟩ := hx
    refine (Green.mem_stable Shop.state_valid).mpr ⟨B * A, fun n => ?_⟩
    rw [mul_right_comm]
    exact to_state (power_mem ho (g.fitted hx) n) (drum_estimate hB hr (g.fitted hx) hx.2 n)
  have fit {x : X I} (hx : (c.state 32 0).mem x) := g.fitted hx.choose_spec
  have mono {x y : ℝ} (h : x < y) := mul_lt_mul_of_pos_right h g.pos
  have both {β : ℝ} (hb : α < β) hg :=
    impulse Shop.state_valid (Phase.gauge_valid (s := 1))
      (fun _ _ hx => Phase.gauge_of_le hx.2 (by norm_num))
      (main _ (mono hb) hg)
      (fun _ hx => high _ (mono (hb₂.trans hb)).le hx) hL.nonneg hK.le
      (fun _ _ hx => drum_estimate hL (mono (hb₁.trans hb)).le (fit hx))
      (fun _ _ hx => gain (fit hx))
  exact ⟨clean, fun hb hg => (both hb hg).1,
    fun hb hg => by simpa only [weight_nat] using (both hb hg).2⟩

end

/-! ## Low-level histories

Here the proxy is the free step for the moving machine, and we carry an
additional state at high regularity. This high-regularity state can be
acted on by the reference at negligible error in the low norm.
-/

theorem gone {x : X I} (hx : fitted c x) : ok c x := Shop.state_mem_erase hx

theorem bounded {x : Hy (X I)} {A : ℝ} (hx : Ev (Phase.gauge s x A)) :
    x ≲g[Phase.gauge s] 1 := ⟨_, hx, .const _⟩

variable {D : Drum}

section

/-- The rough component: a free high-passed solution. -/
def rough (D : Drum) (m : Machine I) (c : Shop) (x : X I) : W I :=
  m.free.solve c 0 D.period (D.high c x, 0)

/-- The smooth component to add: solution in the reference,
restoring low IC and accounting for sender feedback from the rough component. -/
def patch (D : Drum) (l m : Machine I) (c : Shop) (x : X I) : W I :=
  l.solve c 0 D.period (D.low c x, -l.delay.actL (rough D m c x))

def stitch (D : Drum) (l m : Machine I) (c : Shop) (x : X I) : X I :=
  Ground.trace D.period (patch D l m c x)

variable [DecidableEq I] [RunAPI] [StateAPI]

namespace Light

variable {m : Hy (Machine I)} {x : Hy (X I)} {d : Hy ℝ}
  (h : Light l c D.period m) (hd : D.Good c)
include h hd

theorem rough_sol (hx : Ev (fitted c x)) :
    Ev (m.free.Sol c.erase 20 D.slab 0 (rough D m c x) ∧
      Ground.trace 0 (rough D m c x) = D.high c x) :=
  h.free.sol (hx.mono fun hx => gone (hd.high_mem h.bond.ref.ready.shop hx))
    (.of_forall Shop.force_valid.zero_mem)

theorem rough_price (hx : Ev (fitted c x)) (hb : x ≲g[Phase.gauge 1] d) :
    rough D m c x ≲g[Wave 1 D.slab] d :=
  h.free.solve (hx.mono fun hx => gone (hd.high_mem h.bond.ref.ready.shop hx))
    (vx.sub hb (smooth h.bond.ref.ready.erase.shop D le_rfl hb)) Cost.zero

theorem weak_step (hn : l.NoDelay) (hx : Ev (fitted c x)) (ht : x ≺₀g[Phase.gauge 0] 1) :
    Close 1 (D.step m.free c x) (m.monoMap c D.period x) := by
  have sol := h.rough_sol hd hx
  refine h.bond.offer.compare (u := rough D m c x) ?_ (hx.mono gone) ?_ Cost.zero
  · filter_upwards [sol, h.bond.change.delay.layout] with _ sol he
    have hn : m.NoDelay := he.1.trans hn
    have hop : m.op = m.free.op := by rw [hn.op_eq_now, free_noDelay.op_eq_now]; rfl
    exact { sol.1 with eqn := by rw [Eqn, hop]; exact sol.1.eqn }
  · refine (vx.neg (smooth h.bond.ref.ready.erase.shop D zero_le_one ht)).congr ?_
    filter_upwards [sol] with _ sol
    rw [sol.2]
    exact (sub_sub_cancel_left _ _).symm

variable [DelayAPI]

theorem patches (hx : Ev (fitted c x)) (hb : x ≲g[Phase.gauge 1] d) :
    patch D l m c x ≲g[Wave 32 D.slab] d ∧
    Ev (l.Sol c 20 D.slab (-l.delay.actL (rough D m c x)) (patch D l m c x) ∧
      Ground.trace 0 (patch D l m c x) = D.low c x) := by
  have w := reserve h.bond.ref
  have hr := h.bond.ref.ready.mono (subset_univ D.slab)
  have hf : -l.delay.actL (rough D m c x) ≲g[c.force 32 D.slab] d :=
    Shop.force_valid.evValid.neg
      ((w.cheap (by norm_num [threshold])).force (runs (.of_forall hr))
        (.of_forall (Delay.lengths_Icc hd.period.le)) (.const _) (h.rough_price hd hx hb))
  have hm := hx.mono fun hx => StateAPI.low_state hr.shop hd hx 20
  refine ⟨(w.offer (by norm_num) (by norm_num [threshold])).solve (hm.mono gone)
    (smooth hr.erase.shop D (by norm_num) hb) (.of_force (by norm_num)
      (hf.map (.of_forall fun _ => Shop.force_erase))), ?_⟩
  filter_upwards [hm, hf.mem] with _ hm hf
  obtain ⟨hs, he⟩ := hr.solve hd.period aligned_zero hm (Shop.force_mem_of_le hf (by norm_num))
  exact ⟨hs, (hs.class_one.trace_eq (left_mem_Icc.mpr hd.period.le)).trans he⟩

theorem stitch_price (hx : Ev (fitted c x)) (hb : x ≲g[Phase.gauge 1] d) :
    stitch D l m c x ≲g[c.state 32 0] d := by
  obtain ⟨hw, sol⟩ := h.patches hd hx hb
  have ht : D.period ∈ D.slab := right_mem_Icc.mpr hd.period.le
  refine (trace_price hw (.of_forall ht)).map ?_
  filter_upwards [sol] with _ sol A ha
  apply to_state _ ha
  rw [fitted, sol.1.class_one.trace_eq ht, ← state_period h.bond.ref.periodic_shop]
  exact sol.1.pair_mem ht

variable [BoxAPI] [RegAPI] [TorBoxAPI]

theorem sewn (hx : Ev (fitted c x)) (hb : x ≲g[Phase.gauge 1] 1) :
    Close 1 (m.monoMap c D.period x) (D.step m.free c x + stitch D l m c x) := by
  have roughs := h.rough_sol hd hx
  obtain ⟨hw, patches⟩ := h.patches hd hx hb
  have cost := (h.bond.sending (h.rough_price hd hx hb)).add
    (h.bond.fee (by norm_num) (by norm_num) (patches.mono fun h => h.1.smooth) hw)
  refine .symm (.trans (.of_ev (.of_forall (by intro; rw [map_add]; rfl)))
    (h.bond.offer.compare (u := rough D m c x + patch D l m c x) ?_ (hx.mono gone) ?_ cost))
  · filter_upwards [roughs, patches] with _ hv hw
    have hs := (competitor (m := m) hv.1).add (competitor (m := m) hw.1.erase)
    convert hs using 1
    rw [m.op_free, LinearMap.add_apply, LinearMap.add_apply]
    abel
  · apply vx.zero.congr
    filter_upwards [roughs, patches] with _ hv hw
    rw [map_add, hv.2, hw.2]
    exact (sub_eq_zero.mpr (sub_add_cancel x _)).symm

theorem push {y z : Hy (X I)}
    (hx : Ev (fitted c x)) (hy : Ev (fitted c y)) (hz : Ev (fitted c z))
    (ha : y ≲g[Phase.gauge 1] 1) (hb : z ≲g[Phase.gauge 32] 1)
    (he : Close 1 x (y + z)) :
    Close 1 (m.monoMap c D.period x)
      (D.step m.free c y + (stitch D l m c y + l.monoMap c D.period z)) := by
  have g : Close 1 (x - y) z := by simpa only [Close, sub_add_eq_sub_sub] using he
  have hs := h.bond.cycle (by norm_num) (by norm_num) (by norm_num [threshold])
    ((hx.and hy).mono fun h => gone (Shop.state_valid.sub_mem h.1 h.2))
    (hz.mono gone) hb g
  refine (vx.add (h.sewn hd hy ha) hs).congr (.of_forall ?_)
  intro
  dsimp only
  rw [map_sub]
  abel

end Light
end

/-- Equivalent state gauge bound, recording future high-regularity cost. -/
def Charge (l : Machine I) (c : Shop) (P b : ℝ) (z : X I) (A : ℝ) : Prop :=
  ∀ n : ℕ, c.state 32 0 ((l.monoMap c P ^ n) z) (A * weight b n)

namespace Charge

variable {b A C : ℝ} {y z : X I}

theorem zero (ha : 0 ≤ A) : Charge l c P b 0 A := by
  intro n
  rw [map_zero]
  exact Shop.state_valid.mono Shop.state_valid.zero (mul_nonneg ha (w_nn ..))

theorem start (h : Charge l c P b z A) : c.state 32 0 z A := by
  simpa using h 0

theorem add (h : Charge l c P b y A) (g : Charge l c P b z C) :
    Charge l c P b (y + z) (A + C) := by
  intro n
  rw [map_add, add_mul]
  exact Shop.state_valid.add (h n) (g n)

theorem step (h : Charge l c P b z A) :
    Charge l c P b (l.monoMap c P z) (A * weight b 1) := by
  intro n
  rw [mul_right_comm, mul_assoc, ← Green.w_add]
  simpa only [pow_succ, Module.End.mul_apply, Nat.cast_add, Nat.cast_one] using h (n + 1)

theorem from_power [RunAPI] (h : Stationary l c P) (hp : Power l c P 32 univ β C)
    (hz : c.state 32 0 z A) :
    Charge l c P (β * P) z (max 1 C * A) := by
  have hx := Shop.state_of_le hz (by norm_num : (20:ℝ) ≤ 32)
  have ha := Shop.state_valid.nonneg hz
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using Shop.state_valid.mono hz (le_mul_of_one_le_left ha (le_max_left (1:ℝ) C))
  refine to_state (h.map_pow_mem ⟨_, hx⟩ n) ?_
  rw [mul_right_comm, weight_nat]
  apply Phase.gauge_valid.mono (h.power_iff.mp hp n hn ⟨_, hx⟩ hz.2)
  gcongr
  exact le_max_right _ _

end Charge

variable [DecidableEq I]

structure LowPast (l : Machine I) (c : Shop) (P α M : ℝ) (Z : Hy (Set ℤ))
    (F : Hy (Series I)) (x : Hy (ℤ → X I)) : Prop where
  ref : Post l c P threshold
  tight : c.Tight
  cold : l.Cold c P 1 α
  light : ∀ i : Hy ℤ, Ev (i ∈ Z) → Light l c P (F i)
  mem : ∀ i ≤ 0, Ev (fitted c (x i) ∧ Phase.gauge 1 (x i) (M * weight (α * P) i))
  slots : ∀ i < 0, Ev (i ∈ Z)
  defect : ∀ i < 0, Close 1 (x (i + 1)) ((F i).monoMap c P (x i))

namespace LowPast

variable [RunAPI] [StateAPI] {M : ℝ}
  {Z : Hy (Set ℤ)} {F : Hy (Series I)} {x : Hy (ℤ → X I)}

theorem weak [He.NearAPI] [He.RenewalAPI] [TransferAPI]
    (h : LowPast l c P α M Z F x) (hn : l.NoDelay)
    (ht : ∀ i ≤ 0, x i ≺₀g[Phase.gauge 0] 1) :
    x 0 ≺₀g[Phase.gauge 1] 1 := by
  obtain ⟨D, rfl, hd, cools⟩ := light_rope h.ref h.tight h.cold h.light
  exact cools.tails h.mem (fun i hi => ⟨h.slots i hi, (h.defect i hi).trans
    ((h.light i (h.slots i hi)).weak_step hd hn ((h.mem _ hi.le).mono And.left) (ht _ hi.le)).symm⟩)

variable [DelayAPI]

/-- Uniform charge bound per slot for the high-regularity correction. -/
def Covers (D : Drum) (l : Machine I) (c : Shop) (Z : Set ℤ) (F : Series I)
    (b K : ℝ) : Prop :=
  ∀ i ∈ Z, ∀ ⦃y A⦄, fitted c y → Phase.gauge 1 y A →
    Charge l c D.period b (stitch D l (F i) c y) (K * A)

theorem covers {C : ℝ} (h : LowPast l c D.period α M Z F x)
    (hp : Power l c D.period 32 univ β C) (hd : D.Good c) :
    ∃ K > (0:ℝ), Ev (Covers D l c Z F (β * D.period) K) := by
  obtain ⟨B, hB, he⟩ := tariff (Shop.state_valid (s := 32) (t := 0))
    (fun u : ℤ × X I × ℝ => u.1 ∈ Z ∧ fitted c u.2.1 ∧ Phase.gauge 1 u.2.1 u.2.2)
    (fun u => stitch D l (F u.1) c u.2.1) (fun u => u.2.2)
    (fun u hu =>
      ⟨hu.mono fun h => Phase.gauge_valid.nonneg h.2.2,
       (h.light u.1 (hu.mono And.left)).stitch_price hd
        (hu.mono fun h => h.2.1) ⟨_, hu.mono fun h => h.2.2, .refl _⟩⟩)
  refine ⟨max 1 C * B, by positivity, ?_⟩
  filter_upwards [he] with _ he i hi y A hy ha
  rw [mul_assoc]
  exact Charge.from_power h.ref.stationary hp (he (i,y,A) ⟨hi, hy, ha⟩)

variable [BoxAPI] [RegAPI] [TorBoxAPI]

theorem strong [He.NearAPI] [He.RenewalAPI] [TransferAPI]
    (h : LowPast l c P α M Z F x)
    (hp : ∃ β < α, ∃ C, Power l c P 32 univ β C) :
    x 0 ≺₀g[Phase.gauge 1] 1 := by
  obtain ⟨β, hβ, C, hp⟩ := hp
  obtain ⟨D, rfl, hd, a, ha, L, hL, dec⟩ := light_rope h.ref h.tight h.cold h.light
  let b := β * D.period
  obtain ⟨K, hK, cov⟩ := h.covers hp hd
  have hb : b < α * D.period := mul_lt_mul_of_pos_right hβ hd.period
  obtain ⟨μ, hμ, hμ'⟩ := exists_between (max_lt ha hb)
  have hw : 0 < weight μ 1 - weight b 1 :=
    sub_pos.mpr (Real.exp_lt_exp.mpr
      (mul_lt_mul_of_pos_left ((le_max_right _ _).trans_lt hμ) (by norm_num)))
  let B := K * L / (weight μ 1 - weight b 1)
  refine tails_price (j := 0) hμ' M (L + B) (fun n => ?_)
  -- Start at i = -n. We show the data now are close to
  -- a rough component plus a smooth component, both estimated
  -- at the (relaxed) rate μ.
  let i : ℤ := 0 - n
  let W := M * weight (α * D.period) i
  let y : Hy (ℕ → X I) := track (drums D c (fun j => (F j).free)) i (x i)
  have hi := h.mem i (by dsimp [i]; omega)
  have hw' : 0 ≤ W := Phase.gauge_valid.nonneg hi.exists.choose_spec.2
  have rough (k : ℕ) (hk : i + k ≤ 0) :
      Ev (fitted c (y k) ∧ Phase.gauge 1 (y k) (L * weight μ k * W)) := by
    filter_upwards [dec, hi, path_before h.slots i k hk] with _ dec hi path
    exact ⟨dec.mem path hi.1,
      (dec.weaken hL.le ((le_max_left _ _).trans_lt hμ).le).price path hi.1 hi.2⟩
  have both (k : ℕ) (hk : i + k ≤ 0) :
      ∃ z : Hy (X I), Close 1 (x (i + k)) (y k + z) ∧
        Ev (Charge l c D.period b z (B * weight μ k * W)) := by
    induction k with
    | zero =>
      have hz : 0 ≤ B * weight μ ↑(0:ℕ) * W :=
        mul_nonneg (mul_nonneg (by unfold B; positivity) (w_nn ..)) hw'
      rw [Nat.cast_zero, add_zero]
      exact ⟨0, .of_ev (.of_forall (add_zero (y 0)).symm), .of_forall (Charge.zero hz)⟩
    | succ k ih =>
      have hk' : i + k < 0 := by omega
      obtain ⟨z, he, hz⟩ := ih hk'.le
      have hm := h.slots _ hk'
      have hy := rough k hk'.le
      rw [Nat.cast_succ, ← add_assoc]
      refine ⟨_, (h.defect _ hk').trans ((h.light _ hm).push hd
        ((h.mem _ hk'.le).mono And.left) (hy.mono And.left)
        (hz.mono fun h => ⟨_, Shop.state_of_le h.start (by norm_num)⟩)
        (bounded (hy.mono And.right)) (bounded (hz.mono fun h => h.start.2)) he), ?_⟩
      filter_upwards [cov, hm, hy, hz] with _ cov hm hy hz
      have hB : B * (weight μ 1 - weight b 1) = K * L := div_mul_cancel₀ _ hw.ne'
      rw [Green.w_add, show B * (weight μ k * weight μ 1) * W =
          K * (L * weight μ k * W) + (B * weight μ k * W) * weight b 1 by
        linear_combination (weight μ k * W) * hB]
      exact (cov _ hm hy.1 hy.2).add hz.step
  have eq : i + n = 0 := sub_add_cancel ..
  obtain ⟨z, he, hz⟩ := both n eq.le
  rw [eq] at he
  refine ⟨_, he, ?_⟩
  filter_upwards [hz, rough n eq.le] with _ hz hr
  rw [add_mul, add_mul]
  exact Phase.gauge_valid.add hr.2 (Phase.gauge_of_le hz.start.2 (by norm_num))

end LowPast

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Rescue
