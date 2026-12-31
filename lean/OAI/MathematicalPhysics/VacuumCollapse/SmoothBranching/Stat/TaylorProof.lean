module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.HardProof
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Symbolic Taylor expansion

V.D1's effective product calculus. Completes `HardAPI`.

We use a Taylor deformation in the shift of *both* symbols of a product.
This also treats changes of quantization. The assumptions on a frequency
halo are sharp only there; globally (up to a distant boundary) we also
assume very crude regularity. The proof:

* Count modes to get crude bounds, also on mixed jets in all variables
  (including external time), in particular for the full product itself.
  Both above and below, away from slow modes, the tiles are actually
  negligible by the packet calculus; their jets too by interpolation.
* Vary the deformation parameter; the order-`m+1` remainder differentiates
  to the mix derivative of the order-`m` remainder. The initial value is
  negligible by Fourier inversion. Differentiation retains the *global*
  regularity hypothesis and updates the sharp constants.
* Thus in C⁰ the cheap gain per order persists, with just one initial
  counting loss. Raise truncation high enough to absorb this, and pay back
  the extra terms with no loss since those are local differential expressions.
  Interpolate *once*, to recover the sharp jet estimate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open Ultra Micro
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

attribute [local instance] makePacketAPI

local notation "K" => capFreq

variable {n : ℕ} {I J L : Type}

namespace HardProof

/-! ## Jet interpolation in phase space -/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p q A B t : Hy ℝ} {x ξ : Hy (V n)} {a : Hy (ℝ → PS n → E)}

def zoom (p q t : ℝ) (x ξ : V n) (a : ℝ → PS n → E) (z : ℝ × PS n) :=
  a (t + q⁻¹ * z.1) (x + q⁻¹ • z.2.1, ξ + p • z.2.2)

theorem zoom_jet {z : Hy (ℝ × PS n)} {b : Budget}
    (h : TGoodAt b q p q A a (t + q⁻¹ * z.1) (x + q⁻¹ • z.2.1) (ξ + p • z.2.2)) :
    NiceAt b 1 A (zoom p q t x ξ a) z := by
  simpa only [NiceAt, TGoodAt, zoom, inv_one, one_smul, Prod.fst_add, Prod.snd_add, mul_add,
    smul_add, add_assoc] using h

variable [Freq]

def PhaseHalo (p q t : Hy ℝ) (x ξ : Hy (V n)) (P : Hy ℝ → Hy (V n) → Hy (V n) → Prop) :=
  ∀ (s : Hy ℝ) (y η : Hy (V n)), (s-t)*q ≺ₛ 1 → ‖y-x‖*q ≺ₛ 1 → ‖η-ξ‖ ≺ₛ p → P s y η

theorem PhaseHalo.zoom {P} (h : PhaseHalo p q t x ξ P) (hp : Tame p)
    {z : Hy (ℝ × PS n)} (hz : ‖z - 0‖ ≺ₛ 1) :
    P (t + q⁻¹ * z.1) (x + q⁻¹ • z.2.1) (ξ + p • z.2.2) := by
  simp only [sub_zero] at hz
  have ht : z.1 ≲ ‖z‖ :=
    .of_abs_le (.of_forall (by intro; rw [abs_norm]; exact le_max_left ..))
  have hx : ‖z.2.1‖ ≲ ‖z‖ :=
    .of_le (.of_forall (norm_nonneg _)) (.of_forall (by
      intro; rw [Prod.norm_def]; exact le_max_of_le_right (le_max_left ..)))
  have hf : ‖z.2.2‖ ≲ ‖z‖ :=
    .of_le (.of_forall (norm_nonneg _)) (.of_forall (by
      intro; rw [Prod.norm_def]; exact le_max_of_le_right (le_max_right ..)))
  apply h
  · simp only [add_sub_cancel_left]; fgrow [ht, hz]
  · simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]; fgrow [hx, hz]
  · simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]; fgrow [hf, hz, hp.nz]

theorem phase_tiny (hp : Tame p) (hA : Tame A)
    (h : PhaseHalo p q t x ξ fun s y η =>
      TGoodAt poly q p q 1 a s y η ∧ Tiny ‖a s (y, η)‖) :
    TGoodAt subpow q p q A a t x ξ := by
  have hf (z : Hy (ℝ × PS n)) (hz : ‖z - 0‖ ≺ₛ 1) :
      AllJetAt poly 1 (zoom p q t x ξ a) z :=
    NiceAt.one_iff.mp (zoom_jet (h.zoom hp hz).1)
  have ht := interpolate_tiny .one hf (fun z hz => (h.zoom hp hz).2)
  change AllJetAt _ _ (zoom p q t x ξ a) 0
  refine NiceAt.one_iff.mp (.of_iter ev_one_ne
    (fun k => (hf 0 (by simp only [sub_zero, norm_zero]; fgrow []) k).cd) (fun k => ?_))
  simpa only [one_pow, mul_one] using (ht k).small hA

theorem phase_upgrade (hp : Tame p) (hA : A ≲[poly] B)
    (h : PhaseHalo p q t x ξ fun s y η =>
      TGoodAt subpow q p q A a s y η ∧ ‖a s (y, η)‖ ≲ₛ B) :
    TGoodAt subpow q p q B a t x ξ := by
  change AllJetAt _ _ (zoom p q t x ξ a) 0
  refine NiceAt.one_iff.mp (interpolate_niceAt ev_one_ne hA ?_ ?_)
  · intro z hz
    simp only [mul_one] at hz
    exact zoom_jet (h.zoom hp hz).1
  · intro z hz
    simp only [mul_one] at hz
    exact (h.zoom hp hz).2

end

/-! ### Jets of an invisible symbol -/

section

variable [Freq] {p q A : Hy ℝ} {x ξ : Hy (V n)}

/-- cap validity is stable on the scaled halo. -/
theorem cap_halo (hp : Scale p) (hξ : ‖ξ‖ ≲ K)
    {η : Hy (V n)} (hη : ‖η - ξ‖ ≺ₛ p) :
    ‖η‖ ≲ K :=
  .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (by
    intro; rw [norm_sub_rev]; exact norm_le_norm_add_norm_sub ..)))
    (hξ.add (hp.norm_cap hη.bound))

def Invisible {E : Type} [NormedAddCommGroup E] (q : Hy ℝ) (a : Hy (PS n → E)) (x ξ : Hy (V n)) :=
  ∀ y η : Hy (V n), ‖y-x‖*q ≺ₛ 1 → ‖η-ξ‖ ≺ₛ 1 → Tiny ‖a (y, η)‖

theorem Invisible.good {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : Hy (PS n → E)}
    (hi : Invisible q a x ξ) (ha : SymReg q a) (hξ : ‖ξ‖ ≲ K) (hA : Tame A) :
    GoodAt subpow 1 q A a x ξ := by
  refine (phase_tiny (t := 0) (q := q) (a := fun _ => a) .one hA ?_).slice
  obtain ⟨_, hB, hb⟩ := ha.reg
  intro s y η _ hy hη
  exact ⟨((hb y η (cap_halo .one hξ hη)).mono_budget subpow_le_poly).extend.mono hB.1,
    hi y η hy hη⟩

theorem concentrated_invisible {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a : Hy (PS n → E)}
    (hc : Concentrated p a) (hp : Scale p) (hξ : ‖ξ‖ ≲ K) (hn : ¬ ‖ξ‖ ≐ₛ p) :
    Invisible q a x ξ := by
  intro y η _ hη
  by_contra hv
  have hm := hc y η (cap_halo .one hξ hη) hv
  exact hn (norm_gap_rev hm (by fgrow [hη, hp.lower]))

theorem tiny_of_fine {x C : Hy ℝ} (hC : C ≲[poly] 1)
    (h : ∀ A : Hy ℝ, Tame A → x ≲ₛ A*C) : Tiny x :=
  tiny_of_decay (x := Freq.N⁻¹) (by fgrow [Freq.large]) hC
    fun k => h _ (Freq.tame.inv.pow k)

variable [Fintype I] [Fintype J] [Fintype L] {a : Hy (MSym n J L)} {g : Hy (MSym n I J)}

theorem tiny_mixTerm (ha : SymReg q a) (hg : SymReg q g) (hq : Scale q)
    (hξ : ‖ξ‖ ≲ K) (hi : Invisible q a x ξ ∨ Invisible q g x ξ) (σ : Mix) (m : ℕ) :
    Tiny ‖mixTerm σ m a g (x, ξ)‖ := by
  rcases hi with h|h
  · obtain ⟨_, hB, hb⟩ := hg.reg
    refine tiny_of_fine (hB.mul ((hq.tame.div .one).pow m)).1 fun A hA => ?_
    simpa only [mul_assoc] using ((h.good ha hξ hA).mixTerm (hb x ξ hξ)
      ev_one_ne hq.tame.nz σ m).val
  · obtain ⟨B, hB, hb⟩ := ha.reg
    refine tiny_of_fine (hB.mul ((hq.tame.div .one).pow m)).1 fun A hA => ?_
    simpa only [← mul_assoc, mul_comm] using
      ((hb x ξ hξ).mixTerm (h.good hg hξ hA) ev_one_ne hq.tame.nz σ m).val

theorem mixTerm_concentrated (ha : SymReg q a) (hg : SymReg q g) (hp : Gap p q)
    (hc : Concentrated p a ∨ Concentrated p g) (σ : Mix) (m : ℕ) :
    Concentrated p (mixTerm σ m a g) :=
  fun _ _ hξ hv => by_contra fun hn =>
    hv (tiny_mixTerm ha hg hp.slow hξ (hc.imp
      (fun h => concentrated_invisible h hp.freq hξ hn)
      (fun h => concentrated_invisible h hp.freq hξ hn)) σ m)

end

/-! ## Fourier rows and regularity -/

section

variable {p q A t : Hy ℝ} {ξ : Hy (V n)} {b : Budget}

private theorem fiber_cd {d : ℕ} {a : ℝ → PS n → ℂ} {t : ℝ} {x ξ : V n}
    (ha : ContDiffAt ℝ d (Function.uncurry a) (t, x, ξ)) (p q : ℝ) :
    ContDiffAt ℝ d (Function.uncurry (fun z : ℝ × PS n =>
      fun y => a (t + q⁻¹ * z.1) (y, ξ + p • z.2.2))) (0, x) := by
  let f (v : (ℝ × PS n) × V n) := (t + q⁻¹ * v.1.1, v.2, ξ + p • v.1.2.2)
  have hf : ContDiff ℝ d f := by unfold f; fun_prop
  have he : ContDiffAt ℝ d (Function.uncurry a) (f (0, x)) := by simpa [f]
  exact he.comp (f := f) (0, x) hf.contDiffAt

theorem analyze_good {a : Hy (ℝ → PS n → ℂ)}
    (ha : ∀ y : Hy (V n), TGoodAt b q p q A a t y ξ)
    (hp : Ev (p ≠ 0)) (hq : Ev (q ≠ 0))
    (k : Hy (Λ n)) (x : Hy (V n)) :
    TGoodAt b q p q A (fun s z => analyze (fun y => a s (y, z.2)) k) t x ξ := by
  refine allJetAt_analyze (f := fun z : ℝ × PS n =>
    fun y => a (t + q⁻¹ * z.1) (y, ξ + p • z.2.2)) ?_ ?_ k
  · intro y _ d
    exact ((ha y).cd hq hp hq d).mono fun h => fiber_cd h p q
  · intro y _
    have hi : AllJetAt b 1 (fun z : ℝ × PS n => z) 0 := .id (.const _)
    have hj : AllJetAt b 1 (fun z : ℝ × PS n => ((z.1, 0, z.2.2) : ℝ × PS n)) 0 :=
      hi.fst.prodMk (AllJetAt.zero.prodMk hi.snd.snd)
    simpa only [smul_zero, add_zero] using hj.comp_left (ha y).jet

variable [Fintype I] [Fintype J]

theorem xhat_good {a : Hy (ℝ → MSym n I J)} (v : Hy (V n))
    (ha : ∀ y : Hy (V n), TGoodAt b q p q A a t y (ξ + v))
    (hp : Ev (p ≠ 0)) (hq : Ev (q ≠ 0))
    (k : Hy (Λ n)) (x : Hy (V n)) :
    TGoodAt b q p q A (fun s z => xhat (a s) k (z.2 + v)) t x ξ := by
  refine .matrix fun j i => ?_
  simp only [xhat_entry]
  have h := analyze_good (fun y => (ha y).entry j i) hp hq k x
  simpa only [TGoodAt, add_right_comm] using h

end

section

variable [Fintype I] [Fintype J] [Fintype L]

def tile (σ : Mix) (d : Λ n × Λ n) (h : ℝ)
    (a : ℝ → MSym n J L) (g : ℝ → MSym n I J) (s : ℝ) (z : PS n) :=
  osc (d.1+d.2) z.1 • mixEntry σ d.1 d.2 z.2 h (a s) (g s)

variable {p q A B t h : Hy ℝ} {x ξ : Hy (V n)}
  {a : Hy (ℝ → MSym n J L)} {g : Hy (ℝ → MSym n I J)} {d : Hy (Λ n × Λ n)}

theorem tile_good' {b : Budget} (σ : Mix)
    (hp : Ev (p ≠ 0)) (hq : Ev (q ≠ 0))
    (ha : ∀ y : Hy (V n), TGoodAt b q p q A a t y (ξ + offset σ.s σ.t d h))
    (hg : ∀ y : Hy (V n), TGoodAt b q p q B g t y (ξ + offset σ.u σ.v d h))
    (hd : ‖freq d.1‖ ≲[b] q ∧ ‖freq d.2‖ ≲[b] q) :
    TGoodAt b q p q (A*B) (tile σ d h a g) t x ξ := by
  have hf : ‖freq (d.1+d.2)‖ ≲[b] q := by
    simp only [freq_add]
    exact .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_add_le ..))) (hd.1.add hd.2)
  have ho : TGoodAt b q p q 1 (fun _ z => osc (d.1+d.2) z.1) t x ξ := by
    have hi : AllJetAt b 1 (fun z : ℝ × PS n => z) 0 := .id (.const _)
    exact hi.snd.fst.comp_left (nice_osc hq hf x)
  exact (ho.smul ((xhat_good _ ha hp hq d.1 x).mat_mul
    (xhat_good _ hg hp hq d.2 x))).mono (by simp only [one_mul]; exact .refl _)

variable [Freq]

omit [Fintype I] in
theorem baseline (ha : TSymReg q a t) (hp : Scale p) (hq : Scale q)
    (hξ : ‖ξ‖ ≲ K) :
    TGoodAt poly q p q 1 a t x ξ := by
  obtain ⟨_, hA, hr⟩ := ha.reg
  exact (((hr x ξ hξ).mono_budget subpow_le_poly).mono hA.1).rescale
    hq.tame.nz ev_one_ne hq.tame.nz (.refl _) hp.tame.1 (.refl _)

def HaloReg (q : Hy ℝ) (a : Hy (ℝ → MSym n J L)) (t : Hy ℝ) :=
  ∀ s : Hy ℝ, (s-t)*q ≺ₛ 1 → TSymReg q a s

def SlowTile (d : Hy (Λ n × Λ n)) (q : Hy ℝ) :=
  ‖freq d.1‖ ≲ₛ q ∧ ‖freq d.2‖ ≲ₛ q

theorem tile_good (ha : HaloReg q a t) (hg : HaloReg q g t)
    (hp : Scale p) (hq : Scale q) (hA : Tame A) (hB : Tame B)
    (σ : Mix) (hh : h ≲ 1) (hd : Ev (d ∈ modePairs K)) (hξ : ‖ξ‖ ≲ K)
    (ha' : SlowTile d q → ∀ y : Hy (V n), TGoodAt subpow q p q A a t y (ξ + offset σ.s σ.t d h))
    (hg' : SlowTile d q → ∀ y : Hy (V n), TGoodAt subpow q p q B g t y (ξ + offset σ.u σ.v d h)) :
    TGoodAt subpow q p q (A*B) (tile σ d h a g) t x ξ := by
  by_cases he : SlowTile d q
  · exact tile_good' σ hp.tame.nz hq.tame.nz (ha' he) (hg' he) he
  refine phase_tiny hp.tame (hA.mul hB) ?_
  intro s y η hs _ hη
  have hb := cap_halo hp hξ hη
  constructor
  · refine (tile_good' (A := 1) (B := 1) σ hp.tame.nz hq.tame.nz
      (fun _ => baseline (ha s hs) hp hq (shifted hb hd hh σ.s σ.t))
      (fun _ => baseline (hg s hs) hp hq (shifted hb hd hh σ.u σ.v)) ?_).mono (by fgrow [])
    have hi : 2*K ≲[poly] q := by fgrow [capFreq_tame, hq.tame]
    exact ⟨.trans (.of_le (.of_forall (norm_nonneg _))
      (hd.mono fun h => mem_freqBall.mp (Finset.mem_product.mp h).1)) hi,
      .trans (.of_le (.of_forall (norm_nonneg _))
        (hd.mono fun h => mem_freqBall.mp (Finset.mem_product.mp h).2)) hi⟩
  · simp only [tile, norm_smul, norm_osc, one_mul]
    by_contra hv
    obtain ⟨h₁, h₂, -⟩ :=
      entry_visible (ha s hs).slice (hg s hs).slice hq hb hd hh σ hv
    exact he ⟨h₁, h₂⟩

def count (n : ℕ) [UIdx] : ℝ := (modePairs (n := n) K).card

omit [Fintype I] [Fintype J] [Fintype L] in
theorem count_large : 1 ≲ count n := by
  refine .of_le (.of_forall zero_le_one) (capFreq_pos.mono fun h => ?_)
  have h0 : (0 : Λ n) ∈ freqBall n (2*K) := by
    rw [mem_freqBall, freq_zero, norm_zero]; positivity
  unfold count
  exact_mod_cast Finset.card_pos.mpr (show (modePairs (n := n) K).Nonempty from
    ⟨(0, 0), Finset.mem_product.mpr ⟨h0, h0⟩⟩) |>.succ_le

omit [Fintype I] [Fintype J] [Fintype L] in
theorem count_tame : Tame (count n) := ⟨card_pairs, poly.of_bound count_large⟩

theorem sum_tiles (σ : Mix)
    (ht : ∀ d : Hy (Λ n × Λ n), Ev (d ∈ modePairs K) →
      TGoodAt subpow q p q A (tile σ d h a g) t x ξ) :
    TGoodAt subpow q p q (count n * A)
      (fun s => mixedAt K σ h (a s) (g s)) t x ξ := by
  have hj := hsum_jet (f := fun d => zoom p q t x ξ (tile σ d h a g))
    (w := fun _ => A) ht
  refine (hj.mono (B := count n * A) ?_).congr (.of_forall ?_)
  · simp only [Finset.sum_const, nsmul_eq_mul, count]; fgrow []
  · intro
    refine Filter.Eventually.of_forall fun z => ?_
    simp only [mixedAt_sum, Finset.sum_apply, zoom, tile]

omit [Fintype I] in
theorem HaloReg.here (ha : HaloReg q a t) : TSymReg q a t :=
  ha t (by simp only [sub_self, zero_mul]; fgrow [])

theorem tmixed_reg (ha : HaloReg q a t) (hg : HaloReg q g t) (hq : Scale q) (σ : Mix) :
    TSymReg q (fun s => mixed K σ (a s) (g s)) t := by
  obtain ⟨A, hA, ha'⟩ := ha.here.reg
  obtain ⟨B, hB, hg'⟩ := hg.here.reg
  simp only [mixed]
  refine ⟨.of_forall ?_, _, (count_tame (n := n)).mul (hA.mul hB), fun x ξ hξ => ?_⟩
  · intro _ s ξ x k
    simp only [mixedAt_sum, tper_osc _ x k]
  · exact sum_tiles σ fun d hd =>
      tile_good ha hg .one hq hA hB σ (.refl _) hd hξ
        (fun _ y => ha' y _ (shifted hξ hd (.refl _) _ _))
        (fun _ y => hg' y _ (shifted hξ hd (.refl _) _ _))

end

section

variable [Freq] [Fintype I] [Fintype J] [Fintype L]

structure LocalBand (p q A : Hy ℝ) (a : Hy (ℝ → MSym n J L)) (t : Hy ℝ) (ξ : Hy (V n)) : Prop where
  reg : HaloReg q a t
  near : ∀ s : Hy ℝ, (s-t)*q ≺ₛ 1 → TBandNear p q A a s ξ
  tame : Tame A

variable {p q A B t s : Hy ℝ} {x ξ η : Hy (V n)}
  {a : Hy (ℝ → MSym n J L)} {g : Hy (ℝ → MSym n I J)}

omit [Fintype I] [Fintype J] [Fintype L] in
theorem now : (t-t)*q ≺ₛ 1 := by simp only [sub_self, zero_mul]; fgrow []

namespace LocalBand

omit [Fintype I]

theorem shift (ha : LocalBand p q A a t ξ)
    (hs : (s-t)*q ≺ₛ 1) (hη : ‖η-ξ‖ ≺ₛ p) : LocalBand p q A a s η := by
  have hs' (u : Hy ℝ) (hu : (u-s)*q ≺ₛ 1) : (u-t)*q ≺ₛ 1 := by
    simpa only [← add_mul, sub_add_sub_cancel] using
      (show (u-s)*q + (s-t)*q ≺ₛ 1 by fgrow [hu, hs])
  refine ⟨fun u hu => ha.reg u (hs' u hu), fun u hu x ζ hζ => ha.near u (hs' u hu) x ζ ?_, ha.tame⟩
  exact norm_near_small hη (by simpa using hζ)

theorem good (ha : LocalBand p q A a t ξ) (hp : Scale p) (x : Hy (V n)) :
    TGoodAt subpow q p q A a t x ξ :=
  ha.near t now x ξ (by simp only [sub_self, norm_zero]; fgrow [hp.tame.nz])

protected theorem px (ha : LocalBand p q A a t ξ) (hp : Gap p q) (i : Fin n) :
    LocalBand p q (A*q) (fun s => px i (a s)) t ξ :=
  ⟨fun s hs => (ha.reg s hs).px hp.slow i, fun s hs y η h =>
    (ha.near s hs y η h).px hp.slow.tame.nz hp.freq.tame.nz hp.slow.tame.nz i,
    ha.tame.mul hp.slow.tame⟩

protected theorem pξ (ha : LocalBand p q A a t ξ) (hp : Gap p q) (i : Fin n) :
    LocalBand p q (A*p⁻¹) (fun s => pξ i (a s)) t ξ :=
  ⟨fun s hs => (ha.reg s hs).pξ hp.slow i, fun s hs y η h =>
    (ha.near s hs y η h).pξ hp.slow.tame.nz hp.freq.tame.nz hp.slow.tame.nz i,
    ha.tame.mul hp.freq.tame.inv⟩

theorem offset (ha : LocalBand p q A a t ξ) (hp : Gap p q)
    {h : Hy ℝ} (hh : h ≲ 1) (s t' : ℝ)
    {d : Hy (Λ n × Λ n)} (hd : SlowTile d q) (y : Hy (V n)) :
    TGoodAt subpow q p q A a t y (ξ + offset s t' d h) :=
  ha.near t now y _ (by
    simp only [add_sub_cancel_left]
    exact small_of_gap (offset_low hh hd.1 hd.2 s t') hp.gap le_rfl)

end LocalBand

variable (ha : LocalBand p q A a t ξ) (hg : LocalBand p q B g t ξ)
  (hp : Gap p q)

include ha hg hp

theorem crude (hξ : ‖ξ‖ ≲ K) (σ : Mix)
    {h : Hy ℝ} (hh : h ≲ 1) :
    TGoodAt subpow q p q (count n * (A*B)) (fun s => mixedAt K σ h (a s) (g s)) t x ξ :=
  sum_tiles σ fun _ hd => tile_good ha.reg hg.reg hp.freq hp.slow ha.tame hg.tame σ hh hd hξ
    (ha.offset hp hh _ _) (hg.offset hp hh _ _)

theorem term_good (σ : Mix) (m : ℕ) :
    TGoodAt subpow q p q (A*B*(q/p)^m) (fun s => mixTerm σ m (a s) (g s)) t x ξ :=
  (ha.good hp.freq x).mixTerm (hg.good hp.freq x) hp.slow.tame.nz hp.freq.tame.nz
    hp.slow.tame.nz σ m

theorem crude_error (hξ : ‖ξ‖ ≲ K) (σ : Mix) (m : ℕ) :
    TGoodAt subpow q p q (count n * (A*B)) (fun s => mixError K σ m (a s) (g s)) t x ξ := by
  induction m with
  | zero =>
    simp only [mixError_zero, mixed]
    exact crude ha hg hp hξ σ (.refl _)
  | succ m ih =>
    simp only [mixError_succ]
    exact ih.sub ((term_good ha hg hp σ m).mono (by
      fgrow [count_large (n := n), (show (q/p)^m ≲ₛ 1 by simpa using hp.ratio.bound.pow m)]))

end

/-! ## Deformation derivative

We need a frequency-localized version of the PDO Fourier Taylor formula
(`mixEntry_deriv`).
-/

section

variable [Fintype I] [Fintype J]

theorem manalyze_deriv {f : ℝ → V n → Matrix J I ℂ} {g : V n → Matrix J I ℂ} {t : ℝ}
    (hf : ∀ x, ContDiffAt ℝ 1 (Function.uncurry f) (t, x))
    (hg : Continuous g)
    (hd : ∀ x, HasDerivAt (fun u => f u x) (g x) t)
    (k : Λ n) :
    HasDerivAt (fun u => manalyze (f u) k) (manalyze g k) t := by
  refine (hasDerivAt_pi (φ := fun u j i => manalyze (f u) k j i)).mpr fun j =>
    hasDerivAt_pi.mpr fun i => ?_
  let P := (Matrix.entryLinearMap ℝ ℂ j i).toContinuousLinearMap
  exact hasDerivAt_analyze (f := fun u x => P (f u x))
    (fun x _ => P.contDiff.contDiffAt.comp _ (hf x))
    (P.continuous.comp hg).continuousOn
    (fun x _ => P.hasFDerivAt.comp_hasDerivAt t (hd x)) k

structure FiberC (a : MSym n I J) (ξ : V n) : Prop where
  per : TPer (fun x => a (x, ξ))
  cd : ∀ x, ContDiffAt ℝ 1 a (x, ξ)

structure FiberC' (a : MSym n I J) (ξ : V n) : Prop extends FiberC a ξ where
  pξ (i : Fin n) : FiberC (pξ i a) ξ

theorem xhat_line {a : MSym n I J} {ξ v : V n} {t : ℝ}
    (ha : FiberC' a (ξ + t • v)) (k : Λ n) :
    HasDerivAt (fun h => xhat a k (ξ + h • v))
      (∑ i, (v i : ℂ) • xhat (pξ i a) k (ξ + t • v)) t := by
  let g := ∑ i, (v i : ℂ) • fun x => pξ i a (x, ξ + t • v)
  have he : manalyze g k = ∑ i, (v i : ℂ) • xhat (pξ i a) k (ξ + t • v) := by
    simp only [g, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, xhat]
  rw [← he]
  refine manalyze_deriv (f := fun h x => a (x, ξ + h • v)) ?_ ?_ ?_ k
  · exact fun x => (ha.cd x).comp (f := fun z => (z.2, ξ + z.1 • v)) (t, x) (by fun_prop)
  · change Continuous (fun x => g x)
    simp only [g, Finset.sum_apply, Pi.smul_apply]
    exact continuous_finsetSum _ fun i _ =>
      (continuous_const (y := (v i : ℂ))).smul (continuous_iff_continuousAt.mpr fun x =>
        ((ha.pξ i).cd x).continuousAt.comp (f := fun x => (x, ξ + t • v)) (by fun_prop))
  intro x
  have he : g x = fderiv ℝ a (x, ξ+t • v) (0,v) := by simp [g, fderiv_phase]
  rw [he]
  have hd : HasDerivAt (fun h : ℝ => (x, ξ + h • v)) (0,v) t := by
    have hv := ((hasDerivAt_id' t).smul_const v).const_add ξ
    rw [one_smul] at hv
    exact (hasDerivAt_const _ _).prodMk hv
  exact ((ha.cd x).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t hd

variable [Fintype L]

theorem hasDerivAt_matProd
    {a : ℝ → Matrix L J ℂ} {c : ℝ → Matrix J I ℂ} {a' c' t}
    (ha : HasDerivAt a a' t) (hc : HasDerivAt c c' t) :
    HasDerivAt (fun t => a t * c t) (a' * c t + a t * c') t := by
  rw [add_comm]
  exact ContinuousLinearMap.hasDerivAt_of_bilinear (B := cmatMulL)
    (fun _ => ha) (fun _ => hc)

omit [Fintype L] in
theorem FiberC.xhat_px {a : MSym n I J} {ξ}
    (ha : FiberC a ξ) (d : Fin n) (k : Λ n) :
    xhat (px d a) k ξ = (Complex.I * freq k d) • xhat a k ξ :=
  HardProof.xhat_px ha.per ha.cd d k

variable {a : MSym n J L} {c : MSym n I J} {ξ : V n} {t : ℝ}

theorem mixEntry_deriv (σ : Mix) (d : Λ n × Λ n)
    (ha : FiberC' a (ξ + offset σ.s σ.t d t))
    (hc : FiberC' c (ξ + offset σ.u σ.v d t)) :
    HasDerivAt (fun h => mixEntry σ d.1 d.2 ξ h a c)
      (mixD σ (mixEntry σ d.1 d.2 ξ t) a c) t := by
  unfold offset at ha hc
  have hv := hasDerivAt_matProd (xhat_line ha d.1) (xhat_line hc d.2)
  refine hv.congr_deriv ?_
  rw [Matrix.sum_mul, Matrix.mul_sum, ← Finset.sum_add_distrib, mixD]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold mixEntry
  rw [(ha.pξ i).xhat_px, hc.xhat_px, ha.xhat_px, (hc.pξ i).xhat_px]
  simp only [Matrix.smul_mul, Matrix.mul_smul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Complex.ofReal_add, Complex.ofReal_mul, add_smul,
    smul_smul, ← mul_assoc, div_mul_cancel₀ _ Complex.I_ne_zero, add_assoc]

/-- The functional applying one mix derivative to a product formula. -/
def DMap (σ : Mix) (a : MSym n J L) (c : MSym n I J) :
    (MSym n J L → MSym n I J → Matrix L I ℂ) →ₗ[ℂ] Matrix L I ℂ where
  toFun W := mixD σ W a c
  map_add' U W := by
    rw [mixD, mixD, mixD, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply, smul_add]; abel
  map_smul' z W := by
    rw [mixD, mixD, Finset.smul_sum]
    simp only [Pi.smul_apply, RingHom.id_apply, smul_add, smul_comm z]

variable {R : ℝ} {x : V n}

theorem mixed_deriv (σ : Mix)
    (ha : ∀ d ∈ modePairs R, FiberC' a (ξ + offset σ.s σ.t d t))
    (hc : ∀ d ∈ modePairs R, FiberC' c (ξ + offset σ.u σ.v d t)) :
    HasDerivAt (fun h => mixedAt R σ h a c (x, ξ))
      (DMap σ a c (fun f g => mixedAt R σ t f g (x, ξ))) t := by
  have he : (fun (f : MSym n J L) (g : MSym n I J) => mixedAt R σ t f g (x, ξ)) =
      ∑ d ∈ modePairs R, osc (d.1+d.2) x • mixEntry σ d.1 d.2 ξ t := by
    funext f g
    simp only [Finset.sum_apply, Pi.smul_apply, mixedAt_sum]
  simp only [he]
  simp only [mixedAt_sum, map_sum, map_smul]
  exact HasDerivAt.fun_sum fun d hd =>
    (mixEntry_deriv σ d (ha d hd) (hc d hd)).const_smul (osc (d.1+d.2) x)

def monomialMix (σ : Mix) (z : PS n) (m : ℕ) (t : ℝ) (a : MSym n J L) (c : MSym n I J) :=
  t ^ m • mixTerm σ m a c z

theorem monomial_deriv (σ : Mix) (z : PS n) (m : ℕ) :
    HasDerivAt (fun h => monomialMix σ z (m+1) h a c)
      (DMap σ a c (monomialMix σ z m t)) t := by
  let W := mixIter σ m (fun (f : MSym n J L) (g : MSym n I J) => f z * g z)
  have he : monomialMix σ z m t = ((t^m : ℝ) : ℂ) • (m.factorial : ℂ)⁻¹ • W := by
    funext f g
    simp only [monomialMix, mixTerm, W, Pi.smul_apply, Complex.coe_smul]
  refine ((hasDerivAt_pow (m+1) t).smul_const (mixTerm σ (m+1) a c z)).congr_deriv ?_
  rw [he, map_smul, map_smul, mixTerm, mixIter_succ', Nat.factorial_succ,
    ← Complex.coe_smul, smul_smul, smul_smul]
  apply congrArg (· • DMap σ a c W)
  push_cast
  field_simp

def err (R : ℝ) (σ : Mix) (z : PS n) (m : ℕ) (t : ℝ) :
    MSym n J L → MSym n I J → Matrix L I ℂ :=
  (fun a c => mixedAt R σ t a c z) - ∑ j ∈ Finset.range m, monomialMix σ z j t

theorem err_deriv (σ : Mix)
    (ha : ∀ d ∈ modePairs R, FiberC' a (ξ + offset σ.s σ.t d t))
    (hc : ∀ d ∈ modePairs R, FiberC' c (ξ + offset σ.u σ.v d t)) (m : ℕ) :
    HasDerivAt (fun h => err R σ (x, ξ) (m+1) h a c)
      (mixD σ (err R σ (x, ξ) m t) a c) t := by
  change HasDerivAt _ (DMap σ a c _) t
  simp only [err, Pi.sub_apply, Finset.sum_apply, map_sub, map_sum]
  refine (mixed_deriv σ ha hc).sub ?_
  simp only [Finset.sum_range_succ']
  have he (h) : monomialMix σ (x, ξ) 0 h a c = mixTerm σ 0 a c (x, ξ) := by
    rw [monomialMix, pow_zero, one_smul]
  simp only [he]
  exact (HasDerivAt.fun_sum (u := Finset.range m) fun j _ =>
    monomial_deriv σ (x, ξ) j).add_const _

theorem err_one (σ : Mix) (z : PS n) (m : ℕ) :
    err R σ z m 1 a c = mixError R σ m a c z := by
  simp only [err, mixError, mixTaylor, mixed, Pi.sub_apply, Finset.sum_apply, monomialMix,
    one_pow, one_smul]

def reconstruction (R : ℝ) (a : MSym n J L) (x ξ : V n) :=
  ∑ k ∈ freqBall n (2*R), osc k x • xhat a k ξ

theorem err_zero (σ : Mix) (m : ℕ) :
    err R σ (x, ξ) (m+1) 0 a c =
      reconstruction R a x ξ * reconstruction R c x ξ - a (x, ξ) * c (x, ξ) := by
  simp only [err, mixedAt_sum, Pi.sub_apply, Finset.sum_apply, Finset.sum_range_succ',
    Pi.add_apply, monomialMix, pow_zero, pow_succ, mul_zero, zero_smul, one_smul,
    Finset.sum_const_zero, zero_add, mixTerm_zero, mixEntry, add_zero]
  simp only [reconstruction, modePairs, Matrix.sum_mul]
  simp only [Matrix.mul_sum, Finset.sum_product]
  simp only [Matrix.smul_mul]
  simp only [Matrix.mul_smul, smul_smul, osc_add]

end

/-! ## Initial value -/

section

variable [Freq] {q : Hy ℝ} {x ξ : Hy (V n)}

theorem recovery {f : Hy (V n → ℂ)} (hf : TReg f) {S : Hy (Finset (Λ n))}
    (hs : ∀ k : Hy (Λ n), ¬ Tiny ‖analyze f k‖ → Ev (k ∈ S)) (x : Hy (V n)) :
    Tiny ‖(∑ k ∈ S, osc k x * analyze f k) - f x‖ := by
  have h := (hf.soft.tail (S := S) hs).synth.jnorm 0 x
  simp only [jnorm_zero] at h
  refine (tiny_iff_little.mpr h).of_eq (hf.synth_analyze.mono fun he => ?_)
  rw [norm_sub_rev, ← synth_proj]
  congr 1
  rw [eq_sub_iff_add_eq, add_comm, ← Pi.add_apply, ← map_add, projOp_add_compl, he]

variable [Fintype I] [Fintype J]

theorem tiny_reconstruction {a : Hy (MSym n I J)} (ha : SymReg q a)
    (hq : Scale q) (hξ : ‖ξ‖ ≲ K) (x : Hy (V n)) :
    Tiny ‖reconstruction K a x ξ - a (x, ξ)‖ := by
  refine tiny_iff_little.mpr (of_matrix fun j i => tiny_iff_little.mp ?_)
  simp only [reconstruction, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, xhat_entry]
  have hf : Low q (fun y => a (y, ξ) j i) :=
    (low_x ha hq hξ).map (Matrix.entryLinearMap ℝ ℂ j i).toContinuousLinearMap
  exact recovery hf.reg (fun k h =>
    (le_cap ((hf.safe hq).spect (spect_complex.mpr (.inl h)))).mono fun h =>
      mem_freqBall.mpr (by linarith [norm_nonneg (freq k)])) x

variable [Fintype L]

theorem tiny_mmul {X X' : Hy (Matrix L J ℂ)} {Y Y' : Hy (Matrix J I ℂ)}
    (hX : Tiny ‖X' - X‖) (hY : Tiny ‖Y' - Y‖)
    (hx : ‖X‖ ≲[poly] 1) (hy : ‖Y‖ ≲[poly] 1) :
    Tiny ‖X' * Y' - X * Y‖ := by
  have hy' : ‖Y'‖ ≲[poly] 1 :=
    .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (by
      intro; rw [norm_sub_rev]; exact norm_le_norm_add_norm_sub ..)))
      (hy.add (show ‖Y' - Y‖ ≲[poly] 1 by fgrow [hY]))
  refine tiny_trans (y := X * Y') ?_ ?_
  · simp only [← Matrix.sub_mul]
    exact (hX.mul_right hy').of_bound (poly.of_bound (norm_mmul ..))
  · simp only [← Matrix.mul_sub]
    exact (hY.mul_left hx).of_bound (poly.of_bound (norm_mmul ..))

theorem tiny_initial {a : Hy (MSym n J L)} {g : Hy (MSym n I J)}
    (ha : SymReg q a) (hg : SymReg q g) (hq : Scale q)
    (hξ : ‖ξ‖ ≲ K) (σ : Mix) (m : ℕ) :
    Tiny ‖err K σ (x, ξ) (m+1) 0 a g‖ := by
  simp only [err_zero]
  exact tiny_mmul (tiny_reconstruction ha hq hξ x) (tiny_reconstruction hg hq hξ x)
    ((low_x ha hq hξ).reg.val x) ((low_x hg hq hξ).reg.val x)

end

/-! ## Taylor gain -/

open Set

section

variable {E : Type*} [NormedAddCommGroup E]
  {b : Budget} {A h : Hy ℝ}

theorem nadd {x y : Hy E} (hx : ‖x‖ ≲[b] A) (hy : ‖y‖ ≲[b] A) :
    ‖x + y‖ ≲[b] A :=
  .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_add_le ..))) (hx.add hy)

theorem nsum' {ι : Type*} [Fintype ι] {x : Hy (ι → E)} (hx : ∀ i, ‖x i‖ ≲[b] A) :
    ‖∑ i, x i‖ ≲[b] A :=
  .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_sum_le ..)))
    (sum_bound fun i _ => hx i)

theorem nsmul' [NormedSpace ℂ E] {x : Hy E} (c : ℂ) (hx : ‖x‖ ≲[b] A) :
    ‖c • x‖ ≲[b] A := by
  simp only [norm_smul]; fgrow [hx]

theorem unit_bound (hh : Ev (h ∈ Icc 0 1)) : h ≲ 1 :=
  .of_le (hh.mono fun h => h.1) (hh.mono fun h => h.2)

theorem unit_mv [NormedSpace ℝ E] {f g : Hy (ℝ → E)}
    (hd : Ev (∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (g t) t))
    (h0 : ‖f 0‖ ≲[b] A)
    (hg : ∀ t : Hy ℝ, Ev (t ∈ Icc 0 1) → ‖g t‖ ≲[b] A)
    (hh : Ev (h ∈ Icc 0 1)) : ‖f h‖ ≲[b] A := by
  suffices ‖f h - f 0‖ ≲[b] A by simpa only [sub_add_cancel] using nadd this h0
  obtain ⟨C, hc, hp, hu⟩ := b.uniform (· ∈ Icc (0 : ℝ) 1) (fun t => ‖g t‖) (fun _ => A) hg
  simp only [abs_norm] at hu
  refine ⟨C, hc, hp, ?_⟩
  filter_upwards [hd, hh, hp, hu] with _ hd hh hp hu
  have hz := (convex_Icc ..).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hd t ht).hasDerivWithinAt) hu (left_mem_Icc.mpr zero_le_one) hh
  rw [sub_zero, Real.norm_of_nonneg hh.1] at hz
  rw [abs_norm]
  exact hz.trans (mul_le_of_le_one_right (by positivity) hh.2)

end

section

variable [Freq] [Fintype I] [Fintype J]
  {q h : Hy ℝ} {x ξ : Hy (V n)}

theorem fiberC {a : Hy (MSym n I J)} (ha : SymReg q a) (hq : Scale q) (hξ : ‖ξ‖ ≲ K) :
    Ev (FiberC a ξ) := by
  obtain ⟨_, _, hr⟩ := ha.reg
  have hc : Ev (∀ x, ContDiffAt ℝ 1 a (x, ξ)) :=
    ev_forall.mpr fun x => by simpa using (hr x ξ hξ).cd ev_one_ne hq.tame.nz 1
  exact (ha.per.and hc).mono fun h => ⟨h.1 _, h.2⟩

theorem fiber_offset {a : Hy (MSym n I J)} (ha : SymReg q a)
    (hq : Scale q) (hξ : ‖ξ‖ ≲ K) (hh : Ev (h ∈ Icc 0 1)) (s t : ℝ) :
    Ev (∀ d ∈ modePairs K, FiberC' a (ξ + offset s t d h)) := by
  refine ev_forall.mpr fun d => ev_imp.mpr fun hd => ?_
  have he := shifted hξ hd (unit_bound hh) s t
  have hc : Ev (∀ i, FiberC (pξ i a) (ξ + offset s t d h)) :=
    Filter.eventually_all.mpr fun i => fiberC (ha.pξ hq i) hq he
  exact ((fiberC ha hq he).and hc).mono fun h => ⟨h.1, h.2⟩

variable [Fintype L] {p A B t : Hy ℝ}
  {a : Hy (ℝ → MSym n J L)} {g : Hy (ℝ → MSym n I J)}

theorem err_value (hp : Gap p q) (hξ : ‖ξ‖ ≲ K)
    (ha : LocalBand p q A a t ξ) (hg : LocalBand p q B g t ξ) (σ : Mix) (m : ℕ)
    (hh : Ev (h ∈ Icc 0 1)) :
    ‖err K σ (x, ξ) m h (a t) (g t)‖ ≲ₛ count n * (A * B) * (q/p)^m := by
  induction m generalizing a g A B h with
  | zero =>
    simp only [err, Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, mul_one]
    exact (crude ha hg hp hξ σ (unit_bound hh)).val
  | succ m ih =>
    have ra := ha.reg.here.slice
    have rg := hg.reg.here.slice
    refine unit_mv (f := fun h => err K σ (x, ξ) (m+1) h (a t) (g t))
      (g := fun h => mixD σ (err K σ (x, ξ) m h) (a t) (g t)) ?_ ?_ ?_ hh
    · exact ev_forall.mpr fun u => ev_imp.mpr fun hu =>
        ((fiber_offset ra hp.slow hξ hu σ.s σ.t).and
        (fiber_offset rg hp.slow hξ hu σ.u σ.v)).mono fun h => err_deriv σ h.1 h.2 m
    · exact (tiny_initial ra rg hp.slow hξ σ m).small ((count_tame.mul
        (ha.tame.mul hg.tame)).mul ((hp.slow.tame.div hp.freq.tame).pow _))
    intro u hu
    simp only [mixD, pow_succ]
    refine nsum' fun i => nadd (nadd (nadd (nsmul' _ ?_) (nsmul' _ ?_)) (nsmul' _ ?_)) (nsmul' _ ?_)
    · exact (ih ((ha.pξ hp i).px hp i) hg hu).trans (by fgrow [])
    · exact (ih (ha.pξ hp i) (hg.px hp i) hu).trans (by fgrow [])
    · exact (ih (ha.px hp i) (hg.pξ hp i) hu).trans (by fgrow [])
    · exact (ih ha ((hg.pξ hp i).px hp i) hu).trans (by fgrow [])

variable (hp : Gap p q) (hξ : ‖ξ‖ ≲ K)
  (ha : LocalBand p q A a t ξ) (hg : LocalBand p q B g t ξ) (σ : Mix) (m : ℕ)

include hp hξ ha hg

/-- Spend arbitrarily many extra orders to recover the mode-counting loss. -/
theorem sharp_value :
    ‖mixError K σ m (a t) (g t) (x, ξ)‖ ≲ₛ A * B * (q/p)^m := by
  obtain ⟨k, hk⟩ := pow_damp hp.ratio (count_tame (n := n)).1 ev_one_ne
  have H : ‖mixError K σ (m+k) (a t) (g t) (x, ξ)‖ ≲ₛ A * B * (q/p)^m := by
    simp only [← err_one]
    exact (err_value hp hξ ha hg σ _ (.of_forall (right_mem_Icc.mpr zero_le_one))).trans (by
      simp only [pow_add]; fgrow [hk])
  clear hk
  induction k with
  | zero => exact H
  | succ k ih =>
    apply ih
    simp only [← Nat.add_assoc, mixError_succ, Pi.sub_apply] at H
    have hr := (term_good (x := x) ha hg hp σ (m+k)).val
    simp only [pow_add] at hr
    have hk : (q/p)^k ≲ₛ 1 := by simpa using hp.ratio.bound.pow k
    simpa only [sub_add_cancel] using nadd H (hr.trans (by fgrow [hk]))

theorem sharp_jet :
    TGoodAt subpow q p q (A * B * (q/p)^m)
      (fun s => mixError K σ m (a s) (g s)) t x ξ := by
  refine phase_upgrade hp.freq.tame (A := count n * (A * B)) ?_ ?_
  · fgrow [(count_tame (n := n)), ((hp.slow.tame.div hp.freq.tame).pow m)]
  intro s _ η hs _ hη
  have hη' := cap_halo hp.freq hξ hη
  exact ⟨crude_error (ha.shift hs hη) (hg.shift hs hη) hp hη' σ m,
    sharp_value hp hη' (ha.shift hs hη) (hg.shift hs hη) σ m⟩

theorem taylor_near :
    TBandNear p q (A * B * (q/p)^m)
      (fun s => mixError K σ m (a s) (g s)) t ξ :=
  fun _ _ hη => sharp_jet hp (cap_halo hp.freq hξ hη) (ha.shift now hη) (hg.shift now hη) σ m

end

end HardProof

theorem makeHardAPI : HardAPI where
  op_crude := HardProof.op_crude
  mat_visible := fun ha hq θ => fun {k l j i} hv =>
    HardProof.mat_visible' ha hq θ (k := (k, j)) (l := (l, i)) hv
  act_reg := HardProof.act_reg
  act_spect := HardProof.act_spect
  act_left_mode := fun ha hq hk => HardProof.act_left_mode ha hq hk
  act_right_coeff := fun ha hq hf => HardProof.act_right_coeff ha hq hf
  act_position := HardProof.act_position
  pos_act_left := HardProof.pos_act_left
  act_diff := HardProof.act_diff
  pd_act := HardProof.pd_act
  act_left_pd := fun a => fun {_} hf => HardProof.act_left_pd a hf
  low_vsynth := HardProof.low_vsynth
  act_joint_reg := HardProof.act_joint_reg
  act_joint := fun ha hq θ => HardProof.act_joint ha hq θ
  op_reorder := HardProof.op_reorder
  act_comp := fun ha hg hq r t h =>
    HardProof.act_comp ha hg hq r t h
      ((HardProof.tmixed_reg (t := 0) (fun _ _ => ha.extend) (fun _ _ => hg.extend) hq _).slice)
  tmixed_reg := HardProof.tmixed_reg
  taylor_near := fun ha hg hp hA hB hξ ha' hg' =>
    HardProof.taylor_near hp hξ ⟨ha, ha', hA⟩ ⟨hg, hg', hB⟩
  mixed_concentrated := HardProof.mixed_concentrated
  mixTerm_concentrated := HardProof.mixTerm_concentrated
  dustOp_of_mat := HardProof.dustOp_of_mat
  op_dust := HardProof.op_dust
  op_comp_dust := HardProof.op_comp_dust

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.makeHardAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat
