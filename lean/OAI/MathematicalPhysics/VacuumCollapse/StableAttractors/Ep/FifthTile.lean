module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthRefTime
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Rims -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHSum
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewFog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotUniform

/-!
# Tiling in time

Throughout the axis we add up fields indexed by all epochs. Often the
fields are not compactly supported but are negligible unless their epoch
is within `O(log K)` of the time of observation. We use a smooth cutoff
which is invisible in this regime.

Main point: the resulting field retains estimates (`tile_band`),
and we may compute it in powers by a plain sum over a suitable set
of epochs, even when taking derivatives on regular views.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false
open scoped Accelerate FastAdditive
noncomputable section

variable [Epoch]

@[expose] public def tileRadius : ℋ ℝ := 1 + (Real.log K.val)^2

/-- Epoch indices within `3 * tileRadius`. -/
public def tiles : ℋ (ℝ → Finset ℤ) := fun t =>
  Finset.Icc ⌈(t - 3 * tileRadius) / Δ⌉ ⌊(t + 3 * tileRadius) / Δ⌋

/-- Soft cutoff at radius `tileRadius`. -/
public def tileWeight : ℋ (ℝ → ℝ) :=
  fun t => fog {x : X 4 | |x 0| ≤ tileRadius} 0.5 (fun _ => t)

@[expose] public section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Add fields through all epochs, with a soft cutoff which is invisible at
macroscopic times. -/
def tile [Cur] (f : ℤ → X 4 → E) (x : X 4) : E :=
  ∑ i ∈ tiles (x 0), tileWeight (x 0 - mark i) • f i x

/-- Field negligible unless near specified epoch. Ignores view weights. -/
def ByEpoch (d : View K (X 4)) (i : ℋ ℤ) (f : ℋ (X 4 → E)) : Prop :=
  ∀ x : ℋ (X 4), d.has x →
    ¬ordinary.Dom (x 0 - mark i) (Real.log K.val) → K.Negl (f x)

end

public section
open Filter Topology

omit [Epoch] in
private lemma radius [Cur] : 1 ≤ tileRadius :=
  le_add_of_nonneg_right (sq_nonneg _)

theorem mem_tiles [Cur] (i : ℤ) (t : ℝ) : i ∈ tiles t ↔ |t - mark i| ≤ 3 * tileRadius := by
  rw [tiles, Finset.mem_Icc, Int.ceil_le, Int.le_floor, div_le_iff₀ Δ_pos,
      le_div_iff₀ Δ_pos, mark, abs_le]
  constructor <;> rintro ⟨h, g⟩ <;> constructor <;> linarith

theorem tiles_card (t : ℋ ℝ) : K.Bd 0 (Nat.cast (R := ℝ) (tiles t).card) := by
  have hr : K.Bd 0 tileRadius := by
    refine (K.const_bd _).add ?_
    simpa using K.log_mag.bd.pow 2
  have hn : K.Bd 0 (1 + 6 / Δ * tileRadius) :=
    (K.const_bd _).add (by simpa using (K.const_bd (6 / Δ)).mul hr)
  refine hn.mono_left ?_
  evt []
  rw [tiles, Int.card_Icc, Real.norm_natCast, Real.norm_eq_abs]
  refine le_trans ?_ (le_abs_self _)
  rw [← Int.cast_natCast, Int.toNat_eq_max]
  push_cast
  apply max_le
  · calc
      _ ≤ (t+3*tileRadius)/Δ + 1 - (t-3*tileRadius)/Δ :=
        sub_le_sub (add_le_add_left (Int.floor_le _) _) (Int.le_ceil _)
      _ = _ := by ring
  · have : 0 < tileRadius := lt_of_lt_of_le one_pos radius
    have := Δ_pos
    positivity

omit [Epoch] in
theorem le_tileRadius {t : ℋ ℝ} (h : ordinary.Dom t (Real.log K.val)) :
    Ev (|t| ≤ tileRadius) := by
  obtain ⟨c, h⟩ := h
  have hl : Ev (c ≤ Real.log K.val) := K.log_tendsto.eventually (eventually_ge_atTop c)
  evt [h, hl]
  rw [abs_of_pos (Real.log_pos K.one_lt)] at h
  exact h.trans ((mul_le_mul_of_nonneg_right hl (Real.log_pos K.one_lt).le).trans
    (by rw [tileRadius, sq]; exact le_add_of_nonneg_left zero_le_one))

theorem mem_tiles_of_dom {i : ℋ ℤ} {t : ℋ ℝ}
    (h : ordinary.Dom (t - mark i) (Real.log K.val)) : Ev (i ∈ tiles t) := by
  evt [le_tileRadius h] with ht
  exact (mem_tiles ..).mpr (by linarith [radius])

omit [Epoch] in
theorem tileWeight_one [Cur] {t : ℝ} (h : |t| ≤ tileRadius) : tileWeight t = 1 :=
  fog_of_mem (by norm_num) h

omit [Epoch] in
theorem tileWeight_zero [Cur] {t : ℝ} (h : 2 * tileRadius ≤ |t|) : tileWeight t = 0 := by
  refine fog_eq_zero (by norm_num) ?_
  intro y hy
  change |y 0| ≤ tileRadius at hy
  refine le_trans ?_ (dist_le_pi_dist _ _ 0)
  change 2 * 0.5 ≤ dist t (y 0)
  have hh := dist_triangle t (y 0) 0
  simp only [dist_zero_right, Real.norm_eq_abs] at hh
  linarith [radius]

omit [Epoch] in
theorem tileWeight_band (c : ℋ ℝ) :
    (View.all K (X 4)).Band 0 0 0 (fun x => tileWeight (x 0 - c)) := by
  have he : ∀ [Cur], (fun x : X 4 => tileWeight (x 0 - c)) =
      fog {x : X 4 | |x 0 - c| ≤ tileRadius} 0.5 := by
    intro _
    funext x
    refine fog_shift_eq (by norm_num) ?_
    intro z _
    simp only [Set.mem_ofPred, Pi.add_apply, sub_add_eq_add_sub]
  rw [show (fun [Cur] (x : X 4) => tileWeight (x 0 - c)) =
    (fun [Cur] => fog _ _) from funext (fun _ => he)]
  refine fog_band (Ev.all (by norm_num)) ?_ _
  simpa using (K.const_mag (x := (0.5 : ℝ)) (by norm_num)).lo

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem tile_split [Cur] (s : Finset ℤ) (f : ℤ → X 4 → E) (x : X 4) :
    tile f x =
      ∑ i ∈ tiles (x 0) \ s, tileWeight (x 0 - mark i) • f i x +
      ∑ i ∈ s, tileWeight (x 0 - mark i) • f i x := by
  rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_self_eq_union]
  symm
  refine Finset.sum_union_eq_left fun i _ hi => ?_
  rw [mem_tiles] at hi
  rw [tileWeight_zero (by linarith [radius]), zero_smul]

theorem tile_local [Cur] (f : ℤ → X 4 → E) (x : X 4) (t : ℝ)
    (h : |x 0 - t| ≤ tileRadius) :
    tile f x = ∑ i ∈ tiles t, tileWeight (x 0 - mark i) • f i x := by
  rw [tile_split (tiles t), Finset.sum_eq_zero, zero_add]
  intro i hi
  have hi' := (Finset.mem_sdiff.mp hi).2
  rw [mem_tiles] at hi'
  rw [abs_sub_comm] at h
  rw [tileWeight_zero (by linarith [abs_sub_le t (x 0) (mark i)]), zero_smul]

theorem tile_shift [Cur] (f : ℤ → X 4 → E) (x : X 4) (i : ℤ) :
    tile f (x + X.cons (mark i) 0) =
      tile (fun j z => f (j+i) (z + X.cons (mark i) 0)) x := by
  symm
  apply Finset.sum_equiv (Equiv.addRight i)
  · simp [mem_tiles, X.cons]
  · simp [X.cons]

theorem tile_add [Cur] (f g : ℤ → X 4 → E) : tile (f + g) = tile f + tile g := by
  funext x; simp [tile, smul_add, Finset.sum_add_distrib]

theorem tile_sub [Cur] (f g : ℤ → X 4 → E) : tile (f - g) = tile f - tile g := by
  funext x; simp [tile, smul_sub, Finset.sum_sub_distrib]

theorem tile_smul [Cur] (a : ℝ) (f : ℤ → X 4 → E) : tile (a • f) = a • tile f := by
  funext x; simp [tile, Finset.smul_sum, smul_comm a]

private lemma tile_low {d : View K (X 4)} {f : ℋ (ℤ → X 4 → E)} {n : ℕ} {b : ℝ}
    (h : ∀ i : ℋ ℤ, d.Low n b (f i)) : d.Low n b (tile f) := by
  intro x hx
  have hl (i : ℋ ℤ) : d.Low n b (fun y => tileWeight (y 0 - mark i) • f i y) := by
    simpa using (h i).smul_left ((tileWeight_band (mark i) n).restrict d.bare_sub_all)
  have hs : d.Low n b (fun y => ∑ i ∈ tiles (x 0), tileWeight (y 0 - mark i) • f i y) := by
    rw [← add_zero b]
    exact View.Low.hsum (tiles_card _) (fun i _ => hl i)
  refine (hs x hx).congr ?_
  evt []
  filter_upwards [Metric.ball_mem_nhds x (show (0 : ℝ) < 1 by norm_num)] with y hy
  exact tile_local _ _ _ ((dist_le_pi_dist y x 0).trans ((le_of_lt hy).trans radius))

variable {d : View K (X 4)} {f g : ℋ (ℤ → X 4 → E)}

theorem tile_band {n : ℕ} {x y : ℝ} (h : ∀ i : ℋ ℤ, d.Band n x y (f i)) :
    d.Band n x y (tile f) :=
  fun _ => tile_low fun i => h i _

theorem tile_null (h : ∀ i : ℋ ℤ, d.Null (f i)) : d.Null (tile f) :=
  fun _ _ => tile_low fun i => h i _ _

theorem tile_plot {m : PlotKind} {F : ℋ (ℝ → ℤ → X 4 → E)}
    (h : ∀ i : ℋ ℤ, d.Plot m (fun t => F t i)) :
    d.Plot m (fun t => tile (F t)) := by
  intro x hx
  apply Scale.Plot.hsum (tiles_card (x 0))
  intro i _
  exact (Scale.Plot.const_bd ((tileWeight_band (mark i)).bd.all_val x)).smul (h i x hx)

private lemma negligible {x : ℋ (X 4)} {i : ℋ ℤ} {u : ℋ E} (h : K.Negl u) :
    K.Negl (tileWeight (x 0 - mark i) • u) := by
  intro b
  simpa using ((tileWeight_band (mark i)).bd.all_val x).smul (h b)

theorem tile_agrees {τ : RefTime}
    (h : ∀ i : ℋ ℤ, τ.Agrees d (f i) (g (i + τ.epochs))) :
    τ.Agrees d (tile f) (tile g) := by
  intro x hx ht
  have hn : K.Negl (∑ i ∈ tiles (x 0), tileWeight (x 0 - mark i) •
      (f i x - g (i + τ.epochs) (x + τ.offset))) :=
    .hsum (tiles_card _).modt fun i _ => negligible (h i x hx ht)
  refine hn.congr ?_
  evt []
  unfold RefTime.offset RefTime.seconds
  rw [tile_shift]
  simp only [tile, smul_sub, Finset.sum_sub_distrib]

variable {x : ℋ (X 4)}

theorem tile_eq_on {s : ℋ (Finset ℤ)}
    (hcard : K.Bd 0 (Nat.cast (R := ℝ) s.card))
    (hs : ∀ i : ℋ ℤ, ordinary.Dom (x 0 - mark i) (Real.log K.val) → Ev (i ∈ s))
    (h : ∀ i : ℋ ℤ, ¬ordinary.Dom (x 0 - mark i) (Real.log K.val) → K.Negl (f i x)) :
    K.Negl (tile f x - ∑ i ∈ s, f i x) := by
  have hc : K.Bd 0 (Nat.cast (R := ℝ) (tiles (x 0) \ s).card) := by
    refine (tiles_card (x 0)).mono_left ?_
    evt []
    rw [Real.norm_natCast, Real.norm_natCast, Nat.cast_le]
    exact Finset.card_le_card Finset.sdiff_subset
  have h1 : K.Negl (∑ i ∈ tiles (x 0) \ s, tileWeight (x 0 - mark i) • f i x) := by
    refine .hsum hc.modt fun i hi => negligible (h i fun hd => ?_)
    obtain ⟨_, hi, hs⟩ := (hi.and (hs i hd)).exists
    exact (Finset.mem_sdiff.mp hi).2 hs
  have h2 : K.Negl (∑ i ∈ s, (tileWeight (x 0 - mark i) • f i x - f i x)) := by
    refine .hsum hcard.modt fun i _ => ?_
    by_cases hi : ordinary.Dom (x 0 - mark i) (Real.log K.val)
    · refine Scale.Negl.zero.congr ?_
      evt [le_tileRadius hi] with hj
      rw [tileWeight_one hj, one_smul, sub_self]
    · exact (negligible (h i hi)).sub (h i hi)
  refine (h1.add h2).congr ?_
  evt []
  rw [tile_split s, add_sub_assoc, Finset.sum_sub_distrib]

theorem tile_eq (h : ∀ i : ℋ ℤ, ByEpoch d i (f i)) (hx : d.has x) :
    K.Negl (tile f x - ∑ i ∈ tiles (x 0), f i x) :=
  tile_eq_on (tiles_card _) (fun _ => mem_tiles_of_dom) fun i => h i x hx

variable {n : ℕ} {z b : ℝ}

theorem tile_pds_on {s : ℋ (Finset ℤ)}
    (hcard : K.Bd 0 (Nat.cast (R := ℝ) s.card))
    (hs : ∀ i : ℋ ℤ, ordinary.Dom (x 0 - mark i) (Real.log K.val) → Ev (i ∈ s))
    (hr : d.bare.Reg z)
    (hb : ∀ i : ℋ ℤ, d.bare.Band n z b (f i))
    (h : ∀ i : ℋ ℤ, ByEpoch d i (f i)) (hx : d.has x)
    (w : List (Fin 4)) :
    K.Negl (pds w (tile f) x - ∑ i ∈ s, pds w (f i) x) := /-impl-/ by
  let g : ℋ (X 4 → E) := fun y => ∑ i ∈ s, f i y
  have hg : d.bare.Band n z (b + 0) g := .hsum hcard fun i _ => hb i
  have ht := tile_band hb
  have hp : K.Negl (pds w (fun y => tile f y - g y) x) := by
    refine hr.local_negl 1 (ht.cap.sub hg.cap) hx ?_ w
    intro y hy hyx
    refine tile_eq_on hcard (fun i hi => hs i ?_) (fun i => h i y hy)
    have hxy : ordinary.Dom (y 0 - x 0) (Real.log K.val) := by
      refine .of_le ?_
      evt [hyx.ev_lt K.log_mag.lo (by norm_num)] with hlt
      exact (norm_le_pi_norm (y-x) 0).trans hlt.le
    exact (hi.sub hxy).congr (Ev.all (by intro; abel))
  refine hp.congr ?_
  have hf : Ev (∀ i, CAt w.length (f i) x) :=
    Ev.forall_iff.mpr fun i => (hb i).uc x hx _ le_top
  evt [ht.uc x hx w.length le_top, hg.uc x hx w.length le_top, hf] with ht hg hf
  rw [pds_sub w ht hg]
  rw [← pds_sum w (fun i _ => hf i)]

theorem tile_pds
    (hr : d.bare.Reg z)
    (hb : ∀ i : ℋ ℤ, d.bare.Band n z b (f i))
    (h : ∀ i : ℋ ℤ, ByEpoch d i (f i)) (hx : d.has x)
    (w : List (Fin 4)) :
    K.Negl (pds w (tile f) x - ∑ i ∈ tiles (x 0), pds w (f i) x) :=
  tile_pds_on (tiles_card _) (fun _ => mem_tiles_of_dom) hr hb h hx w

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
