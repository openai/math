module
import Mathlib.Analysis.Real.Pi.Bounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Roll.Coord -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tile -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.BandT -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Core -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Stat.ToneBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPartialScale -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSupported -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDSupport -- internal

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Beam.HalfCylinder
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Coordinate change API

We use the tile transfer lemma between the cylinder zone and a
touching annulus: both maps have subpower derivatives on the
intersection, so pulling through this coordinate change with
both cutoffs preserves band; and time slices are respected, so
it preserves tones. To view a field on a given cylinder we first
localize into a subpower number of annuli (relative scale indices
in `cover`, by `Roll.mem_patches`); conversely assembling and
localizing to an annulus involves only that many cylinders.
The stroke calculus follows from chain and product rules.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First

open scoped Accelerate FastAdditive

public section
noncomputable section
set_option autoImplicit false

open Filter Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Beam
open scoped Dominance StableAttractors.Price

open Roll

section Tile

variable {d : ℕ}

theorem torCell_cube (x : X d) : torCell x ∈ Torus.cube d := /-impl-/
  Torus.Fold.rep_mem _

theorem torCell_eq {x : X d} (hx : x ∈ Torus.cube d) : torCell x = x := /-impl-/
  Torus.Fold.rep_of_mem hx

theorem torCell_per : Torus.Per (torCell (d := d)) := /-impl-/
  Torus.Fold.per_rep

/-- Local tiling formula uniform over any family with fixed support radius. -/
theorem torCell_local {b : ℝ} (hb : b < Real.pi) (x : X d) :
    ∀ᶠ y in 𝓝 x, torCell y = y + (torCell x - x) ∨
      (b < ‖torCell y‖ ∧ b < ‖y + (torCell x - x)‖) := /-impl-/
  Tile.rep_local hb x

theorem tile_per (f : X d → E) : Torus.Per (tile f) := /-impl-/
  fun x k => congrArg f (torCell_per x k)

theorem tile_eq (f : X d → E) {x : X d} (hx : x ∈ Torus.cube d) : tile f x = f x := /-impl-/
  congrArg f (torCell_eq hx)

theorem contDiff_tile {f : X d → E} (hs : ∀ x ∈ tsupport f, ‖x‖ < Real.pi) (n : ℕ) :
    ContDiff ℝ n (tile f) ↔ ContDiff ℝ n f := /-impl-/ by
  constructor
  · intro h
    refine contDiff_of_tsupport fun x hx => h.contDiffAt.congr_of_eventuallyEq ?_
    exact (continuous_norm.continuousAt.eventually (gt_mem_nhds (hs x hx))).mono
      (fun y hy => (tile_eq f (Torus.mem_cube_of_lt hy)).symm)
  · intro h
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    exact (h.comp (contDiff_id.add contDiff_const)).contDiffAt.congr_of_eventuallyEq
      (Tile.Box.near hs x)

theorem tile_local {f : X d → E} (hs : ∀ x ∈ tsupport f, ‖x‖ < Real.pi) (x : X d) :
    tile f =ᶠ[𝓝 x] (fun y => f (y + (torCell x - x))) := /-impl-/
  Tile.Box.near hs x

theorem fderiv_tile {f : X d → E} (hs : ∀ x ∈ tsupport f, ‖x‖ < Real.pi) (x : X d) :
    fderiv ℝ (tile f) x = fderiv ℝ f (torCell x) := /-impl-/ by
  rw [(tile_local hs x).fderiv_eq, fderiv_comp_add_right]
  simp

theorem sym_tile {G : Gauge} {f : ℋ (X d → E)}
    (hs : Ev (∀ x ∈ tsupport f, ‖x‖ < Real.pi)) {x : ℋ (X d)}
    {w : ℋ (Fin d → ℝ)} {r : ℋ ℝ} (h : G.Sym ⊤ f (torCell x) w r) :
    G.Sym ⊤ (tile f) x w r := /-impl-/
  Tile.sym_rep hs h

end Tile

section

variable [Trial]

theorem continuous_assemble (n : ℕ) :
    Continuous (assemble (E := E) n) := /-impl-/ by
  refine continuous_pi fun x => ?_
  change Continuous (fun f : ℤ → X 4 → E =>
    ∑ i ∈ patches x, zone n (atPatch i x) • f i (atPatch i x))
  fun_prop

theorem continuous_view (n : ℕ) (i : ℤ) :
    Continuous (view (E := E) n i) := /-impl-/ by
  refine continuous_pi fun x => ?_
  exact continuous_const.smul (continuous_apply _)

/-! ## Stroke calculus -/

theorem stroke_nil (ε : ℝ) (f : X 4 → E) : stroke ε [] f = f := /-impl-/ by
  funext z
  simp [stroke, pds_nil, back_pun]

-- begin internal

private lemma pun_dir (z : X 4) (a : Fin 4) :
    fderiv ℝ pun z (dir a z) = S (z 0) • axis (X 4) a := by
  rw [fderiv_pun]
  congr 1
  unfold dir
  split
  · subst a
    funext j
    cases j using Fin.cases <;> simp [c_pos.ne']
    ring
  · rename_i h
    have : axis (X 4) a 0 = 0 := by simp [Ne.symm h]
    simp only [this, mul_zero, zero_smul, add_zero]
    exact this ▸ X.cons_tail _

omit [Trial] in
private lemma timeD (z : X 4) {f : ℝ → E} {f' : E} (hf : HasDerivAt f f' (z 0)) :
    HasFDerivAt (fun y : X 4 => f (y 0)) ((ContinuousLinearMap.proj (R := ℝ) 0).smulRight f') z := by
  let L : X 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  exact hf.hasFDerivAt.comp (f := L) z L.hasFDerivAt

/-- Undo the prefactor derivative via `ink`'s subtracted term, then use `pun_dir`. -/
private lemma ink_chain (ε : ℝ) (a : Fin 4) (n : ℕ) {z : X 4} {f : X 4 → E}
    (hf : DifferentiableAt ℝ f (pun z)) :
    ink ε a n (fun y => (ε * S (y 0)) ^ n • f (pun y)) z =
      (ε * S (z 0)) ^ (n+1) • pd a f (pun z) := by
  have h : HasDerivAt (fun t => (ε * S t) ^ n)
      ((C (z 0)*n)*(ε * S (z 0)) ^ n) (z 0) := by
    refine (((S_deriv (z 0)).const_mul ε).pow n).congr_deriv ?_
    cases n with
    | zero => simp
    | succ n => simp; ring
  have dp := pun_contDiff.differentiable (by decide) z
  have df : DifferentiableAt ℝ (fun y => f (pun y)) z := hf.comp z dp
  rw [ink, fderiv_fun_smul (timeD z h).differentiableAt df, fderiv_fun_comp z hf dp, (timeD z h).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, pun_dir, map_smul,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, pd]
  module

-- end internal

theorem stroke_cons (ε : ℝ) (a : Fin 4) (w : List (Fin 4))
    {f : X 4 → E} {z : X 4} (hf : CAt (w.length + 1) f z) :
    stroke ε (a :: w) f z = ink ε a w.length (stroke ε w f) z := /-impl-/ by
  have hb : CAt (w.length + 1) (f ∘ back) (pun z) := by
    refine ContDiffAt.comp _ ?_ (back_contDiff.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
    rwa [back_pun]
  exact (ink_chain ε a w.length (hb.pds w (l := 1) (by rw [add_comm])).diff1).symm

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

omit [Trial] in
theorem contDiff_cast {k : WithTop ℕ∞} {M : ℕ} {b : Slot M → X 4 → E} {v : Track M}
    (hb : ∀ i, ContDiff ℝ k (b i)) (hv : ContDiff ℝ k v) :
    ContDiff ℝ k (castRow b v) := /-impl-/ by
  rw [castRow_run]
  exact ContDiff.sum fun i _ =>
    ((contDiff_pi.mp hv i).comp (contDiff_apply ..)).smul (hb i)

-- begin internal

section
open scoped Est
variable {z : X 4} {k : ℕ∞}

private lemma cat_C (z : X 4) : CAt k (fun y : X 4 => C (y 0)) z := by
  unfold C CAt
  simp only [Real.tanh_eq_sinh_div_cosh]
  fun_prop (disch := exact (Real.cosh_pos _).ne')

private lemma cat_dir (a : Fin 4) (z : X 4) : CAt k (dir a) z := by
  unfold dir
  by_cases h : a = 0
  · simp only [ite_eq_left h]
    est [cat_C (k := k) z]
  · simp only [ite_eq_right h]
    est

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
private lemma cat_ink (ε : ℝ) (a : Fin 4) (n : ℕ) {f : X 4 → E} (hf : CAt (k+1) f z) :
    CAt k (ink ε a n f) z := by
  have hd : CAt k (fderiv ℝ f) z := hf.fderiv_right (by simp)
  unfold ink
  est [cat_dir (k := k) a z, cat_C (k := k) z]

variable {M : ℕ} {g : Gen M} {b : Slot M → X 4 → E} {v : Track M}

private lemma cat_stamp (ε : ℝ) (w : List (Fin 4))
    (hg : CAt (k+w.length) g (z 0)) (hb : ∀ i, CAt (k+w.length) (b i) z) :
    ∀ i, CAt k (stamp ε g w b i) z := by
  induction w generalizing k with
  | nil => simpa only [stamp, List.length_nil, Nat.cast_zero, add_zero] using hb
  | cons a w ih =>
    have hg' : CAt k (fun y : X 4 => g (y 0)) z :=
      (hg.lower le_self_add).chain (f := fun y : X 4 => y 0) (by est)
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one,
      add_comm (↑w.length:ℕ∞) 1, ← add_assoc] at hg hb
    have hd := ih hg hb
    intro i
    rw [stamp]
    est [cat_dir (k := k) a z, cat_ink ε a w.length (hd i)]

private lemma ink_cast (ε : ℝ) (a : Fin 4) (n : ℕ)
    (hb : ∀ i, CAt 1 (b i) z)
    {q : Slot M → ℂ} (hv : HasDerivAt v q (z 0)) :
    ink ε a n (castRow b v) z =
      ∑ i, (v (z 0) i • ink ε a n (b i) z +
        (ε * dir a z 0) • (q i • b i z)) := by
  have h (i : Slot M) := (timeD z (hasDerivAt_pi.mp hv i)).fun_smul (hb i).diff1.hasFDerivAt
  rw [castRow_run]
  rw [ink, fderiv_fun_sum, sum_apply, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [(h i).fderiv]
    simp only [ink, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply, smul_assoc]
    module
  · exact fun i _ => (h i).differentiableAt

end

-- end internal

theorem ink_EV {z : X 4} {M : ℕ} {g : Gen M} {b : Slot M → X 4 → E} {v r : Track M}
    (ε : ℝ) (a : Fin 4) (n : ℕ)
    (hb : ∀ i, CAt 1 (b i) z)
    (hv : HasDerivAt v (Stat.act (g (z 0)) (v (z 0)) + r (z 0)) (z 0)) :
    ink ε a n (castRow b v) z =
      castRow (fun i y => ink ε a n (b i) y +
        (ε * dir a y 0) • ∑ j, g (y 0) i j • b j y) v z +
      (ε * dir a z 0) • castRow b r z := /-impl-/ by
  rw [ink_cast ε a n hb hv]
  simp only [castRow_run, Stat.act, Pi.add_apply, add_smul,
    smul_add, Finset.sum_add_distrib, Finset.sum_smul, Finset.smul_sum]
  rw [add_assoc, Finset.sum_comm]
  simp only [mul_smul, smul_comm (_ : ℝ) (v _ _)]

/-- Scaled punctured derivatives of a synthesis row come from stamping out iterates of
`ink_EV` with homogeneous evolution. -/
theorem stroke_cast (ε : ℝ) (w : List (Fin 4))
    {M : ℕ} {g : Gen M} {b : Slot M → X 4 → E} {v : Track M}
    (hg : ContDiff ℝ w.length g) (hb : ∀ i, ContDiff ℝ w.length (b i))
    (hv : ContDiff ℝ w.length v)
    (he : ∀ t, HasDerivAt v (Stat.act (g t) (v t)) t) :
    stroke ε w (castRow b v) = castRow (stamp ε g w b) v := /-impl-/ by
  induction w with
  | nil => rw [stroke_nil, stamp]
  | cons a w ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hg hb hv
    have hs := ih (hg.of_le le_self_add) (fun i => (hb i).of_le le_self_add) (hv.of_le le_self_add)
    funext z
    have hc : CAt (w.length + 1) (castRow b v) z := by
      simpa [CAt] using (contDiff_cast hb hv).contDiffAt
    have hd : ∀ i, CAt 1 (stamp ε g w b i) z := by
      rw [add_comm] at hg hb
      exact cat_stamp ε w (by simpa [CAt] using hg.contDiffAt)
        (fun i => by simpa [CAt] using (hb i).contDiffAt)
    rw [stroke_cons _ _ _ hc, hs,
      ink_EV (g := g) (r := 0) ε a _ hd (by simpa using he (z 0)),
      map_zero, Pi.zero_apply, smul_zero, add_zero, stamp]

end

variable [Run]
attribute [local instance] Run.curr

/-! ## Assemble: support, local formulas and derivatives -/

theorem inZone_rules (n : ℕ) :
    Ev (∀ (f : X 4 → E), InZone n f →
      (∀ z ∈ tsupport f, zone n z = 1 ∧ Large z) ∧
      (∀ ε w, InZone n (stroke ε w f))) := /-impl-/ by
  have hc : Ev (Continuous (zone n)) := by
    simp only [continuous_iff_continuousAt]
    exact Ev.forall_iff.mpr fun z => ((zone_sym n z).uc 0 le_top).mono fun h => h.continuousAt
  evt [hc, zone_spec n] with hc hs
  intro f hf
  have hz : tsupport f ⊆ {z | zone n z = 1} :=
    closure_minimal (fun z h => hf z h) (isClosed_eq hc continuous_const)
  constructor
  · intro z hm
    have : zone n z = 1 := hz hm
    exact ⟨this, hs.2.1 z (subset_tsupport _ (show zone n z ≠ 0 from this.symm ▸ one_ne_zero))⟩
  · intro ε w z hn
    have hm : pun z ∈ tsupport (pds w (f ∘ back)) :=
      subset_tsupport _ (fun he => hn (by rw [stroke, he, smul_zero]))
    have hx : back (pun z) ∈ tsupport f := tsupport_comp_subset_preimage f
      back_contDiff.continuous (tsupport_pds_subset _ _ hm)
    exact hz (by rwa [back_pun] at hx)

-- begin internal

private lemma zoneLarge (n : ℕ) : Ev (∀ z ∈ tsupport (zone n), Large z) :=
  (zone_spec n).mono fun h => h.2.1

private lemma tsum_near (n : ℕ) :
    Ev (∀ (f : ℤ → X 4 → E) x y, len y ∈ Set.Icc (len x / 10) (len x * 10) →
      ∑' i, zone n (atPatch i y) • f i (atPatch i y) =
        ∑ i ∈ patches x, zone n (atPatch i y) • f i (atPatch i y)) := by
  evt [zoneLarge n, mem_patches] with hz hp
  intro f x y hy
  refine tsum_eq_sum fun i hi => ?_
  have : zone n (atPatch i y) = 0 :=
    by_contra fun h => hi (hp x y hy i (hz _ (subset_tsupport _ h)))
  rw [this, zero_smul]

private lemma asm_sum (n : ℕ) :
    Ev (∀ (f : ℤ → X 4 → E) y,
      assemble n f y = ∑' i, zone n (atPatch i y) • f i (atPatch i y)) := by
  evt [tsum_near (E := E) n] with h
  intro f y
  exact (h f y y ⟨by price [len_nonneg y], by price [len_nonneg y]⟩).symm

-- end internal

theorem assemble_near_raw (n : ℕ) :
    Ev (∀ (f : ℤ → X 4 → E) x y, len y ∈ Set.Icc (len x / 10) (len x * 10) →
      assemble n f y = ∑ i ∈ patches x, zone n (atPatch i y) • f i (atPatch i y)) := /-impl-/ by
  evt [asm_sum (E := E) n, tsum_near (E := E) n] with ha ht
  exact fun f x y hy => (ha f y).trans (ht f x y hy)

theorem assemble_near (n : ℕ) :
    Ev (∀ (f : ℤ → X 4 → E), (∀ i, InZone n (f i)) →
      ∀ x y, len y ∈ Set.Icc (len x / 10) (len x * 10) →
        assemble n f y = ∑ i ∈ patches x, f i (atPatch i y)) := /-impl-/ by
  evt [assemble_near_raw (E := E) n] with h
  intro f hf x y hy
  refine (h f x y hy).trans (Finset.sum_congr rfl fun i _ => ?_)
  by_cases he : f i (atPatch i y) = 0
  · simp [he]
  · rw [hf i _ he, one_smul]

theorem pds_assemble (n : ℕ) :
    Ev (∀ (f : ℤ → X 4 → E), (∀ i, InZone n (f i)) →
      ∀ ε (w : List (Fin 4)), (∀ i, ContDiff ℝ w.length (f i)) →
      ∀ x y, len y ∈ Set.Ioo (len x / 10) (len x * 10) →
        (ε * len y) ^ w.length • pds w (assemble n f) y =
          ∑ i ∈ patches x,
            u (atPatch i y) ^ w.length • stroke ε w (f i) (atPatch i y)) := /-impl-/ by
  evt [assemble_near (E := E) n] with ha
  intro f hf ε w hc x y hy
  have he : assemble n f =ᶠ[𝓝 y] (fun z => ∑ i ∈ patches x, f i (atPatch i z)) := by
    filter_upwards [continuous_len.continuousAt.eventually (isOpen_Ioo.mem_nhds hy)] with z hz
    exact ha f hf x z ⟨hz.1.le, hz.2.le⟩
  rw [pds_congr w he, pds_sum, Finset.smul_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    change _ • pds w (fun z => (f i ∘ back) ((2:ℝ)^(-i) • z)) y = _
    rw [pds_comp_smul w (f i ∘ back), stroke, u, atPatch, DSS.patch, pun_back, len_smul]
    simp only [abs_of_pos (show 0 < (2:ℝ)^(-i) by positivity), smul_smul, ← mul_pow]
    congr 2
    rw [mul_left_comm _ ε, div_mul_cancel₀ _ (S_pos _).ne']
    ac_rfl
  · intro i _
    have hd : ContDiff ℝ w.length (fun z : X 4 => (2:ℝ)^(-i) • z) := by fun_prop
    have hb : ContDiff ℝ w.length back := back_contDiff.of_le (WithTop.coe_le_coe.mpr le_top)
    exact ((hc i).comp (hb.comp hd)).contDiffAt

-- begin internal

/-! ## Transfer of bands and prices -/

open Tile
open Torus.Fold (rep)

private def fromPatch [Trial] (i : ℤ) (z : X 4) := dil i (pun z)

omit [Run] in
private lemma inverses [Trial] (i : ℤ) : Function.LeftInverse (fromPatch i) (atPatch i) ∧
    Function.LeftInverse (atPatch i) (fromPatch i) := by
  constructor
  · intro x
    rw [fromPatch, atPatch, DSS.patch, pun_back]
    simpa only [neg_neg] using! dil_neg (-i) x
  · intro z
    change back (dil (-i) (dil i (pun z))) = z
    rw [dil_neg, back_pun]

omit [Run] in
private lemma times [Trial] (i : ℤ) : Timed (fromPatch i) ∧ Timed (atPatch i) := by
  constructor
  · intro x y h
    simp [fromPatch, dil, pun, h]
  · intro x y h
    simp [atPatch, DSS.patch, back, h]

private lemma boxZone (n : ℕ) : Ev (Box (zone n)) :=
  (zoneLarge n).mono fun h z hz => (h z hz).norm_le.trans_lt
    ((by norm_num : (2.5:ℝ) < 3).trans Real.pi_gt_three)

private lemma both (n : ℕ) (i : ℋ ℤ) :
    Both N DSS.χ (zone n) (atPatch i) (fromPatch i) := by
  constructor
  · refine ⟨Ev.all (box_of DSS.window_χ), sym_cut DSS.window_χ, ?_,
      Ev.all (inverses i).1, ?_⟩
    · apply Ev.all; intro
      exact (back_contDiff.differentiable (by decide)).comp
        (show Differentiable ℝ (fun x : X 4 => (2:ℝ)^(-i) • x) by fun_prop)
    · intro x hx
      have hl := len_cut (K := N) DSS.window_χ (x := x) (hx.mono And.left)
      refine (atPatch_sym ?_).cost (fun _ => by dominance only [hl])
      evt [hx, zoneLarge n] with hx hz
      exact hz _ hx.2
  · refine ⟨boxZone n, zone_sym n, ?_, Ev.all (inverses i).2, ?_⟩
    · exact Ev.all (by
        intro; unfold fromPatch dil
        have := pun_contDiff.differentiable (by decide)
        fun_prop)
    · intro z hz
      have hl := len_cut (K := N) DSS.window_χ (x := fromPatch i z) (hz.mono And.right)
      simp only [fromPatch, dil, len_smul] at hl
      have hL : Ev (Large z) := by
        evt [hz, zoneLarge n] with hz h
        exact h _ hz.1
      have hu := u_mag hL
      unfold u at hu
      exact ((Gauge.Sym.const (Gauge.Dom.refl (a := (2:ℝ)^i))).smul (pun_sym hL)).mono
        (by dominance! only [hl, hu])

private def cover : ℋ (Finset ℤ) := patches (Pi.single (0:Fin 4) 1)

private lemma cover_card : N.Bd 0 (Nat.cast (R := ℝ) cover.card) :=
  patches_card _

private lemma covered (n : ℕ) :
    Ev (∀ (y : X 4) i, DSS.χ y ≠ 0 → zone n (atPatch i y) ≠ 0 → i ∈ cover) := by
  evt [mem_patches, zoneLarge n] with hp hl
  intro y i hy hz
  refine hp _ y ?_ i (hl _ (subset_tsupport _ hz))
  obtain ⟨_, _⟩ := DSS.tsupport_χ (subset_tsupport _ hy)
  rw [len_single, abs_one]
  exact ⟨by price, by price⟩

private lemma asm_dilate (n : ℕ) :
    Ev (∀ (f : ℤ → X 4 → E) (s : ℤ) x,
      assemble n f (dil s x) = assemble n (fun i => f (i+s)) x) := by
  evt [asm_sum (E := E) n] with h
  intro f s x
  rw [h, h, ← (Equiv.addRight s).tsum_eq]
  refine tsum_congr fun i => ?_
  have he : atPatch (i+s) (dil s x) = atPatch i x := by
    unfold atPatch DSS.patch dil
    rw [smul_smul, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), show -(i+s)+s = -i by omega]
  simp only [Equiv.coe_addRight, he]

private lemma asm_zero (n : ℕ) :
    Ev (∀ (f : ℤ → X 4 → E), assemble n f 0 = 0) := by
  evt [zoneLarge n] with hl
  intro f
  change ∑ i ∈ patches 0, zone n (atPatch i 0) • f i (atPatch i 0) = 0
  refine Finset.sum_eq_zero (fun i _ => ?_)
  have : zone n (atPatch i 0) = 0 := by
    by_contra h
    exact (hl _ (subset_tsupport _ h)).ne (by simp [atPatch, DSS.patch, pun_back])
  rw [this, zero_smul]

private lemma asm_loc (n : ℕ) :
    Ev (∀ (f : ℤ → X 4 → E) (s : ℤ) x,
      DSS.loc DSS.χ s (assemble n f) x =
        ∑ i ∈ cover, pull DSS.χ (zone n) (atPatch i) (tile (f (i+s))) x) := by
  evt [asm_sum (E := E) n, asm_dilate (E := E) n, boxZone n, covered n] with ha hd hb hc
  intro f s x
  rw [loc_rep DSS.window_χ, DSS.patch, ← dil, hd, ha]
  by_cases hx : DSS.χ (rep x) = 0
  · simp [hx, pull, Tile.raw, mask]
  rw [tsum_eq_sum (s := cover), Finset.smul_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [pull, Tile.raw, mask, mul_smul]
    by_cases hz : zone n (atPatch i (rep x)) = 0
    · simp [hz]
    rw [tile_eq _ (hb.mem hz)]
  · intro i hi
    rw [show zone n (atPatch i (rep x)) = 0 from by_contra (mt (hc _ i hx) hi), zero_smul]

private lemma view_loc (n : ℕ) :
    Ev (∀ (f : X 4 → E) (k : ℤ) x,
      view n k f x = ∑ i ∈ cover,
        pull (zone n) DSS.χ (fromPatch i) (DSS.loc DSS.χ (k-i) f) x) := by
  evt [covered n, zoneLarge n] with hc hl
  intro f k x
  change zone n (rep x) • f (dil k (pun (rep x))) = _
  by_cases hz : zone n (rep x) = 0
  · simp [hz, pull, Tile.raw, mask]
  have hs : ∑ i ∈ cover, DSS.χ (fromPatch i (rep x)) ^ 2 = 1 := by
    have := DSS.sum_patch_χ_sq (hl _ (subset_tsupport _ hz)).ne
    change (∑' i, DSS.χ (fromPatch i (rep x)) ^ 2) = 1 at this
    rwa [tsum_eq_sum (s := cover)] at this
    intro i hi
    have : DSS.χ (fromPatch i (rep x)) = 0 :=
      by_contra fun h => hi (hc _ i h (by rw [(inverses i).2 _]; exact hz))
    simp [this]
  rw [← one_smul ℝ (f _), ← hs, Finset.sum_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pull, Tile.raw, mask, mul_smul, sq, mul_smul]
  by_cases h : DSS.χ (fromPatch i (rep x)) = 0
  · simp [h]
  rw [DSS.window_χ.loc_apply _ _ ((box_of DSS.window_χ).mem h), DSS.patch, fromPatch, dil, dil,
    smul_smul ((2:ℝ)^(k-i)), ← zpow_add₀ (by norm_num), sub_add_cancel]

-- end internal

end Beam

variable [Run]
attribute [local instance] Run.curr

variable [FiniteDimensional ℝ E]

open Stat

variable {P A B : ℋ Type} [∀ [Cur], Fintype A] [∀ [Cur], Fintype B]
variable [∀ [Cur], Nonempty P] [∀ [Cur], Nonempty A] [∀ [Cur], Nonempty B]

-- Uniform hypotheses for API stability.

set_option linter.unusedSectionVars false

variable {a b e : ℝ} {m : Mode}

-- begin internal

open Beam Tile

-- end internal

theorem Packet.view {f : ℋ (X 4 → E)} (hf : Packet a b f) (n : ℕ) (k : ℋ ℤ) :
    N.BandT a b (Beam.view n k f) := /-impl-/ by
  refine (Scale.BandT.finsetSum (f := fun i =>
    pull (Roll.zone n) DSS.χ (fromPatch i) (DSS.loc DSS.χ (k-i) f))
    cover_card.modt (fun i _ => (both n i).symm.band (hf.band _))).congr ?_
  exact (view_loc n).mono fun h => (funext (h f k)).symm

theorem Price.view {f : ℋ (P → A → B → X 4 → E)}
    (hf : Price a b m e f) (n : ℕ) (k : ℋ ℤ) :
    PriceT N a b m e (fun p i j => Beam.view n k (f p i j)) := /-impl-/ by
  refine ⟨fun p i j => (hf.packet p i j).view n k, ?_⟩
  rw [← zero_add e]
  refine (ToneT.finsetSum (u := fun i p a b =>
    pull (Roll.zone n) DSS.χ (fromPatch i) (DSS.loc DSS.χ (k-i) (f p a b)))
    cover_card (fun i _ => (both n i).symm.tone
      (Ev.all (times i).1) (Ev.all (times i).2) (hf.tone _))).congr ?_
  evt [view_loc (E := E) n] with h
  funext p i j
  exact (funext (h (f p i j) k)).symm

theorem Packet.assemble (n : ℕ) {f : ℋ (ℤ → X 4 → E)}
    (hf : ∀ k : ℋ ℤ, N.BandT a b (Beam.tile (f k)))
    (he : Ev (∀ k, f (k + ↑per) = f k)) :
    Packet a b (Beam.assemble n f) := /-impl-/ by
  refine ⟨fun s => ?_, ?_, (asm_zero n).mono (fun h => h f)⟩
  · refine (Scale.BandT.finsetSum (f := fun i =>
      pull DSS.χ (Roll.zone n) (Roll.atPatch i) (tile (f (i+s))))
      cover_card.modt (fun i _ => (both n i).band (hf _))).congr ?_
    exact (asm_loc n).mono fun h => (funext (h f s)).symm
  · evt [asm_dilate (E := E) n, he] with h he
    intro x
    simpa [he, dil] using h f per x

theorem tone_assemble (n : ℕ) {f : ℋ (P → A → B → ℤ → X 4 → E)}
    (hf : ∀ k : ℋ ℤ, ToneT N m e (fun p i j => Beam.tile (f p i j k))) (s : ℋ ℤ) :
    ToneT N m e (fun p i j => DSS.loc DSS.χ s (Beam.assemble n (f p i j))) := /-impl-/ by
  rw [← zero_add e]
  refine (ToneT.finsetSum (u := fun i p a b =>
    pull DSS.χ (Roll.zone n) (Roll.atPatch i) (tile (f p a b (i+s))))
    cover_card (fun i _ => (both n i).tone
      (Ev.all (times i).2) (Ev.all (times i).1) (hf (i+s)))).congr ?_
  evt [asm_loc (E := E) n] with h
  funext p i j
  exact (funext (h _ _)).symm

theorem Price.assemble (n : ℕ) {f : ℋ (P → A → B → ℤ → X 4 → E)}
    (hf : ∀ k : ℋ ℤ, PriceT N a b m e (fun p i j => Beam.tile (f p i j k)))
    (he : Ev (∀ p i j k, f p i j (k + ↑per) = f p i j k)) :
    Price a b m e (fun p i j => Beam.assemble n (f p i j)) := /-impl-/
  ⟨fun p i j => Packet.assemble n (fun k => (hf k).band p i j) (he.mono fun h => h p i j),
    tone_assemble n (fun k => (hf k).tone)⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First
