module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Pack

import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Atlas.Cover
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Packing theorem

Any oriented atlas may be repacked; see `exists_pack` at the end.
For isotopy extension and the small compatible charts it acts on, see
`Isotopy` and `Cover`. Here we position the charts at disjoint centers,
shrink everything into a tiny common cube, make the cutoff and finish
assembling the pack.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Atlas

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

noncomputable section
open SmoothBranching

open Set Filter
open scoped ContDiff Matrix Topology

/-!
## Separating charts and periodizing overlaps
-/

section

open Metric

variable {M : Mfd 3}

def Frame.Separated (F : Frame M) : Prop :=
  ∀ i j, i ≠ j → 2 * F.r < dist (F.c i) (F.c j)

private theorem separate {F : Frame M} (linked : F.Linked) :
    ∃ G : Frame M, G.Linked ∧ G.Separated := by
  let c (i : Fin F.n) : X := fun _ => (i.val : ℝ) * (3 * F.r)
  let v i := c i - F.c i
  have sum (i) : F.c i + v i = c i := add_sub_cancel _ _
  let G : Frame M := { F with
    patch := fun i => shift (F.patch i) (v i)
    good := fun i => (F.good i).shift_good _
    c := c
    target := fun i => by
      ext x
      change x - v i ∈ (F.patch i).target ↔ _
      rw [F.target, mem_ball, mem_ball, ← dist_add_right (x - _) _ (v i),
        sum, sub_add_cancel]
    inner := fun p => by
      change F.patch (F.pref p) p + v (F.pref p) ∈ _
      rw [mem_ball, ← sum, dist_add_right]
      exact F.inner p }
  refine ⟨G, ?_, ?_⟩
  · choose T ht using fun i => extend_translate (isCompact_closedBall (F.c i) F.r) (v i)
    have eq (i : Fin G.n) (p : M) (hp : p ∈ (G.patch i).source) :
        (T i).f 1 (F.patch i p) = G.patch i p :=
      ht i _ (ball_subset_closedBall (by rw [← F.target]; exact (F.patch i).map_source hp))
    intro i j
    obtain ⟨I,hI⟩ := linked i j
    refine ⟨(T i).symm.trans (I.trans (T j)), fun p hp q hq => ?_⟩
    change (T j).f 1 (I.f 1 (((T i).f 1).symm (G.patch i p))) = _ ↔ _
    rw [← eq i p hp, ← eq j q hq, Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq]
    exact hI p hp q hq
  · have h (i j : Fin G.n) (lt : i < j) : 2 * F.r < dist (c i) (c j) := by
      apply lt_of_lt_of_le _ (dist_le_pi_dist (c i) (c j) 0)
      rw [dist_comm, Real.dist_eq]
      apply lt_of_lt_of_le _ (le_abs_self _)
      have inc : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast lt
      unfold c
      linarith [F.hr, mul_le_mul_of_nonneg_right inc F.hr.le]
    intro i j ne
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact h i j lt
    · rw [dist_comm]; exact h j i gt

private theorem pair {F : Frame M} (linked : F.Linked) :
    ∃ I : Fin F.n → Fin F.n → Iso,
      (∀ i j, Link (F.patch i) (F.patch j) (I i j)) ∧
      (∀ i, I i i = Iso.refl) ∧ (∀ i j, I j i = (I i j).symm) := by
  choose J h using linked
  let I i j := if i < j then J i j else if j < i then (J j i).symm else Iso.refl
  refine ⟨I, fun i j p hp q hq => ?_, by simp [I], fun i j => ?_⟩
  · unfold I
    split
    · exact h i j p hp q hq
    split
    · change ((J j i).f 1).symm _ = _ ↔ _
      rw [Equiv.symm_apply_eq, eq_comm, h j i q hq p hp, eq_comm]
    obtain rfl : i = j := by omega
    exact ⟨(F.patch i).injOn hp hq, congrArg (F.patch i)⟩
  · rcases lt_trichotomy i j with lt | rfl | gt
    · simp [I,lt,lt.not_gt]
    · simp only [I, lt_self_iff_false, ↓reduceIte]; rfl
    · simp [I,gt,gt.not_gt]

structure Ready (F : Frame M) where
  sep : F.Separated
  small (i) : closedBall (F.c i) F.r ⊆ ball 0 (1/10)
  I : Fin F.n → Fin F.n → Iso
  link (i j) : Link (F.patch i) (F.patch j) (I i j)
  tiny (i j) : (I i j).Small
  symm (i j) : I j i = (I i j).symm
  self (i t x) : (I i i).f t x = x

theorem ready_cover {F₀ : Frame M} (base : F₀.Linked) :
    ∃ G : Frame M, Nonempty (Ready G) := by
  obtain ⟨F, linked, sep⟩ := separate base
  obtain ⟨I, link, self, symm⟩ := pair linked
  have ev₁ : ∀ᶠ a : ℝ in 𝓝 0, ∀ i j, ∀ ha : 0 < a, ((I i j).scale ha).Small := by
    rw [eventually_all]
    intro i
    exact eventually_all.mpr (fun j => (I i j).scale_small)
  have ev₂ : ∀ᶠ a : ℝ in 𝓝 0, ∀ i, ∀ x ∈ closedBall (F.c i) F.r, ‖a • x‖ < 1/10 :=
    eventually_all.mpr (fun i => Iso.shrink (isCompact_closedBall _ _))
  obtain ⟨a, ha, tiny, small⟩ := (eventually_mem_nhdsWithin.and
    ((ev₁.and ev₂).filter_mono (nhdsWithin_le_nhds (s := Ioi 0)))).exists
  change 0 < a at ha
  have dist_eq (x y : X) : dist (a • x) (a • y) = a * dist x y := by
    rw [dist_smul₀, Real.norm_of_nonneg ha.le]
  have un (x y : X) : dist x (a • y) = a * dist (a⁻¹ • x) y := by
    rw [← dist_eq, smul_inv_smul₀ ha.ne']
  let G : Frame M := { F with
    patch := fun i => scale (F.patch i) ha
    g := fun p => a⁻¹ • a⁻¹ • F.g p
    good := fun i => (F.good i).scale_good ha
    c := fun i => a • F.c i
    r := a * F.r
    hr := mul_pos ha F.hr
    target := fun i => by
      ext x
      change a⁻¹ • x ∈ (F.patch i).target ↔ _
      rw [F.target, mem_ball, mem_ball, un x, mul_lt_mul_iff_right₀ ha]
    inner := fun p => by
      change a • F.patch (F.pref p) p ∈ _
      rw [mem_ball, dist_eq, mul_div_assoc, mul_lt_mul_iff_right₀ ha]
      exact F.inner p }
  refine ⟨G, ⟨⟨?_, ?_, fun i j => (I i j).scale ha, ?_, fun i j => tiny i j ha, ?_, ?_⟩⟩⟩
  · intro i j ne
    change 2 * (a * F.r) < dist (a • F.c i) (a • F.c j)
    rw [dist_eq, mul_left_comm, mul_lt_mul_iff_right₀ ha]
    exact sep i j ne
  · intro i x hx
    have h : a⁻¹ • x ∈ closedBall (F.c i) F.r := by
      rw [mem_closedBall, ← mul_le_mul_iff_right₀ ha, ← un]
      exact hx
    simpa only [mem_ball_zero_iff, smul_inv_smul₀ ha.ne'] using small i _ h
  · intro i j p hp q hq
    change a • (I i j).f 1 (a⁻¹ • a • F.patch i p) = a • F.patch j q ↔ _
    rw [inv_smul_smul₀ ha.ne', (smul_right_injective _ ha.ne').eq_iff]
    exact link i j p hp q hq
  · intro i j
    rw [symm i j, Iso.scale_symm]
  · intro i t x
    rw [self]
    exact smul_inv_smul₀ ha.ne' x

end

/-!
## Quadratic partition and packed cutoff

On each disk we compute the normalizer from all bumps via the extended
overlap maps. Exactness (no false crossings) avoids smooth piecing.
-/

section

open Metric

variable {M : Mfd 3} {F : Frame M}

namespace Ready

variable (R : Ready F) {i j : Fin F.n} {p : M}

theorem jump_eq (hp : p ∈ (F.patch i).source) (hq : p ∈ (F.patch j).source) :
    (R.I i j).f 1 (F.patch i p) = F.patch j p :=
  (R.link i j p hp p hq).mpr rfl

theorem jump_mem (hp : p ∈ (F.patch i).source) :
    (R.I i j).f 1 (F.patch i p) ∈ (F.patch j).target ↔ p ∈ (F.patch j).source := by
  constructor
  · intro h
    have hq := (F.patch j).map_target h
    rwa [(R.link i j p hp _ hq).mp ((F.patch j).right_inv h).symm]
  · intro h
    rw [R.jump_eq hp h]
    exact (F.patch j).map_source h

end Ready

namespace Frame

variable (F)

def bump (i : Fin F.n) : ContDiffBump (F.c i) :=
  ⟨F.r / 3, 2 * F.r / 5, by linarith [F.hr], by linarith [F.hr]⟩

def raw (i : Fin F.n) (p : M) : ℝ :=
  (F.patch i).source.indicator (fun q => F.bump i (F.patch i q)) p

def weight (p : M) := ∑ i, F.raw i p ^ 2

def win (i : Fin F.n) (p : M) := F.raw i p / √(F.weight p)

theorem weight_pos (p) : 0 < F.weight p := by
  apply Finset.sum_pos' (fun _ _ => sq_nonneg _)
  refine ⟨F.pref p, Finset.mem_univ _, ?_⟩
  have eq : F.raw (F.pref p) p = 1 := by
    rw [raw, indicator_of_mem (F.mem p)]
    exact (F.bump _).one_of_mem_closedBall ((mem_ball.mp (F.inner p)).le.trans
      (show F.r / 4 ≤ F.r / 3 by linarith [F.hr]))
  rw [eq]; positivity

theorem square (p) : ∑ i, F.win i p ^ 2 = 1 := by
  simp only [win, div_pow, Real.sq_sqrt (F.weight_pos p).le, ← Finset.sum_div]
  exact div_self (F.weight_pos p).ne'

theorem supp_half (i) : tsupport (F.bump i) ⊆ ball (F.c i) (F.r/2) := by
  rw [(F.bump i).tsupport_eq]
  exact closedBall_subset_ball (show 2 * F.r / 5 < F.r / 2 by linarith [F.hr])

theorem supp (i) : tsupport (F.bump i) ⊆ (F.patch i).target := by
  rw [F.target]
  exact (F.supp_half i).trans (ball_subset_ball (by linarith [F.hr]))

theorem win_supp (i) : tsupport (F.win i) ⊆ (F.patch i).source := by
  have hc : IsCompact (tsupport (F.bump i)) := by
    rw [(F.bump i).tsupport_eq]
    exact isCompact_closedBall _ _
  have cl := (hc.image_of_continuousOn
    ((F.patch i).continuousOn_symm.mono (F.supp i))).isClosed
  refine (closure_minimal ?_ cl).trans ?_
  · intro p hp
    change F.win i p ≠ 0 at hp
    by_cases h : p ∈ (F.patch i).source
    · refine ⟨_, subset_tsupport _ ?_, (F.patch i).left_inv h⟩
      intro hz
      exact hp (by simp [win,raw,h,hz])
    · exact (hp (by simp [win,raw,h])).elim
  · rintro _ ⟨x,hx,rfl⟩
    exact (F.patch i).map_target (F.supp i hx)

end Frame

namespace Ready

variable (R : Ready F) {i j : Fin F.n} {p : M} {x : X}

def w (i : Fin F.n) (x : X) := ∑ j, F.bump j ((R.I i j).f 1 x) ^ 2

def part (i : Fin F.n) (x : X) := F.bump i x / √(R.w i x)

def cut (x : X) := ∑ i, R.part i x

theorem w_eq (hp : p ∈ (F.patch i).source) : R.w i (F.patch i p) = F.weight p := by
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : p ∈ (F.patch j).source
  · simp [Frame.raw, h, R.jump_eq hp h]
  · have off := mt (fun h => F.supp j h) ((R.jump_mem hp).not.mpr h)
    simp [Frame.raw, h, image_eq_zero_of_notMem_tsupport off]

theorem w_pos (hx : x ∈ (F.patch i).target) : 0 < R.w i x := by
  rw [← (F.patch i).right_inv hx, R.w_eq ((F.patch i).map_target hx)]
  exact F.weight_pos _

theorem part_supp (i) : tsupport (R.part i) ⊆ tsupport (F.bump i) := by
  apply closure_mono
  exact fun x hx hz => hx (by simp [part,hz])

theorem cut_supp : tsupport R.cut ⊆ ⋃ i, ball (F.c i) (F.r/2) := by
  intro y hy
  by_contra h
  revert hy
  apply notMem_tsupport_iff_eventuallyEq.mpr
  have ev : ∀ᶠ x in 𝓝 y, ∀ i, R.part i x = 0 :=
    eventually_all.mpr fun i => notMem_tsupport_iff_eventuallyEq.mp
      (fun hi => h (mem_iUnion.mpr ⟨i, F.supp_half i (R.part_supp i hi)⟩))
  filter_upwards [ev] with x hx
  exact Finset.sum_eq_zero fun i _ => hx i

theorem cut_cd : ContDiff ℝ ∞ R.cut := by
  apply ContDiff.sum
  intro i _
  have cw : ContDiff ℝ ∞ (R.w i) := by
    apply ContDiff.sum
    intro j _
    have cj : ContDiff ℝ ∞ ((R.I i j).f 1) :=
      (R.I i j).cd.comp (contDiff_const.prodMk contDiff_id)
    exact ((F.bump j).contDiff.comp cj).pow 2
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases h : y ∈ tsupport (R.part i)
  · have pos := R.w_pos (F.supp i (R.part_supp i h))
    exact (F.bump i).contDiff.contDiffAt.div (cw.contDiffAt.sqrt pos.ne')
      (Real.sqrt_pos.mpr pos).ne'
  · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp h)

theorem cut_eq (hx : x ∈ (F.patch i).target) : R.cut x = R.part i x := by
  apply Finset.sum_eq_single_of_mem _ (Finset.mem_univ _)
  intro j _ ne
  apply image_eq_zero_of_notMem_tsupport
  intro h
  have hy := F.supp j (R.part_supp j h)
  rw [F.target, mem_ball] at hx hy
  rw [dist_comm] at hy
  linarith [dist_triangle (F.c j) x (F.c i), R.sep j i ne]

theorem cut_pos (hx : x ∈ closedBall (F.c i) (F.r/3)) : 0 < R.cut x := by
  have h : x ∈ (F.patch i).target := by
    rw [F.target]
    exact closedBall_subset_ball (by linarith [F.hr] : F.r/3 < F.r) hx
  rw [R.cut_eq h, part, (F.bump i).one_of_mem_closedBall hx]
  exact div_pos zero_lt_one (Real.sqrt_pos.mpr (R.w_pos h))

theorem win_eq (hp : p ∈ (F.patch i).source) : F.win i p = R.cut (F.patch i p) := by
  rw [R.cut_eq ((F.patch i).map_source hp), part, R.w_eq hp, Frame.win, Frame.raw,
    indicator_of_mem hp]

end Ready

end

/-!
## Pack after a change of atlas
-/

variable {M : Mfd 3}

namespace Frame
variable (F : Frame M)

def chart (p : M) := F.patch (F.pref p)

theorem smooth (p : M) : IsChart M ∞ (F.chart p) := (F.good _).cd

theorem compat (p q : M) :
    ContDiffOn ℝ ∞ (F.chart q ∘ (F.chart p).symm)
      ((F.chart p).target ∩ (F.chart p).symm ⁻¹' (F.chart q).source) :=
  fun _ h => (cross_cd (F.smooth p) (F.smooth q) h.1 h.2).contDiffWithinAt

def change : Change M :=
  ⟨F.chart, F.mem, fun p q => (F.compat p q).of_le (by simp)⟩

def Y : Mfd 3 := F.change.on

theorem reg : Reg F.Y ∞ := reg_iff.mpr F.compat

theorem forward : Cd M F.Y ∞ id := by
  intro p
  erw [cdAt_iff_target (F.reg.isChart p) (F.Y.mem p)]
  exact ⟨continuousAt_id, (F.smooth p).cdAt (F.mem p)⟩

theorem backward : Cd F.Y M ∞ id := by
  intro p
  erw [cdAt_iff_source (F.reg.isChart p) (F.Y.mem p)]
  exact (F.smooth p).symm_cdAt ((F.chart p).map_source (F.mem p))

theorem jac_pos (p) : 0 < (jac M F.Y id p).det :=
  (F.good (F.pref p)).pos (F.mem p)

theorem volume : Volume F.Y :=
  fun p q h => (F.good (F.pref q)).cross_det (F.good (F.pref p)) (F.mem q) h

end Frame

namespace Ready
variable {F : Frame M} (R : Ready F) {i j : Fin F.n} {x : X}

theorem overlap (hx : x ∈ (F.patch i).target) :
    let p := (F.patch i).symm x
    let y := (R.I i j).periodic 1 x
    (y ∈ (F.patch j).target ↔ p ∈ (F.patch j).source) ∧
      (p ∈ (F.patch j).source → y = F.patch j p) := by
  have sm := R.small i (Metric.ball_subset_closedBall (by rwa [← F.target]))
  rw [mem_ball_zero_iff] at sm
  dsimp only
  rw [Iso.periodic_eq _ _ (lt_trans sm (by norm_num))]
  have hp := (F.patch i).map_target hx
  exact ⟨by simpa [(F.patch i).right_inv hx] using R.jump_mem (j := j) hp,
    fun h => by simpa [(F.patch i).right_inv hx] using R.jump_eq hp h⟩

include R in
theorem pack [CompactSpace M] : Nonempty (Pack F.Y) := by
  choose a ha using F.onto
  exact ⟨{
    reg := F.reg
    compact := inferInstanceAs (CompactSpace M)
    det := F.volume
    count := F.n
    radius := F.r
    radius_pos := F.hr
    center := F.c
    anchor := a
    patch := F.patch
    patch_eq := fun i => congrArg F.patch (ha i).symm
    target := F.target
    small := R.small
    sep := R.sep _ _
    pref := F.pref
    pref_eq := fun _ => rfl
    pref_small := F.inner
    change_le := fun {i j _} hx hp v => by
      simpa only [(F.patch i).right_inv hx] using!
        (F.good i).cross_bound (F.good j) ((F.patch i).map_target hx) hp v
    cut := R.cut
    cut_cd := R.cut_cd
    cut_supp := R.cut_supp
    cut_pos := R.cut_pos
    win := F.win
    win_supp := F.win_supp
    win_eq := R.win_eq
    square := F.square
    iso := fun i j => (R.I i j).periodic
    iso_cd := fun i j => Iso.periodic_cd (R.tiny i j)
    iso_grid := fun i j => (R.I i j).periodic_grid
    iso_zero := fun i j => Iso.periodic_id (R.I i j).init
    iso_self := fun i t => Iso.periodic_id (R.self i t)
    iso_inv := fun i j t x => by rw [R.symm i j]; exact Iso.periodic_inv (R.tiny i j) t x
    iso_cube := fun i j => Iso.periodic_cube (R.tiny i j)
    iso_mem := fun hx => (R.overlap hx).1
    iso_eq := fun hx => (R.overlap hx).2
  }⟩

end Ready

/-- A closed oriented smooth three-manifold admits
a packed atlas. The change re-presents the same topological space; identity
is a smooth diffeomorphism with positive Jacobian determinant. -/
public theorem exists_pack (M : Mfd 3) [CompactSpace M] (reg : Reg M ∞)
    (ori : Oriented M) :
    ∃ c : Change M, Nonempty (Pack c.on) ∧ c.SameStructure := by
  obtain ⟨g, cov⟩ := good_cover reg ori
  obtain ⟨F₀, base⟩ := linked_cover cov
  obtain ⟨F, ⟨r⟩⟩ := ready_cover base
  exact ⟨F.change, r.pack, F.forward, F.backward, F.jac_pos⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Atlas
