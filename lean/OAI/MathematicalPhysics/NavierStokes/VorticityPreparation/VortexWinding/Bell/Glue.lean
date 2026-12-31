module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.Analysis.IncompressibleFlow.AmbientExtension.Shape
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexWinding.CoordinatesForWinding
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexWinding.Flux.AdaptedFrameEstimates

/-!
# Gluing winding rooms
-/

open OAI.Analysis.Calculus.Gevrey OAI.Analysis.IncompressibleFlow.AmbientExtension
open OAI.Analysis.IncompressibleFlow.VolumePreserving OAI.Analysis.NormEstimates
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.VortexWinding.Bell

open Set Filter
open scoped Real Topology FastVector

open Clasp

/-! ## Joining two winding rooms through a gap -/

section

/-- A Single with equal transverse factors. -/
structure Seed where
  b : ℝ
  B : ℝ
  L : ℝ
  d : ℕ
  c : ℝ → R2
  f : R3 → R3
  vol : SingleVol b B d d c f
  d_ge : 3 ≤ d
  tall : 10 ≤ L
  scale : L ^ 3 = b ^ 2

def Seed.a (s : Seed) := (s.b * s.d)⁻¹
def Seed.m (s : Seed) := (s.d : ℝ) ^ 2

/-- In flat coordinates, the gap is a band about a surface tilted
  with slope `θ` depending on transverse `y`. -/
structure Ribbon where
  θ : ℝ → ℝ
  ε : ℝ
  gev : LocallyGevrey θ
  bound (y) : |θ y| ≤ 1
  pos : 0 < ε
  small : ε ≤ 1

def Ribbon.n (g : Ribbon) (p : R3) : ℝ := p 2 - g.θ (p 1) * p 0

def Ribbon.field (g : Ribbon) : Set R3 :=
  {p | |p 0| ≤ 1 ∧ |p 1| ≤ 2 ∧ |g.n p| ≤ g.ε}

def Seed.cuff (s : Seed) (σ : ℝ) (p : R3) :=
  vec (2 * σ + s.a * (p 0 - 2 * σ)) (s.a * p 1) (s.m * p 2)

/-- A gap embedding, in rescaled coordinates. -/
structure Works (s : Seed) (g : Ribbon) (F : R3 → R3) : Prop where
  gev : GevreyOn F g.field
  det : ∀ᶠ p in 𝓝ˢ g.field, (fderiv ℝ F p).det = 1 / s.b ^ 2
  inj : InjOn F g.field
  seam {p} : p ∈ g.field → |p 0| = 1 → F =ᶠ[𝓝 p] s.cuff (p 0)
  bound {p} : p ∈ g.field → |p 0| < 1 → |F p 0| < 2 - s.a
  back {p} : p ∈ g.field → |F p 0| ≤ 1 → |F p 1| < 2 ∧ |g.n (F p)| < g.ε

/-- Rescaled gap coordinates to circular coordinates. -/
def mount (r : ℝ) (p : R3) := vec (2 + p 0) (r * p 1) (r * p 2)

def board (r : ℝ) (p : R3) := volumeCoordinates (mount r p)

def smallAt (r : ℝ) (p : R3) := |r * p 1| < 0.3 ∧ |r * p 2| < 0.3

/-- Room centers; signs will be ±1. -/
def atX (x : ℝ) := vec x 0 0
def pole (σ : ℝ) := atX (2 + 2 * σ)

def pair (S : Set R3) : Set R3 := {x | ∃ σ, |σ| = 1 ∧ x - pole σ ∈ S}

/-- The trapping body. -/
def body (g : Ribbon) (r : ℝ) := pair disk ∪ board r '' g.field

/-- Rooms plus a selected part of the gap; `w` is a set of transverse coordinates. -/
def lit (g : Ribbon) (r : ℝ) (w : Set ℝ) :=
  pair room ∪ board r '' (g.field ∩ {p | p 1 ∈ w})

structure Small (g : Ribbon) (F : R3 → R3) (r : ℝ) : Prop where
  pos : 0 < r
  tiny : r < 0.1
  small {p} : p ∈ g.field → smallAt r p
  small_out {p} : p ∈ g.field → smallAt r (F p)

/-- Local maps match the seed on the disks and the gap prescription on the gap.
  Identities of germs, even at the seams and other boundaries. -/
structure Fits (s : Seed) (g : Ribbon) (F : R3 → R3) (r : ℝ) (φ : R3 → R3) : Prop where
  onDisk {σ x} : |σ| = 1 → x - pole σ ∈ disk →
    φ =ᶠ[𝓝 x] fun y => pole σ + s.f (y - pole σ)
  gap {p} : p ∈ g.field → ∀ᶠ q in 𝓝 p, φ (board r q) = board r (F q)

/-- Successful insertion of the gap prescription into the two-disk motion. -/
structure Model (s : Seed) (g : Ribbon) (F : R3 → R3) (r : ℝ) (M : Motion) : Prop
    extends Small g F r, Fits s g F r (Flux.next M s.L) where
  works : Works s g F
  bodyMove : BodyMove (body g r) s.L (Flux.next M s.L) M

namespace Seed
variable (s : Seed)

theorem raw : SingleRaw s.b s.B s.d s.d s.c s.f := s.vol.toSingleRaw

theorem b_pos : 0 < s.b := s.raw.b_pos
theorem L_pos : 0 < s.L := lt_of_lt_of_le (by norm_num) s.tall

theorem d_large : 3 ≤ (s.d : ℝ) := by exact_mod_cast s.d_ge

theorem d_one : 1 ≤ (s.d : ℝ) := le_trans (by norm_num) s.d_large

theorem d_pos : 0 < (s.d : ℝ) := one_pos.trans_le s.d_one

theorem a_pos : 0 < s.a := inv_pos.mpr (mul_pos s.b_pos s.d_pos)

theorem a_small : s.a ≤ 1 / 300 := squeeze_bound s.raw.b_ge s.d_large

theorem m_large : 9 ≤ s.m := by unfold m; nlinarith [s.d_large]
theorem m_pos : 0 < s.m := lt_of_lt_of_le (by norm_num) s.m_large

theorem mass : s.a ^ 2 * s.m = 1 / s.b ^ 2 := by
  unfold a m
  have := s.d_pos
  have := s.b_pos
  field_simp

end Seed

variable {s : Seed} {g : Ribbon} {F : R3 → R3} {r σ : ℝ} {p x : R3}

@[fun_prop] theorem Ribbon.continuous_n (g : Ribbon) : Continuous g.n := by
  have := g.gev.continuous
  unfold Ribbon.n
  fun_prop

theorem field_z (h : p ∈ g.field) : |p 2| ≤ 2 := by
  have h₁ : |g.θ (p 1) * p 0| ≤ 1 := by
    rw [abs_mul]
    exact ProductBound.le_one (g.bound _) (abs_nonneg _) h.1
  have := h.2.2.trans g.small
  unfold Ribbon.n at this
  rw [abs_le] at *
  constructor <;> linarith

theorem Ribbon.compact (g : Ribbon) : IsCompact g.field := by
  apply (isCompact_closedBall (0 : R3) 6).of_isClosed_subset
  · unfold Ribbon.field
    rw [ofPred_and, ofPred_and]
    exact IsClosed.inter (isClosed_le (by fun_prop) continuous_const)
      (IsClosed.inter (isClosed_le (by fun_prop) continuous_const)
        (isClosed_le (by fun_prop) continuous_const))
  · intro p hp
    rw [Metric.mem_closedBall, dist_zero_right]
    apply (norm_le_sum_coord p).trans
    simp [Fin.sum_univ_three]
    linarith [hp.1, hp.2.1, field_z hp]

theorem Works.close (h : Works s g F) (hp : p ∈ g.field) : |F p 0| < 2 := by
  rcases hp.1.lt_or_eq with e | e
  · linarith [s.a_pos, h.bound hp e]
  rw [(h.seam hp e).self_of_nhds, Seed.cuff, vec_x]
  rcases sign_cases e with f | f <;>
    rw [f, abs_lt] <;> constructor <;> linarith [s.a_pos, s.a_small]

theorem smallAt_eventually {S : Set R3} (h : IsCompact S) :
    ∀ᶠ r in 𝓝[>] 0, ∀ p ∈ S, smallAt r p := by
  apply mem_nhdsWithin_of_mem_nhds
  apply h.eventually_forall_of_forall_eventually
  intro p hp
  apply Eventually.and
  · exact ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by norm_num)
  · exact ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by norm_num)

theorem Works.small (h : Works s g F) : ∀ᶠ r in 𝓝[>] 0, Small g F r := by
  filter_upwards [smallAt_eventually g.compact,
      smallAt_eventually (g.compact.image_of_continuousOn h.gev.continuousOn),
      Ioo_mem_nhdsGT (show (0 : ℝ) < 0.1 by norm_num)] with r h₁ h₂ h₃
  exact ⟨h₃.1, h₃.2, h₁ _, fun hp => h₂ _ (mem_image_of_mem _ hp)⟩

@[simp] theorem atX_x (t) : atX t 0 = t := rfl
@[simp] theorem atX_y (t) : atX t 1 = 0 := rfl
@[simp] theorem atX_z (t) : atX t 2 = 0 := rfl

@[simp] theorem level_add (t) (p : R3) : level (atX t + p) = level p := by simp [level]
@[simp] theorem level_sub (p : R3) (t) : level (p - atX t) = level p := by simp [level]

@[simp] theorem volumeCoordinates_add (t) (p : R3) :
    volumeCoordinates (atX t + p) = atX t + volumeCoordinates p := by
  apply vec_ext <;> simp [volumeCoordinates]
@[simp] theorem volumeCoordinates_sub (p : R3) (t) :
    volumeCoordinates (p - atX t) = volumeCoordinates p - atX t := by
  apply vec_ext <;> simp [volumeCoordinates]

@[simp] theorem pole_left : pole (-1) = 0 := by apply vec_ext <;> norm_num [pole]

theorem norm_pole (h : |σ| = 1) : ‖pole σ‖ ≤ 4 := by
  apply (norm_le_sum_coord _).trans
  rcases sign_cases h with rfl | rfl <;> norm_num [pole, Fin.sum_univ_three]

theorem pair_union (S) : pair S = S ∪ (pole 1 + ·) '' S := by
  ext p
  constructor
  · rintro ⟨σ, h, hp⟩
    rcases sign_cases h with rfl | rfl
    · exact .inr ⟨_, hp, by simp⟩
    · exact .inl (by simpa using hp)
  · rintro (hp | ⟨x, hx, rfl⟩)
    · exact ⟨-1, by simp, by simpa⟩
    · exact ⟨1, by simp, by simpa⟩

theorem left_subset_pair {S} : S ⊆ pair S := (pair_union S).symm ▸ subset_union_left

theorem compact_pair {S} (h : IsCompact S) : IsCompact (pair S) :=
  (pair_union S).symm ▸ h.union (h.image (by fun_prop))

theorem pair_room_subset : pair room ⊆ pair disk := by
  rintro x ⟨σ, h, hx⟩; exact ⟨_, h, room_subset_disk hx⟩

@[simp] theorem board_x (r) (p : R3) : board r p 0 = 2 + p 0 := rfl

@[fun_prop] theorem continuous_mount (r) : Continuous (mount r) := by
  unfold mount; fun_prop

@[fun_prop] theorem continuous_board (r) : Continuous (board r) := by
  unfold board; fun_prop

theorem compact_body (g r) : IsCompact (body g r) :=
  (compact_pair isCompact_disk).union (g.compact.image (continuous_board _))

theorem disk_body : disk ⊆ body g r :=
  left_subset_pair.trans subset_union_left

variable {w : Set ℝ}

theorem lit_body : lit g r w ⊆ body g r :=
  union_subset_union pair_room_subset (image_mono inter_subset_left)

theorem compact_lit (g r) (hw : IsClosed w) : IsCompact (lit g r w) :=
  (compact_pair isCompact_room).union
    ((g.compact.inter_right (hw.preimage (by fun_prop))).image (continuous_board _))

namespace smallAt

theorem near (h : smallAt r p) : ∀ᶠ q in 𝓝 p, smallAt r q :=
  Eventually.and (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const h.1)
    (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const h.2)

theorem radius (h : smallAt r p) : -π < mount r p 1 := by
  exact lt_trans (by linarith [Real.two_le_pi]) (abs_lt.mp h.1).1

theorem level_board (h : smallAt r p) :
    level (board r p) = r * p 1 := level_volumeCoordinates h.radius

theorem abs_level (h : smallAt r p) : |level (board r p)| < 0.3 :=
  h.level_board.symm ▸ h.1

theorem inj {q} (hr : r ≠ 0) (h : smallAt r p) (k : smallAt r q)
    (e : board r p = board r q) : p = q := by
  obtain ⟨n, eq⟩ := (volumeCoordinates_eq_volumeCoordinates h.radius k.radius).mp e
  have hz : Same (r * p 2) (r * q 2) := ⟨n, by
    change mount r q 2 = _
    rw [eq]; rfl⟩
  refine vec_ext ?_ (mul_left_cancel₀ hr ?_) (mul_left_cancel₀ hr (hz.eq_of_lt_one ?_))
  · simpa using congrArg (fun a : R3 => a 0) e
  · rw [← h.level_board, ← k.level_board, e]
  · linarith [abs_sub (r * p 2) (r * q 2), h.2, k.2]

end smallAt

theorem disk_norm (hx : x ∈ pair disk) : ‖x‖ ≤ 6 := by
  obtain ⟨σ, h, hx⟩ := hx
  linarith [norm_le_norm_sub_add x (pole σ), norm_pole h, norm_lt_two_of_mem_disk hx]

theorem Small.norm (h : Small g F r) (hx : x ∈ body g r) : ‖x‖ ≤ 6 := by
  rcases hx with h | ⟨p, hp, rfl⟩
  · exact disk_norm h
  have hx : board r p - atX 2 ∈ disk := by
    rw [mem_disk, level_sub]
    refine ⟨by simpa using hp.1, ?_⟩
    linarith [(abs_lt.mp (h.small hp).abs_level).2]
  have h2 : ‖atX 2‖ ≤ 2 := by
    exact (norm_le_sum_coord _).trans (by norm_num [Fin.sum_univ_three])
  linarith [norm_le_norm_sub_add (board r p) (atX 2), norm_lt_two_of_mem_disk hx]

theorem disk_side (h : |σ| = 1) (hx : x - pole σ ∈ disk) :
    |x 0 - (2 + 2 * σ)| ≤ 1 ∧ 1 ≤ |x 0 - 2| := by
  refine ⟨hx.1, ?_⟩
  have h₁ : |x 0 - (2 + 2 * σ)| ≤ 1 := hx.1
  rcases sign_cases h with rfl | rfl
  · exact le_trans (by linarith [(abs_le.mp h₁).1]) (le_abs_self _)
  · exact le_trans (by linarith [(abs_le.mp h₁).2]) (neg_le_abs _)

theorem side_unique {τ} (h : |σ| = 1) (g : |τ| = 1)
    (hx : x - pole σ ∈ disk) (hy : x - pole τ ∈ disk) : σ = τ := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp (disk_side h hx).1
  obtain ⟨h₃, h₄⟩ := abs_le.mp (disk_side g hy).1
  rcases sign_cases h with rfl | rfl <;> rcases sign_cases g with rfl | rfl <;> linarith

theorem room_side (hx : |x 0 - (2 + 2 * σ)| ≤ 1) (hy : |level x| ≤ 1) :
    x - pole σ ∈ room :=
  ⟨hx, by simpa [pole]⟩

theorem room_loc (hx : |x 0 - 2| ∈ Icc 1 3) (hy : |level x| ≤ 1) : x ∈ pair room := by
  obtain ⟨hx₁, hx₂⟩ := hx
  rcases abs_cases (x 0 - 2) with h | h
  · exact ⟨1, by simp, room_side (by rw [abs_le]; constructor <;> linarith [h.1]) hy⟩
  · exact ⟨-1, by simp, room_side (by rw [abs_le]; constructor <;> linarith [h.1]) hy⟩

theorem smallAt.lands (h : smallAt r p) (hx : 1 ≤ |p 0|) (hx' : |p 0| ≤ 3) :
    board r p ∈ pair room :=
  room_loc (by simpa using And.intro hx hx') (h.abs_level.le.trans (by norm_num))

theorem Model.lands {M} (h : Model s g F r M) (hp : p ∈ g.field) (hx : 1 ≤ |F p 0|) :
    board r (F p) ∈ pair room :=
  (h.small_out hp).lands hx ((h.works.close hp).le.trans (by norm_num))

theorem board_room (hs : |σ| = 1) (h : smallAt r p) (hx : p 0 = σ) :
    board r p - pole σ ∈ room := by
  refine room_side ?_ (le_trans h.abs_level.le (by norm_num))
  rw [board_x, hx]; rcases sign_cases hs with rfl | rfl <;> norm_num

theorem Fits.disk_eq {φ} (h : Fits s g F r φ) (hs : |σ| = 1)
    (hx : x - pole σ ∈ disk) : φ x = pole σ + s.f (x - pole σ) :=
  (h.onDisk hs hx).self_of_nhds

theorem Fits.gap_eq {φ} (h : Fits s g F r φ) (hp : p ∈ g.field) :
    φ (board r p) = board r (F p) :=
  (h.gap hp).self_of_nhds

end

/-! ## Local constant determinant helpers -/

section

open Ambient

structure Ratio (f : R3 → R3) (x : R3) (a : ℝ) : Prop where
  gev : GevreyAt f x
  near : ∀ᶠ y in 𝓝 x, detD f y = a

variable {f g : R3 → R3} {x : R3} {a b : ℝ}

namespace Ratio

theorem eq (h : Ratio f x a) : detD f x = a := h.near.self_of_nhds

theorem congr (h : Ratio f x a) (e : g =ᶠ[𝓝 x] f) : Ratio g x a := by
  refine ⟨h.gev.congr e, ?_⟩
  filter_upwards [h.near, e.eventuallyEq_nhds] with y hy he
  rw [detD_congr he, hy]

theorem invertible (h : Ratio f x a) (ha : a ≠ 0) : (fderiv ℝ f x).IsInvertible :=
  invertible_det (by rwa [← detD, h.eq])

theorem map (h : Ratio f x a) (ha : a ≠ 0) : map f (𝓝 x) = 𝓝 (f x) :=
  h.gev.map_nhds (h.invertible ha)

theorem post (hf : Ratio f x a) (hg : Ratio g (f x) b) :
    Ratio (g ∘ f) x (b * a) := by
  refine ⟨hf.gev.post hg.gev, ?_⟩
  filter_upwards [hf.gev.eventually, hf.near,
    hf.gev.continuousAt.eventually hg.gev.eventually,
    hf.gev.continuousAt.eventually hg.near] with y h₁ h₂ h₃ h₄
  rw [detD_comp h₃ h₁, h₄, h₂]

theorem of_post_gev {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : R3 → E}
    (hf : Ratio f x a) (ha : a ≠ 0) (hc : GevreyAt (g ∘ f) x) : GevreyAt g (f x) := by
  obtain ⟨u, hu, hl, hr⟩ := hf.gev.exists_inverse (hf.invertible ha)
  conv at hc => rw [← hl.self_of_nhds]
  exact (hu.post hc).congr (hr.mono fun z h => congrArg g h.symm)

theorem of_post (hf : Ratio f x a) (ha : a ≠ 0) (hc : Ratio (g ∘ f) x (b * a)) :
    Ratio g (f x) b := by
  have hg := hf.of_post_gev ha hc.gev
  refine ⟨hg, ?_⟩
  rw [← hf.map ha, eventually_map]
  filter_upwards [hf.near, hc.near, hf.gev.eventually,
    hf.gev.continuousAt.eventually hg.eventually] with y e e' h k
  rw [detD_comp k h, e] at e'
  exact mul_right_cancel₀ ha e'

theorem add (hf : Ratio f x a) (c) : Ratio (fun p => c + f p) x a := by
  refine ⟨gevreyAt_const.add hf.gev, hf.near.mono ?_⟩
  intro p e; rwa [detD, fderiv_const_add]

end Ratio

theorem ratio_sub (c x : R3) : Ratio (fun p => p - c) x 1 :=
  ⟨by fun_prop, .of_forall fun _ => by rw [detD, fderiv_sub_const]; exact detD_id _⟩

theorem ratio_volumeCoordinates (h : -π < x 1) : Ratio volumeCoordinates x 1 := by
  refine ⟨gAt_volumeCoordinates h, ?_⟩
  have : ∀ᶠ y in 𝓝 x, -π < y 1 :=
    ContinuousAt.eventually_lt continuousAt_const (by fun_prop) h
  exact this.mono fun y hy => det_volumeCoordinates hy

theorem ratio_axes (a b c : ℝ) (x : R3) : Ratio (axes a b c) x (a * b * c) := by
  refine ⟨by unfold axes; fun_prop, .of_forall (det_axes _ _ _)⟩

theorem ratio_scale (c : ℝ) (x : R3) : Ratio (fun p => c • p) x (c ^ 3) := by
  rw [pow_succ, sq]
  exact (ratio_axes c c c x).congr (.of_forall fun _ => vec_ext rfl rfl rfl)

theorem mount_eq (r : ℝ) : mount r = fun p => atX 2 + axes 1 r r p := by
  funext p
  apply vec_ext <;> simp [mount, axes]

theorem ratio_mount (r : ℝ) (x : R3) : Ratio (mount r) x (r ^ 2) := by
  rw [mount_eq, sq]
  apply Ratio.add
  simpa using ratio_axes 1 r r x

theorem smallAt.ratio {r : ℝ} (h : smallAt r x) : Ratio (board r) x (r ^ 2) :=
  by simpa only [one_mul] using! (ratio_mount r x).post (ratio_volumeCoordinates h.radius)

theorem fderiv_mount (r : ℝ) (p v : R3) : fderiv ℝ (mount r) p v = axes 1 r r v := by
  rw [mount_eq, fderiv_const_add, axes_eq, ContinuousLinearMap.fderiv]

variable {s : Seed} {g : Ribbon} {F φ : R3 → R3} {r : ℝ}

theorem Fits.ratio (h : Fits s g F r φ) (hw : Works s g F) (hs : Small g F r)
    (hx : x ∈ body g r) : Ratio φ x (1 / s.b ^ 2) := by
  rcases hx with ⟨σ, hσ, hx⟩ | ⟨p, hp, rfl⟩
  · refine Ratio.congr (Ratio.add ?_ _) (h.onDisk hσ hx)
    have hf : Ratio s.f (x - pole σ) (1 / s.b ^ 2) :=
      ⟨s.vol.gev _ hx, (nhds_le_nhdsSet hx) s.vol.det⟩
    simpa only [mul_one] using! (ratio_sub (pole σ) x).post hf
  · apply (hs.small hp).ratio.of_post (pow_ne_zero _ hs.pos.ne')
    have hf : Ratio F p (1 / s.b ^ 2) :=
      ⟨hw.gev _ hp, (nhds_le_nhdsSet hp) hw.det⟩
    rw [mul_comm]
    exact (hf.post (hs.small_out hp).ratio).congr (h.gap hp)

end

/-! ## Gluing disk and gap maps -/

private theorem glue_aux {A B : Set R3} {E : Type*} (hA : IsClosed A) (hB : IsClosed B)
    (f g : R3 → E) (he : ∀ x ∈ A, x ∈ B → f =ᶠ[𝓝 x] g) :
    ∃ u : R3 → E, (∀ x ∈ A, u =ᶠ[𝓝 x] f) ∧ (∀ x ∈ B, u =ᶠ[𝓝 x] g) := by
  let C := (interior {x | f x = g x})ᶜ
  have hd : Disjoint A (B ∩ C) :=
    disjoint_left.mpr fun x hx h => h.2 (mem_interior_iff_mem_nhds.mpr (he x hx h.1))
  obtain ⟨U, V, hU, hV, hAU, hBV, hUV⟩ :=
    normal_separation hA (hB.inter isOpen_interior.isClosed_compl) hd
  classical
  refine ⟨fun x => if x ∈ U then f x else g x, ?_, ?_⟩
  · intro x hx
    exact (hU.eventually_mem (hAU hx)).mono fun y hy => ite_eq_left hy
  · intro x hx
    by_cases h : x ∈ C
    · exact (hV.eventually_mem (hBV ⟨hx, h⟩)).mono fun y hy =>
        ite_eq_right (disjoint_right.mp hUV hy)
    · have : ∀ᶠ y in 𝓝 x, f y = g y :=
        mem_interior_iff_mem_nhds.mp (not_not.mp h)
      filter_upwards [this] with y hy
      simp [hy]

variable {s : Seed} {g : Ribbon} {F φ : R3 → R3} {r σ : ℝ} {p x : R3}

theorem seam_of_disk (hp : p ∈ g.field) (hs : |σ| = 1)
    (hx : board r p - pole σ ∈ disk) : p 0 = σ := by
  have h := (disk_side hs hx).1
  rw [board_x, abs_le] at h
  obtain ⟨h₁, h₂⟩ := abs_le.mp hp.1
  rcases sign_cases hs with rfl | rfl <;> linarith [h.1, h.2]

/-- Glue data (the step, or a field on the dumbbell) across a seam:
pull back with the board map and use general gluing of germs on closed sets. -/
theorem Small.glue {E : Type*} (h : Small g F r)
    (d : ℝ → R3 → E) (e : R3 → E)
    (coh : ∀ p ∈ g.field, |p 0| = 1 → d (p 0) ∘ board r =ᶠ[𝓝 p] e) :
    ∃ u : R3 → E,
      (∀ σ x, |σ| = 1 → x - pole σ ∈ disk → u =ᶠ[𝓝 x] d σ) ∧
      ∀ p ∈ g.field, u ∘ board r =ᶠ[𝓝 p] e := by
  let D σ := {x | x - pole σ ∈ disk}
  have hd (σ) : IsClosed (D σ) := isCompact_disk.isClosed.preimage (by fun_prop)
  obtain ⟨v, v₁, v₂⟩ := glue_aux (hd 1) (hd (-1)) (d 1) (d (-1)) fun x hx hy => by
    have h : (1 : ℝ) = -1 := side_unique (by simp) (by simp) hx hy
    norm_num at h
  have hv (σ x) (hs : |σ| = 1) (hx : x - pole σ ∈ disk) : v =ᶠ[𝓝 x] d σ := by
    rcases sign_cases hs with rfl | rfl
    · exact v₁ x hx
    · exact v₂ x hx
  let S := {p | smallAt r p}
  have inj : InjOn (board r) S := fun _ hx _ hy => smallAt.inj h.pos.ne' hx hy
  let w := e ∘ Function.invFunOn (board r) S
  have hw (p) (hp : p ∈ g.field) : w ∘ board r =ᶠ[𝓝 p] e :=
    (h.small hp).near.mono fun q hq => congrArg e (inj.leftInvOn_invFunOn hq)
  obtain ⟨u, u₁, u₂⟩ := glue_aux (compact_pair isCompact_disk).isClosed
    (g.compact.image (continuous_board r)).isClosed v w (by
      rintro _ ⟨σ, hs, hx⟩ ⟨p, hp, rfl⟩
      apply (hv σ _ hs hx).trans
      obtain rfl := seam_of_disk hp hs hx
      rw [← (h.small hp).ratio.map (pow_ne_zero _ h.pos.ne')]
      exact eventually_map.mpr ((coh p hp hs).trans (hw p hp).symm))
  refine ⟨u, fun σ x hs hx => (u₁ _ ⟨_, hs, hx⟩).trans (hv σ x hs hx), ?_⟩
  intro p hp
  exact ((u₂ _ ⟨_, hp, rfl⟩).comp_tendsto (continuous_board r).continuousAt).trans (hw p hp)

def Seed.wind (s : Seed) := coil s.b s.d s.d s.c

theorem Seed.wind_eq (s : Seed) (p : R3) :
    s.wind p = vec (s.c (p 2) 0 + s.a * p 0) (s.c (p 2) 1 + s.a * p 1) (s.m * p 2) := by
  simp [Seed.wind, coil, Seed.a, Seed.m, sq, vec]
  constructor <;> ring

theorem seam_coil (he : s.c (r * p 2) = 0) (σ : ℝ) :
    pole σ + s.wind (mount r p - pole σ) = mount r (s.cuff σ p) := by
  rw [s.wind_eq]
  apply vec_ext <;> simp [mount, pole, he, Seed.cuff] <;> ring

/-- Here the seed needs to be marked (no transverse offset near the mark). -/
theorem Works.glue (h : Works s g F) : ∀ᶠ r in 𝓝[>] 0, ∃ φ, Fits s g F r φ := by
  obtain ⟨d, hd, he⟩ := Metric.eventually_nhds_iff.mp s.raw.mark
  filter_upwards [h.small, eventually_nhdsWithin_of_eventually_nhds
    (eventually_lt_nhds (half_pos hd))] with r k hr
  refine (k.glue (fun σ x => pole σ + s.f (x - pole σ)) (board r ∘ F) ?_).imp fun φ ⟨h₁, h₂⟩ =>
    ⟨fun hs hx => h₁ _ _ hs hx, fun hp => h₂ _ hp⟩
  intro p hp hs
  have hc : mount r p - pole (p 0) ∈ ctube 1 1 := by
    constructor
    · change |2 + p 0 - (2 + 2 * p 0)| ≤ 1
      rw [show 2 + p 0 - (2 + 2 * p 0) = -(p 0) by ring, abs_neg, hs]
    · simpa [pole, mount] using le_trans (k.small hp).1.le (by norm_num : (0.3 : ℝ) ≤ 1)
  have hcont : ContinuousAt (fun q => mount r q - pole (p 0)) p := by fun_prop
  have hz : ∀ᶠ q in 𝓝 p, dist (r * q 2) 0 < d := by
    refine ContinuousAt.eventually_lt (by fun_prop) continuousAt_const ?_
    rw [Real.dist_0_eq_abs, abs_mul, abs_of_pos k.pos]
    nlinarith [field_z hp, k.pos]
  filter_upwards [h.seam hp hs, hcont.eventually (s.raw.wind _ hc), hz] with q e₁ e₂ e₃
  simp only [Function.comp_apply, e₁, board]
  rw [← seam_coil (he e₃), pole, ← volumeCoordinates_sub, volumeCoordinates_add]
  exact congrArg _ e₂

theorem Seed.linear_near (s : Seed) (hx : x ∈ disk) (h : s.f x ∈ rail) :
    ∀ᶠ y in 𝓝 x, s.f y 0 = s.a * y 0 := by
  have hx' := (s.raw.access x hx).mp h
  let p := vec (x 0) 0 0
  have hp : p ∈ ctube 1 1 := ⟨hx.1, by simp [p]⟩
  have he : volumeCoordinates p = x :=
    (volumeCoordinates_mark (x 0)).trans (vec_ext rfl hx'.1.symm hx'.2.symm)
  have ht : Tendsto (fun q : R3 => q 2) (𝓝 p) (𝓝 0) :=
    (show ContinuousAt (fun q : R3 => q 2) p by fun_prop)
  rw [← he, ← map_nhds_volumeCoordinates (by simp [p, Real.pi_pos]), eventually_map]
  filter_upwards [s.raw.wind p hp, ht.eventually s.raw.mark] with q e hz
  change s.f (volumeCoordinates q) = volumeCoordinates (s.wind q) at e
  rw [e, s.wind_eq, hz]
  simp [volumeCoordinates]

/-- No other branches near the rail. By compactness and the access property,
a disk output meeting even the *extended* gap lies in the compressed axial strip
coming from the single marked turn. -/
theorem Seed.protect (s : Seed) {S : Set R3} (hS : IsCompact S) :
    ∀ᶠ r in 𝓝[>] 0, ∀ x ∈ disk, ∀ p ∈ S,
      s.f x 1 = board r p 1 → s.f x 2 = board r p 2 → |s.f x 0| ≤ s.a := by
  let u (x : R3) := (x 1, x 2)
  have hu : Continuous u := by unfold u; fun_prop
  have h : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ y ∈ disk ×ˢ S,
      u (s.f y.1) = u (board r y.2) → s.f y.1 0 = s.a * y.1 0 := by
    refine (isCompact_disk.prod hS).eventually_forall_of_forall_eventually fun y hy => ?_
    by_cases he : u (s.f y.1) = u (board 0 y.2)
    · have hx : s.f y.1 ∈ rail := by
        simpa [u, board, mount, volumeCoordinates, mem_rail] using he
      filter_upwards [(continuous_fst.comp continuous_snd).continuousAt.eventually
        (s.linear_near hy.1 hx)] with z hz using fun _ => hz
    · have h₁ : ContinuousAt (fun z => u (s.f z.2.1)) ((0 : ℝ), y) :=
        hu.continuousAt.comp' ((s.raw.gev _ hy.1).continuousAt.comp'
          (x := ((0 : ℝ), y)) (f := fun z => z.2.1) (by fun_prop))
      have h₂ : ContinuousAt (fun z => u (board z.1 z.2.2)) ((0 : ℝ), y) := by
        unfold board mount; fun_prop
      exact ((h₁.sub h₂).eventually_ne (sub_ne_zero.mpr he)).mono
        fun z hz e => (hz (sub_eq_zero.mpr e)).elim
  apply eventually_nhdsWithin_of_eventually_nhds
  filter_upwards [h] with r hr x hx p hp h₁ h₂
  rw [show s.f x 0 = s.a * x 0 from hr (x, p) ⟨hx, hp⟩ (Prod.ext h₁ h₂), abs_mul,
    abs_of_pos s.a_pos]
  exact mul_le_of_le_one_right s.a_pos.le hx.1

theorem Fits.disk_next (h : Fits s g F r φ) (hs : |σ| = 1) (hx : x - pole σ ∈ disk) :
    φ x - pole σ ∈ disk := by
  rw [h.disk_eq hs hx, add_sub_cancel_left]
  exact s.raw.mapsTo_disk hx

theorem Fits.disk_inj (h : Fits s g F r φ) : InjOn φ (pair disk) := by
  rintro x ⟨σ, hs, hx⟩ y ⟨τ, ht, hy⟩ e
  obtain rfl := side_unique hs ht (h.disk_next hs hx) (e.symm ▸ h.disk_next ht hy)
  rw [h.disk_eq hs hx, h.disk_eq ht hy] at e
  exact sub_left_inj.mp (s.raw.inj hx hy (add_left_cancel e))

/-- Consequently there can be no collision with a gap output except at the seams;
the step on the whole dumbbell is injective. -/
theorem Works.no_collision (hw : Works s g F) :
    ∀ᶠ r in 𝓝[>] 0, ∀ φ, Fits s g F r φ → InjOn φ (body g r) := by
  filter_upwards [hw.small, s.protect (g.compact.image_of_continuousOn hw.gev.continuousOn)]
    with r k sep φ h
  have cross {x p} (hd : x ∈ pair disk) (hp : p ∈ g.field)
      (e : φ x = φ (board r p)) : x = board r p := by
    rcases hp.1.eq_or_lt with hm | hm
    · exact h.disk_inj hd ⟨_, hm, room_subset_disk (board_room hm (k.small hp) rfl)⟩ e
    · obtain ⟨σ, hs, hx⟩ := hd
      rw [h.disk_eq hs hx, h.gap_eq hp] at e
      have ha := sep _ hx _ (show F p ∈ F '' g.field from ⟨_, hp, rfl⟩)
        (by rw [← e]; simp [pole]) (by rw [← e]; simp [pole])
      have he : (2 + 2 * σ) + s.f (x - pole σ) 0 = 2 + F p 0 :=
        congrArg (fun z : R3 => z 0) e
      obtain ⟨h₁, h₂⟩ := abs_le.mp ha
      obtain ⟨h₃, h₄⟩ := abs_lt.mp (hw.bound hp hm)
      exfalso
      rcases sign_cases hs with rfl | rfl <;> linarith only [he, h₁, h₂, h₃, h₄]
  rintro x (hx | ⟨p, hp, rfl⟩) y (hy | ⟨q, hq, rfl⟩) e
  · exact h.disk_inj hx hy e
  · exact cross hx hq e
  · exact (cross hy hp e.symm).symm
  · rw [h.gap_eq hp, h.gap_eq hq] at e
    rw [hw.inj hp hq (smallAt.inj k.pos.ne' (k.small_out hp) (k.small_out hq) e)]

variable {w : Set ℝ}

/-- Gap point, possibly in or on the seam to a room. -/
theorem board_interior (hr : r ≠ 0) (hk : smallAt r p) (hx : |p 0| < 3)
    (hb : |p 0| ≤ 1 → |p 1| < 2 ∧ |g.n p| < g.ε ∧ p 1 ∈ interior w) :
    board r p ∈ interior (lit g r w) := by
  have ht : ∀ᶠ q in 𝓝 p, |q 0| ≤ 1 → |q 1| < 2 ∧ |g.n q| < g.ε ∧ q 1 ∈ w := by
    rcases le_or_gt |p 0| 1 with h | h
    · obtain ⟨h₁, h₂, h₃⟩ := hb h
      have he : ∀ᶠ q in 𝓝 p, |q 1| < 2 ∧ |g.n q| < g.ε ∧ q 1 ∈ w :=
        Eventually.and (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const h₁)
          (Eventually.and (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const h₂)
            ((show ContinuousAt (fun q : R3 => q 1) p by fun_prop).eventually
              (mem_interior_iff_mem_nhds.mp h₃)))
      exact he.mono fun _ t _ => t
    · have he : ∀ᶠ q in 𝓝 p, 1 < |q 0| :=
        ContinuousAt.eventually_lt continuousAt_const (by fun_prop) h
      exact he.mono fun _ t u => (t.not_ge u).elim
  have hx' : ∀ᶠ q in 𝓝 p, |q 0| < 3 :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const hx
  rw [mem_interior_iff_mem_nhds, ← hk.ratio.map (pow_ne_zero _ hr), mem_map]
  filter_upwards [hx', hk.near, ht] with q h₁ h₂ h₃
  rcases le_total 1 |q 0| with h | h
  · apply Or.inl
    exact h₂.lands h h₁.le
  · obtain ⟨hy, hz, hw⟩ := h₃ h
    exact Or.inr ⟨_, ⟨⟨h, hy.le, hz.le⟩, hw⟩, rfl⟩

theorem pairInterior {S} (hs : |σ| = 1) (hx : x - pole σ ∈ interior S) :
    x ∈ interior (pair S) := by
  have hc : ContinuousAt (fun y => y - pole σ) x := by fun_prop
  rw [mem_interior_iff_mem_nhds] at *
  exact mem_of_superset (hc hx) fun y hy => ⟨_, hs, hy⟩

/-- In the transverse coordinate, every selected gap point returning to
the gap lands strictly in the selected range. -/
def Returns (g : Ribbon) (F : R3 → R3) (w : Set ℝ) :=
  ∀ p ∈ g.field, p 1 ∈ w → |F p 0| ≤ 1 → F p 1 ∈ interior w

theorem returns_univ : Returns g F univ := by simp [Returns]

variable (h : Fits s g F r φ)

include h

theorem Fits.roomNext (hx : x ∈ pair room) : φ x ∈ interior (pair room) := by
  obtain ⟨_, hs, hx⟩ := hx
  apply pairInterior hs
  rw [h.disk_eq hs (room_subset_disk hx), add_sub_cancel_left]
  obtain ⟨h₁, h₂⟩ := s.raw.maps_room _ hx
  exact mem_interior_room (h₁.trans (by norm_num)) (h₂.trans (by norm_num))

theorem Fits.mapsLit (hw : Works s g F) (k : Small g F r) (ret : Returns g F w) :
    MapsTo φ (lit g r w) (interior (lit g r w)) := by
  rintro x (hx | ⟨p, ⟨hp, hpw⟩, rfl⟩)
  · exact interior_mono subset_union_left (h.roomNext hx)
  · rw [h.gap_eq hp]
    apply board_interior k.pos.ne' (k.small_out hp) ((hw.close hp).trans (by norm_num))
    intro hr
    exact ⟨(hw.back hp hr).1, (hw.back hp hr).2, ret p hp hpw hr⟩

theorem Fits.mapsBody (hw : Works s g F) (k : Small g F r) :
    MapsTo φ (body g r) (interior (body g r)) := by
  rintro x (⟨σ, hs, hx⟩ | ⟨p, hp, rfl⟩)
  · apply interior_mono subset_union_left
    apply pairInterior hs
    rw [h.disk_eq hs hx, add_sub_cancel_left]
    exact mem_interior_disk (s.raw.maps _ hx).1 (s.raw.maps _ hx).2
  · exact interior_mono lit_body
      (h.mapsLit hw k returns_univ (Or.inr ⟨_, ⟨hp, trivial⟩, rfl⟩))

end VorticityPreparation.VortexWinding.Bell

end

end OAI.MathematicalPhysics.NavierStokes
