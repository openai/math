module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Early
public import OAI.MathematicalPhysics.NewtonianGravity.One.Probes
import OAI.MathematicalPhysics.NewtonianGravity.Cluster
import OAI.MathematicalPhysics.NewtonianGravity.NBodyBasic
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic
import OAI.MathematicalPhysics.NewtonianGravity.One.Angle
import OAI.MathematicalPhysics.NewtonianGravity.One.UTrop

noncomputable section

open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.FastHom

open ContinuousLinearMap renaming
  map_sub → clm_sub,
  map_smul → clm_smul,
  map_add → clm_add,
  map_zero → clm_zero

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Sites

open Ul Site
open scoped Gauge

variable {ι κ : Type} {d : ℕ} {m : Mass ι}
variable [Fintype ι] (s : Sites m κ)

/-! ## Center, roots, sibling and binary give coordinates -/

omit [Fintype ι] in
theorem coeff_le_one (i) : |s.coeff i| ≤ 1 := by
  have a := s.wt_pos A
  have b := s.wt_pos B
  have h := add_pos a b
  cases i using Site.cases with
  | a =>
    rw [A, coeff, abs_neg, abs_of_pos (div_pos b h), div_le_one h]
    exact le_add_of_nonneg_left a.le
  | b =>
    rw [B, coeff, abs_of_pos (div_pos a h), div_le_one h]
    exact le_add_of_nonneg_right b.le
  | o k => rw [out, coeff, abs_zero]; exact zero_le_one

omit [Fintype ι] in
theorem pair_bound {q : Config ι d} (hX : s.X q = 0) (hx : s.x q = 0)
    (p r : ι) : ‖q p - q r‖ ≤ 2 * ‖s.Y q‖ := by
  have h (p) : ‖q p - s.base q‖ ≤ ‖s.Y q‖ := by
    obtain ⟨i, hi⟩ := s.cover p
    have ht := (s.hm.norm_rel_le hi q).trans (s.part_diam q i)
    rw [hx, norm_zero, norm_le_zero_iff] at ht
    rw [show q p = s.pos i q from sub_eq_zero.mp ht, pos_sub_base, hX, clm_zero,
      Pi.zero_apply, zero_add, norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (s.coeff_le_one i)
  rw [← sub_sub_sub_cancel_right _ _ (s.base q), two_mul]
  exact (norm_sub_le ..).trans (add_le_add (h _) (h _))

theorem chart_kernel {q : Config ι d} (hc : m.cm q = 0)
    (hX : s.X q = 0) (hY : s.Y q = 0) (hx : s.x q = 0) : q = 0 := by
  funext p
  change q p = 0
  rw [← hc]
  refine (s.hm.center_eq_of_const ⟨p, Finset.mem_univ _⟩ fun r _ => ?_).symm
  have h := s.pair_bound hX hx r p
  rwa [hY, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at h

theorem chart_ext {q q' : Config ι d} (hc : m.cm q = m.cm q')
    (hX : s.X q = s.X q') (hY : s.Y q = s.Y q') (hx : s.x q = s.x q') :
    q = q' :=
  sub_eq_zero.mp <| s.chart_kernel (by rw [clm_sub, hc, sub_self])
    (by rw [clm_sub, hX, sub_self]) (by rw [clm_sub, hY, sub_self])
    (by rw [clm_sub, hx, sub_self])

/-! ## Angular decomposition -/

/-- Sibling reduced mass. -/
def μ := s.reduced A B

/-- Binary reduced mass. -/
def ν := m s.fst * m s.snd / (m s.fst + m s.snd)

omit [Fintype ι] in
theorem μ_pos : 0 < s.μ := s.reduced_pos ..

omit [Fintype ι] in
theorem ν_pos : 0 < s.ν := div_pos (mul_pos (s.hm _) (s.hm _))
  (add_pos (s.hm _) (s.hm _))

open Finset

/-- Particles in a root. -/
def rp : Option κ → Finset ι := fun r => r.elim s.sib (fun k => s.part (out k))

omit [Fintype ι] in
theorem mem_rp {p r} : p ∈ s.rp r ↔ ∃ i : Site κ, i.root = r ∧ p ∈ s.part i := by
  constructor
  · cases r with
    | none =>
      exact fun h => (s.mem_sib.mp h).elim (fun ha => ⟨A, rfl, ha⟩)
        (fun hb => ⟨B, rfl, hb⟩)
    | some k => exact fun h => ⟨out k, rfl, h⟩
  · rintro ⟨i, rfl, h⟩
    cases i using Site.cases with
    | a => exact s.mem_sib.mpr (.inl h)
    | b => exact s.mem_sib.mpr (.inr h)
    | o => exact h

omit [Fintype ι] in
theorem rp_mass : m.lump s.rp = s.rmass := by
  funext r
  cases r with
  | none => exact s.wt_sib
  | some => rfl

variable [Fintype κ]

omit [Fintype ι] in
theorem rp_rel (q : Config ι d) :
    s.rmass.rel univ (m.sites s.rp q) = s.rmass.rel univ (embed (s.X q)) := by
  let c : Config (Option κ) d := fun _ => s.base q
  have e : m.sites s.rp q = embed (s.X q) + c := by
    funext r
    cases r <;> simp only [Pi.add_apply, embed_none, embed_some, zero_add, X_apply, c,
      sub_add_cancel] <;> rfl
  rw [e, clm_add, add_eq_left]
  funext i
  exact sub_eq_zero.mpr
    (s.rootMass_pos.center_eq_of_const univ_nonempty (fun _ _ => rfl)).symm

theorem rp_spin (z : Phase ι d) :
    ∑ r, m.cJ (s.rp r) z =
      s.μ • wedge (s.Y z.1) (s.Y z.2) + s.ν • wedge (s.x z.1) (s.x z.2) := by
  classical
  have e : ∑ i, m.cJ (s.part i) z = s.ν • wedge (s.x z.1) (s.x z.2) := by
    rw [sum_eq_single_of_mem _ (mem_univ s.bin), s.part_bin]
    · exact s.hm.cJ_pair s.ne z
    · intro i _ h
      obtain ⟨p, hp⟩ := s.exists_singleton h
      rw [hp, s.hm.cJ_singleton]
  rw [← e, Site.sum, Fintype.sum_option]
  change m.cJ s.sib z + _ = _
  rw [s.sib_eq, s.hm.cJ_union (s.disj A_ne_B), add_comm (_ + _) (_ • _), add_assoc]
  rfl

theorem rp_split (z : Phase ι d) :
    m.cJ univ z = ∑ r, m.cJ (s.rp r) z + s.rootJ (s.X z.1) (s.X z.2) := by
  classical
  have hd : (↑(univ : Finset (Option κ)) : Set _).PairwiseDisjoint s.rp := by
    refine fun _ _ _ _ h => disjoint_left.mpr fun {p} hp hp' => ?_
    obtain ⟨i, rfl, hi⟩ := s.mem_rp.mp hp
    obtain ⟨j, rfl, hj⟩ := s.mem_rp.mp hp'
    exact h (congrArg _ (s.eq_of_mem hi hj))
  have hu : univ.biUnion s.rp = univ := by
    refine eq_univ_of_forall fun p => mem_biUnion.mpr ?_
    obtain ⟨i, hi⟩ := s.cover p
    exact ⟨_, mem_univ _, s.mem_rp.mpr ⟨i, rfl, hi⟩⟩
  rw [← hu, s.hm.cJ_biUnion hd, s.rp_mass, Mass.cJ, s.rp_rel, s.rp_rel]
  rfl

omit [Fintype ι] in
theorem rootJ_sub_smul (x p : Config κ d) (t : ℝ) :
    s.rootJ (x - t • p) p = s.rootJ x p := by
  rw [rootJ, rootJ, Mass.cJ_eq, Mass.cJ_eq]
  simp only [clm_sub, clm_smul, Pi.sub_apply, Pi.smul_apply, sub_apply,
    smul_apply, wedge_self, smul_zero, sub_zero]

theorem split (z : Phase ι d) :
    m.J z =
      s.rootJ (s.retro z.1 z.2) (s.X z.2) +
      (s.μ • wedge (s.Y z.1) (s.Y z.2) + s.ν • wedge (s.x z.1) (s.x z.2)) +
      m.total • wedge (m.cm z.1) (m.cm z.2) := by
  have h := s.hm.covariance wedge univ z.1 z.2
  change (m.inMass _).J z = m.cJ _ z + _ at h
  rw [Mass.inMass_univ, s.rp_split, s.rp_spin, add_comm _ (s.rootJ ..)] at h
  rw [retro, s.rootJ_sub_smul]
  exact h

/-! ## Change of variables -/

open scoped FastEntropy

abbrev Back (d : ℕ) := (V d × V d) × ℝ

/-- Remaining variables at fixed packet. -/
abbrev Residual (d : ℕ) := Back d × V d × V d × V d

/-- Intermediate product, peeling the first packet field separately. -/
abbrev Mid (κ : Type) (d : ℕ) :=
  Config κ d × (Config κ d × V d) × Residual d

def initial : Phase ι d × ℝ →ₗ[ℝ] Mid κ d where
  toFun z := (s.X z.1.1, (s.X z.1.2, s.Y z.1.2),
    ((m.cm z.1.1, m.cm z.1.2), z.2),
    s.Y z.1.1, s.x z.1.1, s.x z.1.2)
  map_add' z z' := by simp only [Prod.fst_add, Prod.snd_add, clm_add]; rfl
  map_smul' c z := by simp only [Prod.smul_fst, Prod.smul_snd, clm_smul]; rfl

open Module in
include s in
theorem mid_dim : finrank ℝ (Phase ι d × ℝ) = finrank ℝ (Mid κ d) := by
  simp only [Mid, Residual, Back, Phase, Config, finrank_prod, finrank_pi_fintype,
    sum_const, card_univ, smul_eq_mul, s.card]
  ring

omit [Fintype κ] in
theorem initial_inj : Function.Injective (s.initial (d := d)) := by
  intro z z' h
  simp only [initial, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq] at h
  obtain ⟨hX, ⟨hp, hz⟩, ⟨⟨hc, hv⟩, hu⟩, hY, hx, hw⟩ := h
  exact Prod.ext (Prod.ext (s.chart_ext hc hX hY hx) (s.chart_ext hv hp hz hw)) hu

variable [World] {g : Gauge (Ul ℝ)}

@[ultra] def shift (x : Ul (Config κ d))
    (y : Ul ((Config κ d × V d) × Residual d)) : Ul (Config κ d) :=
  x - (inn y.snd.snd.fst y.fst.snd / un y.fst.snd ^ 2) • y.fst.fst

omit [World] in
theorem shift_aux {E F : Type} [TopologicalSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {x p : E → F} {a b : E → ℝ}
    (hx : Continuous x) (hp : Continuous p) (ha : Continuous a) (hb : Continuous b) :
    Cloud.MapB (fun e => x e - (a e / b e) • p e) := by
  borelize E F
  exact hx.measurable.sub ((ha.measurable.div hb.measurable).smul hp.measurable)

theorem shift_ok {t : Set (Ul (Mid κ d))} :
    Change g t (fun z => pair (shift z.fst z.snd) z.snd) := by
  refine Change.triangular_left ?_ (fun _ _ => Change.sub_const _)
  transfer
  exact ⟨trivial, shift_aux continuous_fst continuous_snd.fst.fst
    (continuous_snd.snd.snd.fst.inner continuous_snd.fst.snd)
    (continuous_snd.fst.snd.norm.pow 2)⟩

@[ultra] def tail (z : Ul (Phase ι d × ℝ)) : Ul (Residual d) :=
  pair
    (pair (pair (m.uc univ z.fst.fst) (m.uc univ z.fst.snd)) z.snd)
    (pair (s.uY z.fst.fst) (pair (s.ux z.fst.fst) (s.ux z.fst.snd)))

/-- To pass to packet coordinates we have a fixed linear change, a
shear turning current root coordinates into retroprojected ones, and an
associativity change. -/
theorem change (t : Set (Ul (Phase ι d × ℝ))) :
    Change g t (fun z => pair (s.upacket z.fst.fst z.fst.snd) (s.tail z)) := by
  refine (((Change.linearMap (s.mid_dim) s.initial s.initial_inj).trans
    shift_ok).trans Change.unassoc).congr ?_
  transfer
  intro; rfl

end OAI.MathematicalPhysics.NewtonianGravity.One.Sites

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Sites

open Finset
open scoped RealInnerProductSpace

variable {ι κ : Type} {d : ℕ} {m : Mass ι}

/-! ## Energy chord estimate -/

theorem reciprocal {a b c t R M K : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hM : 0 ≤ M) (hR : 1 ≤ R)
    (ha : R ≤ a) (hb : R ≤ b) (hc : R ≤ c)
    (h : c ≤ (1 - t) * a + t * b) (hd : |a - b| ≤ K) :
    (1 - t) * (M / a) + t * (M / b) - M / c ≤ M * (t * (1 - t) * K ^ 2 / R) := by
  let s := (1 - t) * a + t * b
  calc
    _ ≤ (1 - t) * (M / a) + t * (M / b) - M / s :=
      sub_le_sub_left (div_le_div_of_nonneg_left hM (by est [hR, hc]) h) _
    _ = M * (t * (1 - t) * (a - b) ^ 2 / (s * a * b)) := by
      dsimp [s]
      vector [show 0 < a by est [ha, hR], show 0 < b by est [hb, hR],
        show 0 < (1 - t) * a + t * b by est [hR, hc, h]]
    _ ≤ _ := by
      rw [← sq_abs (a - b)]
      have : 1 ≤ s := (hR.trans hc).trans h
      have ht'' := sub_nonneg.mpr ht'
      have hRp : 0 < R := zero_lt_one.trans_le hR
      apply mul_le_mul_of_nonneg_left _ hM
      apply div_le_div₀
      · exact mul_nonneg (mul_nonneg ht ht'') (sq_nonneg _)
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hd 2)
          (mul_nonneg ht ht'')
      · exact hRp
      · est [this, hR, ha, hb]

theorem kinetic [Fintype ι] (m : Mass ι) (v w : Config ι d) (t : ℝ) :
    (1 - t) * m.K v + t * m.K w - m.K ((1 - t) • v + t • w) =
      t * (1 - t) * m.K (w - v) := by
  unfold Mass.K Mass.inertia
  vector

variable (s : Sites m κ)

/-- The shear subtracts this from sibling position. -/
def drag (z x w : V d) :=
  (s.ν / (s.μ * ‖z‖ ^ 2)) • spin (wedge x w) z

def dragBound (z x : V d) :=
  s.ν / (s.μ * ‖z‖ ^ 2) * ‖z‖ * ‖x‖

theorem drag_le (z x w : V d) : ‖s.drag z x w‖ ≤ s.dragBound z x * ‖w‖ := by
  have h := (norm_spin_le (wedge x w) z).trans
    (mul_le_mul_of_nonneg_right (norm_wedge_le x w) (norm_nonneg _))
  unfold drag dragBound
  generalize ha : s.ν / (s.μ * ‖z‖ ^ 2) = a
  have : 0 ≤ a := ha ▸ div_nonneg s.ν_pos.le (mul_nonneg s.μ_pos.le (sq_nonneg _))
  rw [norm_smul, Real.norm_of_nonneg this, mul_assoc, mul_assoc, mul_comm ‖z‖]
  exact mul_le_mul_of_nonneg_left h this

variable [Fintype ι]

/-- Radius beyond which potential energy won't spoil kinetic convexity. -/
def cutoff (z x : V d) :=
  1 + (2 * m.total ^ 2 * (s.dragBound z x) ^ 2) / (s.ν / 4)

theorem cutoff_ge (z x : V d) : 1 ≤ s.cutoff z x := by
  unfold cutoff
  have := s.ν_pos
  exact le_add_of_nonneg_right (by positivity)

/-- Data on a remaining fiber with center, packet, sheared position,
binary position fixed. Within the chord estimate section, `y` in
`Fiber` stands for this fixed *sheared* position. -/
structure Fiber (c b : V d) (X P : Config κ d) (z y x : V d) (p : Phase ι d) : Prop where
  cq : m.cm p.1 = c
  cv : m.cm p.2 = b
  retro : s.retro p.1 p.2 = X
  vel : s.X p.2 = P
  sibling : s.Y p.2 = z
  sheared : s.Y p.1 - s.drag z x (s.x p.2) = y
  binary : s.x p.1 = x
  sep : ∀ i j, i ≠ j → 4 * ‖x‖ + s.cutoff z x < ‖s.edge i j p.1‖

variable {s} {c b : V d} {X P : Config κ d} {z y x : V d} {p p' p'' : Phase ι d}

local notation "fiber" => s.Fiber c b X P z y x

namespace Fiber

theorem eqY (h : fiber p) : s.Y p.1 = y + s.drag z x (s.x p.2) :=
  sub_eq_iff_eq_add.mp h.sheared

theorem eqX (h : fiber p) : s.X p.1 = X + (⟪y, z⟫ / ‖z‖ ^ 2) • P := by
  have ht : s.clock p.1 p.2 = ⟪y, z⟫ / ‖z‖ ^ 2 := by
    rw [clock, h.eqY, h.sibling, drag, inner_add_left,
      real_inner_smul_left, inner_spin_self, mul_zero, add_zero]
  have hr := h.retro
  rwa [Sites.retro, ht, h.vel, sub_eq_iff_eq_add] at hr

/-- An affine fiber, parametrized by binary velocity. -/
theorem interp (h : fiber p) (h' : fiber p') (h'' : fiber p'')
    {t : ℝ} (hw : s.x p'.2 - s.x p.2 = t • (s.x p''.2 - s.x p.2)) :
    p'.1 = (1 - t) • p.1 + t • p''.1 ∧ p'.2 = (1 - t) • p.2 + t • p''.2 := by
  constructor
  · apply s.chart_ext
    · vector [h.cq, h'.cq, h''.cq]
    · rw [clm_add, clm_smul, clm_smul, h.eqX, h'.eqX, h''.eqX,
        ← add_smul, sub_add_cancel, one_smul]
    · rw [clm_add, clm_smul, clm_smul, h.eqY, h'.eqY, h''.eqY,
        sub_eq_iff_eq_add.mp hw]
      unfold drag
      vector
    · vector [h.binary, h'.binary, h''.binary]
  · apply s.chart_ext
    · vector [h.cv, h'.cv, h''.cv]
    · rw [clm_add, clm_smul, clm_smul, h.vel, h'.vel, h''.vel,
        ← add_smul, sub_add_cancel, one_smul]
    · vector [h.sibling, h'.sibling, h''.sibling]
    · vector [hw]

theorem bound (h : fiber p) (h' : fiber p') (i j : ι) :
    |‖p'.1 i - p'.1 j‖ - ‖p.1 i - p.1 j‖| ≤
      2 * (s.dragBound z x * ‖s.x p'.2 - s.x p.2‖) := by
  have hx : s.x (p'.1 - p.1) = 0 := by vector [h.binary, h'.binary]
  have hX : s.X (p'.1 - p.1) = 0 := by rw [clm_sub, h.eqX, h'.eqX, sub_self]
  have hY : s.Y (p'.1 - p.1) = s.drag z x (s.x p'.2 - s.x p.2) := by
    rw [clm_sub, h.eqY, h'.eqY]
    unfold drag
    vector
  refine (abs_norm_sub_norm_le ..).trans ?_
  rw [sub_sub_sub_comm]
  refine (s.pair_bound hX hx i j).trans ?_
  rw [hY]
  exact mul_le_mul_of_nonneg_left (s.drag_le ..) zero_le_two

theorem lower (h : fiber p) {i j I J} (hi : i ∈ s.part I)
    (hj : j ∈ s.part J) (hne : I ≠ J) :
    s.cutoff z x ≤ ‖p.1 i - p.1 j‖ := by
  have close (r k) (hk : k ∈ s.part r) : ‖p.1 k - s.pos r p.1‖ ≤ ‖x‖ := by
    rw [← h.binary]
    exact (s.hm.norm_rel_le hk p.1).trans (s.part_diam _ r)
  have far := h.sep I J hne
  rw [show s.edge I J p.1 =
    (p.1 i - s.pos I p.1) - (p.1 j - s.pos J p.1) - (p.1 i - p.1 j) by
      rw [edge_eq]; vector] at far
  est [far, close _ _ hi, close _ _ hj]

theorem same (h : fiber p) (h' : fiber p') {i j I} (hi : i ∈ s.part I)
    (hj : j ∈ s.part I) : p'.1 i - p'.1 j = p.1 i - p.1 j := by
  have hd := (norm_sub_le_cDiam (p'.1 - p.1) hi hj).trans (s.part_diam _ I)
  rwa [clm_sub, h.binary, h'.binary, sub_self, norm_zero, norm_le_zero_iff,
    Pi.sub_apply, Pi.sub_apply, sub_sub_sub_comm, sub_eq_zero] at hd

/-- The positive potential gets subtracted in the Hamiltonian. So
we must ensure its chord deficit is small relative to that from kinetic energy. -/
theorem potential (h : fiber p) (h' : fiber p') (h'' : fiber p'')
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hq : p'.1 = (1 - t) • p.1 + t • p''.1) :
    (1 - t) * m.U p.1 + t * m.U p''.1 - m.U p'.1 ≤
      s.ν / 4 * (t * (1 - t) * ‖s.x p''.2 - s.x p.2‖ ^ 2) := by
  let R := s.cutoff z x
  let W := ‖s.x p''.2 - s.x p.2‖
  let K := 2 * (s.dragBound z x * W)
  have hR : 1 ≤ R := s.cutoff_ge z x
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have ht0 := sub_nonneg.mpr ht'
  have hnonneg (a : ℝ) : 0 ≤ t * (1 - t) * a ^ 2 :=
    mul_nonneg (mul_nonneg ht ht0) (sq_nonneg _)
  calc
    _ ≤ m.total ^ 2 * (t * (1 - t) * K ^ 2 / R) / 2 := by
      simp only [Mass.U, Mass.total, ← mul_div_assoc, ← add_div, ← sub_div]
      apply div_le_div_of_nonneg_right _ zero_le_two
      rw [mul_div_assoc _ _ R, sq (m.weight _), Mass.weight, sum_mul_sum]
      simp only [mul_sum, sum_mul, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      have hm := mul_nonneg (s.hm i).le (s.hm j).le
      obtain ⟨I, hi⟩ := s.cover i
      obtain ⟨J, hj⟩ := s.cover j
      by_cases e : I = J
      · subst J
        rw [h.same h' hi hj, h.same h'' hi hj, ← add_mul, sub_add_cancel, one_mul, sub_self]
        exact mul_nonneg hm (div_nonneg (hnonneg _) hR0.le)
      · refine reciprocal ht ht' hm hR (h.lower hi hj e)
          (h''.lower hi hj e) (h'.lower hi hj e) ?_ ?_
        · rw [hq, Pi.add_apply, Pi.add_apply]
          simp only [Pi.smul_apply]
          rw [add_sub_add_comm, ← smul_sub, ← smul_sub]
          est [ht, ht0]
        · rw [abs_sub_comm]
          exact h.bound h'' i j
    _ = (2 * m.total ^ 2 * (s.dragBound z x) ^ 2 / R) * (t * (1 - t) * W ^ 2) := by
      unfold K; vector
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (hnonneg _)
      rw [div_le_iff₀ hR0, mul_comm (s.ν / 4), ← div_le_iff₀ (by est [s.ν_pos])]
      exact le_add_of_nonneg_left zero_le_one

theorem energy (h : fiber p) (h' : fiber p') (h'' : fiber p'')
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hw : s.x p'.2 - s.x p.2 = t • (s.x p''.2 - s.x p.2)) :
    s.ν / 4 * (t * (1 - t) * ‖s.x p''.2 - s.x p.2‖ ^ 2) ≤
      (1 - t) * m.H p + t * m.H p'' - m.H p' := by
  classical
  obtain ⟨hq, hv⟩ := h.interp h' h'' hw
  have hk (v : Config ι d) : s.ν * ‖s.x v‖ ^ 2 ≤ 2 * m.K v := by
    rw [m.two_mul_K]
    exact (s.hm.cI_pair s.ne v).symm.trans_le (s.hm.cI_le_inertia _ _)
  have ke := kinetic m p.2 p''.2 t
  have pe := h.potential h' h'' ht ht' hq
  have hkv := hk (p''.2 - p.2)
  rw [clm_sub] at hkv
  rw [← hv] at ke
  unfold Mass.H
  est -enrich [mul_le_mul_of_nonneg_left hkv (mul_nonneg ht (sub_nonneg.mpr ht')), pe, ke]

end Fiber
end OAI.MathematicalPhysics.NewtonianGravity.One.Sites

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Sites

open Ul
open scoped Gauge FastEntropy

variable [World] {d : ℕ} {g : Gauge (Ul ℝ)}

/-! ## Final two coordinates

Core volume computation on binary data. In the plane, use binary
position then the energy chord bound on binary velocity. In space,
additionally use one scalar angular constraint.
-/

section

variable {α : Type} {s : Set α} {ε : Ul ℝ}
variable {x w : α → Ul (V d)}

/-- Thinness condition for an energy shell. -/
def Thin (g : Gauge (Ul ℝ)) (ε : Ul ℝ) (s : Set α) (w : α → Ul (V d)) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, ∀ t ∈ Set.Icc (0 : Ul ℝ) 1,
    w j - w i = t • (w k - w i) → t * (1 - t) * un (w k - w i) ^ 2 ≼⟦g⟧ ε

theorem two_final (hd : d = 3) (h : Thin g ε s w) {v : Ul (V d)} (hn : un v ≠ 0)
    (ha : ∀ i ∈ s, ∀ j ∈ s, inn v (w i - w j) ≼⟦g⟧ ε) :
    Code g s w (fun _ => ε ^ 2 / un v) := by
  obtain ⟨a, hv⟩ := Axis.exists_along (by omega) v
  have cl : Code g s (fun i => a.long (w i)) (fun _ => ε / un v) := by
    refine Code.real_diam (fun i hi j hj => ?_)
    rw [← a.long_sub]
    utrop [hv.inn_eq (w i - w j), ha i hi j hj, hn]
  rw [pow_two, mul_div_right_comm]
  refine Code.axis a (cl.prod fun p _ => Code.chord (by omega) ?_)
  rintro i ⟨hi, ei⟩ j ⟨hj, ej⟩ k ⟨hk, ek⟩ t ht e
  have eq : w j - w i = t • (w k - w i) := by
    refine a.injective ?_ ?_
    · rw [a.long_sub, a.long_smul, a.long_sub, ej, ei, ek, sub_self, mul_zero]
    · rwa [a.tang_sub, a.tang_smul, a.tang_sub]
  rw [← a.tang_sub]
  utrop [h i hi j hj k hk t ht eq]

/-- Binary cost using the energy bound (and in space also
one angular component). In space, peel binary position using the norm of the
lever. This both selects a nonzero lever and pays for the loss from the angular
velocity slice. -/
theorem core (hd : d = 2 ∨ d = 3) (hx : ∀ i ∈ s, un (x i) ≼⟦g⟧ 1)
    (he : ∀ y, Thin g ε {i ∈ s | x i = y} w)
    (ha : d = 3 → ∃ Ω : Ul (Biv d), un Ω = 1 ∧
      ∀ i ∈ s, ∀ j ∈ s, x i = x j → inn (uspin Ω (x i)) (w i - w j) ≼⟦g⟧ ε) :
    Code g s (fun i => pair (x i) (w i)) (fun _ => ε ^ (d - 1)) := by
  rcases hd with h | h
  · refine (Code.unit hx).peel (fun i _ _ => ?_)
    rw [show d - 1 = 1 by omega, pow_one, div_one]
    exact Code.chord h (he _)
  · obtain ⟨Ω, hu, hp⟩ := ha h
    have cl := Code.lever (p := x) (s := s) (g := g) (.inr h) hu 0 (r := 1)
      (fun i hi j hj => by utrop [hx i hi, hx j hj])
    simp only [one_pow, one_mul, sub_zero] at cl
    rw [show d - 1 = 2 by omega]
    refine cl.peel fun i _ hn => (two_final h (he (x i)) hn ?_).mono ?_
    · rintro j ⟨hj, ej⟩ k ⟨hk, ek⟩
      rw [← ej]
      exact hp j hj k hk (ej.trans ek.symm)
    · rintro j ⟨_, ej⟩
      rw [ej]

end

variable {ι κ : Type} [Fintype ι] {m : Mass ι} (s : Sites m κ)
open Finset

/-- Separation needed for the energy chord bound. -/
@[ultra] def SplitSep (q v : Ul (Config ι d)) :=
  ∀ i j, i ≠ j →
    4 * un (s.ux q) + std s.cutoff (s.uY v) (s.ux q) < un (s.uedge i j q)

variable {s} {q v : Ul (Config ι d)}

omit [Fintype ι] in
theorem weights : std s.μ ≍⟦g⟧ 1 ∧ std s.ν ≍⟦g⟧ 1 := by
  have h : 0 < std s.μ ∧ 0 < std s.ν := by
    transfer; exact ⟨s.μ_pos, s.ν_pos⟩
  utrop [h]

theorem Cut.splitSep (h : s.Cut g q v) : s.SplitSep q v := by
  let x := s.ux q
  let z := s.uY v
  have hc : std s.cutoff z x ≼⟦g⟧ 1 := by
    have e : std s.cutoff z x =
        1 + 2 * std m.total ^ 2 *
          (std s.ν / (std s.μ * un z ^ 2) * un z * un x) ^ 2 / (std s.ν / 4) := by
      transfer; rfl
    rw [e]; utrop [h.binary, h.speed, weights (s := s) (g := g)]
  intro i j hij
  utrop [hc, h.binary, h.far hij]

theorem SplitSep.clear (h : s.SplitSep q v) (hq : q ∈ std regularConfig) :
    s.Clear q := by
  constructor
  · transfer [hq]
    intro hp
    rw [norm_pos_iff]
    exact sub_ne_zero.mpr (fun he => s.ne.symm (hp he))
  · intro i j hij
    exact le_trans (le_add_of_nonneg_right (by
      transfer; exact zero_le_one.trans (s.cutoff_ge ..))) (h i j hij).le

/-! ## Angular constraints -/

/-- Angular momentum of the internal (sibling and binary) modes. -/
@[ultra] def mom (s : Sites m κ) (z y x w : Ul (V d)) :=
  std s.μ • uwedge y z + std s.ν • uwedge x w

/-- Coordinates on the ambient states. -/
abbrev UAmb (ι : Type) (d : ℕ) := Ul (Phase ι d × ℝ)

section
variable (s) (p : UAmb ι d)

@[ultra] abbrev px := s.ux p.fst.fst
@[ultra] abbrev py := s.uY p.fst.fst
@[ultra] abbrev pw := s.ux p.fst.snd
@[ultra] abbrev pz := s.uY p.fst.snd
@[ultra] abbrev τ := s.uclock p.fst.fst p.fst.snd
@[ultra] abbrev pkt := s.upacket p.fst.fst p.fst.snd

/-- Relaxed stripping conditions (on the paid cloud). For a single cut
the exterior lengths are ≻ 1 and the siblings nearly back-meet at a clock
time of order `T`. On the cloud we can relax both. -/
structure Ticket [Fintype κ] (g : Gauge (Ul ℝ)) (T : Ul ℝ) (p : UAmb ι d) : Prop where
  speed : un (s.pz p) ≍⟦g⟧ 1
  binary : un (s.px p) ≼⟦g⟧ 1
  align : un (s.py p - s.τ p • s.pz p) ≼⟦g⟧ 1
  vel : un (s.uX p.fst.snd) ≼⟦g⟧ 1
  dummy : T * p.snd ≼⟦g⟧ 1
  gap : un (s.py p) ≼⟦g⟧ T
  sep : s.SplitSep p.fst.fst p.fst.snd

variable (g)

/-- Bounds on the reduced data at a cut. -/
public structure Regular [Fintype κ] (j : Ul (Biv d)) (x : Ul (Packet κ d)) : Prop where
  speed : un x.snd.snd ≍⟦g⟧ 1
  vel : un x.snd.fst ≼⟦g⟧ 1
  ang : un (s.urootJ x.fst x.snd.fst - j) ≼⟦g⟧ 1

end

variable {T e ε : Ul ℝ} {j : Ul (Biv d)}

theorem Ticket.spin [Fintype κ] {p : UAmb ι d} (h : s.Ticket g T p)
    (hl : Slab m e j ε p.fst) (he : e ≼⟦g⟧ 1) (hε : ε ≼⟦g⟧ 1) :
    un (s.mom (s.pz p) (s.py p) (s.px p) (s.pw p)) ≼⟦g⟧ 1 := by
  have hc := h.sep.clear (by transfer [hl.1]; exact fun h => h)
  have hb : un (s.pw p) * un (s.px p) ≼⟦g⟧ 1 := by
    utrop <pw, px> [s.ux_bound p.fst.snd, hc.speed, hl.2.2.2.1, he, hε, h.binary]
  let z := s.pz p
  let y := s.py p
  let t := s.τ p
  have hw : uwedge y z = uwedge (y - t • z) z := by
    transfer
    vector [@wedge_swap d]
  unfold mom
  rw [hw]
  utrop [hb, h.align, h.speed]

theorem tracking [Fintype κ] {p : UAmb ι d} (hl : Slab m e j ε p.fst) (hε : ε ≼⟦g⟧ 1) :
    un (s.mom (s.pz p) (s.py p) (s.px p) (s.pw p) -
      (j - s.urootJ (s.pkt p).fst (s.pkt p).snd.fst)) ≼⟦g⟧ ε := by
  let center := std m.total • uwedge (m.uc univ p.fst.fst) (m.uc univ p.fst.snd)
  have heq : s.mom (s.pz p) (s.py p) (s.px p) (s.pw p) -
      (j - s.urootJ (s.pkt p).fst (s.pkt p).snd.fst) = (m.uJ p.fst - j) - center := by
    dsimp [center]
    transfer
    have rule {a b c r j : Biv d} (h : a = b + c + r) :
        c - (j - b) = (a - j) - r := by rw [h]; abel
    exact rule (s.split _)
  rw [heq]
  utrop [hl.2.1, hl.2.2.1, hl.2.2.2.2, hε]

theorem Ticket.regular [Fintype κ] {p : UAmb ι d} (h : s.Ticket g T p)
    (hl : Slab m e j ε p.fst) (he : e ≼⟦g⟧ 1) (hε : ε ≼⟦g⟧ 1) :
    s.Regular g j (s.pkt p) where
  speed := by rw [pkt, upacket, snd_pair, snd_pair]; exact h.speed
  vel := by rw [pkt, upacket, snd_pair, fst_pair]; exact h.vel
  ang := by vtrop [tracking (s := s) hl hε, h.spin hl he hε, hε]

section Shear

omit [Fintype ι]

@[ultra] def sheared (s : Sites m κ) (z y x w : Ul (V d)) :=
  y - std s.drag z x w

variable {z y x w : Ul (V d)}

theorem dot_shear :
    inn z (s.sheared z y x w) = inn y z := by
  transfer
  rw [drag, inner_sub_right, real_inner_smul_right, inner_self_spin, mul_zero,
    sub_zero, real_inner_comm]

theorem shear_id (hz : 0 < un z) :
    s.sheared z y x w = (inn y z / un z ^ 2) • z -
      (std s.μ * un z ^ 2)⁻¹ • uspin (s.mom z y x w) z := by
  transfer [hz]
  intro h
  rw [clm_add, clm_smul, clm_smul, add_apply, smul_apply, smul_apply,
    spin_wedge, real_inner_self_eq_norm_sq, drag]
  vector [s.μ_pos, h]

theorem scalar {Ω : Ul (Biv d)} (h : uspin Ω z = 0) :
    inn Ω (s.mom z y x w) = std s.ν * inn (uspin Ω x) w := by
  transfer [h]
  intro h
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
    ← inner_spin_left, ← inner_spin_left, spin_skew, h, inner_zero_right,
    neg_zero, mul_zero, zero_add]

theorem shear_change {u : Set (Ul (V d × V d × V d))} :
    Change g u (fun i => pair (s.sheared z i.fst i.snd.fst i.snd.snd) i.snd) := by
  refine Change.triangular_left (k := fun y (r : Ul (V d × V d)) =>
    s.sheared z y r.fst r.snd) ?_ (fun r _ => Change.sub_const (std s.drag z r.fst r.snd))
  transfer
  rw [Cloud.mapB_iff]
  constructor
  · trivial
  · unfold drag
    apply Continuous.measurable
    fun_prop

theorem tang_bound {y' x' w'} (hz : un z ≍⟦g⟧ 1)
    (h : un (s.mom z y x w - s.mom z y' x' w') ≼⟦g⟧ ε)
    (a : Axis d) (ha : a.Along z) :
    un (a.tang (s.sheared z y x w) - a.tang (s.sheared z y' x' w')) ≼⟦g⟧ ε := by
  have hz' : 0 < un z := by utrop [hz]
  have ht : a.tang z = 0 := by rw [← ha.eq, a.tang_smul, a.tang_dir, smul_zero]
  rw [shear_id hz', shear_id hz', ← a.tang_sub, sub_sub_sub_comm, ← sub_smul,
    ← smul_sub, a.tang_sub, a.tang_smul, ht, smul_zero, zero_sub, un_neg]
  have e (o o' : Ul (Biv d)) : uspin o z - uspin o' z = uspin (o - o') z := by
    transfer; rw [clm_sub, sub_apply]
  rw [e]
  utrop [hz, h, (weights (s := s) (g := g)).1]

theorem scalar_bound {Ω : Ul (Biv d)} (hu : un Ω = 1) (hk : uspin Ω z = 0)
    {y' w'} (h : un (s.mom z y x w - s.mom z y' x w') ≼⟦g⟧ ε) :
    inn (uspin Ω x) (w - w') ≼⟦g⟧ ε := by
  have sub (E : Type) [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
      (a b c : Ul E) : inn a (b - c) = inn a b - inn a c := by transfer; rw [inner_sub_right]
  have e : inn Ω (s.mom z y x w - s.mom z y' x w') = std s.ν * inn (uspin Ω x) (w - w') := by
    rw [sub, sub, scalar hk, scalar hk, mul_sub]
  utrop [hu, e, h, (weights (s := s) (g := g)).2]

theorem main_cost {β : Type} {D : Set β} {T : Ul ℝ} (hd : d = 2 ∨ d = 3)
    {y x w : β → Ul (V d)} (hz : un z ≍⟦g⟧ 1)
    (hl : ∀ i ∈ D, un (y i) ≼⟦g⟧ T)
    (hx : ∀ i ∈ D, un (x i) ≼⟦g⟧ 1)
    (ha : ∀ i ∈ D, ∀ j ∈ D,
      un (s.mom z (y i) (x i) (w i) - s.mom z (y j) (x j) (w j)) ≼⟦g⟧ ε)
    (he : ∀ Y' X', Thin g ε {i ∈ D | s.sheared z (y i) (x i) (w i) = Y' ∧ x i = X'} w) :
    Code g D (fun i => pair (y i) (pair (x i) (w i)))
      (fun _ => T * ε ^ (d - 1) * ε ^ (d - 1)) := by
  let b i := s.sheared z (y i) (x i) (w i)
  have code : Code g D b (fun _ => T * ε ^ (d - 1)) := by
    obtain ⟨a, h⟩ := Axis.exists_along (by omega) z
    refine Code.axis a ((Code.real ?_).prod_of (Code.vdiam ?_))
    · intro i hi
      have dt : inn z (b i) = _ := dot_shear
      utrop [dt, h.inn_eq (b i), hl i hi, hz]
    · exact fun i hi j hj => tang_bound hz (ha i hi j hj) a h
  apply Code.change (shear_change (s := s) (z := z))
  simp only [fst_pair, snd_pair]
  refine code.prod fun i _ => core hd (fun j hj => hx j hj.1) ?_ ?_
  · intro X'
    simpa only [Set.mem_ofPred_eq, and_assoc] using he (b i) X'
  · intro hd3
    obtain ⟨Ω, hu, hk⟩ := exists_omega z hd3
    refine ⟨Ω, hu, fun j hj k hl e => ?_⟩
    have h := ha j hj.1 k hl.1
    rw [← e] at h
    exact scalar_bound hu hk h

end Shear

/-! ## On a packet fiber -/

variable [Fintype κ]
variable {D : Set (Ul (Phase ι d × ℝ))} {P : Ul (Packet κ d)}

@[ultra] def back (m : Mass ι) (p : UAmb ι d) : Ul (Back d) :=
  pair (pair (m.uc univ p.fst.fst) (m.uc univ p.fst.snd)) p.snd

theorem fiber {p : UAmb ι d} (hp : s.pkt p = P) (hs : s.SplitSep p.fst.fst p.fst.snd)
    {r : Ul (Back d)} (hb : back m p = r)
    {y x} (hy : s.sheared P.snd.snd (s.py p) (s.px p) (s.pw p) = y)
    (hx : s.px p = x) :
    std s.Fiber r.fst.fst r.fst.snd P.fst P.snd.fst P.snd.snd y x p.fst := by
  subst P r x y
  transfer [hs]
  exact fun h => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, h⟩

omit [Fintype κ] in
theorem fiber_thin {r : Ul (Back d)} {y x}
    (hf : ∀ p ∈ D, std s.Fiber r.fst.fst r.fst.snd P.fst P.snd.fst P.snd.snd y x p.fst)
    (he : ∀ p ∈ D, |m.uH p.fst - e| ≤ ε) :
    Thin g ε D (fun p => s.pw p) := by
  intro p hp p' hp' p'' hp'' t ht hw
  have h : std s.ν / 4 * (t * (1 - t) * un (s.pw p'' - s.pw p) ^ 2) ≤
      (1 - t) * m.uH p.fst + t * m.uH p''.fst - m.uH p'.fst := by
    transfer [hf p hp, hf p' hp', hf p'' hp'', ht.1, ht.2, hw]
    intro h₁ h₂ h₃ h₄ h₅ hw; exact h₁.energy h₂ h₃ h₄ h₅ hw
  have e₁ : (1 - t) * m.uH p.fst + t * m.uH p''.fst - m.uH p'.fst =
      (1 - t) * (m.uH p.fst - e) + t * (m.uH p''.fst - e) - (m.uH p'.fst - e) := by
    transfer; vector
  rw [e₁] at h
  have pos : 0 < std s.ν := by transfer; exact s.ν_pos
  utrop [h, ht.1, ht.2, sub_nonneg.mpr ht.2, he p hp, he p' hp', he p'' hp'', pos]

/-- Charge back coordinates, then use `main_cost` (with chord
control supplied by `fiber_thin`). -/
theorem residual_cost (hd : d = 2 ∨ d = 3) (hε : ε ≼⟦g⟧ 1)
    (hl : ∀ p ∈ D, Slab m e j ε p.fst)
    (hs : ∀ p ∈ D, s.Ticket g T p) (hT : T ≠ 0)
    (hp : ∀ p ∈ D, s.pkt p = P) :
    Code g D s.tail (fun _ => ε ^ (2 * d + 1 + bivDim d)) := by
  apply Code.of_nonempty
  rintro ⟨p₀, hp₀⟩
  have cb : Code g D (back m) (fun _ => (ε ^ d * ε ^ d) * T⁻¹) := by
    unfold back
    refine ((Code.vnorm (fun p h => ?_)).prod_of
      (Code.vnorm (fun p h => ?_))).prod_of (Code.real fun p h => ?_)
    · utrop [(hl p h).2.1]
    · utrop [(hl p h).2.2.1]
    · utrop [(hs p h).dummy, hT]
  have rate : (ε ^ d * ε ^ d) * T⁻¹ * (T * ε ^ (d - 1) * ε ^ (d - 1)) =
      ε ^ (2 * d + 1 + bivDim d) := by
    rw [show 2 * d + 1 + bivDim d = d + d + (d - 1) + (d - 1) by rcases hd with rfl | rfl <;> rfl]
    rw [pow_add, pow_add, pow_add, ← mul_assoc, ← mul_assoc]
    rw [inv_mul_cancel_right₀ hT]
  have hz (p) (h : p ∈ D) : s.pz p = P.snd.snd := by
    rw [← hp p h, pkt, pz, upacket, snd_pair, snd_pair]
  have htrack (p) (h : p ∈ D) :
      un (s.mom P.snd.snd (s.py p) (s.px p) (s.pw p) -
        (j - s.urootJ P.fst P.snd.fst)) ≼⟦g⟧ ε := by
    rw [← hz p h, ← hp p h]
    exact tracking (hl p h) hε
  rw [← rate]
  unfold tail
  refine cb.prod fun p _ => main_cost (s := s) (z := P.snd.snd) hd ?_ ?_ ?_ ?_ ?_
  · rw [← hz p₀ hp₀]; exact (hs p₀ hp₀).speed
  · exact fun i h => (hs i h.1).gap
  · exact fun i h => (hs i h.1).binary
  · intro i hi k hk
    vtrop <py, px, pw> [htrack i hi.1, htrack k hk.1]
  · intro y x
    exact fiber_thin (y := y) (x := x) (r := back m p) (P := P)
      (fun i h => fiber (hp i h.1.1) (hs i h.1.1).sep h.1.2 h.2.1 h.2.2)
      (fun i h => (hl i h.1.1).2.2.2.1)

/-! ## Probe gate

Pass from a probe of the packet to an open ambient probe. We include
a height test allowing various uncertain upper bounds. Separation is
an independent test not depending on that height.
-/

variable (s)
open Filter Topology

def testHeight (t r : ℝ) (z x y : V d) (p : Config κ d) (u : ℝ) :=
  ‖z‖ + ‖z‖⁻¹ + ‖x‖ + ‖y - t • z‖ + ‖p‖ + |r * u| + ‖y‖ / r

def gateSet (i k : Site κ) (G : Probe (Packet κ d)) (h : ℝ) :
    Set (Phase ι d × ℝ) :=
  {p |
    let q := p.1.1
    let v := p.1.2
    let z := s.Y v
    let t := s.clock q v
    let r := 1 + ‖redge i k (s.retro q v)‖
    0 < ‖z‖ ∧
    testHeight t r z (s.x q) (s.Y q) (s.X v) p.2 < h ∧
    (∀ i k, i ≠ k → 4 * ‖s.x q‖ + s.cutoff z (s.x q) < ‖s.edge i k q‖) ∧
    s.packet q v ∈ G.hit h}

omit [World] in
theorem open_gate (i k : Site κ) (G : Probe (Packet κ d)) (h : ℝ) :
    IsOpen (s.gateSet i k G h) := by
  let q (p : Phase ι d × ℝ) := p.1.1
  let v (p : Phase ι d × ℝ) := p.1.2
  let z p := s.Y (v p)
  let t p := s.clock (q p) (v p)
  let X p := s.retro (q p) (v p)
  let r p := 1 + ‖redge i k (X p)‖
  let x p := s.x (q p)
  rw [isOpen_iff_mem_nhds]
  rintro p ⟨hz, ha, hs, hp⟩
  have cq : ContinuousAt q p := continuous_fst.fst.continuousAt
  have cv : ContinuousAt v p := continuous_fst.snd.continuousAt
  have cz : ContinuousAt z p := (s.Y.continuous.continuousAt.comp cv)
  have cx : ContinuousAt x p := (s.x.continuous.continuousAt.comp cq)
  have cy := s.Y.continuous.continuousAt.comp cq
  have dn : ‖z p‖ ^ 2 ≠ 0 := pow_ne_zero _ hz.ne'
  have ct : ContinuousAt t p := (cy.inner cz).div (cz.norm.pow 2) dn
  have cp := s.X.continuous.continuousAt.comp cv
  have cX : ContinuousAt X p := (s.X.continuous.continuousAt.comp cq).sub (ct.smul cp)
  have cr : ContinuousAt r p :=
    continuousAt_const.add ((redge i k).continuous.continuousAt.comp cX).norm
  change ∀ᶠ a in 𝓝 p, _
  refine (continuousAt_const.eventually_lt cz.norm hz).and
    (Eventually.and ?_ (Eventually.and ?_ ?_))
  · have rp : 0 < r p := add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg _)
    have ca : ContinuousAt (fun a =>
        testHeight (t a) (r a) (z a) (x a) (s.Y (q a)) (s.X (v a)) a.2) p :=
      cz.norm.add (cz.norm.inv₀ hz.ne') |>.add cx.norm
      |>.add (cy.sub (ct.smul cz)).norm |>.add cp.norm
      |>.add (cr.mul continuous_snd.continuousAt).abs |>.add (cy.norm.div cr rp.ne')
    exact ca.eventually_lt continuousAt_const ha
  · have cb : ContinuousAt (fun a => s.dragBound (z a) (x a)) p :=
      (continuousAt_const.div (continuousAt_const.mul (cz.norm.pow 2))
        (mul_ne_zero s.μ_pos.ne' dn)).mul cz.norm |>.mul cx.norm
    have cu : ContinuousAt (fun a => 4 * ‖x a‖ + s.cutoff (z a) (x a)) p :=
      (continuousAt_const.mul cx.norm).add (continuousAt_const.add
        ((continuousAt_const.mul (cb.pow 2)).div_const _))
    exact eventually_all.mpr fun i => eventually_all.mpr fun k =>
      eventually_all.mpr fun hn =>
        cu.eventually_lt ((s.edge i k).continuous.continuousAt.comp cq).norm (hs i k hn)
  · exact (cX.prodMk (cp.prodMk cz)) ((G.isOpen h).mem_nhds hp)

/-- Probe for a packet target at a cut, with a choice (`i`, `k`) of
an anchor edge (to anticipate the clock scale). -/
public def gate (i k : Site κ) (G : Probe (Packet κ d)) : Probe (Phase ι d × ℝ) where
  hit := s.gateSet i k G
  mono := by
    rintro h h' hh p ⟨hz, ha, hs, hp⟩
    exact ⟨hz, ha.trans_le hh, hs, G.mono hh hp⟩
  isOpen := s.open_gate i k G

@[ultra] def scale (i k : Site κ) (x : Ul (Packet κ d)) :=
  1 + un (uredge i k x.fst)

@[ultra] def height (i k : Site κ) (p : UAmb ι d) :=
  let r := scale i k (s.pkt p)
  un (s.pz p) + (un (s.pz p))⁻¹ + un (s.px p) + un (s.py p - s.τ p • s.pz p) +
    un (s.uX p.fst.snd) + |r * p.snd| + un (s.py p) / r

variable {s} {i k : Site κ} {G : Ul (Probe (Packet κ d))} {h : Ul ℝ}

theorem mem_gate {p : UAmb ι d} :
    p ∈ Probe.uhit (std (s.gate i k) G) h ↔
      0 < un (s.pz p) ∧ s.height i k p < h ∧
      s.SplitSep p.fst.fst p.fst.snd ∧ s.pkt p ∈ Probe.uhit G h := by
  transfer; rfl

omit [Fintype ι] in
theorem Cut.vel_packet (hc : s.Cut g q v) : un (s.uX v) ≼⟦g⟧ 1 := by
  cases isEmpty_or_nonempty κ
  · have : s.uX v = 0 := by transfer; exact Subsingleton.elim ..
    rw [this, un_zero]
    utrop
  obtain ⟨k, e⟩ := exists_un_at (s.uX v)
  have ha : s.ubase v = s.upos Site.A v - std (s.coeff Site.A) • s.uY v := by
    rw [eq_sub_iff_add_eq, add_comm, ← eq_sub_iff_add_eq]
    symm
    transfer
    exact (s.pos_sub_base _ Site.A).trans (zero_add _)
  rw [e, s.uX_at, ha]
  utrop [hc.vel Site.A, hc.vel (Site.out k), hc.speed]

theorem hit_gate {p : UAmb ι d} (hc : s.Cut g p.fst.fst p.fst.snd)
    (hu : s.τ p * p.snd ≼⟦g⟧ 1)
    (hh : h ≼⟦g⟧ 1) (hp : s.pkt p ∈ Probe.uhit G h) :
    ∃ i k h', h' ≼⟦g⟧ 1 ∧ p ∈ Probe.uhit (std (s.gate i k) G) h' := by
  obtain ⟨i, k, _, ha⟩ := hc.anchor
  have late : 1 ≺⟦g⟧ s.τ p ∧ un (s.py p) ≼⟦g⟧ s.τ p := by
    utrop <τ, py, uY> [hc.speed, hc.align, hc.far Site.A_ne_B]
  have hr : scale i k (s.pkt p) ≍⟦g⟧ s.τ p := by
    rw [scale, pkt, upacket, fst_pair]
    utrop <τ> [late.1, ha]
  have ht : s.height i k p ≼⟦g⟧ 1 := by
    utrop <height, τ, pz, px, py> [hc.speed, hc.vel_packet, hr, late, hc.align, hc.binary, hu]
  let h' := max h (s.height i k p + 1)
  refine ⟨i, k, h', by utrop [hh, ht], mem_gate.mpr
    ⟨by utrop <pz> [hc.speed], lt_of_lt_of_le (lt_add_one _) (le_max_right ..), hc.splitSep, ?_⟩⟩
  transfer [hp, show h ≤ h' from le_max_left ..]
  exact fun h le => Probe.mono _ le h

omit [Fintype ι] [Fintype κ] in
theorem scale_pos {x : Ul (Packet κ d)} : 0 < scale i k x := by utrop <scale>

theorem in_gate {p : UAmb ι d} (hh : h ≼⟦g⟧ 1)
    (hp : p ∈ Probe.uhit (std (s.gate i k) G) h) :
    s.Ticket g (scale i k (s.pkt p)) p ∧ s.pkt p ∈ Probe.uhit G h := by
  obtain ⟨hz, ha, hs, hp⟩ := mem_gate.mp hp
  let r := scale i k (s.pkt p)
  suffices un (s.pz p) ≍⟦g⟧ 1 ∧
      un (s.px p) ≼⟦g⟧ 1 ∧
      un (s.py p - s.τ p • s.pz p) ≼⟦g⟧ 1 ∧
      un (s.uX p.fst.snd) ≼⟦g⟧ 1 ∧
      r * p.snd ≼⟦g⟧ 1 ∧
      un (s.py p) ≼⟦g⟧ r by
    obtain ⟨a, b, c, d, e, f⟩ := this
    exact ⟨⟨a, b, c, d, e, f, hs⟩, hp⟩
  utrop <height> [hz, ha, hh, show 0 < r from scale_pos]

/-- Paying at ambient gates gives a packet cloud: energy and original
angular constraints have been stripped from the budget calculation,
leaving only root angular momentum to unit accuracy. This needs one
probe for each possible anchor edge. -/
public theorem Cut.pay {B u : Ul ℝ} {z : Ul (Phase ι d)}
    (hc : s.Cut g z.fst z.snd) (hd : d = 2 ∨ d = 3)
    (paid : ∀ i k, Paid m B (std (s.gate i k) G) z u)
    (he : m.uH z ≼⟦g⟧ 1) (hu : s.uclock z.fst z.snd * u ≼⟦g⟧ 1)
    (hh : h ≼⟦g⟧ 1) (hp : s.upacket z.fst z.snd ∈ Probe.uhit G h) :
    ∃ h', h' ≼⟦g⟧ 1 ∧ ∃ D : Cloud (Packet κ d),
      B ≼⟦g⟧ D.mass ∧ ∀ x ∈ D.set,
        s.Regular g (m.uJ z) x ∧ x ∈ Probe.uhit G h' := by
  obtain ⟨i, k, h', hh', hit⟩ := hit_gate (s := s) (p := pair z u) (G := G)
    (by rwa [fst_pair]) (by rwa [τ, fst_pair, snd_pair]) hh (by rwa [pkt, fst_pair])
  obtain ⟨ε, pos, cap, C, hB, hC⟩ := paid i k _ hit 1 zero_lt_one
  have hε : ε ≼⟦g⟧ 1 := by trop [pos, cap]
  have facts (p) (hp : p ∈ C.set) := in_gate hh' (hC p hp).1

  -- Change and slice: packet plus residual. Pay the latter using
  -- estimates on a single packet fiber.
  obtain ⟨A, hA, mA⟩ := (s.change (g := g) _).push C Set.Subset.rfl
  obtain ⟨D, hD, P, -, R, hR, mR⟩ := A.slice
  have hc := residual_cost (D := {p ∈ C.set | s.pkt p = P}) (T := scale i k P) hd hε
    (fun p hp => (hC p hp.1).2)
    (fun p hp => by rw [← hp.2]; exact (facts p hp.1).1)
    scale_pos.ne' (fun _ hp => hp.2)
  have hm := hc.cost R (by
    intro y hy
    obtain ⟨p, h, e⟩ := hA (hR y hy)
    obtain ⟨e₁, e₂⟩ := Cloud.pair_inj.mp e
    exact ⟨p, ⟨h, e₁⟩, e₂⟩)
  have hn := (pow_pos pos (2 * d + 1 + bivDim d)).ne'
  refine ⟨h', hh', D, by utrop [hn, hB, mA, mR, hm], fun y hy => ?_⟩
  obtain ⟨_, h⟩ := hD y hy
  obtain ⟨p, hp, e⟩ := hA h
  obtain ⟨rfl, -⟩ := Cloud.pair_inj.mp e
  obtain ⟨ticket, hit⟩ := facts p hp
  exact ⟨ticket.regular (hC p hp).2 he hε, hit⟩

end OAI.MathematicalPhysics.NewtonianGravity.One.Sites
