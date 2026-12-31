module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRCKDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CBd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomainAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRCKAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.RImpl.Blend -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.RImpl.Average -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VPrice -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Universal CK extension from domains with inward cones

This extension for continuous functions (or raw maps) does not go through
distributions. One linear extension works at *all* degrees k, with no loss.
Regularity preservation is also local, and the extension is smoothing
outside. We can prescribe the allowed directions for reading the domain.
Combined with translation-equivariance, this permits preserving periodicity
and past support, and also bounding differences with weights.

See `CKDefs`: hypothesis `CKCones s dirs r a`, reach r and aperture a.
Costs depend polynomially on 1/a and are scale-invariant at frequencies ≥ 1/r
(`ckExtend_bound`). For plain extension, use dirs = univ, conveniently by
`LipDomain.ckCones` on bounded domains.

Proof idea. Use cone averages and extrapolation as in Sobolev extension,
but no synthesis smoothing. In dyadic collars outside, apply a low pass
whose scale is proportional to boundary distance. This samples only inside
and along allowed directions. High degrees of cancellation absorb derivative
losses from cutoff transitions.

Core estimate: in each transition region, if the input jets where
sampled are near given anchors (zero or not), so are output jets. The
difference of a low pass and its predecessor gains powers of the
scale, compensating derivatives of the gates. Zero anchors give
the quantitative norm estimate; for qualitative regularity up to
the boundary, take anchors equal to the boundary jet.

Implementation in namespace `RImpl.Collar`:

* First the abstract blending of approximants and collars:
  `coat` exterior limit, `coat_shape` stabilized single transition,
  `coat_cAt_inside` boundary gluing criterion.
* Then supply the averages on partition patches: construction `output`,
  geometry `foot_read`, core estimate `Anchored.est`, boundary criterion
  `ready`, quantitative results `part_bound` and `output_bound`.
* Finally, at "API", the public results.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

noncomputable section
open scoped Price

set_option autoImplicit false

open scoped Accelerate FastAdditive

-- begin internal

section
namespace RImpl

open Torus Set Filter
open scoped Topology ContDiff

variable {d : ℕ}

/-! ## Exterior collars for CK extension -/

structure Collar (d : ℕ) extends Blend d where
  s : Set (X d)
  sing : sets = {s}
  good : toBlend.Good

namespace Collar

def ofCones {s dirs : Set (X d)} {r a : ℝ} (h : CKCones s dirs r a) : Collar d :=
  ⟨⟨{s}, dirs, r, a, h.rpos, h.rle, h.apos, h.ale⟩, s, rfl, by
    intro x
    obtain ⟨v, hv, hc⟩ := h.cone x
    refine ⟨v, hv, fun w hw => ⟨(hc w hw).1, ?_⟩⟩
    intro t ht
    rw [show t = s from ht]
    exact (hc w hw).2⟩

/-! Inner and outer sampling scales of the nth transition.
`hi n` allows for the previous averaging step as well. -/

def lo (n : ℕ) : ℝ := (4 ^ n)⁻¹

def hi (n : ℕ) : ℝ := ((2 : ℝ) ^ (n-1))⁻¹

theorem lo_pos (n) : 0 < lo n := by unfold lo; positivity

theorem hi_le (n) : hi n ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

theorem lo_succ (n) : lo (n+1) = lo n / 4 := by
  rw [lo, lo, pow_succ, mul_inv, div_eq_mul_inv]

theorem reach (n) : (2 : ℝ)^n * lo n = hi (n+1) := by
  rw [lo, show (4 : ℝ) = 2*2 by norm_num, mul_pow, mul_inv, ← mul_assoc,
    mul_inv_cancel₀ (by positivity), one_mul]
  rfl

theorem hi_mono : Antitone hi := fun _ _ h =>
  inv_anti₀ (by positivity)
    (pow_le_pow_right₀ (by norm_num) (Nat.sub_le_sub_right h _))

theorem lo_mono : Antitone lo := fun _ _ h =>
  inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) h)

theorem hi_small : Tendsto hi atTop (𝓝 0) :=
  ((tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)).comp
    (tendsto_sub_atTop_nat 1)).inv_tendsto_atTop

theorem lo_small : Tendsto lo atTop (𝓝 0) :=
  (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 4 by norm_num)).inv_tendsto_atTop

/-! ### Nested gates at collar scales -/

variable (c : Collar d) {m n : ℕ} {x : X d}

def thickness (n : ℕ) := c.r * c.a / 512 * lo n

def gate (n : ℕ) := fog c.s (c.thickness n)

def zone (n : ℕ) := tsupport (c.gate n)

theorem t_pos (n) : 0 < c.thickness n :=
  mul_pos (div_pos (mul_pos c.rp c.ap) (by norm_num)) (lo_pos _)

theorem zone_near (hx : x ∈ c.zone n) :
    ∃ y ∈ c.s, dist x y < 2 * c.thickness n :=
  near_of_mem_tsupport_fog (c.t_pos _) hx

theorem gate_smooth (n) (x) : CAt ⊤ (c.gate n) x :=
  fog_cAt (c.t_pos n) _ _

theorem gate_off (hx : x ∉ c.zone n) : c.gate n x = 0 :=
  image_eq_zero_of_notMem_tsupport hx

theorem gate_on (hx : x ∈ c.zone n) (hm : m < n) :
    c.gate m =ᶠ[𝓝 x] fun _ => 1 := by
  obtain ⟨y, hy, h⟩ := c.zone_near hx
  refine fog_eventually_one (c.t_pos m) hy (h.le.trans ?_)
  have hl := lo_mono (show m+1 ≤ n from hm)
  rw [lo_succ] at hl
  unfold thickness
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by price only [hl, lo_pos m])
    (div_nonneg (mul_nonneg c.rp.le c.ap.le) (by norm_num))

theorem zone_mono : Antitone c.zone := by
  intro m n h x hx
  rcases h.eq_or_lt with rfl | h
  · exact hx
  exact subset_tsupport _ (((c.gate_on hx h).self_of_nhds).trans_ne one_ne_zero)

theorem zone_nhds (hx : x ∈ closure c.s) (n) : c.zone n ∈ 𝓝 x := by
  obtain ⟨y, hy, h⟩ := Metric.mem_closure_iff.mp hx _ (c.t_pos n)
  exact (fog_eventually_one (c.t_pos n) hy h.le).mono fun _ hz =>
    subset_tsupport _ (hz.trans_ne one_ne_zero)

theorem outside (hx : x ∉ closure c.s) : ∃ n, x ∉ c.zone n := by
  by_contra! hn
  have ht : Tendsto (fun n => 2 * c.thickness n) atTop (𝓝 0) := by
    simpa only [mul_zero, thickness] using (lo_small.const_mul (c.r * c.a / 512)).const_mul 2
  apply hx
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨n, h⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  obtain ⟨y, hy, hxy⟩ := c.zone_near (hn n)
  exact ⟨y, hy, hxy.trans h⟩

theorem gate_bound (d k : ℕ) : ∃ C > (0 : ℝ), ∀ (c : Collar d) (n) (x) (w : List (Fin d)),
    w.length ≤ k → ‖pds w (c.gate n) x‖ ≤ C * (c.thickness n)⁻¹ ^ w.length := by
  obtain ⟨C, hC, h⟩ := fog_bound d k
  exact ⟨C, hC, fun c n x => h _ (c.t_pos n) _ x⟩

theorem gate_period {p} (h : ∀ y, y+p ∈ c.s ↔ y ∈ c.s) (n) :
    Function.Periodic (c.gate n) p :=
  fog_periodic (c.t_pos n) h

theorem weight_period {p} (h : ∀ y, y+p ∈ c.s ↔ y ∈ c.s) (i) :
    Function.Periodic (c.weight i) p := by
  apply c.periodic
  rw [c.sing]
  rintro _ rfl
  exact h

def read (x) := ckReads c.s c.dirs c.r x

/-! ### Telescoping blend at the boundary -/

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ F] in
def prev (L : ℕ → X d → F) : ℕ → X d → F
  | 0 => 0
  | n+1 => L n

variable (L : ℕ → X d → F)

/-- Use the nth update from L(n−1) to L(n) near the domain. -/
def crop (N : ℕ) (x) :=
  ∑ n ∈ Finset.range N, c.gate n x • (L n x - prev L n x)

/-- Exterior stabilized output, using f itself on the closure. -/
def coat (f : X d → F) (x : X d) : F := by
  classical
  exact if x ∈ closure c.s then f x else limUnder atTop fun N => c.crop L N x

theorem coat_inside (f) (hx : x ∈ closure c.s) : c.coat L f x = f x :=
  ite_eq_left hx

theorem crop_stable (hx : x ∉ c.zone n) (hm : n ≤ m) : c.crop L m x = c.crop L n x := by
  refine (Finset.sum_subset (Finset.range_mono hm) (fun i _ hi => ?_)).symm
  rw [c.gate_off (fun hx' => hx (c.zone_mono
    (not_lt.mp (mt Finset.mem_range.mpr hi)) hx')), zero_smul]

theorem coat_outside (f) (hx : x ∉ c.zone n) :
    c.coat L f =ᶠ[𝓝 x] c.crop L n := by
  have op : IsOpen (c.zone n)ᶜ := (isClosed_tsupport _).isOpen_compl
  refine (op.eventually_mem hx).mono fun y hy => ?_
  rw [coat, ite_eq_right (fun h => hy (mem_of_mem_nhds (c.zone_nhds h n)))]
  exact Tendsto.limUnder_eq (tendsto_const_nhds.congr'
    ((eventually_ge_atTop n).mono fun _ hm => (c.crop_stable L hy hm).symm))

/-- Single transition formula. By nestedness, locally *is* the
corresponding crop if in its zone. -/
def step (n : ℕ) (x) :=
  prev L n x + c.gate n x • (L n x - prev L n x)

theorem crop_step (hx : x ∈ c.zone n) :
    c.crop L (n+1) =ᶠ[𝓝 x] c.step L n := by
  filter_upwards [eventually_all_finset (Finset.range n) |>.mpr
    (fun _ hi => c.gate_on hx (Finset.mem_range.mp hi))] with y hy
  rw [step, crop, Finset.sum_range_succ]
  congr 1
  have summand (i) (hi : i ∈ Finset.range n) :
      c.gate i y • (L i y - prev L i y) = prev L (i+1) y - prev L i y := by
    rw [hy i hi, one_smul]
    rfl
  rw [Finset.sum_congr rfl summand, Finset.sum_range_sub (fun i => prev L i y),
    show prev L 0 y = 0 from rfl, sub_zero]

theorem crop_shape (hx : x ∈ c.zone n) (hm : n < m) :
    ∃ j ≥ n, x ∈ c.zone j ∧ c.crop L m =ᶠ[𝓝 x] c.step L j := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : x ∈ c.zone m
    · exact ⟨m, by omega, h, c.crop_step L h⟩
    have h' : n < m := lt_of_le_of_ne (by omega) (by rintro rfl; exact h hx)
    obtain ⟨j, hj, hxj, e⟩ := ih h'
    refine ⟨j, hj, hxj, EventuallyEq.trans ?_ e⟩
    have op : IsOpen (c.zone m)ᶜ := (isClosed_tsupport _).isOpen_compl
    exact (op.eventually_mem h).mono fun _ hy => c.crop_stable L hy (Nat.le_succ _)

theorem coat_shape (f) (hx : x ∉ closure c.s) :
    c.coat L f =ᶠ[𝓝 x] 0 ∨
    ∃ n, x ∈ c.zone n ∧ c.coat L f =ᶠ[𝓝 x] c.step L n := by
  by_cases hz : x ∈ c.zone 0
  · obtain ⟨m, hm⟩ := c.outside hx
    obtain ⟨n, _, hn, e⟩ := c.crop_shape L hz (Nat.zero_lt_succ m)
    exact Or.inr ⟨n, hn, (c.coat_outside L f
      (fun hx => hm (c.zone_mono (Nat.le_succ _) hx))).trans e⟩
  · exact Or.inl ((c.coat_outside L f hz).mono fun y h => by rw [h]; simp [crop])

/-! ### Regularity at the boundary via truncated blends -/

variable {k : ℕ}

/-- Uniform jet convergence on a compact neighborhood. -/
theorem limit_cAt [CompleteSpace F] {l : ℕ → X d → F} {f : X d → F}
    {t : Set (X d)} (ht : IsCompact t) (hx : x ∈ interior t)
    (hc : ∀ᶠ i in atTop, COn k (l i) t)
    (hd : ∀ y ∈ t, Tendsto (fun i => l i y) atTop (𝓝 (f y)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ p in 𝓝 y ×ˢ (atTop ×ˢ atTop),
        ∀ w : List (Fin d), w.length ≤ k →
          dist (pds w (l p.2.1) p.1) (pds w (l p.2.2) p.1) ≤ ε) :
    CAt k f x := by
  have sub : closure (interior t) ⊆ t := closure_minimal interior_subset ht.isClosed
  have hc' : ∀ᶠ i in atTop, CKOn k (l i) t :=
    hc.mono fun _ hi => CKOn.of_cOn (ht.of_isClosed_subset isClosed_closure sub)
      (fun y hy => hi y (sub hy))
  let u (i) := ckRep k (l i) t
  have h : CauchySeq u := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0, ← prod_atTop_atTop_eq]
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨V, hV, A, hA, h⟩ := mem_prod_iff.mp (ht.mem_nhdsSet_prod_of_forall
      fun y hy => (hd y hy).2 _ (half_pos hε))
    filter_upwards [hA, hc'.prod_mk hc'] with ⟨m, n⟩ hmn ⟨hm, hn⟩
    rw [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg, dist_eq_norm]
    refine lt_of_le_of_lt ((u m - u n).norm_le_of_interior (half_pos hε).le ?_)
      (half_lt_self hε)
    intro w hw z hz
    rw [CKSpace.jet_sub, Pi.sub_apply, Pi.sub_apply, ← dist_eq_norm]
    simp only [u, hm.jet_eq _ hw hz, hn.jet_eq _ hw hz]
    exact h (a := (z, m, n)) ⟨subset_of_mem_nhdsSet hV (interior_subset hz), hmn⟩ w hw
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete h
  refine (v.cOn x hx).congr ((isOpen_interior.eventually_mem hx).mono fun y hy => ?_)
  refine tendsto_nhds_unique (hd y (interior_subset hy)).1 ?_
  exact (((CKSpace.eval [] y).continuous.tendsto v).comp hv).congr'
    (hc'.mono fun _ hi => hi.rep (subset_closure hy))

/-- Near y (in the closure), deep crops are Cᵏ with jets
converging to an anchor. -/
def Ready (k : ℕ) (f : X d → F) (y : X d) : Prop :=
  ∃ a : List (Fin d) → F, a [] = f y ∧
    ∀ ε : ℝ, 0 < ε → ∃ N, ∀ᶠ z in 𝓝 y, ∀ n ≥ N,
      CAt k (c.crop L n) z ∧ ∀ w : List (Fin d), w.length ≤ k →
        dist (pds w (c.crop L n) z) (a w) ≤ ε

/-- Regularity at the boundary: on a compact neighborhood, truncations converge
pointwise and are locally uniformly Cauchy on jets. Inside the closure, use
readiness; outside, stabilization. -/
theorem coat_cAt_inside [CompleteSpace F] {f} (hx : x ∈ closure c.s)
    (h : ∀ᶠ y in 𝓝 x, y ∈ closure c.s → c.Ready L k f y) :
    CAt k (c.coat L f) x := by
  obtain ⟨_, _, hr⟩ := h.self_of_nhds hx
  obtain ⟨M, hM⟩ := hr _ one_pos
  obtain ⟨δ, hδ, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (eventually_iff.mp (h.and hM))
  have ht := isCompact_closedBall x δ
  have htx := Metric.closedBall_mem_nhds x hδ
  refine limit_cAt (l := c.crop L) ht (mem_interior_iff_mem_nhds.mpr htx)
    ((eventually_ge_atTop M).mono fun n hn y hy => ((hsub hy).2 n hn).1) ?_
  intro y hy
  by_cases hys : y ∈ closure c.s
  · obtain ⟨a, e, hr⟩ := (hsub hy).1 hys
    rw [c.coat_inside _ _ hys, ← e]
    refine ⟨Metric.tendsto_nhds.mpr (fun ε hε => ?_), fun ε hε => ?_⟩
    · obtain ⟨N, hN⟩ := hr _ (half_pos hε)
      exact (eventually_ge_atTop N).mono fun n hn =>
        ((hN.self_of_nhds n hn).2 [] (Nat.zero_le _)).trans_lt (half_lt_self hε)
    · obtain ⟨N, hN⟩ := hr _ (half_pos hε)
      have hn := eventually_ge_atTop N
      exact (hN.prod_mk (hn.prod_mk hn)).mono fun _ ⟨hz, h1, h2⟩ w hw =>
        (dist_triangle_right _ _ (a w)).trans
          ((add_le_add ((hz _ h1).2 w hw) ((hz _ h2).2 w hw)).trans (add_halves _).le)
  · obtain ⟨N, hN⟩ := c.outside hys
    have hn := eventually_ge_atTop N
    rw [(c.coat_outside L f hN).self_of_nhds]
    refine ⟨tendsto_const_nhds.congr' (hn.mono fun _ h => (c.crop_stable L hN h).symm), fun ε hε => ?_⟩
    have op : IsOpen (c.zone N)ᶜ := (isClosed_tsupport _).isOpen_compl
    refine ((op.eventually_mem hN).prod_mk (hn.prod_mk hn)).mono fun p ⟨hz, h1, h2⟩ w _ => ?_
    have e (i) (hi : N ≤ i) : c.crop L i =ᶠ[𝓝 p.1] c.crop L N :=
      (op.eventually_mem hz).mono fun _ h => c.crop_stable L h hi
    rw [pds_congr _ (e _ h1), pds_congr _ (e _ h2), dist_self]
    exact hε.le

end Collar
end RImpl
end

/-! ## The extension via low passes (`Impl.Average`) -/

section
namespace RImpl.Collar
open scoped VPrice

open Set Filter
open scoped Topology ContDiff

variable {d k n : ℕ} {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {x : X d} {f : X d → F} {B M : ℝ}

variable (c : Collar d)

/-! ### Construction -/

def seq (i : Fin c.N) (f : X d → F) (n : ℕ) := avg (c.stub i) n (lo n) f

def part (i : Fin c.N) (f : X d → F) := c.coat (c.seq i f) f

def output (f : X d → F) (x : X d) := ∑ i, c.weight i x • c.part i f x

/-- Sampling tube large enough to cover both averages involved in the
nth transition. -/
def footprint (i : Fin c.N) (x : X d) (n : ℕ) :=
  tube (c.stub i) x (Icc (lo n) (hi n))

variable {i : Fin c.N}

theorem nowFoot :
    tube (c.stub i) x (times n (lo n)) ⊆ c.footprint i x n :=
  tube_mono _ (Icc_subset_Icc le_rfl
    ((reach n).le.trans (hi_mono (Nat.le_succ _))))

theorem prevFoot :
    tube (c.stub i) x (times n (lo n)) ⊆ c.footprint i x (n+1) :=
  tube_mono _ (Icc_subset_Icc (lo_mono (Nat.le_succ _)) (reach n).le)

/-- In a transition zone near the patch, the tube samples strictly
inside the allowed region. -/
theorem foot_read {p} (hp : p ∈ tsupport (c.weight i))
    (hxp : dist x p ≤ c.r / 4) (hx : x ∈ c.zone n) :
    c.footprint i x n ⊆ interior (c.read x) := by
  rintro _ ⟨t, ht, v, hv, rfl⟩
  have t01 : t ∈ Ioc (0 : ℝ) 1 :=
    ⟨(lo_pos _).trans_le ht.1, ht.2.trans (hi_le _)⟩
  -- Tube segments sit in open balls.
  have op := (isOpenMap_add_left x).comp (isOpenMap_smul₀ t01.1.ne')
  refine interior_maximal ?_ (op _ Metric.isOpen_ball) ⟨v, hv, rfl⟩
  rintro _ ⟨w, hw', rfl⟩
  have hw := (Metric.mem_ball.mp hw').le
  change x + t • w ∈ _
  refine ⟨?_, ?_, t*(c.r/64), by price only [c.rp, t01],
    _, (c.cone c.good hp (w := w) (by price only [hw])).1, ?_⟩
  · -- x is so close to c.s that this remains a valid sample from c.s.
    obtain ⟨y, hy, hxy⟩ := c.zone_near hx
    have hyx : dist x y ≤ t * (c.stub i).r := by
      rw [c.radius_eq]
      unfold thickness at hxy
      price only [hxy, c.ap, c.rp, ht.1]
    let u := w + t⁻¹ • (x-y)
    have du : dist u w ≤ (c.stub i).r := by unfold u; vprice only [hyx, t01.1]
    have e : x + t • w = y + t • u := by
      dsimp only [u]; rw [smul_add, smul_inv_smul₀ t01.1.ne']; abel
    rw [e]
    apply (c.cone c.good hp (w := u) (by vprice only [du, hw])).2 _
      (by rw [c.sing]; exact rfl) y (subset_closure hy) _ t t01
    vprice only [hyx, hxp, t01, c.size_le i, (c.stub i).r_le_size, c.rp]
  · have hb : ‖t • w‖ ≤ _ := (c.stub i).bound_shift ⟨t, t01, w, hw, rfl⟩
    rw [dist_eq_norm, add_sub_cancel_left]
    price only [hb, c.size_le i]
  · rw [mul_smul, smul_inv_smul₀ (show c.r/64 ≠ 0 by price only [c.rp])]

theorem foot_read_self (hi : x ∈ tsupport (c.weight i))
    (hx : x ∈ c.zone n) : c.footprint i x n ⊆ interior (c.read x) :=
  c.foot_read hi (by rw [dist_self]; price only [c.rp]) hx

theorem foot_tiny {U} (hu : U ∈ 𝓝 x) (i : Fin c.N) :
    ∃ N, ∀ᶠ z in 𝓝 x, ∀ n ≥ N, c.footprint i z n ⊆ U := by
  obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.mp hu
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hi_small.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨N, ?_⟩
  filter_upwards [Metric.ball_mem_nhds x (half_pos hε)] with z hz n hn
  rintro _ ⟨t, ht, w, hw, rfl⟩
  have hw1 : ‖w‖ ≤ 1 := by vprice only [hw, (c.stub i).small]
  exact h (by vprice only [hz, ht, show hi n < ε/2 from hN n hn, hw1, lo_pos n])

/-! ### Transition estimate -/

/-- Anchor hypothesis for the n'th transition. At n=0, the transition
turns the extension off, so the anchor must be zero. -/
structure Anchored (i : Fin c.N) (k n : ℕ) (f : X d → F) (x : X d)
    (A : List (Fin d) → F) (B M : ℝ) : Prop where
  nonneg : 0 ≤ B
  scale : c.r⁻¹ ≤ M
  init : n = 0 → A = 0
  reg : COn k f (c.footprint i x n)
  near (w : List (Fin d)) (hw : w.length ≤ k) :
    ∀ z ∈ c.footprint i x n, dist (pds w f z) (A w) ≤ B * M^w.length

namespace Anchored

variable {c} {A : List (Fin d) → F} (h : c.Anchored i k n f x A B M)
include h

theorem pos : 0 < M := (inv_pos.mpr c.rp).trans_le h.scale

theorem tail_reg (w : List (Fin d)) {j : ℕ} (hw : j+w.length ≤ k) :
    COn j (pds w f) (c.footprint i x n) :=
  fun y hy => (h.reg y hy).pds w (by exact_mod_cast hw)

theorem tail_cont (w : List (Fin d)) (hw : w.length ≤ k) :
    ∀ z ∈ c.footprint i x n, ContinuousAt (pds w f) z :=
  fun z hz => (h.tail_reg w ((zero_add _).le.trans hw) z hz).continuousAt

variable [CompleteSpace F]

theorem pdseq {m} (sub : tube (c.stub i) x (times m (lo m)) ⊆ c.footprint i x n)
    (w : List (Fin d)) (hw : w.length ≤ k) :
    pds w (c.seq i f m) x = avg (c.stub i) m (lo m) (pds w f) x :=
  pds_avg _ (lo_pos _).le w (fun z hz => (h.reg z (sub hz)).lower (Nat.cast_le.mpr hw))

theorem close {m} (sub : tube (c.stub i) x (times m (lo m)) ⊆ c.footprint i x n)
    (w : List (Fin d)) (hw : w.length ≤ k) :
    dist (pds w (c.seq i f m) x) (A w) ≤ mass 0 * (B*M^w.length) := by
  rw [h.pdseq sub w hw]
  exact avg_close _ (lo_pos _).le (fun z hz => h.tail_cont w hw z (sub hz))
    (fun z hz => h.near w hw z (sub hz))

theorem prev_close (w : List (Fin d)) (hw : w.length ≤ k) :
    dist (pds w (prev (c.seq i f) n) x) (A w) ≤ mass 0 * (B*M^w.length) := by
  cases n with
  | zero =>
    have hp := h.pos
    have hb := h.nonneg
    rw [h.init rfl]
    change dist (pds w (fun _ => 0) x) 0 ≤ _
    rw [pds_zero, dist_self]
    exact mul_nonneg (mass_pos _).le (by positivity)
  | succ => exact h.close (c.prevFoot) w hw

end Anchored

/-- Gain per derivative in an update. Overestimated by the order-dependent
factor to allow for the first k+1 transitions, when cancellation might not
yet be available. -/
def gain (k n : ℕ) := lo n * c.r * 4^k

theorem coarse (h : n ≤ k) (hm : c.r⁻¹ ≤ M) : 1 ≤ c.gain k n * M := by
  unfold gain lo
  price +logs only [h, hm, c.rp]

theorem fine : lo n * (c.stub i).size ≤ c.gain k (n+1) := by
  rw [gain, lo_succ]
  price +logs only [lo_pos n, c.rp, (c.stub i).size_pos, c.size_le i]

variable [CompleteSpace F]

variable {c} {A : List (Fin d) → F}

theorem Anchored.diff (h : c.Anchored i k n f x A B M)
    (w : List (Fin d)) (j : ℕ) (hw : j+w.length ≤ k) :
    dist (pds w (c.seq i f n) x) (pds w (prev (c.seq i f) n) x) ≤
      3 * fee d k * c.gain k n^j * (B*M^(j+w.length)) := by
  have hj : j ≤ k := by omega
  have hw' : w.length ≤ k := by omega
  have hp := h.pos
  have hb := h.nonneg
  have nn := mul_nonneg hb (pow_nonneg hp.le (j+w.length))
  by_cases hs : n ≤ k
  · -- Coarse transition: no cancellation needed.
    refine (dist_triangle_right _ _ (A w)).trans ((add_le_add
      (h.close c.nowFoot w hw') (h.prev_close w hw')).trans ?_)
    have fee0 : 2*mass 0 ≤ fee d k := fee_mono d (Nat.zero_le k)
    rw [← two_mul, ← mul_assoc]
    rw [pow_add, mul_left_comm B, ← mul_assoc _ (M^j)]
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg hb (pow_nonneg hp.le _))
    rw [mul_assoc, ← mul_pow]
    exact (show 2*mass 0 ≤ 3*fee d k by price only [fee0, fee_pos d k]).trans
      (le_mul_of_one_le_right (by price only [fee_pos d k]) (one_le_pow₀ (c.coarse hs h.scale)))
  -- Fine transition: ray gain from order j derivatives.
  obtain _ | n := n
  · omega
  rw [prev, h.pdseq c.nowFoot w hw', h.pdseq c.prevFoot w hw']
  have sub : tube (c.stub i) x (Icc (lo (n+1)) (2^n * lo n)) ⊆ c.footprint i x (n+1) := by
    rw [reach]
    exact Subset.rfl
  have h2 : 2*lo (n+1) ≤ lo n := by rw [lo_succ]; price only [lo_pos n]
  refine (avg_adjacent _ (lo_pos _).le h2 nn (show j ≤ n by omega)
    (fun z hz => h.tail_reg w hw z (sub hz)) ?_).trans ?_
  · intro v hv
    have e : (v ++ w).length = j+w.length := by rw [List.length_append, hv]
    rw [← pds_append, ← e]
    exact ⟨_, fun z hz => h.near _ (e.le.trans hw) z (sub hz)⟩
  · rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ nn
    price +logs only [fee_pos d j, fee_mono d hj, c.fine (i := i) (k := k) (n := n),
      lo_pos n, (c.stub i).size_pos]

theorem both_reg
    (hf : ∀ z ∈ c.footprint i x n, ContinuousAt f z) :
    CAt k (c.seq i f n) x ∧ CAt k (prev (c.seq i f) n) x := by
  refine ⟨(avg_smooth _ (lo_pos _) (fun z hz => hf z (c.nowFoot hz))).lower le_top, ?_⟩
  cases n with
  | zero => exact contDiffAt_const
  | succ =>
    exact (avg_smooth _ (lo_pos _) (fun z hz => hf z (c.prevFoot hz))).lower le_top

theorem step_reg (hf : ∀ z ∈ c.footprint i x n, ContinuousAt f z) :
    CAt k (c.step (c.seq i f) n) x := by
  obtain ⟨hn, hp⟩ := both_reg (k := k) hf
  exact hp.add (((c.gate_smooth n x).lower le_top).smul (hn.sub hp))

def gateK (d k : ℕ) := (gate_bound d k).choose

theorem gateK_pos (d k) : 0 < gateK d k := (gate_bound d k).choose_spec.1

def crossK (d k : ℕ) := gateK d k * (3 * fee d k) * (512 * 4^k)^k

theorem crossK_pos (d k) : 0 < crossK d k :=
  mul_pos (mul_pos (gateK_pos ..) (by price only [fee_pos d k]))
    (by positivity)

def stepK (d k : ℕ) := mass 0 + 2^k * crossK d k

theorem stepK_pos (d k) : 0 < stepK d k :=
  add_pos (mass_pos _) (mul_pos (by positivity) (crossK_pos ..))

theorem cancel_thickness {j : ℕ} (hj : j ≤ k) :
    (c.thickness n)⁻¹ ^ j * c.gain k n^j ≤ (512 * 4^k)^k * c.a⁻¹^k := by
  have h : (c.thickness n)⁻¹ * c.gain k n = 512 * 4^k * c.a⁻¹ := by
    unfold thickness gain
    price +logs only [lo_pos n, c.rp, c.ap]
  rw [← mul_pow, h, ← mul_pow]
  exact pow_le_pow_right₀ (by price +logs only [c.ap, c.al]) hj

/-- Transition jet estimate. -/
theorem Anchored.est (h : c.Anchored i k n f x A B M) (w : List (Fin d)) (hw : w.length ≤ k) :
    dist (pds w (c.step (c.seq i f) n) x) (A w) ≤
      stepK d k * c.a⁻¹^k * (B*M^w.length) := by
  have ha : 1 ≤ c.a⁻¹^k := one_le_pow₀ (by price only [c.ap, c.al])
  have hn := mul_nonneg h.nonneg (pow_nonneg h.pos.le w.length)
  obtain ⟨hnw, hpr⟩ := both_reg (k := k) (fun _ hz => (h.reg _ hz).continuousAt)
  have hg := (c.gate_smooth n x).lower (show (k : ℕ∞) ≤ ⊤ from le_top)
  have hc : CAt k (fun x => c.gate n x • (c.seq i f n x - prev (c.seq i f) n x)) x :=
    hg.smul (hnw.sub hpr)
  unfold step
  rw [pds_add w (hpr.lower (Nat.cast_le.mpr hw)) (hc.lower (Nat.cast_le.mpr hw)),
    stepK, add_mul, add_mul]
  refine (dist_triangle_right _ _ (pds w (prev (c.seq i f) n) x)).trans ?_
  rw [dist_eq_norm, add_sub_cancel_left, dist_comm (A w), add_comm]
  refine add_le_add ((h.prev_close w hw).trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (mass_pos _).le ha) hn)) ?_
  rw [mul_assoc (2^k), mul_assoc (2^k)]
  apply norm_pds_smul_le w hw hg (hnw.sub hpr)
  intro u v huv
  have hu : u.length ≤ k := by omega
  have hv : (v.length : ℕ∞) ≤ k := Nat.cast_le.mpr (by omega)
  rw [pds_sub v (hnw.lower hv) (hpr.lower hv), ← dist_eq_norm]
  have hgb : ‖pds u (c.gate n) x‖ ≤ gateK d k * (c.thickness n)⁻¹ ^ u.length :=
    (gate_bound d k).choose_spec.2 c n x u hu
  refine (mul_le_mul hgb (h.diff v u.length (by omega)) (dist_nonneg)
    ((norm_nonneg _).trans hgb)).trans ?_
  rw [huv, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hn
  rw [crossK, mul_mul_mul_comm (gateK d k), mul_assoc _ ((512 * 4^k)^k)]
  exact mul_le_mul_of_nonneg_left (cancel_thickness hu)
    (mul_nonneg (gateK_pos ..).le (by price only [fee_pos d k]))

/-! ### Local regularity -/

theorem read_dense (hx : x ∈ closure c.s) : x ∈ closure (c.read x) := by
  obtain ⟨v, hv, h⟩ := c.good x
  obtain ⟨hd, hc⟩ := h v (by rw [dist_self]; exact c.ap.le)
  have h' : Tendsto (fun t : ℝ => x + t • v) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
    simpa only [ContinuousWithinAt, zero_smul, add_zero] using
      ((continuous_const.add (continuous_id.smul continuous_const)).continuousAt
        (x := (0 : ℝ)) (f := fun t => x+t • v)).continuousWithinAt (s := Ioi 0)
  refine mem_closure_of_tendsto h' ((eventually_iff.mpr (Ioc_mem_nhdsGT c.rp)).mono
    fun t ht => ⟨hc c.s (by rw [c.sing]; exact rfl) x hx (by rw [dist_self]; exact c.rp.le)
      t ht, ?_, t, ht, v, hd, rfl⟩)
  vprice only [ht, hv]

omit [CompleteSpace F] in
theorem boundary_jet (hx : x ∈ closure c.s) (hf : CKAt k f c.s x) :
    ∃ A : List (Fin d) → F, A [] = f x ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ y in 𝓝 x, y ∈ interior c.s →
        CAt k f y ∧ ∀ w : List (Fin d), w.length ≤ k → dist (pds w f y) (A w) ≤ ε := by
  obtain ⟨U, hU, hf⟩ := hf
  have ux := mem_interior_iff_mem_nhds.mpr hU
  have cx : x ∈ closure (interior (c.s ∩ U)) := by
    rw [interior_inter, inter_comm]
    refine isOpen_interior.inter_closure ⟨ux,
      closure_mono (show c.read x ⊆ interior c.s from fun _ h => h.1) (read_dense hx)⟩
  let v := ckRep k f (c.s ∩ U)
  refine ⟨fun w => v.jet w x, hf.rep cx, fun ε he => ?_⟩
  have h : ∀ᶠ y in 𝓝[closure (interior (c.s ∩ U))] x,
      ∀ w ∈ {w : List (Fin d) | w.length ≤ k}, dist (v.jet w y) (v.jet w x) ≤ ε :=
    (eventually_all_finite (CKSpace.finite_words _ k)).mpr fun w _ =>
      (v.good.continuousOn w _ cx).eventually (Metric.closedBall_mem_nhds _ he)
  filter_upwards [isOpen_interior.mem_nhds ux, eventually_nhdsWithin_iff.mp h] with y hy hh hy'
  have yi : y ∈ interior (c.s ∩ U) := by rw [interior_inter]; exact ⟨hy', hy⟩
  refine ⟨hf.cOn y yi, fun w hw => ?_⟩
  rw [← hf.jet_eq w hw yi]
  exact hh (subset_closure yi) w hw

/-- Apply the transition estimate with boundary jet as anchor.
Locally, all deep crops are deep steps; their footprints are tiny
and in the domain; hence the interior jets sampled are close
to the anchor as needed for the estimate. -/
theorem ready {p} (hp : p ∈ tsupport (c.weight i))
    (hx : x ∈ closure c.s) (hxp : dist x p < c.r/4) (hf : CKAt k f c.s x) :
    c.Ready (c.seq i f) k f x := by
  obtain ⟨A, ha, hh⟩ := boundary_jet hx hf
  refine ⟨A, ha, fun ε he => ?_⟩
  let M := c.r⁻¹
  let K := stepK d k * c.a⁻¹^k
  have hm : 1 ≤ M := by unfold M; price only [c.rp, c.rl]
  have hk : 0 < K := mul_pos (stepK_pos d k) (pow_pos (inv_pos.mpr c.ap) k)
  let B := ε / (K * M^k)
  have hb : 0 < B := div_pos he (mul_pos hk (pow_pos (zero_lt_one.trans_le hm) k))
  obtain ⟨N, hN⟩ := c.foot_tiny (eventually_iff.mp (hh B hb)) i
  refine ⟨N+2, ?_⟩
  filter_upwards [hN, Metric.isOpen_ball.mem_nhds hxp, c.zone_nhds hx (N+1)] with z hz hzp hzz m hm'
  obtain ⟨n, hn, hzn, e⟩ := c.crop_shape (c.seq i f) hzz hm'
  have hr := fun y hy => hz n (Nat.le_of_succ_le hn) (a := y) hy
    (interior_subset (c.foot_read hp (le_of_lt hzp) hzn hy)).1
  have an : c.Anchored i k n f z A B M :=
    ⟨hb.le, le_rfl, fun h => by omega, fun y hy => (hr y hy).1,
      fun w hw y hy => ((hr y hy).2 w hw).trans
        (le_mul_of_one_le_right hb.le (one_le_pow₀ hm))⟩
  refine ⟨(step_reg (fun y hy => (an.reg y hy).continuousAt)).congr e, fun w hw => ?_⟩
  rw [pds_congr w e]
  refine (an.est w hw).trans ?_
  change K * (ε / (K * M^k) * M^w.length) ≤ ε
  price +logs only [he, hk, hm, hw]

theorem part_reg (hi : x ∈ tsupport (c.weight i))
    (hx : x ∈ closure c.s → CKAt k f c.s x) (hf : ContinuousOn f (c.read x)) :
    CAt k (c.part i f) x := by
  by_cases hc : x ∈ closure c.s
  · apply c.coat_cAt_inside _ hc
    filter_upwards [(hx hc).eventually, Metric.ball_mem_nhds x
      (div_pos c.rp (by norm_num : (0 : ℝ)<4))] with y hy hyx hyc
    exact ready hi hyc hyx hy
  · rcases c.coat_shape (c.seq i f) f hc with he | ⟨n, hn, he⟩
    · exact CAt.congr (show CAt k (0 : X d → F) x from contDiffAt_const) he
    · exact (step_reg (fun _ hz => hf.continuousAt
        (mem_interior_iff_mem_nhds.mp (c.foot_read_self hi hn hz)))).congr he

/-! ### Final bound -/

structure Bounds (c : Collar d) (k : ℕ) (f : X d → F) (x) (B M : ℝ) : Prop where
  inside : x ∈ closure c.s → CKAt k f c.s x
  reads : COn k f (c.read x)
  scale : c.r⁻¹ ≤ M
  nonneg : 0 ≤ B
  jet (w : List (Fin d)) (hw : w.length ≤ k) :
    ∀ y ∈ c.read x, ‖pds w f y‖ ≤ B*M^w.length

omit [CompleteSpace F] in
theorem Bounds.pos (h : c.Bounds k f x B M) : 0 < M :=
  (inv_pos.mpr c.rp).trans_le h.scale

theorem part_bound (hi : x ∈ tsupport (c.weight i)) (h : c.Bounds k f x B M)
    (w : List (Fin d)) (hw : w.length ≤ k) :
    ‖pds w (c.part i f) x‖ ≤ stepK d k * c.a⁻¹^k * (B*M^w.length) := by
  have hk : 1 ≤ stepK d k :=
    (show 1 ≤ mass 0 from Real.one_le_exp (by positivity)).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity) (crossK_pos ..).le))
  have ha : 1 ≤ c.a⁻¹ := by price only [c.ap, c.al]
  have big := one_le_mul_of_one_le_of_one_le hk (one_le_pow₀ (n := k) ha)
  have nn := mul_nonneg h.nonneg (pow_nonneg h.pos.le w.length)
  by_cases hx : x ∈ closure c.s
  · -- Transfer from samples approaching x inside.
    have hr := part_reg hi h.inside
      (fun _ hz => (h.reads _ hz).continuousAt.continuousWithinAt)
    have ht := (hr.pds (l := 0) w (by rw [zero_add]; exact Nat.cast_le.mpr hw)).continuousAt
    have := mem_closure_iff_nhdsWithin_neBot.mp (read_dense hx)
    refine (le_of_tendsto ((ht.continuousWithinAt (s := c.read x)).norm) ?_).trans
      (le_mul_of_one_le_left nn big)
    refine (eventually_mem_nhdsWithin).mono fun y hy => ?_
    have he : c.part i f =ᶠ[𝓝 y] f :=
      (isOpen_interior.eventually_mem hy.1).mono fun _ hz =>
        c.coat_inside _ _ (subset_closure (interior_subset hz))
    rw [pds_congr w he]
    exact h.jet w hw y hy
  · unfold part
    rcases c.coat_shape (c.seq i f) f hx with he | ⟨n, hn, he⟩
    · rw [pds_congr w he, show pds w (0 : X d → F) x = 0 from pds_zero _, norm_zero]
      exact mul_nonneg (zero_le_one.trans big) nn
    · have sub := (c.foot_read_self hi hn).trans interior_subset
      have an : c.Anchored i k n f x 0 B M :=
        ⟨h.nonneg, h.scale, fun _ => rfl, fun _ hz => h.reads _ (sub hz),
          fun v hv y hy => (dist_zero_right _).le.trans (h.jet v hv y (sub hy))⟩
      rw [pds_congr w he, ← dist_zero_right]
      exact an.est w hw

def weightK (d k : ℕ) := (Blend.weight_bound d k).choose
def outK (d k : ℕ) := 5^d * (2^k * (weightK d k * stepK d k))

theorem weightK_pos (d k) : 0 < weightK d k := (Blend.weight_bound d k).choose_spec.1

theorem outK_pos (d k) : 0 < outK d k :=
  mul_pos (by positivity) (mul_pos (by positivity) (mul_pos (weightK_pos ..) (stepK_pos ..)))

omit [CompleteSpace F] in
theorem weighted_zero (hi : x ∉ tsupport (c.weight i)) :
    (fun y => c.weight i y • c.part i f y) =ᶠ[𝓝 x] fun _ => 0 :=
  ((isClosed_tsupport _).isOpen_compl.eventually_mem hi).mono fun _ hy =>
    smul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hy) _

theorem weight_reg (i : Fin c.N) : CAt k (c.weight i) x :=
  ((c.smooth i).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt

theorem weighted_reg (hx : x ∈ closure c.s → CKAt k f c.s x)
    (hf : ContinuousOn f (c.read x)) (i : Fin c.N) :
    CAt k (fun y => c.weight i y • c.part i f y) x := by
  by_cases hi : x ∈ tsupport (c.weight i)
  · exact (weight_reg i).smul (part_reg hi hx hf)
  · exact CAt.congr contDiffAt_const (weighted_zero hi)

theorem output_bound (h : c.Bounds k f x B M) (w : List (Fin d)) (hw : w.length ≤ k) :
    ‖pds w (c.output f) x‖ ≤ outK d k * c.a⁻¹^(k+d) * B * M^w.length := by
  let P := (weightK d k * stepK d k) * c.a⁻¹^k * B * M^w.length
  have hp : 0 ≤ P := mul_nonneg (mul_nonneg (mul_nonneg
    (mul_nonneg (weightK_pos ..).le (stepK_pos ..).le)
      (pow_nonneg (inv_pos.mpr c.ap).le k)) h.nonneg) (pow_nonneg h.pos.le _)
  have hc : ContinuousOn f (c.read x) :=
    fun _ hy => (h.reads _ hy).continuousAt.continuousWithinAt
  unfold output
  rw [pds_sum w (fun i _ => (weighted_reg h.inside hc i).lower (Nat.cast_le.mpr hw))]
  refine (norm_sum_le_of_le _ (n := fun _ => 2^k * P) ?_).trans ?_
  · intro i _
    by_cases hi : x ∈ tsupport (c.weight i)
    · refine norm_pds_smul_le w hw (weight_reg i) (part_reg hi h.inside hc) ?_
      intro u v huv
      have hb : ‖pds u (c.weight i) x‖ ≤ weightK d k * M^u.length :=
        ((Blend.weight_bound d k).choose_spec.2 _ i x u (by omega)).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_pos.mpr c.rp).le h.scale _)
            (weightK_pos d k).le)
      refine (mul_le_mul hb (part_bound hi h v (by omega)) (norm_nonneg _)
        ((norm_nonneg _).trans hb)).trans ?_
      unfold P
      rw [← huv, pow_add]
      price! only
    · rw [pds_congr w (weighted_zero hi), pds_zero, norm_zero]
      exact mul_nonneg (by positivity) hp
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right c.count (mul_nonneg (by positivity) hp)).trans ?_
    unfold P outK
    rw [pow_add]
    price! only

/-! ### Locality, linearity, and periods -/

omit [CompleteSpace F]

theorem natural (hx : x ∉ closure c.s) {j : X d → G} (L : F →L[ℝ] G)
    (h : ∀ i, x ∈ tsupport (c.weight i) → ∀ n, x ∈ c.zone n →
      c.seq i j n x = L (c.seq i f n x)) :
    c.output j x = L (c.output f x) := by
  obtain ⟨m, hm⟩ := c.outside hx
  have map {I : Type} {s : Finset I} {r : I → X d → ℝ} {u : I → G} {v : I → F}
      (h : ∀ i, x ∈ tsupport (r i) → u i = L (v i)) :
      ∑ i ∈ s, r i x • u i = L (∑ i ∈ s, r i x • v i) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    by_cases hi : x ∈ tsupport (r i)
    · rw [h i hi]
    · rw [image_eq_zero_of_notMem_tsupport hi, zero_smul, zero_smul]
  unfold output
  refine map fun i hi => ?_
  rw [part, part, (c.coat_outside _ _ hm).self_of_nhds, (c.coat_outside _ _ hm).self_of_nhds]
  unfold crop
  refine map fun n hn => ?_
  rw [h i hi n hn, map_sub]
  congr 1
  cases n with
  | zero => exact (map_zero L).symm
  | succ n => exact h i hi n (c.zone_mono (Nat.le_succ _) hn)

theorem output_period {p} (hp : ∀ y, y+p ∈ c.s ↔ y ∈ c.s) :
    c.output f (x+p) = c.output (fun y => f (y+p)) x := by
  unfold output
  apply Finset.sum_congr rfl
  intro i _
  rw [c.weight_period hp]
  have sq (n) : c.seq i f n (x+p) = c.seq i (fun y => f (y+p)) n x :=
    avg_translate ..
  have pr (n) : prev (c.seq i f) n (x+p) = prev (c.seq i (fun y => f (y+p))) n x := by
    cases n with
    | zero => rfl
    | succ => exact sq _
  have gt (n) : c.gate n (x+p) = c.gate n x := c.gate_period hp n x
  by_cases hx : x ∈ closure c.s
  · rw [part, part, c.coat_inside _ _ hx, c.coat_inside _ _ ((Blend.period_closure hp x).mpr hx)]
  · rw [part, part, coat, coat, ite_eq_right (mt (Blend.period_closure hp x).mp hx), ite_eq_right hx]
    simp only [crop, sq, pr, gt]

end RImpl.Collar
end

-- end internal

/-! ## API -/

public section

open Set
open RImpl.Collar -- internal

variable {d : ℕ} {s dirs : Set (X d)} {r a : ℝ}

theorem CKCones.mono (h : CKCones s dirs r a)
    {dirs' : Set (X d)} {r' a' : ℝ} (hd : dirs ⊆ dirs')
    (hr : r' ∈ Ioc 0 r) (ha : a' ∈ Ioc 0 a) : CKCones s dirs' r' a' := /-impl-/ by
  refine ⟨hr.1, ha.1, hr.2.trans h.rle, ha.2.trans h.ale, fun x => ?_⟩
  obtain ⟨v, hv, hc⟩ := h.cone x
  refine ⟨v, hv, fun w hw => ?_⟩
  obtain ⟨hwd, hwi⟩ := hc w (hw.trans ha.2)
  exact ⟨hd hwd, fun _ hy hyx t ht =>
    hwi _ hy (hyx.trans hr.2) t ⟨ht.1, ht.2.trans hr.2⟩⟩

theorem CKCones.commonCones (h : CKCones s dirs r a) : CommonCones {s} (min r a) := /-impl-/ by
  intro x
  obtain ⟨v, hv, hc⟩ := h.cone x
  refine ⟨v, hv, ?_⟩
  rintro _ rfl y hy hyx w hw t ht
  exact (hc w (hw.trans (min_le_right ..))).2 y hy
    (hyx.trans (min_le_left ..)) t ⟨ht.1, ht.2.trans (min_le_left ..)⟩

theorem CommonCones.ckCones (h : CommonCones {s} r)
    (hr : 0 < r) (hr' : r ≤ 1) : CKCones s univ r r := /-impl-/ by
  refine ⟨hr, hr, hr', hr', fun x => ?_⟩
  obtain ⟨v, hv, hc⟩ := h x
  exact ⟨v, hv, fun w hw => ⟨mem_univ _, fun y hy hyx =>
    hc s (mem_singleton _) y hy hyx w hw⟩⟩

theorem CKCones.lipDomain (h : CKCones s dirs r a) : LipDomain s := /-impl-/
  h.commonCones.lipDomain
    (lt_min h.rpos h.apos) (mem_singleton _)

theorem LipDomain.ckCones (h : LipDomain s) (hb : Bornology.IsBounded s) :
    ∃ r, CKCones s univ r r := /-impl-/ by
  obtain ⟨δ, hδ, hc⟩ := h.commonCones hb
  exact ⟨_, (hc.mono (min_le_left δ 1)).ckCones (lt_min hδ one_pos) (min_le_right ..)⟩

variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {x : X d} {f g : X d → F} {k : ℕ}

/-- CK extension (with allowed directions). For continuous inputs.
See file doc and `CKDefs`. -/
def ckExtend {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (s dirs : Set (X d)) (r a : ℝ) (f : X d → F) : X d → F := /-impl-/ by
  classical
  exact if h : CKCones s dirs r a then (ofCones h).output f else f

/-- Cost constant (apart from explicit geometry dependence). -/
def ckC (d k : ℕ) : ℝ := /-impl-/
  outK d k

theorem ckC_pos (d k : ℕ) : 0 < ckC d k := /-impl-/
  outK_pos d k

namespace CKCones

variable (h : CKCones s dirs r a)
include h

theorem ckExtend_eqOn (f : X d → F) :
    EqOn (ckExtend s dirs r a f) f (closure s) := /-impl-/ by
  simp only [ckExtend, dite_eq_left h]
  let c := ofCones h
  intro y hy
  change c.output f y = _
  simp only [output, part, c.coat_inside _ _ hy, ← Finset.sum_smul, c.partition, one_smul]

/-- Locality, with no regularity assumption. -/
theorem ckExtend_congr (hout : x ∉ closure s) (hfg : EqOn f g (ckReads s dirs r x)) :
    ckExtend s dirs r a f x = ckExtend s dirs r a g x := /-impl-/ by
  simp only [ckExtend, dite_eq_left h]
  let c := ofCones h
  exact natural (c := c) (f := g) hout (ContinuousLinearMap.id ℝ F) fun _ hi _ hn =>
    RImpl.avg_congr _ (lo_pos _).le fun _ hz =>
      hfg (interior_subset (c.foot_read_self hi hn (c.nowFoot hz)))

theorem ckExtend_period {z : X d} (hz : ∀ y, y + z ∈ s ↔ y ∈ s)
    (f : X d → F) (x : X d) :
    ckExtend s dirs r a f (x+z) = ckExtend s dirs r a (fun y => f (y+z)) x := /-impl-/ by
  simp only [ckExtend, dite_eq_left h]
  exact output_period hz

theorem ckExtend_clm (hf : ContinuousOn f (ckReads s dirs r x))
    (L : F →L[ℝ] G) :
    ckExtend s dirs r a (L ∘ f) x = L (ckExtend s dirs r a f x) := /-impl-/ by
  by_cases hx : x ∈ closure s
  · rw [h.ckExtend_eqOn _ hx, h.ckExtend_eqOn _ hx]; rfl
  simp only [ckExtend, dite_eq_left h]
  let c := ofCones h
  exact natural (c := c) hx L fun _ hi _ hn =>
    RImpl.avg_clm _ (lo_pos _).le (fun _ hz => hf.continuousAt
      (mem_interior_iff_mem_nhds.mp (c.foot_read_self hi hn (c.nowFoot hz)))) L

theorem ckExtend_zero :
    ckExtend s dirs r a (0 : X d → F) = 0 := /-impl-/ by
  funext x
  exact h.ckExtend_clm (x := x) (f := 0) continuousOn_const (0 : F →L[ℝ] F)

theorem ckExtend_add
    (hf : ContinuousOn f (ckReads s dirs r x))
    (hg : ContinuousOn g (ckReads s dirs r x)) :
    ckExtend s dirs r a (f+g) x =
      ckExtend s dirs r a f x + ckExtend s dirs r a g x := /-impl-/ by
  have hh := hf.prodMk hg
  let p := ContinuousLinearMap.fst ℝ F F
  let q := ContinuousLinearMap.snd ℝ F F
  exact (h.ckExtend_clm hh (p + q)).trans
    (congrArg₂ (· + ·) (h.ckExtend_clm hh p).symm (h.ckExtend_clm hh q).symm)

theorem ckExtend_sub
    (hf : ContinuousOn f (ckReads s dirs r x))
    (hg : ContinuousOn g (ckReads s dirs r x)) :
    ckExtend s dirs r a (f-g) x =
      ckExtend s dirs r a f x - ckExtend s dirs r a g x := /-impl-/ by
  rw [eq_sub_iff_add_eq, ← h.ckExtend_add (f := f-g) (hf.sub hg) hg, sub_add_cancel]

theorem ckExtend_smul (hf : ContinuousOn f (ckReads s dirs r x))
    (t : ℝ) :
    ckExtend s dirs r a (t • f) x = t • ckExtend s dirs r a f x := /-impl-/
  h.ckExtend_clm hf (t • ContinuousLinearMap.id ℝ F)

/-- Outer support bound. -/
theorem ckExtend_vanish (hfar : ∀ y ∈ s, r < dist y x) (f : X d → F) :
    ckExtend s dirs r a f x = 0 := /-impl-/ by
  have hout : x ∉ closure s := by
    intro hx
    obtain ⟨y, hy, hyx⟩ := Metric.mem_closure_iff.mp hx r h.rpos
    exact (hfar y hy).not_ge (by rw [dist_comm]; exact hyx.le)
  have zero : EqOn f 0 (ckReads s dirs r x) := fun _ hy =>
    False.elim ((hfar _ (interior_subset hy.1)).not_ge hy.2.1)
  rw [h.ckExtend_congr hout zero, h.ckExtend_zero]; rfl

/-- Local regularity. For x outside closure s, no local CK assumption needed. -/
theorem ckExtend_cAt (hx : x ∈ closure s → CKAt k f s x)
    (hf : ContinuousOn f (ckReads s dirs r x)) :
    CAt k (ckExtend s dirs r a f) x := /-impl-/ by
  simp only [ckExtend, dite_eq_left h]
  exact ContDiffAt.sum (fun i _ => weighted_reg (c := ofCones h) hx hf i)

/-- Pointwise derivative bound in terms of a jet envelope on `ckReads`.
See also `ckExtend_cAt`. -/
theorem ckExtend_bound
    (hx : x ∈ closure s → CKAt k f s x)
    (hf : COn k f (ckReads s dirs r x))
    {M B : ℝ} (hM : r⁻¹ ≤ M) (hB : 0 ≤ B)
    (hb : ∀ w : List (Fin d), w.length ≤ k →
      ∀ y ∈ ckReads s dirs r x, ‖pds w f y‖ ≤ B * M^w.length)
    (w : List (Fin d)) (hw : w.length ≤ k) :
    ‖pds w (ckExtend s dirs r a f) x‖ ≤
      ckC d k * (a⁻¹)^(k+d) * B * M^w.length := /-impl-/ by
  simp only [ckExtend, dite_eq_left h]
  exact output_bound (c := ofCones h) ⟨hx, hf, hM, hB, hb⟩ w hw

/-- Global bound. See `ckExtend_bound` for the scaled version. -/
theorem ckExtend_cb {B : ℝ} (hf : CKBd k f s B) :
    CBd k (ckExtend s dirs r a f)
      (ckC d k * (a⁻¹)^(k+d) * B * (r⁻¹)^k) := /-impl-/ by
  have hm : 1 ≤ r⁻¹ := (one_le_inv₀ h.rpos).mpr h.rle
  have hx x (_ : x ∈ closure s) := hf.ckOn.ckAt x
  have hc x : ContinuousOn f (ckReads s dirs r x) :=
    hf.continuousOn.mono fun _ hy => subset_closure hy.1
  refine ⟨contDiff_iff_contDiffAt.mpr (fun x => h.ckExtend_cAt (hx x) (hc x)),
    fun w hw x => (h.ckExtend_bound (hx x) (fun _ hy => hf.cOn _ hy.1)
      le_rfl hf.nonneg (fun _ hv _ hy => (hf.bound _ hv _ hy.1).trans
        (le_mul_of_one_le_right hf.nonneg (one_le_pow₀ hm))) w hw).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm hw)
    (mul_nonneg (mul_nonneg (ckC_pos ..).le (pow_nonneg (inv_pos.mpr h.apos).le _)) hf.nonneg)

/-- CK extension as a continuous linear map. -/
def ckCLM (h : CKCones s dirs r a) (k : ℕ) (F : Type)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] :
    CKSpace k s F →L[ℝ] CKSpace k (univ : Set (X d)) F := /-impl-/ by
  let L (u : CKSpace k s F) := ckRep k (ckExtend s dirs r a u.val) univ
  have hb (u : CKSpace k s F) := (h.ckExtend_cb u.ckBd).ckBd univ
  have he (u : CKSpace k s F) : (L u).val = ckExtend s dirs r a u.val :=
    funext fun _ => (hb u).rep (by simp)
  have hc (u : CKSpace k s F) (x) : ContinuousOn u.val (ckReads s dirs r x) :=
    u.continuousOn.mono fun _ hy => subset_closure hy.1
  refine LinearMap.mkContinuous ⟨⟨L, ?_⟩, ?_⟩
    (ckC d k * (a⁻¹)^(k+d) * (r⁻¹)^k) ?_
  · intro u v
    apply CKSpace.ext
    intro x _
    rw [he, CKSpace.val_add, CKSpace.val_add, he, he]
    exact h.ckExtend_add (hc u x) (hc v x)
  · intro t u
    change L (t • u) = t • L u
    apply CKSpace.ext
    intro x _
    rw [he, CKSpace.val_smul, CKSpace.val_smul, he]
    exact h.ckExtend_smul (hc u x) t
  · intro u
    exact (hb u).norm_le.trans (mul_right_comm _ _ _).le

theorem ckCLM_val (u : CKSpace k s F) :
    (h.ckCLM k F u).val = ckExtend s dirs r a u.val := /-impl-/
  funext fun _ =>
    ((h.ckExtend_cb u.ckBd).ckBd univ).rep (by simp)

theorem ckCLM_bound :
    ‖h.ckCLM k F‖ ≤ ckC d k * (a⁻¹)^(k+d) * (r⁻¹)^k := /-impl-/ by
  unfold ckCLM
  apply LinearMap.mkContinuous_norm_le
  exact mul_nonneg (mul_nonneg (ckC_pos ..).le (pow_nonneg (inv_pos.mpr h.apos).le _))
    (pow_nonneg (inv_pos.mpr h.rpos).le _)

end CKCones

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
