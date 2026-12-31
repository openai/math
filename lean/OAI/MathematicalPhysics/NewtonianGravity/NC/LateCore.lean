module

public import OAI.MathematicalPhysics.NewtonianGravity.NC.LateBasic
public import OAI.MathematicalPhysics.NewtonianGravity.NC.NCAnalysisBasic
public import OAI.MathematicalPhysics.NewtonianGravity.NC.CommonCore
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Cheap computation and power margins

## Power margins in the two-level filter

`Moderate` and `Near` apply on the **total** filter. This is important for
using power-accuracy predictions: the precision loss in applying a fixed
operation has to be bounded *independently* of the later parameters.
-/

@[expose] public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.NC
open Filter
open scoped Topology

namespace Late

variable {κ α β E F : Type} {S : Late κ α} {T : Late κ β}

section
variable (S)

/-- Decays faster than every power. -/
def Tiny [Norm E] (x : α → E) : Prop :=
  ∀ d : ℝ, ∀ᶠ a in S.l, ‖x a‖ ≤ S.L a ^ d

/-- Bounded below by a power. -/
def Safe (x : α → ℝ) : Prop :=
  ∃ d : ℝ, ∀ᶠ a in S.l, S.L a ^ d ≤ x a

theorem pow_mono (a : α) {d d' : ℝ} : d ≤ d' → S.L a ^ d ≤ S.L a ^ d' :=
  Real.rpow_le_rpow_of_exponent_le (S.one_le_L a)

theorem pow_pos (a : α) (d : ℝ) : 0 < S.L a ^ d :=
  Real.rpow_pos_of_pos (S.L_pos a) d

theorem tendsto_pow {d : ℝ} (hd : 0 < d) :
    Tendsto (fun a => S.L a ^ d) S.l atTop :=
  (tendsto_rpow_atTop hd).comp S.tendsto_L

theorem tendsto_pow_zero {d : ℝ} (hd : d < 0) :
    Tendsto (fun a => S.L a ^ d) S.l (𝓝 0) := by
  refine (S.tendsto_pow (neg_pos.mpr hd)).inv_tendsto_atTop.congr (fun a => ?_)
  change (S.L a ^ (-d))⁻¹ = _
  rw [Real.rpow_neg (S.L_pos a).le, inv_inv]

theorem tendsto_L_fiber (k : κ) : Tendsto S.L (S.fiber k) atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (S.big k)

theorem eventually_pow_fiber (k : κ) (c : ℝ) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ a in S.fiber k, c ≤ S.L a ^ d :=
  ((tendsto_rpow_atTop hd).comp (S.tendsto_L_fiber k)).eventually (eventually_ge_atTop c)

theorem eventually_two_le_L : ∀ᶠ a in S.l, 2 ≤ S.L a :=
  S.tendsto_L.eventually (eventually_ge_atTop 2)

end

namespace Ext

variable {p : β → α}

theorem tendsto (e : S.Ext T p) : Tendsto p T.l S.l := by
  intro u hu
  exact T.eventually_l.mpr ((e.fiber.and
    ((S.eventually_l.mp hu).filter_mono e.outer)).mono fun _ h => h.1 h.2)

theorem L (e : S.Ext T p) (b : β) : S.L (p b) = T.L b := by
  unfold Late.L
  rw [e.n]

theorem proj (e : S.Ext T p) : ∀ᶠ b in T.l, S.proj (p b) = T.proj b :=
  T.eventually_l.mpr (e.fiber.mono fun k ht =>
    ((ht.eventually (S.proj_ok k)).and (T.proj_ok k)).mono fun _ h => h.1.trans h.2.symm)

end Ext

private theorem add_step_aux {L : ℝ} (h : 2 ≤ L) (d : ℝ) :
    L ^ d + L ^ d ≤ L ^ (d + 1) := by
  have hp := zero_lt_two.trans_le h
  rw [← mul_two, Real.rpow_add hp, Real.rpow_one]
  exact mul_le_mul_of_nonneg_left h (Real.rpow_pos_of_pos hp _).le

theorem add_step {L : ℝ} (h : 2 ≤ L) (d : ℝ) :
    L ^ (d - 1) + L ^ (d - 1) ≤ L ^ d :=
  by simpa only [sub_add_cancel] using add_step_aux h (d - 1)

variable {x x' : α → E} {y y' : α → F} {f g : α → ℝ} {p : β → α}

namespace Moderate

theorem mono [Norm E] [Norm F] (hx : S.Moderate x)
    (h : ∀ᶠ a in S.l, ‖y a‖ ≤ ‖x a‖) : S.Moderate y := by
  obtain ⟨d, hd⟩ := hx
  exact ⟨d, (h.and hd).mono fun _ z => z.1.trans z.2⟩

theorem of_le [Norm E] (hf : S.Moderate f) (h : ∀ᶠ a in S.l, ‖x a‖ ≤ f a) :
    S.Moderate x :=
  hf.mono (h.mono fun _ ha => ha.trans (le_abs_self _))

theorem congr [Norm E] (hx : S.Moderate x) (h : x =ᶠ[S.l] x') :
    S.Moderate x' :=
  hx.mono (h.mono fun _ ha => (congrArg norm ha.symm).le)

theorem lift [Norm E] (hx : S.Moderate x) (e : S.Ext T p) :
    T.Moderate (fun b => x (p b)) := by
  obtain ⟨d, hd⟩ := hx
  exact ⟨d, (e.tendsto.eventually hd).mono fun b h => e.L b ▸ h⟩

theorem const [Norm E] (v : E) : S.Moderate (fun _ => v) :=
  ⟨1, (S.tendsto_pow zero_lt_one).eventually (eventually_ge_atTop ‖v‖)⟩

theorem of_bounded_fiber [Norm E]
    (h : ∀ᶠ k in S.outer, ∃ c, ∀ᶠ a in S.fiber k, ‖x a‖ ≤ c) :
    S.Moderate x := by
  refine ⟨1, S.eventually_l.mpr (h.mono ?_)⟩
  rintro k ⟨c, hc⟩
  exact (hc.and (S.eventually_pow_fiber k c zero_lt_one)).mono fun _ z => z.1.trans z.2

theorem proj [Norm E] (v : κ → E) : S.Moderate (fun a => v (S.proj a)) :=
  of_bounded_fiber (Eventually.of_forall fun k =>
    ⟨‖v k‖, (S.proj_ok k).mono fun _ ha => (congrArg (fun i => ‖v i‖) ha).le⟩)

theorem rpow (d : ℝ) : S.Moderate (fun a => S.L a ^ d) :=
  ⟨d, Eventually.of_forall fun a => (Real.norm_of_nonneg (S.pow_pos a d).le).le⟩

theorem L : S.Moderate S.L :=
  (rpow 1).congr (Eventually.of_forall fun _ => Real.rpow_one _)

section
variable [SeminormedAddCommGroup E]

theorem norm (hx : S.Moderate x) : S.Moderate (fun a => ‖x a‖) :=
  hx.mono (Eventually.of_forall fun _ => (norm_norm _).le)

theorem neg (hx : S.Moderate x) : S.Moderate (fun a => - x a) :=
  hx.mono (Eventually.of_forall fun _ => (norm_neg _).le)

theorem add (hx : S.Moderate x) (hx' : S.Moderate x') :
    S.Moderate (fun a => x a + x' a) := by
  obtain ⟨d, hd⟩ := hx
  obtain ⟨e, he⟩ := hx'
  exact ⟨max d e + 1, ((hd.and he).and S.eventually_two_le_L).mono fun a h =>
    (norm_add_le ..).trans ((add_le_add
      (h.1.1.trans (S.pow_mono a (le_max_left d e)))
      (h.1.2.trans (S.pow_mono a (le_max_right d e)))).trans (add_step_aux h.2 _))⟩

theorem sub (hx : S.Moderate x) (hx' : S.Moderate x') :
    S.Moderate (fun a => x a - x' a) :=
  (hx.add hx'.neg).congr (Eventually.of_forall fun _ => (sub_eq_add_neg ..).symm)

end

theorem mul [NonUnitalSeminormedRing E] (hx : S.Moderate x) (hx' : S.Moderate x') :
    S.Moderate (fun a => x a * x' a) := by
  obtain ⟨d, hd⟩ := hx
  obtain ⟨e, he⟩ := hx'
  refine ⟨d + e, (hd.and he).mono fun a h => ?_⟩
  rw [Real.rpow_add (S.L_pos a)]
  exact (norm_mul_le ..).trans (mul_le_mul h.1 h.2 (norm_nonneg _) (S.pow_pos a d).le)

theorem pair [Norm E] [Norm F] (hx : S.Moderate x) (hy : S.Moderate y) :
    S.Moderate (fun a => (x a, y a)) := by
  obtain ⟨d, hd⟩ := hx
  obtain ⟨e, he⟩ := hy
  refine ⟨max d e, (hd.and he).mono fun a h => ?_⟩
  rw [Prod.norm_def]
  exact max_le (h.1.trans (S.pow_mono a (le_max_left d e)))
    (h.2.trans (S.pow_mono a (le_max_right d e)))

theorem pi {ι : Type} [Fintype ι] {G : ι → Type} [∀ i, SeminormedAddCommGroup (G i)]
    {u : α → ∀ i, G i} (h : ∀ i, S.Moderate (fun a => u a i)) :
    S.Moderate u := by
  choose d hd using h
  obtain ⟨e, he⟩ := Finite.exists_le d
  exact ⟨e, (eventually_all.mpr hd).mono fun a ha =>
    (pi_norm_le_iff_of_nonneg (S.pow_pos a e).le).mpr fun i =>
      (ha i).trans (S.pow_mono a (he i))⟩

end Moderate

namespace Safe

theorem mono (hf : S.Safe f) (h : f ≤ᶠ[S.l] g) : S.Safe g := by
  obtain ⟨d, hd⟩ := hf
  exact ⟨d, (hd.and h).mono fun _ ha => ha.1.trans ha.2⟩

theorem lift (hf : S.Safe f) (e : S.Ext T p) : T.Safe (fun b => f (p b)) := by
  obtain ⟨d, hd⟩ := hf
  exact ⟨d, (e.tendsto.eventually hd).mono fun b h => e.L b ▸ h⟩

theorem pos (hf : S.Safe f) : ∀ᶠ a in S.l, 0 < f a := by
  obtain ⟨d, hd⟩ := hf
  exact hd.mono fun a ha => (S.pow_pos a d).trans_le ha

theorem const {c : ℝ} (hc : 0 < c) : S.Safe (fun _ => c) :=
  ⟨-1, (S.tendsto_pow_zero neg_one_lt_zero).eventually (ge_mem_nhds hc)⟩

theorem rpow (d : ℝ) : S.Safe (fun a => S.L a ^ d) :=
  ⟨d, Eventually.of_forall fun _ => le_rfl⟩

theorem mul (hf : S.Safe f) (hg : S.Safe g) : S.Safe (fun a => f a * g a) := by
  obtain ⟨d, hd⟩ := hf
  obtain ⟨e, he⟩ := hg
  refine ⟨d + e, (hd.and he).mono fun a h => ?_⟩
  rw [Real.rpow_add (S.L_pos a)]
  exact mul_le_mul h.1 h.2 (S.pow_pos a e).le ((S.pow_pos a d).le.trans h.1)

theorem moderate_inv (hf : S.Safe f) : S.Moderate (fun a => (f a)⁻¹) := by
  obtain ⟨d, hd⟩ := hf
  refine ⟨-d, hd.mono fun a h => ?_⟩
  rw [Real.rpow_neg (S.L_pos a).le, norm_inv]
  exact inv_anti₀ (S.pow_pos a d) (h.trans (le_abs_self _))

end Safe

theorem Moderate.safe_inv (hf : S.Moderate f) (hp : ∀ᶠ a in S.l, 0 < f a) :
    S.Safe (fun a => (f a)⁻¹) := by
  obtain ⟨d, hd⟩ := hf
  refine ⟨-d, (hd.and hp).mono fun a h => ?_⟩
  rw [Real.rpow_neg (S.L_pos a).le]
  exact inv_anti₀ h.2 ((le_abs_self _).trans h.1)

namespace Tiny

theorem mono [Norm E] [Norm F] (hx : S.Tiny x)
    (h : ∀ᶠ a in S.l, ‖y a‖ ≤ ‖x a‖) : S.Tiny y :=
  fun d => (h.and (hx d)).mono fun _ z => z.1.trans z.2

theorem of_le [Norm E] (hf : S.Tiny f) (h : ∀ᶠ a in S.l, ‖x a‖ ≤ f a) :
    S.Tiny x :=
  hf.mono (h.mono fun _ ha => ha.trans (le_abs_self _))

theorem moderate [Norm E] (hx : S.Tiny x) : S.Moderate x :=
  ⟨0, hx 0⟩

theorem le_safe [Norm E] (hx : S.Tiny x) (hf : S.Safe f) :
    ∀ᶠ a in S.l, ‖x a‖ ≤ f a := by
  obtain ⟨d, hd⟩ := hf
  exact ((hx d).and hd).mono fun _ h => h.1.trans h.2

theorem mul_left (hf : S.Tiny f) (hg : S.Moderate g) :
    S.Tiny (fun a => g a * f a) := by
  intro d
  obtain ⟨e, he⟩ := hg
  refine (he.and (hf (d - e))).mono fun a h => ?_
  rw [norm_mul]
  refine (mul_le_mul h.1 h.2 (norm_nonneg _) (S.pow_pos a e).le).trans ?_
  rw [← Real.rpow_add (S.L_pos a), add_sub_cancel]

variable [SeminormedAddCommGroup E]

theorem tendsto (hx : S.Tiny x) : Tendsto x S.l (𝓝 0) :=
  squeeze_zero_norm' (hx (-1)) (S.tendsto_pow_zero neg_one_lt_zero)

theorem add (hx : S.Tiny x) (hx' : S.Tiny x') : S.Tiny (fun a => x a + x' a) :=
  fun d => (((hx (d - 1)).and (hx' (d - 1))).and S.eventually_two_le_L).mono fun _ h =>
    (norm_add_le ..).trans ((add_le_add h.1.1 h.1.2).trans (add_step h.2 d))

end Tiny

namespace Near
section
variable [PseudoMetricSpace E]

theorem mono (hf : S.Tiny f) (h : ∀ᶠ a in S.l, dist (x a) (x' a) ≤ f a) :
    S.Near x x' :=
  fun d => (h.and (hf (-d))).mono fun _ z => z.1.trans ((le_abs_self _).trans z.2)

theorem of_eq (h : x =ᶠ[S.l] x') : S.Near x x' := by
  intro d
  refine h.mono fun a ha => ?_
  rw [ha, dist_self]
  exact (S.pow_pos a (-d)).le

theorem refl (x : α → E) : S.Near x x := of_eq EventuallyEq.rfl

theorem bound (h : S.Near x x') (d : ℝ) : ∀ᶠ a in S.l, dist (x a) (x' a) ≤ S.L a ^ d :=
  by simpa only [neg_neg] using h (-d)

theorem tiny (h : S.Near x x') : S.Tiny (fun a => dist (x a) (x' a)) :=
  fun d => (h.bound d).mono fun _ ha => (Real.norm_of_nonneg dist_nonneg).trans_le ha

theorem symm (h : S.Near x x') : S.Near x' x :=
  fun d => (h d).mono fun _ ha => (dist_comm ..).trans_le ha

theorem trans {x'' : α → E} (h : S.Near x x') (h' : S.Near x' x'') : S.Near x x'' :=
  mono (h.tiny.add h'.tiny) (Eventually.of_forall fun _ => dist_triangle ..)

theorem le_safe (h : S.Near x x') (hf : S.Safe f) :
    ∀ᶠ a in S.l, dist (x a) (x' a) ≤ f a := by
  obtain ⟨d, hd⟩ := hf
  exact ((h.bound d).and hd).mono fun _ z => z.1.trans z.2

variable [PseudoMetricSpace F]

/-- Apply functions of moderate sensitivity. -/
theorem of_le_mul (hx : S.Near x x') (hf : S.Moderate f)
    (h : ∀ᶠ a in S.l, dist (y a) (y' a) ≤ f a * dist (x a) (x' a)) :
    S.Near y y' :=
  mono (hx.tiny.mul_left hf) h

theorem pair (hx : S.Near x x') (hy : S.Near y y') :
    S.Near (fun a => (x a, y a)) (fun a => (x' a, y' a)) :=
  fun d => ((hx d).and (hy d)).mono fun _ z => Prod.dist_eq.trans_le (max_le z.1 z.2)

end

theorem lift [Dist E] (hx : S.Near x x') (e : S.Ext T p) :
    T.Near (fun b => x (p b)) (fun b => x' (p b)) :=
  fun d => (e.tendsto.eventually (hx d)).mono fun b h => e.L b ▸ h

theorem add [SeminormedAddCommGroup E] {z z' : α → E} (hx : S.Near x x') (hz : S.Near z z') :
    S.Near (fun a => x a + z a) (fun a => x' a + z' a) :=
  mono (hx.tiny.add hz.tiny) (Eventually.of_forall fun _ => dist_add_add_le ..)

theorem norm [SeminormedAddCommGroup E] (hx : S.Near x x') :
    S.Near (fun a => ‖x a‖) (fun a => ‖x' a‖) :=
  mono hx.tiny (Eventually.of_forall fun _ =>
    (dist_norm_norm_le ..).trans_eq (dist_eq_norm ..).symm)

theorem pi {ι : Type} [Fintype ι] {G : ι → Type} [∀ i, PseudoMetricSpace (G i)]
    {u v : α → ∀ i, G i} (h : ∀ i, S.Near (fun a => u a i) (fun a => v a i)) :
    S.Near u v :=
  fun d => (eventually_all.mpr fun i => h i d).mono fun a ha =>
    (dist_pi_le_iff (S.pow_pos a (-d)).le).mpr ha

end Near

/-- Transfer size upper bound by a moderate error. -/
theorem Moderate.of_dist [SeminormedAddCommGroup E] (hx : S.Moderate x) (hf : S.Moderate f)
    (h : ∀ᶠ a in S.l, dist (x a) (x' a) ≤ f a) : S.Moderate x' :=
  (hx.norm.add hf).of_le (h.mono fun _ ha =>
    (norm_le_insert ..).trans (add_le_add le_rfl ((dist_eq_norm ..).symm.trans_le ha)))

theorem Moderate.near [SeminormedAddCommGroup E] (hx : S.Moderate x) (he : S.Near x x') :
    S.Moderate x' :=
  hx.of_dist he.tiny.moderate (Eventually.of_forall fun _ => le_rfl)

/-- Lower bounds have slack. -/
theorem Safe.near (hf : S.Safe f) (he : S.Near f g) : S.Safe g := by
  obtain ⟨d, hd⟩ := hf
  refine ⟨d - 1, ((hd.and (he.bound (d - 1))).and S.eventually_two_le_L).mono fun a h => ?_⟩
  have h1 : f a - g a ≤ S.L a ^ (d - 1) :=
    (le_abs_self _).trans ((Real.dist_eq ..).symm.trans_le h.1.2)
  exact le_of_add_le_add_right (((add_step h.2 d).trans h.1.1).trans
    (sub_le_iff_le_add'.mp h1))

/-! ### Lengths -/

variable {m m' : α → ℕ}

theorem short_iff :
    S.Short m ↔ ∀ r : ℝ, 0 < r → ∀ᶠ k in S.outer, ∀ᶠ a in S.fiber k,
      m a ≤ S.L a ^ (r * S.rate k) := by
  constructor
  · exact fun h r hr => (S.eventually_l.mp (h r hr)).mono fun k hk =>
      (hk.and (S.proj_ok k)).mono fun _ z => z.2 ▸ z.1
  · exact fun h r hr => S.eventually_l.mpr ((h r hr).mono fun k hk =>
      (hk.and (S.proj_ok k)).mono fun _ z => z.2.symm ▸ z.1)

namespace Short

theorem mono (h : S.Short m) (hle : m' ≤ᶠ[S.l] m) : S.Short m' :=
  fun r hr => (hle.and (h r hr)).mono fun _ z => (Nat.cast_le.mpr z.1).trans z.2

theorem lift (h : S.Short m) (e : S.Ext T p) : T.Short (fun b => m (p b)) := by
  intro r hr
  refine ((e.tendsto.eventually (h r hr)).and e.proj).mono fun b z => ?_
  rw [← z.2, ← e.rate, ← e.L]
  exact z.1

theorem proj (v : κ → ℕ) : S.Short (fun a => v (S.proj a)) :=
  short_iff.mpr (fun r hr => Eventually.of_forall fun k =>
    ((S.eventually_pow_fiber k (v k) (mul_pos hr (S.rate_pos k))).and
      (S.proj_ok k)).mono fun _ z => by rw [z.2]; exact z.1)

theorem const (n : ℕ) : S.Short (fun _ => n) := proj (fun _ => n)

theorem max (h : S.Short m) (h' : S.Short m') : S.Short (fun a => max (m a) (m' a)) := by
  intro r hr
  refine ((h r hr).and (h' r hr)).mono fun _ z => ?_
  rw [Nat.cast_max]
  exact max_le z.1 z.2

theorem mul (h : S.Short m) (h' : S.Short m') : S.Short (fun a => m a * m' a) := by
  intro r hr
  refine ((h _ (half_pos hr)).and (h' _ (half_pos hr))).mono fun a z => ?_
  rw [Nat.cast_mul]
  refine (mul_le_mul z.1 z.2 (Nat.cast_nonneg _) (S.pow_pos ..).le).trans ?_
  rw [← Real.rpow_add (S.L_pos a), ← add_mul, add_halves]

theorem add (h : S.Short m) (h' : S.Short m') : S.Short (fun a => m a + m' a) :=
  ((const 2).mul (h.max h')).mono (Eventually.of_forall fun _ =>
    (add_le_add (le_max_left ..) (le_max_right ..)).trans_eq (two_mul _).symm)

theorem moderate (h : S.Short m) : S.Moderate (fun a => (m a : ℝ)) :=
  ⟨1, (h 1 zero_lt_one).mono fun a ha =>
    (Real.norm_of_nonneg (Nat.cast_nonneg _)).trans_le (ha.trans
      (S.pow_mono a ((one_mul _).trans_le (S.rate_le_one _))))⟩

end Short

/-! ### Total-filter bounds to word-size bounds -/

-- Only estimate needed for moderate inputs: `2^(n²)` eventually dominates.
theorem eventually_pow_le_exp_sq (d : ℝ) :
    ∀ᶠ n : ℕ in atTop, (2 ^ n : ℝ) ^ d ≤ 2 ^ (n ^ 2 : ℕ) := by
  obtain ⟨m, hm⟩ := exists_nat_gt d
  refine (eventually_ge_atTop m).mono fun n hn => ?_
  rw [sq, pow_mul, ← Real.rpow_natCast (2 ^ n : ℝ)]
  exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two)
    (hm.le.trans (Nat.cast_le.mpr hn))

theorem Moderate.clip (h : S.Moderate (fun a => (m a : ℝ))) :
    ∀ᶠ a in S.l, m a ≤ 2 ^ ((S.n a) ^ 2) := by
  obtain ⟨d, hd⟩ := h
  refine (hd.and (S.tendsto_n.eventually (eventually_pow_le_exp_sq d))).mono fun a z => ?_
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_pow, Nat.cast_ofNat]
  exact (le_abs_self _).trans (z.1.trans z.2)

end Late

variable {κ α : Type}

theorem Ctx.pow_le_mag (C : Ctx α) (d : ℝ) :
    ∃ k, ∀ a, (2 ^ C.n a : ℝ) ^ d ≤ C.mag k a := by
  obtain ⟨m, hm⟩ := exists_nat_gt d
  refine ⟨m + 1, fun a => ?_⟩
  refine (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two) hm.le).trans ?_
  unfold Ctx.mag
  rw [Real.rpow_natCast, ← pow_mul, pow_succ' (C.n a + 2)]
  exact pow_le_pow_right₀ one_le_two (Nat.mul_le_mul (Nat.le_add_right ..)
    (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (Nat.le_add_left ..) m)))

theorem Ctx.eps_le_pow (C : Ctx α) (d : ℝ) :
    ∃ k, ∀ a, C.eps k a ≤ (2 ^ C.n a : ℝ) ^ d := by
  obtain ⟨k, hk⟩ := C.pow_le_mag (-d)
  refine ⟨k, fun a => ?_⟩
  have hp := pow_pos (zero_lt_two (α := ℝ)) (C.n a)
  refine (inv_anti₀ (Real.rpow_pos_of_pos hp _) (hk a)).trans ?_
  rw [Real.rpow_neg hp.le, inv_inv]

variable {S : Late κ α} {f : α → ℝ}

theorem Late.Moderate.fiber (h : S.Moderate f) :
    ∀ᶠ k in S.outer, NC.Moderate (S.ctx k) f := by
  obtain ⟨d, hd⟩ := h
  refine (S.eventually_l.mp hd).mono fun k hk => ?_
  obtain ⟨j, hj⟩ := (S.ctx k).pow_le_mag d
  exact ⟨j, hk.mono fun a ha => (le_abs_self _).trans (ha.trans (hj a))⟩

theorem Late.Safe.fiber (h : S.Safe f) :
    ∀ᶠ k in S.outer, Guarded (S.ctx k) f := by
  obtain ⟨d, hd⟩ := h
  refine (S.eventually_l.mp hd).mono fun k hk => ?_
  obtain ⟨j, hj⟩ := (S.ctx k).eps_le_pow d
  exact ⟨j, hk.mono fun a ha => (hj a).trans ha⟩

end OAI.MathematicalPhysics.NewtonianGravity.NC

/-!
## Core rules for cheap computation

* Power-precision `Approx` rules, `RunsR.approx`
* Free & cheap computations transport along extensions of `Late` contexts.
* `Cheap.of_approx` closure under arbitrarily accurate approximation.
* **Super-accurate approximant trick**: `Cheap.word` and `Cheap.shadow` reduce to
  a single approximant (free discrete word, or a vector queried by `RunsR`) of
  tiny error: accurate to **all** fixed powers simultaneously. This makes
  transferring results from precision-sensitive formulations easy.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.NC
open Filter
open scoped Topology

variable {κ α β A B E F : Type} {S : Late κ α} {T : Late κ β}
variable [Encode A] [Encode B]
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F] [Coord F]

variable {C : Ctx α} {D : Ctx β} {m : Mode} {p q r s : ℝ} {π : β → α}
variable {x y : α → E} {w : α → A}

attribute [nc_pred] Approx Free Cheap Late.Ext Late.Moderate Late.Safe Late.Short

/-! ### Power-precision computations -/

namespace Approx

theorem mono (hx : Approx m C p x) (h : q ≤ p) : Approx m C q x := by
  obtain ⟨z, hz, he⟩ := hx
  exact ⟨z, hz, he.mono fun _ ha => ha.trans (Real.rpow_le_rpow_of_exponent_le
    (one_le_pow₀ one_le_two) (neg_le_neg h))⟩

theorem rate_mono (hx : Approx (.rate r) C p x) (h : r ≤ s) : Approx (.rate s) C p x := by
  obtain ⟨z, hz, he⟩ := hx
  exact ⟨z, hz.rate_mono h, he⟩

theorem up (hx : Approx .nc C p x) : Approx m C p x := by
  obtain ⟨z, hz, he⟩ := hx
  exact ⟨z, hz.up, he⟩

theorem congr (hx : Approx m C p x) (h : x =ᶠ[C.l] y) : Approx m C p y := by
  obtain ⟨z, hz, he⟩ := hx
  exact ⟨z, hz, (he.and h).mono fun _ a => a.2 ▸ a.1⟩

theorem of_dist (hx : Approx m C (p + 1) x) (hb : Tendsto C.n C.l atTop)
    (h : ∀ᶠ a in C.l, dist (x a) (y a) ≤ (2 ^ C.n a : ℝ) ^ (-(p + 1))) :
    Approx m C p y := by
  obtain ⟨z, hz, he⟩ := hx
  have ht := ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp hb).eventually
    (eventually_ge_atTop (2 : ℝ))
  refine ⟨z, hz, ((he.and h).and ht).mono fun a e => ?_⟩
  refine (dist_triangle _ (x a) _).trans ((add_le_add
    ((dist_comm ..).trans_le e.1.2) e.1.1).trans ?_)
  rw [neg_add, ← sub_eq_add_neg]
  exact Late.add_step e.2 _

theorem lift (hx : Approx m C p x) (e : Ext C D π) : Approx m D p (fun b => x (π b)) := by
  obtain ⟨z, hz, he⟩ := hx
  exact ⟨_, hz.lift e, (e.tendsto.eventually he).mono fun b h => e.n b ▸ h⟩

theorem supply (hw : Runs m C w) (hx : Approx .nc (C.more w hw.small) p x) :
    Approx m C p x := by
  obtain ⟨z, hz, he⟩ := hx
  exact ⟨z, hw.supply hz, he⟩

theorem rate_supply (hw : Runs (.rate s) C w)
    (hx : Approx (.rate r) (C.more w hw.small) p x) (hs : 0 ≤ s) (hr : 0 ≤ r) :
    Approx (.rate (s + r)) C p x := by
  obtain ⟨z, hz, he⟩ := hx
  exact ⟨z, hw.rate_supply hz hs hr, he⟩

end Approx

theorem RunsR.approx (hx : RunsR m C x) (p : ℝ) : Approx m C p x := by
  obtain ⟨k, hk⟩ := C.eps_le_pow (-p)
  obtain ⟨z, hz, he⟩ := hx k
  exact ⟨z, hz, he.mono fun a ha => ha.trans (hk a)⟩

/-! ### Free computations -/

namespace Free

theorem congr {w' : α → A} (h : Free S w) (he : w =ᶠ[S.l] w') : Free S w' :=
  fun r hr => ((h r hr).and (S.eventually_l.mp he)).mono fun _ z => z.1.congr z.2

theorem small (h : Free S w) : ∀ᶠ k in S.outer, (S.ctx k).Small w :=
  (h 1 zero_lt_one).mono fun _ hk => hk.small

theorem of_nc (h : ∀ᶠ k in S.outer, Runs .nc (S.ctx k) w) : Free S w :=
  fun _ _ => h.mono fun _ hk => hk.up

@[nc high] theorem const (v : A) : Free S (fun _ => v) :=
  of_nc (Eventually.of_forall fun _ => Runs.const v)

theorem proj (v : κ → A) : Free S (fun a => v (S.proj a)) :=
  of_nc (Eventually.of_forall fun k =>
    (Runs.const (v k)).congr ((S.proj_ok k).mono fun _ he => congrArg v he.symm))

@[nc] theorem n : Free S S.n :=
  of_nc (Eventually.of_forall fun k => Runs.n (C := S.ctx k))

@[nc] theorem inp : Free S S.inp :=
  of_nc (Eventually.of_forall fun k => Runs.inp (C := S.ctx k))

@[nc] theorem pair {v : α → B} (hw : Free S w) (hv : Free S v) :
    Free S (fun a => (w a, v a)) :=
  fun r hr => ((hw r hr).and (hv r hr)).mono fun _ z => z.1.pair z.2

@[nc] theorem fst {z : α → A × B} (h : Free S z) : Free S (fun a => (z a).1) :=
  fun r hr => (h r hr).mono fun _ hk => hk.fst

@[nc] theorem snd {z : α → A × B} (h : Free S z) : Free S (fun a => (z a).2) :=
  fun r hr => (h r hr).mono fun _ hk => hk.snd

@[nc] theorem encode (h : Free S w) : Free S (fun a => code (w a)) :=
  fun r hr => (h r hr).mono fun _ hk => hk.encode

@[nc] theorem weave {f g : α → ℕ} (hf : Free S f) (hg : Free S g) :
    Free S (fun a => weave (f a) (g a)) :=
  fun r hr => ((hf r hr).and (hg r hr)).mono fun _ z => z.1.weave z.2

/-- Transport to a richer context. Split the rate budget between the original
algorithm and supplying its operand. -/
theorem lift (h : Free S w) (e : S.Ext T π) : Free T (fun b => w (π b)) := by
  intro r hr
  have hh := half_pos hr
  refine ((((h _ hh).filter_mono e.outer).and (e.inp _ hh)).and e.fiber).mono ?_
  rintro k ⟨⟨hk, hi⟩, ht⟩
  rw [e.rate] at hk
  have hs := (mul_pos hh (T.rate_pos k)).le
  have hn : (fun b => (S.ctx k).n (π b)) = (T.ctx k).n := funext e.n
  refine (hk.rate_feed (t := 1) ht ?_ ?_ hi hs hs).rate_mono ?_
  · rw [hn]; exact RateBound.self
  · rw [hn]; exact Runs.n
  · rw [mul_one, ← add_mul, add_halves]

/-- Supply a free operand as NC. -/
theorem supply {v : α → B} (hw : Free S w) (h : ∀ᶠ k in S.outer, ∀ h,
    Runs .nc ((S.ctx k).more w h) v) : Free S v :=
  fun r hr => ((hw r hr).and h).mono fun _ z => z.1.supply (z.2 z.1.small)

end Free

/-! ### Extensions -/

namespace Late.Ext

theorem refl (S : Late κ α) : S.Ext S (fun a => a) :=
  ⟨le_rfl, fun _ => rfl, rfl, Eventually.of_forall fun _ => tendsto_id, Free.inp⟩

variable {γ : Type} {U : Late κ γ}

theorem trans {q : γ → β} (e : S.Ext T π) (e' : T.Ext U q) :
    S.Ext U (fun c => π (q c)) where
  outer := e'.outer.trans e.outer
  n c := (e.n (q c)).trans (e'.n c)
  rate := e.rate.trans e'.rate
  fiber := ((e.fiber.filter_mono e'.outer).and e'.fiber).mono fun _ h => h.1.comp h.2
  inp := e.inp.lift e'

theorem pull (S : Late κ α) (π : β → α) : S.Ext (S.pull π) π :=
  ⟨le_rfl, fun _ => rfl, rfl, Eventually.of_forall fun _ => tendsto_comap,
    Free.inp (S := S.pull π)⟩

theorem of_pull {q : γ → β} (e : S.Ext U (fun c => π (q c))) :
    (S.pull π).Ext U q :=
  ⟨e.outer, e.n, e.rate, e.fiber.mono fun _ h => tendsto_comap_iff.mpr h, e.inp⟩

theorem on (S : Late κ α) (s : Set α) : S.Ext (S.on s) (fun a => a) :=
  ⟨le_rfl, fun _ => rfl, rfl, Eventually.of_forall fun _ =>
    tendsto_id.mono_left inf_le_left, Free.inp (S := S.on s)⟩

theorem of_on (e : S.Ext T π) {s : Set α} (h : ∀ᶠ b in T.l, π b ∈ s) :
    (S.on s).Ext T π :=
  ⟨e.outer, e.n, e.rate, (e.fiber.and (T.eventually_l.mp h)).mono fun _ z =>
    tendsto_inf.mpr ⟨z.1, tendsto_principal.mpr z.2⟩, e.inp⟩

theorem more (h : ∀ k, (S.ctx k).Small w) : S.Ext (S.more w h) (fun a => a) :=
  ⟨le_rfl, fun _ => rfl, rfl, Eventually.of_forall fun _ => tendsto_id,
    Free.of_nc (Eventually.of_forall fun k => (NC.Ext.more (h k)).inp)⟩

theorem of_more (e : S.Ext T π) {h : ∀ k, (S.ctx k).Small w}
    (hw : Free T (fun b => w (π b))) : (S.more w h).Ext T π :=
  ⟨e.outer, e.n, e.rate, e.fiber, e.inp.weave hw.encode⟩

theorem index (S : Late κ α) (m : α → ℕ) : S.Ext (S.index m) Prod.fst := by
  unfold Late.index
  exact (pull S Prod.fst).trans ((on _ _).trans (more _))

theorem of_index (e : S.Ext T π) {m : α → ℕ} {i : β → ℕ}
    (hi : Free T i) (hib : T.Moderate (fun b => (i b : ℝ)))
    (h : ∀ᶠ b in T.l, i b < m (π b)) : (S.index m).Ext T (fun b => (π b, i b)) := by
  unfold Late.index
  apply of_more
  · apply of_on
    · exact of_pull e
    · exact h
  refine hi.congr ?_
  refine hib.clip.mono fun b hb => (min_eq_left ?_).symm
  change i b ≤ 2 ^ ((S.n (π b)) ^ 2)
  rw [e.n]
  exact hb

end Late.Ext

theorem Free.extra {h : ∀ k, (S.ctx k).Small w} : Free (S.more w h) w :=
  of_nc (Eventually.of_forall fun k => Runs.extra (hx := h k))

theorem Free.idx {m : α → ℕ} (h : S.Moderate (fun a => (m a : ℝ))) :
    Free (S.index m) Prod.snd := by
  unfold Late.index
  apply congr extra
  apply S.eventually_index.mpr
  exact h.clip.mono fun _ ha _ hi => min_eq_left (hi.le.trans ha)

/-! ### Cheap computations -/

/-- Numerical value computable to *any polynomial bit precision*, in arbitrarily
small rate. Useful for approximants (see `Cheap.shadow`). -/
def FreeR (S : Late κ α) (x : α → E) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ᶠ k in S.outer, RunsR (.rate (r * S.rate k)) (S.ctx k) x

theorem Free.unword {z : α → RWord} (h : Free S z) :
    FreeR S (fun a => unword E (z a)) :=
  fun r hr => (h r hr).mono fun _ hk => RunsR.unword hk

theorem FreeR.cheap (h : FreeR S x) (hm : S.Moderate x) : Cheap S x :=
  ⟨hm, fun r hr p => (h r hr).mono fun _ hk => hk.approx p⟩

namespace Cheap

/-- Closure under power-accurate approximation. -/
theorem of_approx (h : ∀ p : ℝ, ∃ y, Cheap S y ∧
    ∀ᶠ a in S.l, dist (x a) (y a) ≤ S.L a ^ (-p)) :
    Cheap S x where
  moderate := by
    obtain ⟨y, hy, he⟩ := h 0
    exact hy.moderate.of_dist (.rpow (-0))
      (he.mono fun _ ha => (dist_comm ..).trans_le ha)
  approx r hr p := by
    obtain ⟨y, hy, he⟩ := h (p + 1)
    exact ((hy.approx r hr (p + 1)).and (S.eventually_l.mp he)).mono fun k z =>
      z.1.of_dist (S.big k) (z.2.mono fun _ ha => (dist_comm ..).trans_le ha)

theorem near (h : Cheap S x) (he : S.Near x y) : Cheap S y :=
  of_approx fun p => ⟨x, h, he.symm p⟩

theorem congr (h : Cheap S x) (he : x =ᶠ[S.l] y) : Cheap S y :=
  h.near (.of_eq he)

theorem of_nc (hm : S.Moderate x) (h : ∀ᶠ k in S.outer, RunsR .nc (S.ctx k) x) :
    Cheap S x :=
  ⟨hm, fun _ _ p => h.mono fun _ hk => (hk.approx p).up⟩

theorem const {v : E} (h : NCConst v) : Cheap S (fun _ => v) :=
  of_nc (.const v) (Eventually.of_forall fun _ => h.runsR_nc _)

theorem proj {v : κ → E} (h : ∀ᶠ k in S.outer, NCConst (v k)) :
    Cheap S (fun a => v (S.proj a)) :=
  of_nc (.proj v) (h.mono fun k hk =>
    (hk.runsR_nc _).congr ((S.proj_ok k).mono fun _ he => congrArg v he.symm))

theorem of_shadow (hm : S.Moderate x) (hy : FreeR S y) (he : S.Near x y) :
    Cheap S x :=
  (hy.cheap (hm.near he)).near he.symm

theorem of_word {z : α → RWord} (hm : S.Moderate x)
    (hz : Free S z) (he : S.Near x (fun a => unword E (z a))) :
    Cheap S x :=
  of_shadow hm hz.unword he

end Cheap

theorem Late.diagonal (S : Late κ α) {P : κ → ℕ → Prop}
    (h : ∀ n, ∀ᶠ k in S.outer, P k n) :
    ∃ g, Tendsto g S.outer atTop ∧ ∀ᶠ k in S.outer, P k (g k) := by
  classical
  obtain ⟨b, hb⟩ := S.diag
  exact ⟨_, tendsto_atTop.2 fun n =>
    ((hb.eventually (eventually_ge_atTop n)).and (h n)).mono fun _ z =>
      Nat.le_findGreatest z.1 z.2,
    (h 0).mono fun _ h0 => Nat.findGreatest_spec (Nat.zero_le _) h0⟩

namespace Cheap

/-- Super-accurate approximation. -/
theorem word (h : Cheap S x) :
    ∃ z, Free S z ∧ S.Near x (fun a => unword E (z a)) := by
  let r (i : ℕ) := 1 / ((i : ℝ) + 1)
  have hp (i) : 0 < r i :=
    one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one)
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨g, hg, hga⟩ := S.diagonal (fun i => h.approx (r i) (hp i) (i : ℝ))
  obtain ⟨w, hw⟩ := Filter.skolem.mp hga
  refine ⟨fun a => w (S.proj a) a, fun s hs => ?_, fun p => ?_⟩
  · exact (hw.and ((hr.comp hg).eventually (eventually_lt_nhds hs))).mono fun k h' =>
      (h'.1.1.rate_mono (mul_le_mul_of_nonneg_right h'.2.le (S.rate_pos k).le)).congr
        ((S.proj_ok k).mono fun a ha => congrArg (fun i => w i a) ha.symm)
  · have hg' : ∀ᶠ k in S.outer, p ≤ (g k : ℝ) :=
      (tendsto_natCast_atTop_atTop.comp hg).eventually (eventually_ge_atTop p)
    refine S.eventually_l.mpr ((hw.and hg').mono fun k z =>
      (z.1.2.and (S.proj_ok k)).mono fun a h' => ?_)
    dsimp only
    rw [h'.2]
    exact h'.1.trans (S.pow_mono a (neg_le_neg z.2))

theorem shadow (h : Cheap S x) : ∃ y, FreeR S y ∧ S.Near x y := by
  obtain ⟨_, hz, he⟩ := h.word
  exact ⟨_, hz.unword, he⟩

theorem lift (h : Cheap S x) (e : S.Ext T π) : Cheap T (fun b => x (π b)) := by
  obtain ⟨_, hz, he⟩ := h.word
  exact of_word (h.moderate.lift e) (hz.lift e) (he.lift e)

/-- Supply a free discrete operand as NC. -/
theorem supply (hw : Free S w) (hm : S.Moderate x) (h : ∀ᶠ k in S.outer, ∀ h,
    RunsR .nc ((S.ctx k).more w h) x) : Cheap S x :=
  ⟨hm, fun r hr p => ((hw r hr).and h).mono fun _ z =>
    (Approx.supply z.1 ((z.2 z.1.small).approx p))⟩

/-- Supply discrete and numerical operands in NC; need stability for the latter.
For every near input vector, need a near output which can be computed from it
and the discrete operand. This last computation is in the fiber contexts
(with arbitrary extra operand); no rate or precision loss to calculate. -/
theorem transfer {y : α → F} (hw : Free S w) (hx : Cheap S x) (hm : S.Moderate y)
    (h : ∀ x', S.Near x x' → ∃ y', S.Near y y' ∧ ∀ᶠ k in S.outer,
      ∀ (z : α → A × RWord) (h), let C := (S.ctx k).more z h
      Runs .nc C w → RunsR .nc C x' → RunsR .nc C y') :
    Cheap S y := by
  obtain ⟨v, hv, he⟩ := hx.word
  obtain ⟨y', hy, h'⟩ := h _ he
  exact (supply (hw.pair hv) (hm.near hy) (h'.mono fun _ hk hs =>
    hk _ hs (Runs.extra (hx := hs)).fst (RunsR.unword (Runs.extra (hx := hs)).snd))).near hy.symm

end Cheap

/-! ### Common domain changes -/

theorem Free.on (h : Free S w) (s : Set α) : Free (S.on s) w := h.lift (.on S s)
theorem Cheap.on (h : Cheap S x) (s : Set α) : Cheap (S.on s) x := h.lift (.on S s)

theorem Late.mem_on {s : Set α} : ∀ᶠ a in (S.on s).l, a ∈ s := by
  rw [S.l_on, eventually_inf_principal]
  exact Eventually.of_forall fun _ h => h

theorem Free.index (h : Free S w) (m : α → ℕ) :
    Free (S.index m) (fun z => w z.1) := h.lift (.index S m)

theorem Cheap.index (h : Cheap S x) (m : α → ℕ) :
    Cheap (S.index m) (fun z => x z.1) := h.lift (.index S m)

theorem Late.mem_index {m : α → ℕ} : ∀ᶠ z in (S.index m).l, z.2 < m z.1 :=
  S.eventually_index.mpr (Eventually.of_forall fun _ _ h => h)

section
variable {m i : α → ℕ}

theorem Late.ext_select (hi : Free S i) (hm : S.Moderate (fun a => (m a : ℝ)))
    (hib : ∀ᶠ a in S.l, i a < m a) : (S.index m).Ext S (fun a => (a, i a)) :=
  (Late.Ext.refl S).of_index hi (hm.of_le (hib.mono fun _ h =>
    (Real.norm_of_nonneg (Nat.cast_nonneg _)).trans_le (Nat.cast_le.mpr h.le))) hib

theorem Free.select {v : α × ℕ → A} (h : Free (S.index m) v)
    (hi : Free S i) (hm : S.Moderate (fun a => (m a : ℝ))) (hib : ∀ᶠ a in S.l, i a < m a) :
    Free S (fun a => v (a, i a)) :=
  h.lift (Late.ext_select hi hm hib)

theorem Cheap.select {v : α × ℕ → E} (h : Cheap (S.index m) v)
    (hi : Free S i) (hm : S.Moderate (fun a => (m a : ℝ))) (hib : ∀ᶠ a in S.l, i a < m a) :
    Cheap S (fun a => v (a, i a)) :=
  h.lift (Late.ext_select hi hm hib)

end

/-! ### Branching -/

variable {P : α → Prop}

@[nc] theorem Free.ite [DecidablePred P] {v : α → A}
    (hp : Free S P) (hw : Free S w) (hv : Free S v) :
    Free S (fun a => if P a then w a else v a) :=
  fun r hr => (((hp r hr).and (hw r hr)).and (hv r hr)).mono fun _ z =>
    z.1.1.ite z.1.2 z.2

theorem Free.split (hp : Free S P) (ht : Free (S.on {a | P a}) w)
    (hf : Free (S.on {a | ¬P a}) w) : Free S w := by
  classical
  exact fun r hr => (((hp r hr).and (ht r hr)).and (hf r hr)).mono fun _ z =>
    (z.1.1.ite_on z.1.2 z.2).congr (Eventually.of_forall fun _ => ite_self ..)

omit [NormedSpace ℝ E] [Coord E] in
theorem Late.Moderate.split (ht : (S.on {a | P a}).Moderate x)
    (hf : (S.on {a | ¬P a}).Moderate x) : S.Moderate x := by
  obtain ⟨d, hd⟩ := ht
  obtain ⟨e, he⟩ := hf
  rw [S.l_on, eventually_inf_principal] at hd he
  refine ⟨max d e, (hd.and he).mono fun a z => ?_⟩
  by_cases h : P a
  · exact (z.1 h).trans (S.pow_mono a (le_max_left ..))
  · exact (z.2 h).trans (S.pow_mono a (le_max_right ..))

theorem Approx.split (hp : Runs m C P) (ht : Approx m (C.on {a | P a}) p x)
    (hf : Approx m (C.on {a | ¬P a}) p x) : Approx m C p x := by
  classical
  obtain ⟨_, hw, he⟩ := ht
  obtain ⟨_, hv, he'⟩ := hf
  rw [Ctx.eventually_on] at he he'
  refine ⟨_, hp.ite_on hw hv, (he.and he').mono fun a z => ?_⟩
  split
  · exact z.1 ‹_›
  · exact z.2 ‹_›

theorem Cheap.split (hp : Free S P) (ht : Cheap (S.on {a | P a}) x)
    (hf : Cheap (S.on {a | ¬P a}) x) : Cheap S x where
  moderate := ht.moderate.split hf.moderate
  approx r hr p :=
    (((hp r hr).and (ht.approx r hr p)).and (hf.approx r hr p)).mono fun _ z =>
      Approx.split z.1.1 z.1.2 z.2

theorem Cheap.ite_on [DecidablePred P] (hp : Free S P)
    (hx : Cheap (S.on {a | P a}) x) (hy : Cheap (S.on {a | ¬P a}) y) :
    Cheap S (fun a => if P a then x a else y a) :=
  Cheap.split hp (hx.congr (Late.mem_on.mono fun _ h => (ite_eq_left h).symm))
    (hy.congr (Late.mem_on.mono fun _ h => (ite_eq_right h).symm))

@[nc] theorem Cheap.ite [DecidablePred P] (hp : Free S P)
    (hx : Cheap S x) (hy : Cheap S y) :
    Cheap S (fun a => if P a then x a else y a) :=
  Cheap.ite_on hp (hx.on _) (hy.on _)

end OAI.MathematicalPhysics.NewtonianGravity.NC
