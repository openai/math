module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.GraphOp.LeadingEquationAndCoefficientTests
public import OAI.Analysis.MaximumPrinciple.Scalar

/-! # Comparison for graph equations

As in Paper I §43, we use local maximum principles on squared lengths.
Here for comparison of two pairs including comparison of magnified secants:
see `Prep.comparison`. `Prep.base` is enough for ordinary comparison.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.MaximumPrinciple OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace VorticityPreparation.VortexLayer.GraphOp

open Set Filter Spec
open scoped Topology ContDiff FastNormed FastVector Principal.Fast

open Principal Graph

/-! ## Localized maximum principle -/

open Parabolic (level heatTest)

/-- Vectors to which the drift/diffusion tests apply. -/
def Tiny (p : GraphOp) (M : ℝ) (v : R3) :=
  ‖vertScale p.B⁻¹ v‖ ≤ M⁻¹

abbrev AtTest (p : GraphOp) (K M E : ℝ) (f : R3 → GS) :=
  Parabolic.AtTest (vertScale p.B⁻¹) K M E f

lemma mem_near (p : GraphOp) (E : ℝ) (x : R3) : x ∈ p.near E x :=
  Parabolic.mem_near _ E x

lemma Prep.localized {p : GraphOp} {G K M E r δ t : ℝ}
    {f : ℝ → R3 → GS} {c : R3} (h : p.Prep G K M E)
    (hu : Parabolic.Localized (vertScale p.B⁻¹) K M E p.t₀ p.t₁ (p.win r) f δ)
    (ht : t ∈ p.I) (hc : c ∈ p.win (r - 1 / 8)) :
    ‖f t c‖ ≤ Parabolic.level K E δ :=
  Parabolic.Patch.localized
    ⟨⟨h.E_min, h.E_le, h.gap⟩, isCompact_box h.B_pos.ne', fun _ hx =>
      box_mono (by linarith) (box_trans hc hx)⟩
    (by pay [h.cheapE]) hu ht ((h.duration _ ht _ h.left).trans h.G_le)

/-! ## Difference and secant equations -/

section
variable (p : GraphOp)

def secant (u : Slice) (x : R3) :=
  p.s • (u true x - u false x)

/-- Forcing of the difference equation (last argument: difference of residuals). -/
def force (t : ℝ) (x : R3) (u v : Slice) (b : Bool) (e : GS) :=
  p.gapRow t x u v b (sample 1 (p.sig t) (v b) x) + e

/-- Forcing of the magnified secant equation. -/
def kick (t : ℝ) (x : R3) (u v : Slice) (e : Bool → GS) :=
  (p.s • (p.row t x u true - p.row t x u false)) (sample 0 (p.sig t) ((u - v) false) x) +
  p.s • (p.force t x u v true (e true) - p.force t x u v false (e false))

variable {t : ℝ} {x : R3} {u v : Slice}

lemma jet_sub (b : Bool)
    (hu : ContDiffAt ℝ 2 (u b) x) (hv : ContDiffAt ℝ 2 (v b) x) :
    sample 0 (p.sig t) ((u - v) b) x =
      sample 1 (p.sig t) (u b) x - sample 1 (p.sig t) (v b) x := by
  have eq := sample_secant hu hv 1 1 (p.sig t)
  simp only [one_smul] at eq
  exact eq

lemma rhs_eq (t : ℝ) (x : R3) (u : Slice) (b : Bool) :
    p.rhs t b (u b) x =
      p.row t x u b (sample 1 (p.sig t) (u b) x) - p.damp t (u b x) := by
  rw [rhs, act_eq]
  rfl

variable {U V : States}

def drive (t : ℝ) (x : R3) (u v : Slice) (b : Bool) (e : GS) :=
  p.row t x u b (sample 0 (p.sig t) ((u - v) b) x) - p.damp t ((u - v) b x) + p.force t x u v b e

lemma derivative (b : Bool)
    (hu : ContDiffAt ℝ 2 (U t b) x) (hv : ContDiffAt ℝ 2 (V t b) x)
    {a c : GS}
    (du : HasDerivWithinAt (U · b x) (p.rhs t b (U t b) x + a) (Ici t) t)
    (dv : HasDerivWithinAt (V · b x) (p.rhs t b (V t b) x + c) (Ici t) t) :
    HasDerivWithinAt (fun s => (U s - V s) b x)
      (p.drive t x (U t) (V t) b (a - c)) (Ici t) t := by
  have eq :
      p.drive t x (U t) (V t) b (a - c) =
        (p.rhs t b (U t b) x + a) - (p.rhs t b (V t b) x + c) := by
    rw [rhs_eq p _ _ (U t), rhs_eq p _ _ (V t),
      drive, jet_sub p b hu hv, force, gapRow, sub_apply,
      Pi.sub_apply, Pi.sub_apply, map_sub, map_sub]
    abel
  rw [eq]
  exact du.sub dv

lemma delta_drive (hs : ∀ b, ContDiffAt ℝ 2 ((u - v) b) x) (e : Bool → GS) :
    p.s • (p.drive t x u v true (e true) - p.drive t x u v false (e false)) =
      p.row t x u true (sample 0 (p.sig t) (p.secant (u - v)) x) -
        p.damp t (p.secant (u - v) x) + p.kick t x u v e := by
  unfold drive kick
  rw [add_sub_add_comm, sub_sub_sub_comm, ← map_sub, smul_add, smul_sub,
    Both.clm_sub, ← map_smul, ← sample_secant (hs true) (hs false),
    add_sub_right_comm, add_assoc]
  rfl

lemma derivative_secant
    (hu : ∀ b, ContDiffAt ℝ 2 (U t b) x)
    (hv : ∀ b, ContDiffAt ℝ 2 (V t b) x)
    {a c : Bool → GS}
    (du : ∀ b, HasDerivWithinAt (U · b x) (p.rhs t b (U t b) x + a b) (Ici t) t)
    (dv : ∀ b, HasDerivWithinAt (V · b x) (p.rhs t b (V t b) x + c b) (Ici t) t) :
    HasDerivWithinAt (fun s => p.secant (U s - V s) x)
      (p.row t x (U t) true (sample 0 (p.sig t) (p.secant (U t - V t)) x) -
        p.damp t (p.secant (U t - V t) x) + p.kick t x (U t) (V t) (a - c)) (Ici t) t := by
  rw [← delta_drive p (fun b => (hu b).sub (hv b))]
  have d b := derivative p b (hu b) (hv b) (du b) (dv b)
  exact ((d true).sub (d false)).const_smul p.s

end

variable {p : GraphOp} {G K M E r δ η t : ℝ} {x : R3}

/-! ## Energy test against principal part -/

section
open scoped RealInnerProductSpace

structure Directions (p : GraphOp) (M t : ℝ) (c : Principal) : Prop where
  drift : p.Tiny M (vertScale (p.sig t) c.drift)
  dir (i : Fin 3) : p.Tiny M (vertScale (p.sig t) (c.dir i))
  cross (i : Fin 3) : ‖c.cross i‖ ≤ (M ^ 10)⁻¹

namespace Prep
variable (h : p.Prep G K M E)
include h

lemma tiny_vertical (ht : t ∈ p.I) {v : R3} {z : ℝ}
    (hz : |z| ≤ M) (hv : ‖v - z • ez‖ ≤ (M ^ 10)⁻¹) :
    p.Tiny M (vertScale (p.sig t) v) := by
  unfold Tiny
  rw [vertScale_comp_apply]
  let d := p.B⁻¹ * p.sig t
  have hd : |d| ≤ (M ^ 100)⁻¹ := by
    unfold d
    pay [h.B_pos, h.M_pos, h.sig_mem ht, h.vl_B ht]
  change ‖vertScale d v‖ ≤ _
  rw [← sub_add_cancel v (z • ez), map_add, map_smul, vertScale_ez]
  exact (norm_add_le _ _).trans
    (by pay [h.cheap, hz, hv, hd, norm_ez, norm_vertScale_apply_le d (v - z • ez)])

lemma directions (ht : t ∈ p.I)
    {c : Principal} (hc : p.Close M t x c) : p.Directions M t c := by
  have he := (norm_snd_le (c - p.lead t x)).trans hc
  have hi i := (norm_le_pi_norm _ i).trans ((norm_snd_le _).trans he)
  constructor
  · apply h.tiny_vertical ht (show |(0 : ℝ)| ≤ M by simp [h.M_pos.le])
    rw [zero_smul]
    exact (norm_fst_le _).trans he
  · intro i
    exact h.tiny_vertical ht (h.Q_bound ht (x 2) i) ((norm_fst_le _).trans (hi i))
  · intro i
    have : ‖c.cross i - 0‖ ≤ (M ^ 10)⁻¹ := (norm_snd_le _).trans (hi i)
    rwa [sub_zero] at this

omit h in
private lemma cross_le (u v : GS) (L : GS →L[ℝ] GS) :
    ⟪u, L v⟫ ≤ ‖v‖ ^ 2 + (‖u‖ * ‖L‖) ^ 2 := by
  calc
    _ ≤ ‖u‖ * ‖L v‖ := real_inner_le_norm ..
    _ ≤ 2 * (‖u‖ * ‖L‖) * ‖v‖ := by pay [L.le_opNorm v]
    _ ≤ _ := (two_mul_le_add_sq ..).trans_eq (add_comm ..)

variable {f : R3 → GS} {T : ℝ}

lemma cross_energy (test : p.AtTest K M E f x T)
    {v : R3} (hv : p.Tiny M v)
    {L : GS →L[ℝ] GS} (hL : ‖L‖ ≤ (M ^ 10)⁻¹) :
    ⟪f x, fderiv ℝ (fderiv ℝ f) x v v + L (fderiv ℝ f x v)⟫ ≤ T ^ 2 / K ^ 9 := by
  rw [inner_add_right]
  calc
    _ ≤ Parabolic.heatTest f x v + (‖f x‖ * ‖L‖) ^ 2 := by
      rw [Parabolic.heatTest, add_assoc]
      exact add_le_add le_rfl (cross_le ..)
    _ ≤ _ := by pay [test.heat v hv, test.near x (p.mem_near ..), h.cheap, hL]

lemma energy (ht : t ∈ p.I)
    (test : p.AtTest K M E f x T)
    {c : Principal} (hc : p.Close M t x c)
    {e : GS} (he : ‖e‖ ≤ T / K ^ 7) :
    ⟪f x, c.reader (sample 0 (p.sig t) f x) - p.damp t (f x) + e⟫ ≤
      T ^ 2 / K ^ 4 := by
  have hd := h.directions ht hc
  rw [reader_sample, zero_smul, zero_add, inner_add_right, inner_sub_right,
    inner_add_right, inner_sum]
  calc
    _ ≤ (T ^ 2 / K ^ 10 + ∑ _i : Fin 3, T ^ 2 / K ^ 9) + ‖f x‖ * ‖e‖ :=
      add_le_add
        (sub_le_self _ (h.damp_nonneg ht _) |>.trans
          (add_le_add (test.drift _ hd.drift)
            (Finset.sum_le_sum fun i _ => h.cross_energy test (hd.dir i) (hd.cross i))))
        (real_inner_le_norm ..)
    _ ≤ _ := by
      norm_num
      pay [test.near x (p.mem_near ..), h.K10, he]

end Prep
end

/-! ## Comparison: values only -/

variable {u v : States}

public lemma win_mono {a b : ℝ} (hab : a ≤ b) : p.win a ⊆ p.win b := box_mono hab

public lemma Actual.mono {A B ε : ℝ} (hu : p.Actual u r A δ) (h : A ≤ B) (he : δ ≤ ε) :
    p.Actual u r B ε where
  smooth := hu.smooth
  bound t ht b x hx := (hu.bound t ht b x hx).trans h
  deriv t ht b x hx := by
    obtain ⟨e, hb, hd⟩ := hu.deriv t ht b x hx
    exact ⟨e, hb.trans he, hd⟩

lemma Actual.regular (hu : p.Actual u r (M ^ 2) δ)
    (ht : t ∈ p.I) (b : Bool) {N : Set R3} (hN : N ⊆ p.win r) :
    p.Regular M N (fun _ => u t b) where
  cont _ _ hy := ((hu.smooth b).smooth ⟨ht, hN hy⟩).continuousAt.continuousWithinAt
  bounds y hy := Both.const (hu.bound t ht b y (hN hy))

/-- Compare solutions on each face by a localized maximum principle.
We only need derivative bounds on the second solution. -/
public lemma Prep.base (h : p.Prep G K M E)
    (hu : p.Actual u r (M ^ 2) δ) (hv : p.Actual v r (M ^ 2) δ)
    (jet : ∀ t ∈ p.I, ∀ x ∈ p.win r, ∀ b, ‖sample 1 (p.sig t) (v t b) x‖ ≤ M ^ 3)
    (init : ∀ x ∈ p.win r, ∀ b, ‖u p.t₀ b x - v p.t₀ b x‖ ≤ δ)
    (ht : t ∈ p.I) (hx : x ∈ p.win (r - 1 / 8)) (b : Bool) :
    ‖u t b x - v t b x‖ ≤ Parabolic.level K E δ := by
  refine h.localized (f := fun t x => u t b x - v t b x) ?_ ht hx
  refine ⟨(hu.smooth b).sub (hv.smooth b), ?_, fun x hx => init x hx b, ?_⟩
  · intro t ht x hx
    pay [hu.bound t ht b x hx, hv.bound t ht b x hx, h.cheap]
  intro t hi x hN T test low
  have ht : t ∈ p.I := Ico_subset_Icc_self hi
  have hx := hN (p.mem_near ..)
  obtain ⟨a, ha, du⟩ := hu.deriv t hi b x hx
  obtain ⟨c, hc, dv⟩ := hv.deriv t hi b x hx
  -- Use retraction on a constant pair for this face. No secant needed.
  have fees := h.fees ht (hu.regular ht b hN) (hv.regular ht b hN)
    test.pos (fun y hy => Both.const (test.near y hy))
  have gap : ‖p.gapRow t x (u t) (v t) b‖ ≤ T / M ^ 6 := fees.gap.1 b
  have force : ‖p.force t x (u t) (v t) b (a - c)‖ ≤ T / K ^ 7 := by
    unfold force
    pay [ContinuousLinearMap.le_of_opNorm_le_of_le _ gap (jet t ht x hx b),
      ha, hc, test.pos, low, h.cheap]
  exact ⟨_, p.derivative b ((hu.smooth b).smooth ⟨ht, hx⟩)
      ((hv.smooth b).smooth ⟨ht, hx⟩) du dv,
    h.energy ht test (fees.close b) force⟩

/-! ## Paired comparison -/

namespace Pair
variable (hu : p.Pair u r M δ η)
include hu

lemma cx (ht : t ∈ p.I) (hx : x ∈ p.win r) (b : Bool) :
    ContDiffAt ℝ 2 (u t b) x :=
  (hu.smooth b).smooth ⟨ht, hx⟩

end Pair

namespace Prep
variable (h : p.Prep G K M E)
include h

lemma actual (hu : p.Pair u r M δ η) : p.Actual u r (M ^ 2) δ where
  smooth := hu.smooth
  bound _ ht b _ hx := (((hu.jet _ ht).state hx).1 b).trans (by pay [h.cheap])
  deriv t ht b x hx := by
    obtain ⟨e, he, hd⟩ := hu.deriv t ht x hx
    exact ⟨e b, he.1 b, hd b⟩

lemma pair_jet (hu : p.Pair u r M δ η) (ht : t ∈ p.I) (hx : x ∈ p.win r) :
    Both p.s (fun b => sample 1 (p.sig t) (u t b) x) (M ^ 3) (M ^ 3) :=
  have le : M * 2 ≤ M ^ 3 := by pay [h.cheap]
  ((hu.jet t ht).samples (hu.sig_pos t ht) (by pay [h.cheap]) hx).mono le le

variable (hu : p.Pair u r M δ η) (hv : p.Pair v r M δ η)
  (init : ∀ x ∈ p.win r, Both p.s (fun b => u p.t₀ b x - v p.t₀ b x) δ η)
include hu hv init

lemma pair_base (ht : t ∈ p.I) (hx : x ∈ p.win (r - 1 / 8)) (b : Bool) :
    ‖u t b x - v t b x‖ ≤ Parabolic.level K E δ :=
  h.base (h.actual hu) (h.actual hv) (fun _ ht _ hx => (h.pair_jet hv ht hx).1)
    (fun x hx => (init x hx).1) ht hx b

lemma pair_interp (ht : t ∈ p.I) (hx : x ∈ p.win (r - 1 / 4)) (b : Bool) :
    ‖sample 0 (p.sig t) ((u t - v t) b) x‖ ≤ M ^ 2 * Real.sqrt (Parabolic.level K E δ) := by
  -- Interpolate the face error to gain smallness of the sample.
  have high := ((hu.jet t ht).1 b).sub ((hv.jet t ht).1 b)
  have pos := hu.sig_pos t ht
  have scale : p.sig t ≤ p.B := (h.sig_mem ht).2.trans
    (by pay [h.cheap, h.vl_B ht, h.vl_pos ht])
  have two := ((high.subset (win_mono (by linarith))).interp (k := 2) pos scale
    (fun _ hy => h.pair_base hu hv init ht hy b)) x (win_mono (by linarith) hx)
  refine (Principal.sample_norm 0 (two.smooth pos.ne') two).trans ?_
  unfold dInterpCost
  pay [h.cheap, interpCost_one_le, interpCost_pos 1,
    show 0 ≤ Parabolic.level K E δ by unfold Parabolic.level; positivity]

variable {ε : ℝ} (he : η ≤ ε) (hb : Parabolic.level K E δ ≤ ε)
  (hs : Real.sqrt (Parabolic.level K E δ) ≤ ε)
include he hs

lemma kick_bound (ht : t ∈ p.I) (hx : x ∈ p.win (r - 1 / 4))
    {T : ℝ} (pos : 0 < T) (low : ε ≤ T / K ^ 10)
    (fees : p.Fees M T t x (u t) (v t))
    {a c : Bool → GS} (ha : Both p.s a δ η) (hc : Both p.s c δ η) :
    ‖p.kick t x (u t) (v t) (a - c)‖ ≤ T / K ^ 7 := by
  have hy : x ∈ p.win r := win_mono (by linarith) hx
  have gap := (fees.gap.clm_apply (h.pair_jet hv ht hy)).add (ha.sub hc)
  have ip := ContinuousLinearMap.le_of_opNorm_le_of_le _ fees.delta
    (h.pair_interp hu hv init ht hx false)
  exact (norm_add_le ..).trans ((add_le_add ip gap.2).trans
    (by pay [hs, he, low, pos, h.cheap, show 0 ≤ η from (norm_nonneg _).trans ha.2]))

include hb

lemma pair_second (ht : t ∈ p.I) (hx : x ∈ p.win (r - 0.5)) :
    ‖p.secant (u t - v t) x‖ ≤ Parabolic.level K E ε := by
  have dom : p.win (r - 1 / 4) ⊆ p.win r := win_mono (by linarith)
  refine h.localized (r := r - 1 / 4) (f := fun t => p.secant (u t - v t))
    ?_ ht (win_mono (by linarith) hx)
  constructor
  · have hc b := (hu.smooth b).sub (hv.smooth b)
    exact ((cxOn_const p.s).smul ((hc true).sub (hc false))).mono
      fun _ hz => ⟨hz.1, dom hz.2⟩
  · intro t ht x hx
    have hu := (hu.jet _ ht).state (dom hx)
    have hv := (hv.jet _ ht).state (dom hx)
    exact (hu.sub hv).2.trans (by pay [h.cheap])
  · exact fun x hx => (init x (dom hx)).2.trans he
  intro t hi x hN T test low
  have ht : t ∈ p.I := Ico_subset_Icc_self hi
  have hx := hN (p.mem_near ..)
  obtain ⟨a, ha, du⟩ := hu.deriv t hi x (dom hx)
  obtain ⟨c, hc, dv⟩ := hv.deriv t hi x (dom hx)
  have cost : Parabolic.level K E δ ≤ T := hb.trans (low.trans (by pay [h.K10, test.pos]))
  have fees := h.fees ht (h.regular (hu.jet _ ht) (hu.sig_pos _ ht) (hN.trans dom))
    (h.regular (hv.jet _ ht) (hv.sig_pos _ ht) (hN.trans dom)) test.pos fun y hy =>
      ⟨fun b => (h.pair_base hu hv init ht
        (win_mono (by linarith) (hN hy)) b).trans cost, test.near y hy⟩
  have kick := h.kick_bound hu hv init he hs ht hx test.pos low fees ha hc
  exact ⟨_, p.derivative_secant (hu.cx ht (dom hx)) (hv.cx ht (dom hx)) du dv,
    h.energy ht test (fees.close true) kick⟩

end Prep

/-- Compare solution pairs on a local box, including their magnified secants.
Face errors feed into the secant errors with a square-root loss.
Initial accuracy and allowed equation defects: at most δ for each face,
η for the magnified secant. -/
public theorem Prep.comparison {r : ℝ} (h : p.Prep G K M E) :
    ∀ {u v : States} {δ η : ℝ}, 0 ≤ δ → δ ≤ η →
      p.Pair u r M δ η → p.Pair v r M δ η →
      (∀ x ∈ p.win r, Both p.s (fun b => u p.t₀ b x - v p.t₀ b x) δ η) →
      ∀ t ∈ p.I, ∀ x ∈ p.win (r - 0.5),
        Both p.s (fun b => u t b x - v t b x)
          (M * δ + Real.exp (-E)) (M * (η + Real.sqrt δ) + Real.exp (-E)) := by
  intro u v δ η hd hle hu hv init t ht x hx
  let ε := max η (max (Parabolic.level K E δ) (Real.sqrt (Parabolic.level K E δ)))
  constructor
  · exact fun b => (h.pair_base hu hv init ht (win_mono (by linarith) hx) b).trans
      (by unfold Parabolic.level; pay [hd, h.cheapE])
  · refine (h.pair_second hu hv init (ε := ε) (le_max_left ..)
      ((le_max_left ..).trans (le_max_right ..))
      ((le_max_right ..).trans (le_max_right ..)) ht hx).trans ?_
    unfold ε Parabolic.level
    pay [hd, hle, h.cheapE]

end VorticityPreparation.VortexLayer.GraphOp

end

end OAI.MathematicalPhysics.NavierStokes
