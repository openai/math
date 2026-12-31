module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.MaterialKernel.Dwell.AngularFilterAndThreeRegimes
public import OAI.Analysis.AsymptoticField.MatrixJet
public import OAI.Analysis.AsymptoticField.DirectionalJets
public import OAI.Analysis.AsymptoticField.Length
import OAI.Analysis.AsymptoticField.MatrixNorm
import OAI.Analysis.AsymptoticField.JetScale
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic

/-!
# Kernel at the focal scale

We compute the kernel producing each atom in zoom coordinates,
including an identity trading a base derivative for a zoom
derivative. Then estimate it and all its angular derivatives.
This file handles the background and the far interpolation nodes;
Focus handles leading asymptotics during the dwell.
-/

open OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.MaterialKernel.Dwell
open Analysis.AsymptoticField Set Filter
open scoped Matrix Matrix.Norms.Elementwise FastNormed FastCol Fast

variable [Scale]

def Flavor.post (F : Flavor) (Y : AsymptoticVector3) : 𝓡 :=
  match F with
  | .coord i => Y i
  | _ => 1

/-- Work at fixed time and base point. -/
structure Shot where
  S : Setup
  P : Case
  m : Motion
  x : AsymptoticVector3
  t : 𝓡

namespace Shot

variable (w : Shot)

def Y := w.S.angle w.P
def A := w.m.A w.t w.x
def R (z : AsymptoticVector3) := w.A *ᵥ w.Y z
def H := w.m.cum w.t w.x
def D (i) := pulled w.m w.t w.x (asymptoticUnitVec i)

/-- Zoomed principal kernel. -/
def K (z : AsymptoticVector3) := w.S.ε ^ 5 • K₀ w.A (w.Y z)

/-- Kernel before taking multi-partials. -/
def Z (F : Flavor) (z : AsymptoticVector3) : AsymptoticMatrix3 :=
  match F with
  | .heat i k => w.H i k • w.K z
  | .base i => dirDerivWithin univ (w.D i *ᵥ w.Y z) w.K z -
      w.S.ε ^ 2 • (w.D i * w.K z + w.K z * (w.D i)ᵀ)
  | _ => w.K z

def integrand {j} (F : Flavor) (l : Multi j) (z) :=
  F.post (w.Y z) • md l (w.Z F) z

/-- Undo zoom on a base derivative. -/
private theorem transform {a : Aperture}
    (hc : Controls a w.m) (hx : w.x ∈ a.domain) (ht : w.t ∈ w.m.I)
    (i) {z} (hY : w.Y z ∈ a.angles) :
    w.Z (.base i) z = (w.S.ε ^ 5 * w.S.ε ^ 2) •
      dirDerivWithin univ (asymptoticUnitVec i, 0)
        (fun p => K₀ (w.m.A w.t p.1) p.2) (w.x, w.Y z) := by
  have h := hc.det_ne ht hx
  have hd : dirDerivWithin univ (asymptoticUnitVec i) (w.m.A w.t) w.x = w.m.A w.t w.x * w.D i :=
    (Matrix.mul_nonsing_inv_cancel_left _ _ h.isUnit).symm
  have hr : RegularAt (K₀ w.A) (w.Y z) :=
    (hc.principal.right _).at_instant ht ⟨hx, hY⟩
  have hk (v) : dirDerivWithin univ v w.K z =
      w.S.ε ^ 5 • w.S.ε ^ 2 • dirDerivWithin univ v (K₀ w.A) (w.Y z) := by
    refine (CDR.cds_comp_affine (w.S.axis w.P)
      (w.S.ε ^ 2 • ContinuousLinearMap.id 𝓡 AsymptoticVector3)
      ((RegularAt.const (w.S.ε ^ 5)).smul hr).cdr [v]).trans ?_
    exact (hr.cdr.dirDerivWithin_const_smul _ _).trans (congrArg (_ • ·) (dirDerivWithin_smul_dir ..))
  rw [← (hc.principal.at_instant (x := (w.x, w.Y z)) ht ⟨hx, hY⟩).dirDerivWithin_left,
    ← hc.dK₀_base hx ht hY, hd, Frozen.transform h _ (Aperture.angle_ne_zero hY)]
  rw [Z, hk, K]
  rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add,
    smul_comm (w.S.ε ^ 2) (w.S.ε ^ 5), ← smul_sub, ← smul_sub, mul_smul, ← sub_add_eq_sub_sub, A]

end Shot

section Reconstruction

variable (S : Setup) (P : Case) {a : Aperture} {m : Motion} {x : AsymptoticVector3}

private theorem scale {U : Set AsymptoticVector3} {f f' : 𝓡 → AsymptoticVector3 → AsymptoticMatrix3}
    {g g' : AsymptoticVector3 → AsymptoticMatrix3}
    (b : Bundles m U f g) {s : AsymptoticVector3 → 𝓡} (hs : RegularOn s U)
    (hf : ∀ t ∈ m.I, ∀ z ∈ U, f' t z = s z • f t z)
    (hg : ∀ z ∈ U, g' z = s z • g z) : Bundles m U f' g' where
  time := b.time
  len := b.len
  domain := b.domain
  joint := ((hs.comp RegularOn.id.fst fun _ hp => hp.1).smul b.joint).congr
    fun _ hp => hf _ hp.2 _ hp.1
  eq z hz := by
    rw [hg z hz]
    refine (((b.ci hz).smul _).congr ?_).eq
    rw [uIcc_of_le b.time.le]
    exact fun t ht => (hf t ht z hz).symm

theorem bundle (hc : Controls a m) (hx : x ∈ a.domain)
    {j} (F : Flavor) (l : Multi j) :
    Bundles m S.window (fun t => (Shot.mk S P m x t).integrand F l)
      (fun z => S.ε ^ 3 • S.amp (F.order j) • F.atom m x l (S.angle P z)) := by
  let U := {Y | (x, Y) ∈ a.domain ×ˢ a.angles}
  have hm : MapsTo (S.angle P) S.window U := fun z hz =>
    ⟨hx, (S.angle_norm P hz).trans_le (Real.one_le_exp a.ω_pos.le), S.angle_normal P hz⟩
  -- Before zoom: use the appropriate kernel identity.
  obtain ⟨f, g, b, hf, hg⟩ :
      ∃ f : 𝓡 → AsymptoticVector3 → AsymptoticMatrix3, ∃ g :
        AsymptoticVector3 → AsymptoticMatrix3, Bundles m U f g ∧
        (∀ t ∈ m.I, ∀ z ∈ S.window, (Shot.mk S P m x t).Z F z =
          (S.ε ^ 5 * (S.ε ^ 2) ^ (F.order 0)) • f t (S.angle P z)) ∧
        ∀ Y ∈ U, F.atom m x l Y = F.post Y • md l g Y := by
    cases F
    case base i =>
      refine ⟨_, _, (hc.principal.deriv (asymptoticUnitVec i, 0)).right x, ?_, ?_⟩
      · intro t ht z hz
        rw [Flavor.order, zero_add, pow_one]
        exact Shot.transform ⟨S, P, m, x, t⟩ hc hx ht i (z := z) (hm hz).2
      · intro Y hY
        simp only [Flavor.post, one_smul, Flavor.atom]
        refine md_congr ?_ l
        filter_upwards [a.isOpen_angles.mem_nhds hY.2] with Z hZ
        exact (hc.principal.atPoint (x := (x, Z)) ⟨hx, hZ⟩).dirDerivWithin_left (asymptoticUnitVec i)
    case heat i k =>
      refine ⟨_, _, (hc.heated i k).right x, fun t _ z _ => ?_, by simp [Flavor.atom, Flavor.post]⟩
      simp only [Flavor.order, pow_zero, mul_one]
      exact smul_comm ..
    all_goals
      refine ⟨_, _, hc.principal.right x, fun t _ z _ => ?_, by simp [Flavor.atom, Flavor.post]⟩
      simp only [Flavor.order, pow_zero, mul_one]
      rfl
  -- Scale and zoom the bundle, then angular derivatives.
  have hr : RegularOn (S.angle P) S.window :=
    .add (.const _) (.smul (.const _) .id)
  let c := S.ε ^ 5 * (S.ε ^ 2) ^ (F.order 0)
  have bz : Bundles m S.window (fun t => (Shot.mk S P m x t).Z F)
      (fun z => c • g (S.angle P z)) :=
    scale (b.comp S.window_open hr hm) (.const c) hf (fun _ _ => rfl)
  have hp : RegularOn (fun z => F.post (S.angle P z)) S.window := by
    cases F
    case coord i => exact hr.apply i
    all_goals exact .const 1
  refine scale (bz.partials l) hp (fun _ _ _ _ => rfl) ?_
  intro z hz
  have ha := hr.regAt (S.window_open.mem_nhds hz)
  have hr' := b.atPoint (hm hz)
  have hj : F.order j = F.order 0 + j := by cases F <;> simp [Flavor.order, add_comm]
  have he : c * (S.ε ^ 2) ^ j = S.ε ^ 3 * S.amp (F.order j) := by
    rw [Setup.amp, hj, pow_succ, pow_add]
    unfold c
    ring
  rw [hg _ (hm hz), md_smul (hr'.comp ha)]
  unfold Setup.angle
  rw [md_affine _ _ hr',
    ← mul_smul, ← mul_smul c, he, smul_comm]

end Reconstruction

namespace Shot

/-- Rational expression in the kernel. -/
def form (V : AsymptoticVector3) (Y : AsymptoticVector3)
    (G : AsymptoticMatrix3) : AsymptoticMatrix3 :=
  (3 * (clen V)⁻¹ ^ 5) • Matrix.vecMulVec Y Y - ((clen V)⁻¹ ^ 3) • (G * Gᵀ)

theorem K_eq (s : Shot) (z) : s.K z = s.S.ε ^ 5 • form (s.R z) (s.Y z) s.A⁻¹ := by
  simp only [K, K₀, form, div_eq_mul_inv, one_mul, ← inv_pow]
  rfl

theorem jet_form {E : Type} {E₀ : ℕ → Type} [Model E E₀]
    [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    {V Y : E → AsymptoticVector3} {G : E → AsymptoticMatrix3} {p : E} {Q : Set E} {r B}
    (hv : JetBound Q V p r) (hy : JetBound Q Y p 1) (hg : JetBound Q G p B)
    (h : ‖V p‖ = r) (hp : 0 < r) :
    JetBound Q (fun x => form (V x) (Y x) (G x)) p
      (max (r⁻¹ ^ 5) (r⁻¹ ^ 3 * B ^ 2)) := by
  have hn := (norm_clen (V p)).trans h
  have hl := (hv.clen (norm_pos_iff.mp (h.symm ▸ hp)) h.ge).inv
    (norm_pos_iff.mp (hn.symm ▸ hp)) hn.ge
  have ha := ((JetBound.const (3 : 𝓡)).mul (hl.pow 5)).smul (hy.vecMulVec hy)
  have hb := (hl.pow 3).smul (hg.matMul hg.transpose)
  simpa [form, sq] using ha.sub hb

abbrev dirs (L : ℝ) : Set AsymptoticVector3 := {z | ‖z‖ ≤ L}

section
variable {z : AsymptoticVector3} {L B D : ℝ} {f : AsymptoticVector3 → AsymptoticMatrix3}

private theorem jet_dirDerivWithin (hf : JetBound (dirs L) f z B) (hl : 0 < L) (i) :
    JetBound (dirs L) (dirDerivWithin univ (asymptoticUnitVec i) f) z (B / L) := by
  simpa only [norm_asymptoticUnitVec, one_mul] using hf.dirDerivWithin_of_ball_subset hl
    (fun _ h => mem_closedBall_zero_iff.mp h) (asymptoticUnitVec i)

theorem jet_md (hf : JetBound (dirs L) f z B) (hl : 0 < L)
    {j} (l : Multi j) : JetBound (dirs L) (md l f) z (L⁻¹ ^ j * B) := by
  suffices ∀ vs : List (Fin 3),
      JetBound (dirs L) (cds univ (vs.map asymptoticUnitVec) f) z (L⁻¹ ^ vs.length * B) by
    unfold md
    simpa using this l.val.toList
  intro vs
  induction vs with
  | nil => simpa [cds_nil]
  | cons i vs ih =>
    rw [List.length_cons, pow_succ', mul_assoc, ← div_eq_inv_mul]
    exact jet_dirDerivWithin ih hl i

theorem jet_direction (hf : JetBound (dirs L) f z B) (hl : 0 < L)
    {v : AsymptoticVector3 → AsymptoticVector3} (hv : JetBound (dirs L) v z D) :
    JetBound (dirs L) (fun u => dirDerivWithin univ (v u) f u) z (D * (B / L)) := by
  rw [funext (fun u => dirDerivWithin_eq_sum_asymptoticUnitVec univ (v u) f u)]
  exact .sum (mul_nonneg hv.nonneg (div_nonneg hf.nonneg hl.le)) fun i _ =>
    (hv.apply i).smul (jet_dirDerivWithin hf hl i)
end

variable {L B : ℝ} (s : Shot) {z : AsymptoticVector3} {j : ℕ}

theorem jet_correction (i) {R}
    (hk : JetBound (dirs L) s.K z R) (h : ‖s.D i‖ ≤ B) :
    JetBound (dirs L)
      (fun u => s.S.ε ^ 2 • (s.D i * s.K u + s.K u * (s.D i)ᵀ)) z
      (‖s.S.ε ^ 2‖ * (B * R)) := by
  refine (JetBound.const _).smul (JetBound.add_same ((JetBound.const_of h).matMul hk) ?_)
  exact (hk.matMul (JetBound.const_of h).transpose).mono (mul_comm ..).le

theorem jet_Z {R} (hb : 1 ≤ B) (hl : (B ^ 3)⁻¹ ≤ L)
    (hk : JetBound (dirs L) s.K z R) (hy : JetBound (dirs L) s.Y z 1)
    (hh : ‖s.H‖ ≤ B) (hd : ∀ i, ‖s.D i‖ ≤ B) (F : Flavor) :
    JetBound (dirs L) (s.Z F) z (B ^ 4 * R) := by
  have hp : 0 < L := by trop [hb, hl]
  cases F
  case heat i k =>
    have hm : ‖s.H i k‖ ≤ B ^ 4 :=
      s.H.norm_entry_le_entrywise_sup_norm.trans (hh.trans (by trop [hb]))
    exact (JetBound.const_of hm).smul hk
  case base i =>
    have ht := jet_direction hk hp ((JetBound.const_of (hd i)).mulVec hy)
    exact (ht.sub (s.jet_correction i hk (hd i))).mono (by
      trop [hb, hl, hp, hk.nonneg, s.S.sq_le])
  all_goals exact hk.mono (by trop [hb, hk.nonneg])

def cost (z : AsymptoticVector3) := ‖s.S.ε‖ ^ 5 *
  max (‖s.R z‖⁻¹ ^ 5) (‖s.R z‖⁻¹ ^ 3 * ‖s.A⁻¹‖ ^ 2)

/-- Safe radius estimate. Choose the radius L small enough so
variation in the stretched separation vector R does not exceed
its current size. Then even the rational-type denominator is
controlled in jets; this controls derivatives too, with a loss
depending on the minimum radius. -/
theorem safe {F : Flavor}
    (hb : 1 ≤ B) (hl : (B ^ 3)⁻¹ ≤ L) (hz : z ∈ s.S.window)
    (hh : ‖s.H‖ ≤ B) (hd : ∀ i, ‖s.D i‖ ≤ B)
    (hr : 0 < ‖s.R z‖) (hu : ‖s.S.ε‖ ^ 2 * L ≤ 1)
    (hm : ‖s.A‖ * (‖s.S.ε‖ ^ 2 * L) ≤ ‖s.R z‖)
    (hj : F.order j ≤ 4) (l : Multi j) :
    JetBound (dirs L) (s.integrand F l) z (B ^ 16 * s.cost z) := by
  let T := s.S.ε ^ 2 • ContinuousLinearMap.id 𝓡 AsymptoticVector3
  have ht (v) (hv : v ∈ dirs L) : ‖T v‖ ≤ ‖s.S.ε‖ ^ 2 * L := by
    change ‖s.S.ε ^ 2 • v‖ ≤ _
    rw [norm_smul, norm_pow]
    exact mul_le_mul_of_nonneg_left hv (sq_nonneg _)
  have hy : JetBound (dirs L) s.Y z 1 :=
    (JetBound.id_box (s.S.angle_norm s.P hz).le).comp_affine (s.S.axis s.P) T
      fun v hv => (ht v hv).trans hu
  have hv : JetBound (dirs L) s.R z ‖s.R z‖ := by
    let T' := s.A.mulVecLin.toContinuousLinearMap.comp T
    have e : s.R = fun u => s.A *ᵥ s.S.axis s.P + T' u :=
      funext fun _ => Matrix.mulVec_add ..
    rw [e]
    refine (JetBound.id_box le_rfl).comp_affine _ T' fun v h => ?_
    rw [← congrFun e z]
    exact (norm_mulVec_le s.A (T v)).trans
      ((mul_le_mul_of_nonneg_left (ht v h) (norm_nonneg _)).trans hm)
  have hk : JetBound (dirs L) s.K z (s.cost z) := by
    rw [funext s.K_eq, cost, ← norm_pow]
    exact (JetBound.const _).smul (jet_form hv hy (.const _) rfl hr)
  have hw : JetBound (dirs L) (fun u => F.post (s.Y u)) z 1 := by
    cases F
    case coord i => exact hy.apply i
    all_goals exact .const_of norm_one.le
  have hp : 0 < L := by trop [hb, hl]
  refine hw.smul_one_left ((jet_md (s.jet_Z hb hl hk hy hh hd F) hp l).mono ?_)
  have hj' : j ≤ 4 := by cases F <;> simp only [Flavor.order] at hj <;> omega
  have hi : L⁻¹ ^ j ≤ B ^ 12 := calc
    _ ≤ (B ^ 3) ^ j := pow_le_pow_left₀ (by positivity) (by trop [hb, hl, hp]) _
    _ ≤ _ := by rw [← pow_mul]; exact pow_le_pow_right₀ hb (by omega)
  trop [hb, hi, hk.nonneg]

theorem background {F : Flavor}
    (hdet : s.A.det ≠ 0) (hb : 1 ≤ B) (h : BoundedBy s.m B s.t s.x)
    (hz : z ∈ s.S.window) (hj : F.order j ≤ 4) (l : Multi j) :
    ‖s.integrand F l z‖ ≤ B ^ 100 * s.S.prec ∧
    (‖s.S.ε‖ * ‖s.A‖ ≤ ‖s.A *ᵥ s.S.axis s.P‖ →
      JetBound {s.S.step} (s.integrand F l) z (B ^ 100 * s.S.prec)) := by
  have hm : ‖s.A‖ ≤ B := h.mat
  have hi : ‖s.A⁻¹‖ ≤ B := h.inv
  have hr : 1 ≤ B * ‖s.R z‖ := by
    have he := norm_mulVec_le s.A⁻¹ (s.R z)
    rw [show s.A⁻¹ *ᵥ s.R z = s.Y z from by
      rw [R, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet.isUnit, Matrix.one_mulVec],
      Y, s.S.angle_norm s.P hz] at he
    exact he.trans (mul_le_mul_of_nonneg_right hi (norm_nonneg _))
  have hp : 0 < ‖s.R z‖ := pos_of_mul_pos_right
    (zero_lt_one.trans_le hr) (zero_le_one.trans hb)
  have hc : B ^ 16 * s.cost z ≤ B ^ 100 * s.S.prec := by
    rw [cost, Setup.prec, norm_pow]
    trop [hb, hi, hp, hr, s.S.ε_le_η, s.S.small]
  have hd (i) : ‖s.D i‖ ≤ B := h.bend _ (norm_asymptoticUnitVec _).le
  constructor
  · refine (s.safe hb le_rfl hz h.cum hd hp ?_ ?_ hj l).norm.trans hc
      <;> trop [hb, s.S.ε_le, hm, hp, hr]
  · intro ha
    -- Room for a larger radius away from focus.
    have he : ‖s.R z‖ = ‖s.A *ᵥ s.S.axis s.P‖ := by
      have hpos : 0 < ‖s.A‖ := norm_pos_iff.mpr fun e =>
        hdet (by rw [e, Matrix.det_zero])
      rw [R, Y, Setup.angle, Matrix.mulVec_add]
      exact um_add_eq_left (((norm_mulVec_le ..).trans_lt
        (mul_lt_mul_of_pos_left (s.S.angle_delta_lt hz) hpos)).trans_le
        ((mul_comm ..).trans_le ha))
    have hl : (B ^ 3)⁻¹ ≤ ‖s.S.step‖ := by
      trop [hb, s.S.norm_step, s.S.small, s.S.ηpos]
    have hu : ‖s.S.ε‖ ^ 2 * ‖s.S.step‖ ≤ ‖s.S.ε‖ := by
      trop [s.S.norm_step, s.S.norm_ε, s.S.small, s.S.ηpos]
    refine ((s.safe hb hl hz h.cum hd hp (hu.trans s.S.ε_le) ?_ hj l).mono hc).mono_set
      (singleton_subset_iff.mpr (le_refl ‖s.S.step‖))
    rw [he, mul_comm]
    exact (mul_le_mul_of_nonneg_right hu (norm_nonneg _)).trans ha

/-! ## Focus regime, and decay away from the unit ball -/

def Lit := Focus s.S s.P s.m s.t s.x

def short := s.S.ε⁻¹ • (s.A *ᵥ s.S.axis s.P)
def long := s.S.ε • s.A
def longModel : AsymptoticMatrix3 := Matrix.vecMulVec (asymptoticUnitVec 1) s.P.ξ
def invModel : AsymptoticMatrix3 := Matrix.vecMulVec s.P.X (asymptoticUnitVec 0)

theorem expand (z) : s.S.ε⁻¹ • s.R z = s.short + s.long *ᵥ z := by
  rw [R, Y, Setup.angle, Matrix.mulVec_add, Matrix.mulVec_smul, smul_add,
    ← mul_smul, sq, inv_mul_cancel_left₀ s.S.ε_ne, long, Matrix.smul_mulVec, short]

theorem longModel_mulVec (v) : s.longModel *ᵥ v = (s.P.ξ ⬝ᵥ v) • asymptoticUnitVec 1 := by
  rw [longModel, Matrix.vecMulVec_mulVec]
  funext i; exact mul_comm _ _

theorem norm_longModel : ‖s.longModel‖ ≤ 1 :=
  (norm_vecMulVec_le ..).trans (by rw [norm_asymptoticUnitVec, one_mul]; exact s.P.norm_ξ)

theorem norm_invModel : ‖s.invModel‖ ≤ 1 :=
  (norm_vecMulVec_le ..).trans (by rw [norm_asymptoticUnitVec, s.P.norm_X, one_mul])

theorem freq_end : s.P.ξ ⬝ᵥ asymptoticUnitVec 2 =
    1 := by simp [asymptoticUnitVec, show s.P.ξ 2 = 1 from rfl]

theorem unit_of_close {E : Type*} [SeminormedAddCommGroup E] [IsUltrametricDist E]
    {x y : E} (h : ‖x - y‖ ≤ ‖s.S.η‖) (hy : ‖y‖ ≤ 1) : ‖x‖ ≤ 1 := by
  rw [← sub_add_cancel x y]
  exact um_add (h.trans s.S.small.le) hy

namespace Lit

variable {s} (h : Lit s)
include h

theorem short_close : ‖s.short - asymptoticUnitVec 0‖ ≤ ‖s.S.η‖ := h.short
theorem long_close : ‖s.long - s.longModel‖ ≤ ‖s.S.η‖ := h.long
theorem inv_close : ‖s.S.ε • s.A⁻¹ - s.invModel‖ ≤ ‖s.S.η‖ := h.inv

theorem norm_short : ‖s.short‖ ≤ 1 := s.unit_of_close h.short_close (norm_asymptoticUnitVec _).le

theorem mat_bound : ‖s.S.ε‖ * ‖s.A‖ ≤ 1 := by
  rw [← norm_smul]
  exact s.unit_of_close h.long_close s.norm_longModel

theorem inv_bound : ‖s.S.ε‖ * ‖s.A⁻¹‖ ≤ 1 := by
  rw [← norm_smul]
  exact s.unit_of_close h.inv_close s.norm_invModel

theorem heat_bound : ‖s.H‖ ≤ 1 := s.unit_of_close h.heat (s.S.norm_g _)

theorem bend (i) : ‖s.D i‖ ≤ 1 := h.bound _ (norm_asymptoticUnitVec _).le

theorem long_unit : ‖s.long *ᵥ asymptoticUnitVec 2‖ = 1 := by
  have hm := norm_mulVec_le (s.long - s.longModel) (asymptoticUnitVec 2)
  rw [Matrix.sub_mulVec, s.longModel_mulVec, norm_asymptoticUnitVec, mul_one] at hm
  rw [s.freq_end, one_smul] at hm
  have he := (hm.trans h.long_close).trans_lt s.S.small
  exact (um_eq_of_near (he.trans_eq (norm_asymptoticUnitVec 1).symm)).trans (norm_asymptoticUnitVec 1)

theorem far {F : Flavor} (hj : F.order j ≤ 4) (l : Multi j)
    (u : 𝓡) (hu : ‖u‖ = ‖s.S.η‖⁻¹) :
    ‖s.integrand F l (u • asymptoticUnitVec 2)‖ ≤ ‖s.S.η‖ := by
  have hw : u • asymptoticUnitVec 2 ∈ s.S.window := by
    change ‖_‖ ≤ _
    rw [norm_smul, norm_asymptoticUnitVec, mul_one, hu]
    trop [s.S.small, s.S.ηpos]
  have hr : ‖s.S.ε‖⁻¹ * ‖s.R (u • asymptoticUnitVec 2)‖ = ‖s.S.η‖⁻¹ := by
    rw [← norm_inv, ← norm_smul, expand, Matrix.mulVec_smul]
    have he : ‖u • (s.long *ᵥ asymptoticUnitVec 2)‖ = ‖s.S.η‖⁻¹ := by
      rw [norm_smul, h.long_unit, mul_one, hu]
    have ht : 1 < ‖s.S.η‖⁻¹ := by trop [s.S.small, s.S.ηpos]
    exact (um_add_eq_right (h.norm_short.trans_lt (ht.trans_eq he.symm))).trans he
  have hp : 0 < ‖s.R (u • asymptoticUnitVec 2)‖ := pos_of_mul_pos_right
    (hr.symm ▸ inv_pos.mpr s.S.ηpos) (inv_nonneg.mpr (norm_nonneg _))
  apply (s.safe le_rfl (L := 1) (by simp) hw h.heat_bound h.bend hp
    (by trop [s.S.ε_le]) _ hj l).norm.trans
  · rw [one_pow, one_mul, cost]
    trop [hr, hp, s.S.norm_ε, s.S.ηpos, s.S.small, h.inv_bound]
  · trop [hr, hp, s.S.norm_ε, s.S.ηpos, s.S.small, h.mat_bound]

end Lit
end Shot
end StableCascade.MaterialKernel.Dwell

end

end OAI.MathematicalPhysics.NavierStokes
