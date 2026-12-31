module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Radar.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Radar.Weigh

/-!
# Elementary scales and pointwise estimates

Toolkit for estimates in radar coordinates. See `Basic` for setup.

1. Basic L² plumbing
2. Radial scaling: clipped weight `rho`, conormal costs, joining scale bounds
3. Comparing coordinates
4. Domination rules (including scoped extensions for `est`)
5. Working with conormal symbols
6. Half-period translation estimates
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
set_option synthInstance.maxSize 512

@[expose] public section
noncomputable section
open scoped Est Lens.Radar.Weigh

open ER
open scoped Accelerate FastAdditive Lens.Radar.Fly Real

section
namespace Lens.Radar
open scoped Price

open Corner (rad dir)
open Robust (Princip principal)
open MeasureTheory Topology
open Filter hiding principal

variable {K : Scale}

/-! ## Basic L² probe lemmas -/

section
variable {E : Type} [NormedAddCommGroup E]
  {u v : ℋ (Pt → E)} {r : ℋ ℝ} {w w' : ℋ ScalF}

namespace Size

lemma probe (h : Size K u w) :
    ∀ᶠ z : LProbe Pt in lProbe volume,
      K.g.Dom (u z.x) (w z.x * (√(rho K.val z.x) ^ 3 * z.b)) := h

lemma mono (h : Size K u w) (hw : ∀ x : ℋ Pt, K.g.Dom (w x) (w' x)) :
    Size K u w' := by
  filter_upwards [h] with z hz
  exact hz.trans ((hw z.x).mul .refl)

lemma congr (h : Size K u w) (he : Ev (u = v)) : Size K v w := by
  filter_upwards [h] with z hz
  exact hz.congr (he.mono fun e => congrFun e _)

lemma add (hu : Size K u w) (hv : Size K v w) : Size K (u + v) w := by
  filter_upwards [hu, hv] with z h₁ h₂
  exact h₁.add h₂

lemma sub (hu : Size K u w) (hv : Size K v w) : Size K (u - v) w := by
  filter_upwards [hu, hv] with z h₁ h₂
  exact h₁.sub h₂

variable {ι : Type} [Fintype ι]

lemma tuple {f : ℋ (Pt → ι → E)} (h : ∀ i, Size K (fun x => f x i) w) :
    Size K f w := by
  filter_upwards [eventually_all.mpr h] with z hz
  exact Gauge.Dom.pi hz

lemma coord {f : ℋ (Pt → ι → E)} (h : Size K f w) (i : ι) : Size K (fun x => f x i) w := by
  filter_upwards [h] with z hz
  exact hz.coord i

end Size

variable [NormedSpace ℝ E]

lemma ZB.pd (h : ZB K u r) (i : Fin 4) : XB K (pd i u) r :=
  Size.coord h.grad i

end

/-! ## Radial weights -/

lemma rad_nn (x : Pt) : 0 ≤ rad x := len_nonneg _

lemma rad_cont : Continuous rad := (continuous_len ..).comp X.continuous_tail

lemma near_lt_rad {x : Pt} {a : ℝ} (h : a < rad x) : ∀ᶠ y in 𝓝 x, a < rad y :=
  rad_cont.continuousAt.eventually (lt_mem_nhds h)

lemma near_rad_lt {x : Pt} {a : ℝ} (h : rad x < a) : ∀ᶠ y in 𝓝 x, rad y < a :=
  rad_cont.continuousAt.eventually (gt_mem_nhds h)

lemma rad_lip (x y : Pt) : |rad x - rad y| ≤ 2 * ‖x - y‖ := by
  unfold Corner.rad
  refine (abs_len_sub_len_le ..).trans ?_
  rw [← X.tail_sub]
  apply (len_le ..).trans
  gcongr
  · apply Real.sqrt_le_iff.mpr; norm_num
  · exact X.norm_tail_le _

lemma rad_le (x : Pt) : rad x ≤ 2 * ‖x‖ := by
  have := (le_abs_self _).trans (rad_lip x 0)
  simpa [Corner.rad] using this

lemma rho_cont (k : ℝ) : Continuous (rho k) :=
  (continuous_const.min rad_cont).add continuous_const

lemma rho_lip (k : ℝ) (x y : Pt) : |rho k x - rho k y| ≤ 2 * ‖x - y‖ := by
  unfold rho
  price only [rad_lip x y]

lemma rho_min {k : ℝ} (x : Pt) : k⁻¹ ≤ rho k x :=
  le_add_of_nonneg_left (le_min zero_le_one (rad_nn _))

lemma rho_pos {k : ℝ} (hk : 0 < k) (x : Pt) : 0 < rho k x :=
  (inv_pos.mpr hk).trans_le (rho_min x)

lemma rho_max {k : ℝ} (hk : 1 ≤ k) (x : Pt) : rho k x ≤ 2 := by
  rw [← one_add_one_eq_two]
  exact add_le_add (min_le_left ..) (inv_le_one_of_one_le₀ hk)

lemma rad_rho {k : ℝ} (hk : 0 < k) {x : Pt} (hr : rad x ≤ 1) : rad x ≤ rho k x := by
  rw [rho, min_eq_right hr]
  exact le_add_of_nonneg_right (inv_pos.mpr hk).le

local notation "k" => (K.val)
local notation "ε" => (a K.val)

lemma rad_Ev (x : ℋ Pt) : Ev (0 ≤ rad x) := Ev.all (rad_nn _)

section
variable (K)

/-- Ledger of radial bounds for use with `weigh`. -/
lemma radial (x : ℋ Pt) : Ev (k⁻¹ ≤ rho k x ∧ rho k x ≤ 2) :=
  Ev.all ⟨rho_min _, rho_max K.one_lt.le _⟩

lemma rhoP (x : ℋ Pt) : Ev (0 < rho k x) :=
  Ev.all (rho_pos K.pos _)

lemma visible {x : ℋ Pt} (h : Ev (rad x ≤ 1)) :
    Ev (0 ≤ rad x ∧ rad x ≤ rho k x) := by
  evt [h]
  exact ⟨rad_nn _, rad_rho K.pos h⟩

lemma visible₂ {x : ℋ Pt} (h : Ev (rad x ≤ 2)) :
    Ev (0 ≤ rad x ∧ rad x ≤ 2 * rho k x) := by
  evt [h]
  unfold rho
  price only [h, K.pos, rad_nn x]

lemma rad_over₂ {x : ℋ Pt} {G : Gauge} (h : Ev (rad x ≤ 2)) : G.Dom (rad x) (rho k x) := by
  weigh [visible₂ K h]

end

/-- Uniform ledger in bulk region including radius 2. -/
lemma bulk {x : ℋ Pt} (h : Ev (k⁻¹ ≤ rad x ∧ rad x ≤ 2)) :
    Ev (k⁻¹ ≤ rad x ∧ rad x ≤ 2 ∧
      k⁻¹ ≤ rho k x ∧ rho k x ≤ 2 * rad x ∧ rad x ≤ 2 * rho k x) := by
  evt [h]
  unfold rho
  price only [h, K.pos]

lemma bulk_pos {x : ℋ Pt} (hx : Ev (k⁻¹ ≤ rad x ∧ rad x ≤ 2)) : Ev (0 < rad x) := by weigh [hx]

lemma bulk_cap {x : ℋ Pt} (hx : Ev (k⁻¹ ≤ rad x ∧ rad x ≤ 2)) : Ev (rad x ≤ 2) :=
  (Ev.and_iff.mp hx).2

variable {G : Gauge}

variable (K) in
lemma rho_shift (x y : ℋ Pt) :
    Ev (k⁻¹ ≤ rho k x ∧ k⁻¹ ≤ rho k (x-y) ∧
      rho k x ≤ rho k (x-y) + 2 * ‖y‖ ∧ rho k (x-y) ≤ rho k x + 2 * ‖y‖) := by
  evt []
  refine ⟨rho_min _, rho_min _, ?_⟩
  have h := rho_lip k x (x-y)
  rw [sub_sub_cancel] at h
  price only [h]

section
variable (K)

lemma con_to_inv (x : ℋ Pt) (i : Fin 4) :
    G.Dom (con k x i) (rho k x)⁻¹ := by
  by_cases h : i = 0
  · simp only [con, ite_eq_left h]
    weigh [radial K x]
  · simp only [con, ite_eq_right h]
    exact .refl

lemma con_to_k (x : ℋ Pt) (i : Fin 4) :
    G.Dom (con k x i) k :=
  (con_to_inv K x i).trans (by weigh [radial K x])

lemma con_lower (x : ℋ Pt) (i : Fin 4) :
    G.Dom (1 : ℋ ℝ) (con k x i) := by
  by_cases h : i = 0
  · simp only [con, ite_eq_left h]
    exact .refl
  · simp only [con, ite_eq_right h]
    weigh [radial K x]

end

lemma con_change {x y : ℋ Pt} (h : G.Dom (rho k x) (rho k y)) (i : Fin 4) :
    G.Dom (con k y i) (con k x i) := by
  by_cases hi : i = 0
  · simp only [con, ite_eq_left hi]
    exact .refl
  · simp only [con, ite_eq_right hi]
    weigh [h, rhoP K x]

lemma con_zero (k' : ℝ) (x : Pt) : con k' x 0 = 1 := ite_eq_left rfl

namespace Bands

variable {d L b : ℋ ℝ} (h : Bands K d L b)
include h

lemma scales : Ev (0 < L ∧ 0 < b) := by
  rw [Ev.and_iff]
  exact ⟨by weigh [h], by weigh [h]⟩

lemma tiny (c : ℝ) : Ev (c * b < 1) := by weigh [h]

/-- Freely usable late-stage scale margins. -/
lemma room :
    Ev (k⁻¹ < ε ^ 3 ∧ ε ^ 3 < b / 100 ∧ 100 * b < L ∧ L ≤ 1) := by
  rw [Ev.and_iff, Ev.and_iff, Ev.and_iff]
  exact ⟨by weigh, by weigh [h], by weigh [h], h.max⟩

end Bands

section
open scoped VPrice
/-! ## Coordinate comparison -/

/-- Small Lipschitz change from identity, fixing axis. -/
structure Offset (S : Pt → Pt) : Prop where
  lip (x y : Pt) : ‖(S x - x) - (S y - y)‖ ≤ ‖x-y‖/10
  axis (t : ℝ) : S (X.cons t 0) = X.cons t 0

namespace Offset

variable {S : Pt → Pt} (h : Offset S)
include h

lemma bounds (x y) :
    ‖S x - S y‖ ≤ 2 * ‖x-y‖ ∧ ‖x-y‖ ≤ 2 * ‖S x - S y‖ := by
  vprice only [h.lip x y]

lemma lipschitz : LipschitzWith 2 S :=
  LipschitzWith.of_dist_le_mul fun x y => by
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_ofNat]
    exact (h.bounds x y).1

lemma antilipschitz : AntilipschitzWith 2 S :=
  AntilipschitzWith.of_le_mul_dist fun x y => by
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_ofNat]
    exact (h.bounds x y).2

lemma shift (x : Pt) : ‖S x - x‖ ≤ rad x / 10 := by
  let y := X.cons (x 0) (0 : X 3)
  have hx : ‖x-y‖ ≤ rad x := by
    rw [← X.cons_tail (x-y), X.norm_cons, X.tail_sub]
    simp only [y, Pi.sub_apply, X.cons_zero, X.tail_cons, sub_self, norm_zero, sub_zero]
    exact max_le (rad_nn x) (norm_le_len _)
  have hy : S y = y := h.axis _
  vprice only [h.lip x y, hy, hx]

lemma radial (x) : rad (S x) ≤ 2 * rad x ∧ rad x ≤ 2 * rad (S x) := by
  price only [rad_lip (S x) x, h.shift x]

end Offset

lemma offsets {S : Pt ≃ₜ Pt}
    (hl : ∀ x y, ‖(S x - x) - (S y - y)‖ ≤ ‖x-y‖ / 100)
    (ha : ∀ t, S (X.cons t 0) = X.cons t 0) : Offset S ∧ Offset S.symm := by
  have ho : Offset S := ⟨fun x y => by price only [hl x y], ha⟩
  refine ⟨ho, ?_, fun t => S.injective (by rw [S.apply_symm_apply, ha])⟩
  intro x y
  obtain ⟨x, rfl⟩ := S.surjective x
  obtain ⟨y, rfl⟩ := S.surjective y
  rw [S.symm_apply_apply, S.symm_apply_apply]
  vprice only [hl x y]

lemma Charted.offset {D} (h : Charted D) : Offset D := (offsets h.lip h.axis).1
lemma Charted.offset_old {D} (h : Charted D) : Offset D.symm := (offsets h.lip h.axis).2

variable {S : ℋ (Pt → Pt)}

lemma offset_rad (ho : Ev (Offset S)) (x : ℋ Pt) :
    ordinary.Dom (rad (S x)) (rad x) ∧ ordinary.Dom (rad x) (rad (S x)) := by
  have h : Ev (rad (S x) ≤ 2 * rad x ∧ rad x ≤ 2 * rad (S x)) :=
    ho.mono fun ho => ho.radial x
  constructor <;> weigh [h, rad_Ev (S x), rad_Ev x]

variable (K) in
lemma offset_rho (ho : Ev (Offset S)) (x : ℋ Pt) :
    ordinary.Dom (rho k (S x)) (rho k x) ∧ ordinary.Dom (rho k x) (rho k (S x)) ∧
      Ev (0 < rho k x) ∧ Ev (0 < rho k (S x)) := by
  refine ⟨?_, ?_, rhoP K x, rhoP K (S x)⟩ <;>
    (unfold rho; weigh [offset_rad ho x, rad_Ev x, rad_Ev (S x)])

end

/-! ## Elementary domination rules (e.g. for `est`) -/

/-- First reshape the expression using pointwise identities, then
estimate. -/
lemma reshape {g : Gauge} {A : Type} [Norm A] {r : ℋ ℝ} {x y : ℋ A}
    (he : Ev (x = y)) (h : g.Dom y r) : g.Dom x r :=
  h.congr (he.mono fun e => e.symm)

lemma fill_diff {g : Gauge} {A : Type} [NormedAddCommGroup A] {x y : ℋ A} {r : ℋ ℝ}
    (h : g.Dom (x-y) r) (hy : g.Dom y r) : g.Dom x r :=
  (h.add hy).congr (Ev.all (sub_add_cancel ..))

section

variable {u v : ℋ ℝ}

lemma dom_tail (x : ℋ Pt) : G.Dom (X.tail x) (rad x) :=
  Gauge.Dom.of_len .refl

@[scoped est] lemma dom_dir (x : ℋ Pt) : G.Dom (dir x) 1 := by
  unfold Corner.dir ang
  refine (Gauge.Dom.refl.smul (dom_tail x)).trans ?_
  unfold Corner.rad
  weigh

@[scoped est] lemma dom_normal (x : ℋ Pt) : G.Dom (normal x) 1 :=
  Gauge.Dom.cons .zero (dom_dir x)

@[scoped est] lemma dom_ray (s : Bool) (x : ℋ Pt) : G.Dom (ray s x) 1 := by
  unfold ray
  est
  weigh

@[scoped est] lemma dom_omega (m : Rot) (x : ℋ Pt) : G.Dom (omega m x) (rad x) := by
  have h (i : Fin 3) : G.Dom (x i.succ) (rad x) := (dom_tail x).coord i
  unfold omega rotVec
  est
  weigh

@[scoped est] lemma dom_cis (θ : ℋ ℝ) : G.Dom (cis θ) 1 :=
  .of_le (by evt []; simp [cis, Complex.norm_exp])

@[scoped est] lemma dom_realPart {z : ℋ (Ten ℂ)} (h : G.Dom z u) :
    G.Dom (realPart z) u :=
  .pi fun i => (h.coord i).mono_left (Ev.all (Complex.abs_re_le_norm _))

@[scoped est] lemma dom_osc {z : ℋ (Ten ℂ)} (h : G.Dom z u) (θ : ℋ ℝ) :
    G.Dom (osc θ z) u := by
  unfold osc
  est
  weigh

@[scoped est] lemma dom_mulV {z : ℋ EndMat} {y : ℋ Val}
    (hz : G.Dom z u) (hy : G.Dom y v) :
    G.Dom (mulV z y) (u*v) := by
  unfold mulV
  est

@[scoped est] lemma dom_run {z : ℋ Op} {y : ℋ (Jet Val)}
    (hz : G.Dom z u) (hy : G.Dom y v) :
    G.Dom (z.run y) (u*v) := by
  unfold Op.run
  est
  weigh

lemma dom_oscJet {z : ℋ (Ten ℂ)} (hz : G.Dom z u) {q : ℋ Pt} (hq : G.Dom q 1)
    (θ : ℋ ℝ) : G.Dom (oscJet θ q z) u := by
  unfold oscJet
  est
  weigh

end

lemma Table.beam {M : ℝ} {B : ℋ Plate} (t : Table K M B) (s) (x : ℋ Pt) :
    K.g.Dom (B.beam k s x) (ε * k / rho k x) := by
  unfold Plate.beam
  est [(t.amp s x).val]
  weigh

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℋ (Pt → E)} {x : ℋ Pt} {u v : ℋ ℝ}

@[scoped est] lemma dom_pd (h : G.Dom (grad4 f x) u) (i : ℋ (Fin 4)) :
    G.Dom (pd i f x) u :=
  h.coord i

@[scoped est] lemma dom_pds_pair (h : G.Dom (hes4 f x) u) (i j : ℋ (Fin 4)) :
    G.Dom (pds [i, j] f x) u :=
  (h.coord i).coord j

@[scoped est] lemma dom_principal {g : ℋ Princip} (hg : G.Dom (g x) u) (hf : G.Dom (hes4 f x) v) :
    G.Dom (principal g f x) (u*v) := by
  unfold principal
  est

lemma dom_jet (h₀ : G.Dom (f x) u) (h₁ : G.Dom (grad4 f x) (k * u))
    (h₂ : G.Dom (hes4 f x) (k ^ 2 * u)) :
    G.Dom (jet k f x) u := by
  exact h₀.prodMk (Gauge.Dom.prodMk (by weigh [h₁]) (by weigh [h₂]))

lemma jet_dom0 (h : G.Dom (jet k f x) u) : G.Dom (f x) u := h.fst

lemma jet_dom1 (h : G.Dom (jet k f x) u) : G.Dom (grad4 f x) (k * u) := by
  have h' : G.Dom (k⁻¹ • grad4 f x) u := h.snd.fst
  weigh [h']

lemma sym_reshape {g : Gauge} {x : ℋ Pt} {c : ℋ (Fin 4 → ℝ)} {f f' : ℋ (Pt → E)} {r : ℋ ℝ}
    (he : Ev (f = f')) (h : g.Sym ⊤ f' x c r) : g.Sym ⊤ f x c r :=
  h.congr (by evt [he]; rw [he])

end Lens.Radar
end

section
namespace Gauge.Sym

open Lens Lens.Radar

/-! ## Conormal symbols

`iso`: isotropic cost. `con`: unit time cost, spatial cost `1/rho`. -/

variable {K : Scale} {G : Gauge} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℋ (Pt → E)} {x : ℋ Pt} {s t : ℋ ℝ} {c : ℋ (Fin 4 → ℝ)}

local notation "k" => (K.val)

lemma pd4 (h : G.Sym ⊤ f x c s) (hc : ∀ i, G.Dom (c i) t) (i : Fin 4) :
    G.Sym ⊤ (StableAttractors.pd i f) x c (s * t) :=
  (h.pd i le_top).mono (Dom.refl.mul (hc i))

lemma grad4_bound (h : G.Sym ⊤ f x c s) (hc : ∀ i, G.Dom (c i) t) :
    G.Sym ⊤ (grad4 f) x c (s * t) :=
  .pi (fun i => h.pd4 hc i)

lemma to_hes (h : G.Sym ⊤ (grad4 f) x c s) (hc : ∀ i, G.Dom (c i) t) :
    G.Sym ⊤ (hes4 f) x c (s * t) :=
  .pi fun i => .pi fun j => (h.apply j).pd4 hc i

lemma hes4_bound (h : G.Sym ⊤ f x c s) (hc : ∀ i, G.Dom (c i) t) :
    G.Sym ⊤ (hes4 f) x c (s * t ^ 2) := by
  simp only [pow_two, ← mul_assoc]
  exact (h.grad4_bound hc).to_hes hc

lemma iso_grad4 (h : G.Sym ⊤ f x (fun _ => t) s) :
    G.Sym ⊤ (grad4 f) x (fun _ => t) (s * t) :=
  h.grad4_bound (fun _ => .refl)

lemma iso_hes4 (h : G.Sym ⊤ f x (fun _ => t) s) :
    G.Sym ⊤ (hes4 f) x (fun _ => t) (s * t ^ 2) :=
  h.hes4_bound (fun _ => .refl)

lemma con_grad (h : G.Sym ⊤ f x (con k x) s) :
    G.Sym ⊤ (grad4 f) x (con k x) (s * (rho k x)⁻¹) :=
  h.grad4_bound (con_to_inv K x)

lemma con_hes (h : G.Sym ⊤ f x (con k x) s) :
    G.Sym ⊤ (hes4 f) x (con k x) (s * (rho k x)⁻¹ ^ 2) :=
  h.hes4_bound (con_to_inv K x)

lemma con_time {y : ℋ Pt} {k' : ℋ ℝ} (h : G.Sym ⊤ f x (con k' y) s) :
    G.Sym ⊤ (StableAttractors.pd 0 f) x (con k' y) s := by
  apply (h.pd 0 le_top).mono
  simp only [con_zero, mul_one]
  exact .refl

lemma con_fast (h : G.Sym ⊤ f x (con k x) s) :
    G.Sym ⊤ f x (fun _ => k) s :=
  h.cost (con_to_k K x)

end Gauge.Sym
end

namespace Lens.Radar

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Gauge} {f : ℋ (Pt → E)} {x : ℋ Pt} {s : ℋ ℝ}

/-! ## Differencing with a half-period shift -/

lemma segment_tail {x y z : Pt} (h : z ∈ segment ℝ x y) (e : X.tail x = X.tail y) :
    X.tail z = X.tail y := by
  rw [segment_eq_image'] at h
  obtain ⟨t, -, rfl⟩ := h
  simp [e]

/-- Same spatial point, within one half-period in time. -/
def nextTo (k : ℝ) (x y : Pt) :=
  X.tail y = X.tail x ∧ ‖y - x‖ ≤ |π/k|

lemma nextTo.symm {k : ℝ} {x y : Pt} (h : nextTo k x y) : nextTo k y x :=
  ⟨h.1.symm, (norm_sub_rev ..).trans_le h.2⟩

variable {y : ℋ Pt} {k : ℋ ℝ}

lemma next_here (k : ℋ ℝ) (x : ℋ Pt) : Ev (nextTo k x x) := by
  evt []
  simp [nextTo]

lemma next_back (k : ℋ ℝ) (x : ℋ Pt) : Ev (nextTo k x (back k x)) := by
  evt []
  refine ⟨tail_back .., ?_⟩
  rw [norm_sub_rev, back, sub_sub_cancel, X.norm_cons, norm_zero, Real.norm_eq_abs]
  exact max_le le_rfl (abs_nonneg _)

open Corner (rad)

lemma next_rad (h : Ev (nextTo k x y)) : Ev (rad y = rad x) :=
  h.mono fun h => congrArg len h.1

lemma next_rho (h : Ev (nextTo k x y)) : Ev (rho k y = rho k x) :=
  (next_rad h).mono fun h => by unfold rho; rw [h]

lemma next_con (h : Ev (nextTo k x y)) (i) : G.Dom (con k y i) (con k x i) :=
  .congr_right .refl ((next_rho h).mono fun e => by unfold con; rw [e])

lemma dom_gap
    (h : ∀ y : ℋ Pt, Ev (nextTo k x y) →
      Ev (DifferentiableAt ℝ f y) ∧ G.Dom (pd 0 f y) s) :
    G.Dom (gap k f x) (k⁻¹ * s) := by
  change G.Dom (f x - f (back k x)) _
  apply Gauge.dom_segment_coord
  intro z hz
  have hn : Ev (nextTo k x z) := by
    evt [hz, next_back k x] with hz hy
    refine ⟨segment_tail hz hy.1, le_trans (norm_sub_le_of_mem_segment ?_) hy.2⟩
    rwa [segment_symm]
  refine ⟨(h z hn).1, fun i => ?_⟩
  change G.Dom ((x - back k x) i • pd i f z) _
  simp only [back, sub_sub_cancel]
  cases i using Fin.cases
  · simp only [X.cons_zero]
    exact Gauge.Dom.smul (by weigh) (h z hn).2
  · simp only [X.cons_succ, Pi.zero_apply, zero_smul]
    exact .zero

lemma pds_slide (w : List (Fin 4)) (k : ℝ) (u : Pt → E) :
    pds w (slide k u) = slide k (pds w u) := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [pds_cons, ih, pd_slide, pds_cons]

lemma sym_slide {c : ℋ (Fin 4 → ℝ)}
    (h : G.Sym ⊤ f (back k x) c s) : G.Sym ⊤ (slide k f) x c s := by
  refine ⟨h.uc.comp ?_, ?_⟩
  · apply UCAt.of_ev
    evt []
    unfold back
    est
  · intro w hw _
    simp only [pds_slide]
    exact h.bound w hw

/-- Half-period difference gains one power on conormal symbols, using
time differentiability along the segment. -/
lemma sym_gap (k : ℋ ℝ)
    (h : ∀ y : ℋ Pt, Ev (nextTo k x y) → G.Sym ⊤ f y (con k x) s) :
    G.Sym ⊤ (gap k f) x (con k x) (k⁻¹ * s) := by
  have hf := h x (next_here k x)
  have hs := sym_slide (h _ (next_back k x))
  refine ⟨(hf.sub hs).uc, ?_⟩
  intro w hw _
  have e : Ev (pds w (gap k f) x = gap k (pds w f) x) := by
    evt [hf.uc _ hw, hs.uc _ hw] with h₁ h₂
    exact (pds_sub w h₁ h₂).trans (by rw [pds_slide]; rfl)
  simp only [mul_assoc]
  apply reshape e
  apply dom_gap
  intro y hy
  have hp := (h y hy).pds (l := ⊤) w le_top
  exact ⟨hp.uc.diff le_top, hp.con_time.val⟩

/-- Specialization when size depends on `rho` only. -/
lemma con_gap (k : ℋ ℝ) {s : ℋ (ℝ → ℝ)}
    (h : ∀ y : ℋ Pt, G.Sym ⊤ f y (con k y) (s (rho k y))) (x : ℋ Pt) :
    G.Sym ⊤ (gap k f) x (con k x) (k⁻¹ * s (rho k x)) := by
  refine sym_gap k fun y hy => ((h y).cost (next_con hy)).mono ?_
  exact .congr_right .refl ((next_rho hy).mono fun e => congrArg s e)

end Lens.Radar

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
