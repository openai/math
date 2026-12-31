module

public import OAI.Analysis.AsymptoticField.Trajectory.Basic
public import OAI.Analysis.AsymptoticField.Flow.Peano
import OAI.Analysis.AsymptoticField.Flow.Linear
import OAI.Analysis.AsymptoticField.Flow.RoomAPI
import OAI.Analysis.AsymptoticField.ElemReg
import OAI.Analysis.AsymptoticField.VectorOps
import OAI.Analysis.AsymptoticField.Length
import OAI.Analysis.AsymptoticField.Flow.Representation
import OAI.Analysis.ODE.CompleteFlow.Basic
import OAI.Analysis.AsymptoticField.SmoothRepresentative.Lift
import OAI.Analysis.AsymptoticField.Point
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension


open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.SmoothRepresentative
open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.ODE.CompleteFlow
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

noncomputable section

namespace Trajectory
open Set
open scoped FastCol

variable [Scale]

/-! ## Basics and existence of paths -/

@[expose] public section

variable {a b s t : 𝓡} {I J : Set 𝓡} {K M ε : ℝ}
variable {u v : 𝓡 → AsymptoticVector3 → AsymptoticVector3}

section General

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  {w : 𝓡 → X → X}

theorem LinStable.between (h : LinStable w a b M) (h' : LinStable w b a M)
    (hs : s ∈ uIcc a b) (ht : t ∈ uIcc a b) :
    LinStable w s t M := by
  have d : t ∈ uIcc a s ∪ uIcc s b := uIcc_subset_uIcc_union_uIcc ht
  rcases d with g | g
  · exact (h'.right ((uIcc_comm a b).le hs)).left ((uIcc_comm a s).le g)
  · exact (h.right hs).left g

end General

variable {x : CCurve AsymptoticVector3} {y : 𝓡 → AsymptoticVector3}

namespace CVehicle

theorem mono (h : CVehicle I v K) (s : J ⊆ I) : CVehicle J v K where
  ni := h.ni.mono (prod_mono s .rfl)
  ni_d := h.ni_d.mono (prod_mono (prod_mono s .rfl) .rfl)
  value ht := h.value (s ht)
  d ht := h.d (s ht)
  quad ht := h.quad (s ht)
  d_lip ht := h.d_lip (s ht)

theorem lip (h : CVehicle I v K) (ht : t ∈ I) (z w : AsymptoticVector3) :
    ‖v t z - v t w‖ ≤ K * ‖z - w‖ := by
  have k := (norm_nonneg _).trans (h.value ht z)
  rcases le_total 1 ‖z - w‖ with far | near
  · refine le_trans ?_ (le_mul_of_one_le_right k far)
    exact um_sub (h.value ht z) (h.value ht w)
  · have q : ‖z - w‖ ^ 2 ≤ ‖z - w‖ := by
      rw [sq]
      exact mul_le_of_le_one_right (norm_nonneg _) near
    exact um_pass ((h.quad ht w z).trans (mul_le_mul_of_nonneg_left q k)) (h.d ht w _)

theorem drift [hI : OrdConnected I] (h : CVehicle I v K)
    (hx : x.Tracks I ε v) (he : ε ≤ K) (ht : t ∈ I) (hs : s ∈ I) :
    ‖x t - x s‖ ≤ K * ‖t - s‖ := by
  rw [mul_comm]
  have sub := hI.uIcc_subset hs ht
  have g := hx.mono sub
  refine g.ni.norm_sub_le' g.deriv ?_
  intro r hr
  exact um_pass ((g.err _ hr).trans he) (h.value (sub hr) _)

theorem ni_clin (h : CVehicle I v K) (n : NearlyInternalOn y I) :
    NearlyInternalOn (Function.uncurry (clin v y)) (I ×ˢ univ) :=
  h.ni_d.comp ((NearlyInternalOn.id.fst.prod
    (n.comp NearlyInternalOn.id.fst (fun _ hp => hp.1))).prod NearlyInternalOn.id.snd)
    (fun _ hp => ⟨⟨hp.1, trivial⟩, trivial⟩)

end CVehicle

theorem CCurve.Calm.stable (h : x.Calm I 0 v M) (hM : 0 ≤ M)
    (ni : NearlyInternalOn (Function.uncurry (clin v x)) (I ×ˢ univ))
    (sub : uIcc a b ⊆ I) :
    LinStable (clin v x) a b M where
  nonneg := hM
  ni := ni.mono (prod_mono sub .rfl)
  linear _ _ := ⟨_, rfl⟩
  bound s hs t ht _ hy := by
    have ht' := uIcc_subset_uIcc_right hs ht
    have l := (CTraj.driven hy (ni.mono (prod_mono ((uIcc_subset_uIcc hs ht').trans sub)
      .rfl))).linearizes
    have g := h s (sub hs) t (sub ht') _ l
    exact g

theorem CCurve.calm_of_stable (h : LinStable (clin v x) a b M)
    (h' : LinStable (clin v x) b a M) :
    x.Calm (uIcc a b) 0 v M :=
  fun _ hs _ ht _ hy => (LinStable.between h h' hs ht).end_bound hy.tracks.traj

namespace CVehicle

private theorem extend_right (h : CVehicle (uIcc a b) v K)
    (ht : t ∈ uIcc a b) (hy : CTraj v y (uIcc a t)) :
    ∃ z, CTraj v z (uIcc a b) ∧ EqOn z y (uIcc a t) := by
  have h' := h.mono (uIcc_subset_uIcc_right ht)
  obtain ⟨q, hq, e⟩ := NearlyInternalOn.exists_traj h'.ni (fun _ => h'.value) (y t)
  obtain ⟨z, hz, e, _⟩ := hy.splice hq ht e.symm
  exact ⟨z, hz, e⟩

theorem extend (h : CVehicle (uIcc a b) v K)
    (hs : s ∈ uIcc a b) (ht : t ∈ uIcc a b)
    (hy : CTraj v y (uIcc s t)) :
    ∃ x : CCurve AsymptoticVector3, x.Tracks (uIcc a b) 0 v ∧ EqOn x y (uIcc s t) := by
  wlog hst : t ∈ uIcc s b generalizing s t
  · rw [uIcc_comm s t] at hy ⊢
    apply this ht hs hy
    have d : t ∈ uIcc a s ∨ t ∈ uIcc s b := uIcc_subset_uIcc_union_uIcc ht
    have d' : s ∈ uIcc a t ∨ s ∈ uIcc t b := uIcc_subset_uIcc_union_uIcc hs
    rcases d' with l | r
    · rw [eq_of_mem_uIcc_of_mem_uIcc' l (d.resolve_right hst)]
      exact left_mem_uIcc
    · exact r
  obtain ⟨y', hy', e⟩ := (h.mono (uIcc_subset_uIcc_right hs)).extend_right hst hy
  rw [uIcc_comm] at hy'
  rw [uIcc_comm a b] at h hs ⊢
  obtain ⟨y'', hy'', f⟩ := h.extend_right hs hy'
  rw [uIcc_comm] at f
  exact ⟨_, CTraj.driven hy'' h.ni, (f.mono (uIcc_subset_uIcc_left hst)).trans e⟩

theorem through (h : CVehicle (uIcc a b) v K)
    (ht : t ∈ uIcc a b) (z : AsymptoticVector3) :
    ∃ x : CCurve AsymptoticVector3, x.Tracks (uIcc a b) 0 v ∧ x t = z := by
  obtain ⟨x, hx, e⟩ := h.extend ht ht (cTraj_self (y := fun _ => z))
  exact ⟨x, hx, e left_mem_uIcc⟩

end CVehicle

/-! ## Quantitative shadowing -/

/-- The estimates for shadowing a guide path `y` with guide field `u`. -/
structure CCurve.Shadows (x : CCurve AsymptoticVector3) (I : Set 𝓡) (ε : ℝ)
    (v : 𝓡 → AsymptoticVector3 → AsymptoticVector3) (y : 𝓡 → AsymptoticVector3)
      (u : 𝓡 → AsymptoticVector3 → AsymptoticVector3) (K M : ℝ) : Prop where
  near : ∀ t ∈ I, ‖x t - y t‖ ≤ M * ε
  calm : x.Calm I ε v M
  factor : ∀ ⦃s t⦄, s ∈ I → t ∈ I → ∀ ⦃g⦄, K * M ^ 3 * ε ≤ g →
    (∀ z, ‖cflow (clin u y) s t z‖ ≤ g * ‖z‖) → x.Factor s t ε v g

/-- A relative error small enough still allows the sharp endpoint estimate. -/
theorem CCurve.Linearizes.bound_sharp {A : 𝓡 → AsymptoticVector3 → AsymptoticVector3} {g : ℝ}
    (h : x.Linearizes (uIcc a b) ε A) (hs : LinStable A a b M)
    (time : ‖b - a‖ ≤ 1) (he : 0 ≤ ε) (small : M * ε < 1) (pay : M ^ 2 * ε ≤ g)
    (sharp : ∀ z, ‖cflow A a b z‖ ≤ g * ‖z‖) :
    ‖x b‖ ≤ g * ‖x a‖ := by
  have m := hs.nonneg
  have low := (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left m time) he).trans_lt small
  let f t := x.d t - A t (x t)
  have d t (ht : t ∈ uIcc a b) : HasDerivWithinAt x (A t (x t) + f t) (uIcc a b) t := by
    simpa [f] using h.deriv t ht
  -- First a coarse bound throughout, by absorbing the relative error.
  have coarse t (ht : t ∈ uIcc a b) : ‖x t‖ ≤ M * ‖x a‖ := by
    simpa [mul_nonneg m (norm_nonneg (x a))] using hs.absorb h.ni d he low (le_refl 0)
      (fun r hr => le_max_of_le_right (h.err r hr)) t ht
  -- Then use Duhamel again to bound the *error*.
  refine um_pass ((hs.error h.ni d
    (fun r hr => (h.err r hr).trans (mul_le_mul_of_nonneg_left (coarse r hr) he))).trans ?_)
    (sharp _)
  rw [← mul_assoc ε, mul_comm ε M, ← mul_assoc M _ ‖x a‖, ← mul_assoc M M, ← sq]
  exact (mul_le_of_le_one_left (by positivity) time).trans
    (mul_le_mul_of_nonneg_right pay (norm_nonneg _))

-- The path estimate itself, using local absorption with an IVT bootstrap.
private theorem CVehicle.shadow_path (h : CVehicle (uIcc a b) v K)
    (hy : CTraj u y (uIcc a b)) (stable : LinStable (clin u y) a b M)
    (gap : ∀ t ∈ uIcc a b, VGap u v ε t (y t))
    (time : ‖b - a‖ ≤ 1) (hK : 1 ≤ K) (hM : 1 ≤ M)
    (small : K * M ^ 2 * ε < 1)
    (hx : x.Tracks (uIcc a b) ε v) (meet : ‖x a - y a‖ ≤ ε) :
    ‖x b - y b‖ ≤ M * ε := by
  have ke := zero_lt_one.trans_le hK
  have me := zero_lt_one.trans_le hM
  have e := (norm_nonneg _).trans meet
  have bound : M * ε < 1 / (M * K) := by
    rw [lt_div_iff₀ (mul_pos me ke),
      show M * ε * (M * K) = K * M ^ 2 * ε by ring]
    exact small
  obtain ⟨R, hr, hr'⟩ := exists_between bound
  have rn := (mul_nonneg me.le e).trans_lt hr
  have d : ε ≤ K * R :=
    (le_mul_of_one_le_left e hM).trans <| hr.le.trans (le_mul_of_one_le_left rn.le hK)
  have low : M * (K * R) < 1 := by
    rw [← mul_assoc, mul_comm]
    exact (lt_div_iff₀ (mul_pos me ke)).mp hr'

  have gain := mul_le_of_le_one_left me.le time
  have cap := max_le (mul_le_mul_of_nonneg_left meet me.le)
    (mul_le_mul_of_nonneg_right gain e)
  refine (stable.absorb_local
    (f := fun t => x.d t - u t (y t) - clin u y t (x t - y t))
    (hx.ni.sub hy.ni) ?_ (e.trans d)
    ((mul_le_mul_of_nonneg_right gain (e.trans d)).trans_lt low)
    e ?_ (cap.trans_lt hr) b right_mem_uIcc).trans cap
  · intro t ht
    rw [add_sub_cancel]
    exact (hx.deriv t ht).sub (hy.deriv t ht)
  · intro t ht near
    -- Pay for derivative gap at y, then quadratic vehicle remainder,
    -- then the two absolute errors.
    have g := (gap t ht).symm
    refine um_trans ?_ (le_max_of_le_right ((g.weaken d).lin _))
    have q := h.quad ht (y t) (x t)
    rw [sq, ← mul_assoc] at q
    refine um_trans ?_ (le_max_of_le_right
      (q.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left near ke.le)
        (norm_nonneg _))))
    rw [sub_sub_sub_comm]
    exact le_max_of_le_left (um_sub (hx.err t ht) (gap t ht).1)

/-- Shadow a path of the guide field `u` by any path tracking a vehicle
`v`. Existence along `v` is separate; see `CVehicle.through`. The guide
has growth bound M in both time directions. Compare velocities just
on the guide path. -/
theorem CVehicle.shadow
    (h : CVehicle (uIcc a b) v K)
    (hy : CTraj u y (uIcc a b))
    (stable : LinStable (clin u y) a b M)
    (rev : LinStable (clin u y) b a M)
    (gap : ∀ t ∈ uIcc a b, VGap u v ε t (y t))
    (time : ‖b - a‖ ≤ 1) (hK : 1 ≤ K) (hM : 1 ≤ M)
    (small : K * M ^ 2 * ε < 1)
    [hJ : OrdConnected J] (sub : J ⊆ uIcc a b) (hx : x.Tracks J ε v)
    (hs : s ∈ J) (meet : ‖x s - y s‖ ≤ ε) :
    x.Shadows J ε v y u K M := by
  have ke := zero_le_one.trans hK
  have me := zero_le_one.trans hM
  have e := (norm_nonneg _).trans meet
  have stable' := fun {r t} (hr : r ∈ J) (ht : t ∈ J) =>
    LinStable.between stable rev (sub hr) (sub ht)
  have time' := fun {r t} (hr : r ∈ J) (ht : t ∈ J) =>
    (col_span ((hJ.uIcc_subset hr ht).trans sub)).trans time

  -- First shadowing to order zero.
  have near t (ht : t ∈ J) : ‖x t - y t‖ ≤ M * ε :=
    let seg' := (hJ.uIcc_subset hs ht).trans sub
    (h.mono seg').shadow_path (hy.mono seg') (stable' hs ht) (fun _ hr => gap _ (seg' hr))
      (time' hs ht) hK hM small (hx.mono (hJ.uIcc_subset hs ht)) meet

  -- Then transfer factors from guide variations, since now
  -- the two variation equations are close.
  have transfer {r t} (hr : r ∈ J) (ht : t ∈ J) {g} (pay : K * M ^ 3 * ε ≤ g)
      (sharp : ∀ z, ‖cflow (clin u y) r t z‖ ≤ g * ‖z‖) : x.Factor r t ε v g := by
    have high : ε ≤ K * (M * ε) := (le_mul_of_one_le_left e hM).trans
      (le_mul_of_one_le_left (mul_nonneg me e) hK)
    intro z hz
    refine CCurve.Linearizes.bound_sharp ?_ (stable' hr ht) (time' hr ht) (e.trans high)
      (by convert small using 1; ring) (by convert pay using 1; ring) sharp
    refine ⟨hz.toReg, fun q hq => um_trans ((hz.weaken high).err q hq) ?_⟩
    have hj := hJ.uIcc_subset hr ht hq
    refine um_trans ?_ (((gap q (sub hj)).symm.weaken high).lin _)
    exact (h.d_lip (sub hj) _ _ _).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (near q hj) ke) (norm_nonneg _))
  have pay : K * M ^ 3 * ε ≤ M := by
    rw [show K * M ^ 3 * ε = K * M ^ 2 * ε * M by ring]
    exact mul_le_of_le_one_left me small.le
  exact ⟨near, fun _ hr _ ht _ h => transfer hr ht pay (stable' hr ht).cflow_bound h, @transfer⟩

theorem CVehicle.shadow_calm
    (h : CVehicle (uIcc a b) v K)
    {y : CCurve AsymptoticVector3} (hy : y.Tracks (uIcc a b) 0 v)
    (calm : y.Calm (uIcc a b) 0 v M)
    (time : ‖b - a‖ ≤ 1) (hK : 1 ≤ K) (hM : 1 ≤ M)
    (small : K * M ^ 2 * ε < 1)
    [hJ : OrdConnected J] (sub : J ⊆ uIcc a b) (hx : x.Tracks J ε v)
    (hs : s ∈ J) (meet : ‖x s - y s‖ ≤ ε) :
    x.Shadows J ε v y v K M := by
  have m := zero_le_one.trans hM
  have n := h.ni_clin hy.ni
  exact h.shadow hy.traj (calm.stable m n .rfl) (calm.stable m n (uIcc_comm b a).le)
    (fun _ _ => VGap.refl ((norm_nonneg _).trans meet))
    time hK hM small sub hx hs meet

end

/-! ## Log-growth with a free gauge

A `CTrail` carries the variation in the form exp(h)y (only formally;
y is vector-valued). Local estimates via the derivative `charge` of
its log-size `amount`. Stability of ordinary variations controls
these variations too; see the trick at `unwind`. -/

@[expose] public section

namespace CTrail

variable {I J : Set 𝓡} {p q : CTrail} {a b c : 𝓡}
variable {v : 𝓡 → AsymptoticVector3 → AsymptoticVector3} {ε M B : ℝ}

def charge (p : CTrail) (t : 𝓡) : 𝓡 :=
  p.y t ⬝ᵥ (p.y.d t + p.h.d t • p.y t) / (p.y t ⬝ᵥ p.y t)

theorem ni_amount (hy : NearlyInternalOn p.y I)
    (hh : NearlyInternalOn p.h I) (hne : ∀ t ∈ I, p.y t ≠ 0) :
    NearlyInternalOn p.amount I :=
  hh.add (((hy.dot hy).clog (fun t ht => (asymptoticVector_dot_self_pos (hne t ht)).ne')).div
    (NearlyInternalOn.const _) (fun _ _ => two_ne_zero))

theorem deriv_amount {t : 𝓡}
    (dy : HasDerivWithinAt p.y (p.y.d t) I t)
    (dh : HasDerivWithinAt p.h (p.h.d t) I t)
    (hne : p.y t ≠ 0) :
    HasDerivWithinAt p.amount (p.charge t) I t := by
  have de : HasDerivWithinAt (fun t => p.y t ⬝ᵥ p.y t)
      (p.y t ⬝ᵥ p.y.d t + p.y.d t ⬝ᵥ p.y t) I t :=
    dotBiLinear.hasDerivWithinAt_of_bilinear dy dy
  have nz := (asymptoticVector_dot_self_pos hne).ne'
  have d := (hasDerivAt_clog nz).comp_hasDerivWithinAt_of_eq t de rfl
  refine (dh.add (d.div_const 2)).congr_deriv ?_
  rw [dotProduct_comm (p.y.d t), charge, dotProduct_add, dotProduct_smul, smul_eq_mul]
  field_simp
  ring

theorem charge_le {t : 𝓡} (hne : p.y t ≠ 0)
    (he : ‖p.y.d t + p.h.d t • p.y t‖ ≤ M * ‖p.y t‖) :
    ‖p.charge t‖ ≤ M := by
  rw [charge, norm_div, norm_dotProduct_self]
  refine (div_le_iff₀ (pow_pos (norm_pos_iff.mpr hne) _)).mpr ?_
  exact le_trans (norm_dotProduct_le ..)
    ((mul_le_mul_of_nonneg_left he (norm_nonneg _)).trans_eq (by ring))

theorem amount_sub_le (p : CTrail) (t : 𝓡) :
    ‖p.amount t - p.h t‖ ≤ 1 := by
  rw [amount, add_sub_cancel_left, norm_div, norm_ofNat_col, div_one]
  exact norm_clog_le _

theorem amount_sub_le_iff (hb : 1 ≤ B) :
    ‖p.amount b - p.amount a‖ ≤ B ↔ ‖p.h b - p.h a‖ ≤ B := by
  have l := (amount_sub_le p b).trans hb
  have r := (amount_sub_le p a).trans hb
  constructor
  · exact fun h => um_trans (um_symm l) (um_trans h r)
  · exact fun h => um_trans l (um_trans' h r)

theorem Bill.mono (h : p.Bill I B) (s : J ⊆ I) :
    p.Bill J B :=
  fun _ ha _ hb => h _ (s ha) _ (s hb)

theorem Bill.weaken (h : p.Bill I B) (le : B ≤ M) :
    p.Bill I M :=
  fun _ ha _ hb => (h _ ha _ hb).trans le

theorem Bill.of_gauge (h : p.Bill I B) (hb : 1 ≤ B) (e : q.h = p.h) :
    q.Bill I B :=
  fun _ ha _ hb' => (amount_sub_le_iff hb).mpr <| e.symm ▸
    (amount_sub_le_iff hb).mp (h _ ha _ hb')

theorem Bill.union (h : p.Bill I B) (g : p.Bill J B) (hne : (I ∩ J).Nonempty) :
    p.Bill (I ∪ J) B := by
  obtain ⟨_, hi, hj⟩ := hne
  rintro _ (ha | ha) _ (hb | hb)
  · exact h _ ha _ hb
  · exact um_trans (g _ hj _ hb) (h _ ha _ hi)
  · exact um_trans (h _ hi _ hb) (g _ ha _ hj)
  · exact g _ ha _ hb

theorem Bill.append (h : p.Bill (uIcc a b) B) (g : p.Bill (uIcc b c) B) :
    p.Bill (uIcc a c) B :=
  (h.union g ⟨b, right_mem_uIcc, left_mem_uIcc⟩).mono uIcc_subset_uIcc_union_uIcc

/-- Removing the gauge. If $h \le H$ then $\exp(h-H)y$ solves
the ordinary variation problem with the same relative error. -/
def unwind (p : CTrail) (H : 𝓡) : CCurve AsymptoticVector3 where
  val t := cexp (p.h t - H) • p.y t
  d t := cexp (p.h t - H) • (p.y.d t + p.h.d t • p.y t)

theorem Along.unwind (h : p.Along I ε v) {H : 𝓡}
    (high : ∀ t ∈ I, p.h t ≤ H) :
    (p.unwind H).Linearizes I ε (clin v p.x) := by
  have ok := fun t ht => ExpOK.of_nonpos (sub_nonpos.mpr (high t ht))
  have n := (h.h_reg.ni.sub (NearlyInternalOn.const H)).cexp ok
  refine ⟨⟨n.smul h.y_reg.ni, n.smul (h.y_reg.ni_d.add (h.h_reg.ni_d.smul h.y_reg.ni)),
    fun t ht => ?_⟩, fun t ht => ?_⟩
  · have d := (hasDerivAt_cexp (ok t ht)).comp_hasDerivWithinAt_of_eq t
      ((h.h_reg.deriv t ht).sub_const H) rfl
    exact (d.smul (h.y_reg.deriv t ht)).congr_deriv (by
      simp only [CTrail.unwind, Function.comp_apply, smul_add, mul_smul])
  · simp only [CTrail.unwind, clin, map_smul, ← smul_sub, norm_smul]
    rw [mul_left_comm ε]
    exact mul_le_mul_of_nonneg_left (h.err t ht) (norm_nonneg _)

-- On a calm path we may unwind the gauge and retain the log growth.
private theorem Along.realize (h : p.Along (uIcc a b) ε v)
    (calm : p.x.Calm (uIcc a b) ε v M) :
    ∃ y : CCurve AsymptoticVector3, y.Linearizes (uIcc a b) ε (clin v p.x) ∧ y a ≠ 0 ∧ y b ≠ 0 ∧
      p.amount b - p.amount a = clog (clen (y b)) - clog (clen (y a)) := by
  obtain ⟨t, ht, m⟩ := kSet_uIcc.exists_isMaxOn nonempty_uIcc h.h_reg.ni
  let y := p.unwind (p.h t)
  have L : y.Linearizes (uIcc a b) ε (clin v p.x) := h.unwind fun _ hs => m hs
  have nz s (hs : s ∈ uIcc a b) : y s ≠ 0 := by
    -- If zero anywhere, would vanish also at the peak.
    intro e
    have k := calm s hs t ht _ (L.mono (uIcc_subset_uIcc hs ht))
    have peak : y t = p.y t := by simp [y, CTrail.unwind]
    rw [peak, e, norm_zero, mul_zero] at k
    exact h.ne t ht (norm_le_zero_iff.mp k)
  refine ⟨y, L, nz a left_mem_uIcc, nz b right_mem_uIcc, ?_⟩
  have amount (s) (hs : s ∈ uIcc a b) : p.amount s = p.h t + clog (clen (y s)) := by
    have ne : clen (p.y s) ≠ 0 := (clen_pos.mpr (h.ne s hs)).ne'
    have z : cexp (p.h s - p.h t) ≠ 0 := by
      intro e; exact nz s hs (by simp [y, CTrail.unwind, e])
    simp only [y, CTrail.amount, CTrail.unwind]
    rw [← sq_clen, sq, clog_mul ne ne, clen_smul, abs_of_nonneg (cexp_nonneg _),
      clog_mul z ne, clog_cexp_of_ne_zero (ExpOK.of_nonpos (sub_nonpos.mpr (m hs))) z]
    ring
  rw [amount b right_mem_uIcc, amount a left_mem_uIcc, add_sub_add_left_eq_sub]

/-- Calm paths control log-growth. -/
theorem Along.bill [hI : OrdConnected I] (h : p.Along I ε v)
    (calm : p.x.Calm I ε v M) :
    p.Bill I 1 := by
  intro a ha b hb
  have sub := hI.uIcc_subset ha hb
  obtain ⟨_, _, _, _, eq⟩ := (h.mono sub).realize (calm.mono sub)
  rw [eq]
  exact um_sub (norm_clog_le _) (norm_clog_le _)

/-- A sharp forward factor translates to a log-growth bound. -/
theorem Along.cost (h : p.Along (uIcc a b) ε v)
    (calm : p.x.Calm (uIcc a b) ε v M) {g : ℝ}
    (factor : p.x.Factor a b ε v g) {C : 𝓡} (pos : 0 < C) (room : g < ‖C‖) :
    p.amount b - p.amount a ≤ clog C := by
  obtain ⟨y, L, ha, hb, eq⟩ := h.realize calm
  rw [eq, sub_le_iff_le_add, ← clog_mul pos.ne' (clen_pos.mpr ha).ne']
  refine clog_le_clog (clen_pos.mpr hb) (col_lt (mul_nonneg pos.le (clen_nonneg _)) ?_).le
  rw [norm_mul, norm_clen, norm_clen]
  exact (factor L).trans_lt (mul_lt_mul_of_pos_right room (norm_pos_iff.mpr ha))

end CTrail

end

/-! ## Transport of masks

Labels at a point come from trajectories through that point and their
initial labels. Pull back the initial labels by actual flows of a
representative field, and show those continuous functions descend to
a possible label. Then use IVT to control increments. -/

open scoped ContDiff

variable {I : Set 𝓡} {v : 𝓡 → AsymptoticVector3 → AsymptoticVector3} {K : ℝ}

local notation "V" => (Fin 3 → ℝ)

private theorem complete_rep (h : CVehicle I v K) :
    ∃ w : ℕ → ℝ → V → V, (∀ i, CompleteVelocity ∞ (w i) univ) ∧
      RepOn (fun i => Function.uncurry (w i)) (Function.uncurry v) (I ×ˢ univ) := by
  obtain ⟨W, r, d⟩ := NearlyInternalOn.exists_smooth h.ni
  -- Truncate large outputs so that each smooth field is complete.
  let η i : ContDiffBump (0 : V) :=
    ⟨scalePower K i, scalePower K i + 1, scalePower_pos _ _, lt_add_one _⟩
  refine ⟨fun i t x => η i (W i (t, x)) • W i (t, x), fun i => ?_, fun A a ha ra => ?_⟩
  · refine CompleteVelocity.of_bounded (C := (η i).rOut) (nat_le_infty 1) le_rfl ordConnected_univ
      (cxOn_of_contDiff (((η i).contDiff.comp (d i)).smul (d i))) (fun t _ x => ?_)
    dsimp only
    rcases le_total (η i).rOut ‖W i (t, x)‖ with l | l
    · rw [(η i).zero_of_le_dist (by rwa [dist_zero_right]), zero_smul, norm_zero]
      exact (η i).rOut_pos.le
    · rw [norm_smul, Real.norm_of_nonneg (η i).nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg _) (η i).le_one).trans l
  · have y := r ha ra
    refine y.congr ((y.eventually_lt ((h.value ha.1 _).trans_lt
      ((lt_add_one K).trans_le (Real.add_one_le_exp K)))).mono (fun i li => ?_))
    have e : η i (W i (A i)) = 1 :=
      (η i).one_of_mem_closedBall (mem_closedBall_zero_iff.mpr li.le)
    simp [Function.uncurry, e]

variable {a b s t : 𝓡} {w : ℕ → ℝ → V → V}

private theorem descend (h : CVehicle (uIcc a b) v K)
    (vc : ∀ i, CompleteVelocity ∞ (w i) univ)
    (rep : RepOn (fun i => Function.uncurry (w i))
      (Function.uncurry v) (uIcc a b ×ˢ univ))
    (hs : s ∈ uIcc a b) (ht : t ∈ uIcc a b)
    {z : AsymptoticVector3} {S T Z} (rs : Represents S s)
      (rt : Represents T t) (rz : Represents Z z) :
    ∃ x : CCurve AsymptoticVector3, x.Tracks (uIcc a b) 0 v ∧ x s = z ∧
      Represents (fun i => flow (w i) (S i) (T i) (Z i)) (x t) := by
  have seg := uIcc_subset_uIcc hs ht
  have arc' := HyperArc.of_flow (v := v) (holds_of_all vc)
    (fun _ _ hx => rep ⟨seg hx.1, hx.2⟩) rs rt rz
  obtain ⟨y, hy, ey, shadow⟩ := arc'.descend (C := max (K * ‖t - s‖) ‖z‖) (by
    intro r hr y hy ey
    have sub := uIcc_subset_uIcc_left hr
    have H := h.mono (sub.trans seg)
    have k := (norm_nonneg _).trans (h.value hs z)
    have d := H.drift (CTraj.driven hy H.ni) k right_mem_uIcc left_mem_uIcc
    rw [← ey]
    exact um_pass (le_max_of_le_left (d.trans
      (mul_le_mul_of_nonneg_left (col_step hr) k))) (le_max_right ..))
  obtain ⟨x, hx, e⟩ := h.extend hs ht hy
  exact ⟨x, hx, (e left_mem_uIcc).trans ey, (e right_mem_uIcc).symm ▸
    shadow (holds_of_all (fun _ => right_mem_uIcc)) rt⟩

-- An IVT argument on representatives. If every representative-level value
-- descends to some scalar in a set containing no interval, then they all
-- descend to the same scalar.
private theorem total_descent
    {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    [∀ i, NormedAddCommGroup (X₀ i)] [∀ i, NormedSpace ℝ (X₀ i)] [ModelNorm X X₀]
    {F : ∀ i, X₀ i → ℝ} (cont : ∀ i, Continuous (F i))
    (x : X) (D : Set 𝓡)
    (sparse : ∀ a ∈ D, ∀ b ∈ D, a < b → ∃ c ∈ Ioo a b, c ∉ D)
    (desc : ∀ p, Represents p x → ∃ a ∈ D, Represents (fun i => F i (p i)) a) :
    ∃ a ∈ D, ∀ p, Represents p x → Represents (fun i => F i (p i)) a := by
  have mono (p q) (hp : Represents p x) (hq : Represents q x) (a b) (ha : a ∈ D) (hb : b ∈ D)
      (ra : Represents (fun i => F i (p i)) a) (rb : Represents (fun i => F i (q i)) b) :
      b ≤ a := by
    by_contra! lt
    obtain ⟨c, ⟨ca, cb⟩, miss⟩ := sparse a ha b hb lt
    obtain ⟨r, rc⟩ := exists_represents c
    have ev : Ev i, ∃ t ∈ uIcc (0 : ℝ) 1, F i (p i + t • (q i - p i)) = r i := by
      refine ((ra.lt rc ca).and (rc.lt rb cb)).mono ?_
      intro i hi
      have h : Continuous (fun t : ℝ => F i (p i + t • (q i - p i))) :=
        (cont i).comp (by fun_prop)
      exact intermediate_value_uIcc h.continuousOn (by
        simpa using mem_uIcc_of_le hi.1.le hi.2.le)
    nonstandard at ev
    obtain ⟨T, hT, e⟩ := ev
    obtain ⟨t, _, rt⟩ := HyperArc.represent Represents.zero Represents.one hT
    have rep := hp.add (rt.smul (hq.sub hp))
    rw [sub_self, smul_zero, add_zero] at rep
    obtain ⟨c', hc', rc'⟩ := desc _ rep
    exact miss ((rc'.congr e).eq rc ▸ hc')
  obtain ⟨p, hp⟩ := exists_represents x
  obtain ⟨a, ha, ra⟩ := desc p hp
  refine ⟨a, ha, fun q hq => ?_⟩
  obtain ⟨b, hb, rb⟩ := desc q hq
  rwa [le_antisymm (mono q p hq hp b a hb ha rb ra) (mono p q hp hq a b ha hb ra rb)]

variable {i : 𝓡} {f F : 𝓡 → AsymptoticVector3 → 𝓡}

private structure Setup (a b i : 𝓡) (v : 𝓡 → AsymptoticVector3 → AsymptoticVector3)
    (f : 𝓡 → AsymptoticVector3 → 𝓡) (K : ℝ) :
    Prop where
  veh : CVehicle (uIcc a b) v K
  cost : 1 ≤ K
  time : ‖b - a‖ ≤ 1
  start : i ∈ uIcc a b
  seed : CMask {i} f K
  calm : ∀ x : CCurve AsymptoticVector3, x.Tracks (uIcc a b) 0 v →
    f i (x i) ∈ Ioo 0 1 → x.Calm (uIcc a b) 0 v K

private lemma range_le_one {u v : 𝓡} (hu : u ∈ Icc 0 1) (hv : v ∈ Icc 0 1) :
    ‖u - v‖ ≤ 1 :=
  um_sub (col_unit_le hu) (col_unit_le hv)

/-- For a nearly internal function with endpoints in [0,1], to bound its change,
it suffices to control oscillation about any point where it meets (0,1). -/
public theorem band_osc (g : 𝓡 → 𝓡) (ni : NearlyInternalOn g (uIcc s t))
    (gs : g s ∈ Icc 0 1) (gt : g t ∈ Icc 0 1) {C : ℝ} (hc : 0 ≤ C)
    (meet : ∀ r ∈ uIcc s t, g r ∈ Ioo 0 1 → ∀ q ∈ uIcc s t, ‖g q - g r‖ ≤ C) :
    ‖g t - g s‖ ≤ C := by
  rcases eq_or_ne (g t) (g s) with e | e
  · simpa [e]
  obtain ⟨c, lc, uc⟩ := exists_between (min_lt_max.mpr e.symm)
  obtain ⟨r, hr, rfl⟩ := ni.ivt (show c ∈ _ from ⟨lc.le, uc.le⟩)
  have m := meet r hr ⟨(le_min gs.1 gt.1).trans_lt lc, uc.trans_le (max_le gs.2 gt.2)⟩
  exact um_trans' (m t right_mem_uIcc) (m s left_mem_uIcc)

namespace Setup

variable (h : Setup a b i v f K)
include h

private theorem nonneg : 0 ≤ K := zero_le_one.trans h.cost

variable {x y : CCurve AsymptoticVector3}

-- Stability near a trajectory whose label lies in (0, 1).
private theorem compare (hx : x.Tracks (uIcc a b) 0 v) (hy : y.Tracks (uIcc a b) 0 v)
    (band : f i (y i) ∈ Ioo 0 1) (ht : t ∈ uIcc a b) :
    ‖f i (x i) - f i (y i)‖ ≤ K ^ 3 * ‖x t - y t‖ := by
  rcases le_or_gt 1 (K ^ 3 * ‖x t - y t‖) with far | close
  · exact (range_le_one (h.seed.range rfl _) (h.seed.range rfl _)).trans far
  rw [pow_succ'] at close
  have near := (h.veh.shadow_calm hy (h.calm _ hy band)
    h.time h.cost h.cost close .rfl (hx.weaken (norm_nonneg _)) ht le_rfl).near i h.start
  calc
    _ ≤ K * ‖x i - y i‖ := by simpa using h.seed.lip rfl rfl (x i) (y i)
    _ ≤ K * (K * ‖x t - y t‖) := mul_le_mul_of_nonneg_left near h.nonneg
    _ ≤ _ := by
      rw [← mul_assoc, ← sq]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.cost (by decide)) (norm_nonneg _)

omit h in
private def labels (a b i : 𝓡) (v : 𝓡 → AsymptoticVector3 → AsymptoticVector3)
    (f : 𝓡 → AsymptoticVector3 → 𝓡)
    (t : 𝓡) (z : AsymptoticVector3) : Set 𝓡 :=
  {r | ∃ x : CCurve AsymptoticVector3, x.Tracks (uIcc a b) 0 v ∧ x t = z ∧ f i (x i) = r}

private theorem sparse (ht : t ∈ uIcc a b) (z : AsymptoticVector3) :
    ∀ r ∈ labels a b i v f t z, ∀ s ∈ labels a b i v f t z, r < s →
      ∃ c ∈ Ioo r s, c ∉ labels a b i v f t z := by
  rintro _ ⟨x, hx, ex, rfl⟩ _ ⟨y, _, _, rfl⟩ lt
  obtain ⟨c, hc, hc'⟩ := exists_between lt
  refine ⟨c, ⟨hc, hc'⟩, ?_⟩
  rintro ⟨w, hw, ew, rfl⟩
  have g := h.compare hx hw
    ⟨(h.seed.range rfl _).1.trans_lt hc, hc'.trans_le (h.seed.range rfl _).2⟩ ht
  rw [ex, ew, sub_self, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at g
  exact hc.ne g

private theorem construct :
    ∃ F : 𝓡 → AsymptoticVector3 → 𝓡, NearlyInternalOn (Function.uncurry F) (uIcc a b ×ˢ univ) ∧
      ∀ t ∈ uIcc a b, ∀ z, F t z ∈ labels a b i v f t z := by
  obtain ⟨w, vc, rep⟩ := complete_rep h.veh
  obtain ⟨g, rg, dg⟩ := NearlyInternalOn.exists_smooth h.seed.ni
  obtain ⟨A, ra⟩ := exists_represents i
  let G n (p : ℝ × V) := g n (A n, flow (w n) p.1 (A n) p.2)
  have cont (n) : Continuous (G n) :=
    (dg n).continuous.comp (continuous_const.prodMk
      (continuousOn_univ.mp ((vc n).continuousOn_flow continuousOn_fst
        continuousOn_const continuousOn_snd (mapsTo_univ ..) (mapsTo_univ ..))))

  have good (t) (ht : t ∈ uIcc a b) (z) :
      ∃ r ∈ labels a b i v f t z, ∀ p, Represents p (t, z) → Represents (fun n => G n (p n)) r := by
    refine total_descent cont _ _ (h.sparse ht z) (fun p rp => ?_)
    obtain ⟨x, hx, ex, rx⟩ := descend h.veh vc rep ht h.start rp.fst ra rp.snd
    exact ⟨_, ⟨x, hx, ex, rfl⟩, rg (show (i, x i) ∈ _ from ⟨rfl, trivial⟩) (ra.prod rx)⟩
  choose! F m r using good
  exact ⟨F, ⟨G, fun _ _ hp => r _ hp.1 _ _⟩, m⟩

variable (mem : ∀ t ∈ uIcc a b, ∀ z, F t z ∈ Setup.labels a b i v f t z)
  (ni : NearlyInternalOn (Function.uncurry F) (uIcc a b ×ˢ univ))
include mem

private theorem range (ht : t ∈ uIcc a b) (z) : F t z ∈ Icc 0 1 := by
  obtain ⟨x, _, _, e⟩ := mem t ht z
  exact e ▸ h.seed.range rfl _

include ni

/-- Label increment bound on a spacetime path. We need approximate shadowing
by a single trajectory in case the path meets the transition band. -/
private theorem along {ε : ℝ} (p : 𝓡 → 𝓡 × AsymptoticVector3)
    (np : NearlyInternalOn p (uIcc s t)) (time : ∀ r ∈ uIcc s t, (p r).1 ∈ uIcc a b)
    (he : 0 ≤ ε)
    (near : K * K ^ 2 * ε < 1 →
      ∀ r ∈ uIcc s t, ∀ y : CCurve AsymptoticVector3, y.Tracks (uIcc a b) 0 v →
        f i (y i) ∈ Ioo 0 1 → y (p r).1 = (p r).2 →
        ∀ q ∈ uIcc s t, ‖(p q).2 - y (p q).1‖ ≤ K * ε) :
    ‖F (p t).1 (p t).2 - F (p s).1 (p s).2‖ ≤ K ^ 4 * ε := by
  have k := h.nonneg
  have rs := h.range mem (time s left_mem_uIcc) (p s).2
  have rt := h.range mem (time t right_mem_uIcc) (p t).2
  rcases le_or_gt 1 (K ^ 3 * ε) with far | close
  · exact (range_le_one rt rs).trans <| far.trans <|
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.cost (by decide)) he
  refine band_osc (fun r => F (p r).1 (p r).2)
    (ni.comp np (fun _ hr => ⟨time _ hr, trivial⟩)) rs rt (by positivity) ?_
  intro r hr band q hq
  obtain ⟨y, hy, ey, fy⟩ := mem _ (time r hr) (p r).2
  obtain ⟨x, hx, ex, fx⟩ := mem _ (time q hq) (p q).2
  rw [← fy] at band
  rw [← fy, ← fx]
  refine (h.compare hx hy band (time q hq)).trans ?_
  rw [ex, show K ^ 4 = K ^ 3 * K from pow_succ _ _, mul_assoc]
  rw [pow_succ'] at close
  exact mul_le_mul_of_nonneg_left (near close r hr y hy band ey q hq) (by positivity)

private theorem drift {ε : ℝ}
    (sub : uIcc s t ⊆ uIcc a b) (hx : x.Tracks (uIcc s t) ε v) :
    ‖F t (x t) - F s (x s)‖ ≤ K ^ 4 * ε := by
  have e := (norm_nonneg _).trans (hx.err _ left_mem_uIcc)
  refine h.along mem ni (fun r => (r, x r)) (NearlyInternalOn.id.prod hx.ni) (fun _ hr => sub hr) e ?_
  intro small r hr y hy band ey
  exact (h.veh.shadow_calm hy (h.calm _ hy band) h.time h.cost h.cost small sub hx hr
    (by simpa [show y r = x r from ey])).near

private theorem lip (ht : t ∈ uIcc a b) (hs : s ∈ uIcc a b) (z w : AsymptoticVector3) :
    ‖F t z - F s w‖ ≤ K ^ 4 * max ‖t - s‖ ‖z - w‖ := by
  let p (r : 𝓡) := (s + r • (t - s), w + r • (z - w))
  have time r (hr : r ∈ uIcc (0 : 𝓡) 1) : (p r).1 ∈ uIcc s t := by
    rw [← segment_eq_uIcc, segment_eq_image']
    exact ⟨r, (uIcc_of_le zero_le_one).le hr, rfl⟩
  have time' r hr := uIcc_subset_uIcc hs ht (time r hr)
  rw [← show F (p 1).1 (p 1).2 - F (p 0).1 (p 0).2 = F t z - F s w by simp [p]]
  refine h.along mem ni (s := 0) (t := 1) p (by unfold p; fun_prop) time' (by positivity) ?_
  intro _ r hr y hy _ ey q hq
  refine um_trans ?_ ((h.veh.drift hy h.nonneg (time' r hr) (time' q hq)).trans
    (mul_le_mul_of_nonneg_left (le_max_of_le_left
      (col_span (uIcc_subset_uIcc (time q hq) (time r hr)))) h.nonneg))
  rw [ey, show (p q).2 - (p r).2 = (q - r) • (z - w) by simp [p, sub_smul]]
  have span : ‖q - r‖ ≤ 1 := um_sub (col_unit_le' hq) (col_unit_le' hr)
  exact (um_smul_left span (le_max_right ..)).trans (le_mul_of_one_le_left (by positivity) h.cost)

end Setup

@[expose] public section

/-- Coarse mask with quantitative approximate transport along disturbed
paths (hence exact transport along exact paths). -/
structure Carried (I : Set 𝓡) (v : 𝓡 → AsymptoticVector3 → AsymptoticVector3)
    (F : 𝓡 → AsymptoticVector3 → 𝓡) (K : ℝ) : Prop
    extends CMask I F K where
  drift {s t : 𝓡} {ε : ℝ} {x : CCurve AsymptoticVector3} :
    uIcc s t ⊆ I → x.Tracks (uIcc s t) ε v →
    ‖F t (x t) - F s (x s)‖ ≤ K * ε

theorem CVehicle.transport (h : CVehicle (uIcc a b) v K)
    (cost : 1 ≤ K) (time : ‖b - a‖ ≤ 1)
    (start : i ∈ uIcc a b) (seed : CMask {i} f K)
    (calm : ∀ x : CCurve AsymptoticVector3, x.Tracks (uIcc a b) 0 v →
      f i (x i) ∈ Ioo 0 1 → x.Calm (uIcc a b) 0 v K) :
    ∃ F, Carried (uIcc a b) v F (K ^ 4) ∧ F i = f i := by
  have s : Setup a b i v f K := ⟨h, cost, time, start, seed, calm⟩
  obtain ⟨F, n, m⟩ := s.construct
  refine ⟨F, ⟨⟨n, s.range m, s.lip m n⟩, s.drift m n⟩, ?_⟩
  funext z
  obtain ⟨x, _, rfl, e⟩ := m i start z
  exact e.symm

variable {M : ℝ}

theorem CMask.weaken (h : CMask I F K) (le : K ≤ M) : CMask I F M where
  ni := h.ni
  range := h.range
  lip ht hu z w := (h.lip ht hu z w).trans (mul_le_mul_of_nonneg_right le (by positivity))

theorem Carried.eq (h : Carried I v F K) {x : CCurve AsymptoticVector3}
    (sub : uIcc s t ⊆ I) (hx : x.Tracks (uIcc s t) 0 v) :
    F t (x t) = F s (x s) :=
  sub_eq_zero.mp (norm_le_zero_iff.mp ((h.drift sub hx).trans_eq (mul_zero _)))

end
end Trajectory

end

end OAI.Analysis.AsymptoticField
