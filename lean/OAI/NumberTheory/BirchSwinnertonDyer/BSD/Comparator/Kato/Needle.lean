module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Pass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.Speed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Flow
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Velocity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PadicLimit

/-!
# The −X/Y normalization

Lie scaling in the periods and the log. Both comparisons use chart coordinates.
-/

public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 35000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato
open Common BSDSpec.Kato
open Nat (Primes)

open Cubic Elliptic.Y Filter Topology
open scoped Classical

variable (W : WeierstrassCurve ℚ) [W.IsElliptic]

section
variable {K L : Type} [Field K] [Field L] [CharZero K] [CharZero L]
variable [DecidableEq K] [DecidableEq L]

/-- Field points in the cubic-group model. -/
def π : Points W K ≃+ (ec W).pts K := ofPt W (algebraMap ℚ K)

lemma natural (f : K →+* L) (P : Points W K) :
    π W (mapPoint f P) = (ec W).mapPts f.toRatAlgHom (π W P) :=
  (map_ofPt W f.toRatAlgHom P).symm

private lemma chart_on (P : Points W K) (x z : K)
    (hx : On (π W P) (-x) z) : chart P = some (x,z) := by
  cases P with
  | zero =>
    change On (π W 0) _ _ at hx
    rw [map_zero] at hx
    obtain ⟨a,b⟩ := hx.eq on_zero
    rw [neg_eq_zero.mp a,b]
    rfl
  | some u v h =>
    have e : π W (.some u v h) = aff W (algebraMap ℚ K) _ _ h.1 :=
      ofPt_some W (algebraMap ℚ K) _
    rw [e] at hx
    obtain ⟨j,k⟩ := hx.crossAff
    have hv : v ≠ 0 := by rintro rfl; simp at k
    have bz : 1/v = z := (div_eq_iff hv).mpr (by rw [mul_comm]; exact k)
    rw [chart,_root_.ite_eq_right hv,neg_div,div_eq_mul_one_div,bz,← j,neg_neg]

end

section

variable (E : EC ℚ) (K : Type) [Field K] [CharZero K]

def gauge : E.LieOver K ≃ₗ[K] K := by
  let b := E.lieBasisOver K E.readingBasis
  refine LinearEquiv.ofBijective (E.readingOver K)
    ⟨(injective_iff_map_eq_zero _).mpr (fun x => (E.readingOver_zero_iff K x).mp),
      fun a => ⟨a • b 0, ?_⟩⟩
  change b.coord 0 _ = _
  simp

lemma gauge_apply (v : E.LieOver K) :
    gauge E K v = E.readingOver K v := by rfl

lemma gauge_extend (v : E.Lie) :
    gauge E K (E.lieExtend K v) = (E.readingForm v : K) :=
  E.lieBasisOver_repr (S := K) E.readingBasis v 0

end

section

variable (K : Type) [Field K] [CharZero K]
local notation "E" => ec W

def adjust : ℚ := ((E).readingForm (-dg W))⁻¹
private def speed : (E).LieOver K := -dg (W.map (algebraMap ℚ K))
private lemma reading_dg :
    (E).readingOver K (speed W K) = (adjust W : K)⁻¹ := by
  rw [adjust, Rat.cast_inv, inv_inv]
  have e : speed W K = (E).lieExtend K (-dg W) := by
    rw [speed, ← dg_bc]
    exact ((E).lieExtend K).map_neg _ |>.symm
  rw [e]
  exact (E).lieBasisOver_repr (S := K) (E).readingBasis (-dg W) 0

lemma adjust_ne : adjust W ≠ 0 := by
  intro h
  have e := reading_dg W ℚ
  rw [h, Rat.cast_zero, inv_zero, EC.readingOver_zero_iff] at e
  exact dg_ne _ (neg_eq_zero.mp e)

theorem reading_neg_dg :
    (adjust W : K) * (E).readingOver K (-dg (W.map (algebraMap ℚ K))) = 1 := by
  change (adjust W : K) * (E).readingOver K (speed W K) = _
  rw [reading_dg]
  exact mul_inv_cancel₀ (by exact_mod_cast adjust_ne W)

private lemma reading_span (a : K) :
    (E).readingOver K ((adjust W * a) • speed W K) = a := by
  rw [map_smul, smul_eq_mul, reading_dg]
  field_simp [show (adjust W : K) ≠ 0 by exact_mod_cast adjust_ne W]

abbrev gs := (E).bc (algebraMap ℚ K)

private lemma position (v : (E).LieOver K) : On v.val (ε (-(adjust W * gauge E K v))) 0 := by
  have e : (-(adjust W * gauge E K v)) • dg (W.map (algebraMap ℚ K)) = v := by
    rw [neg_smul, ← smul_neg]
    apply (gauge E K).injective
    exact reading_span W K _
  exact (congrArg (fun v : (E).LieOver K => v.val) e) ▸ on_smul _ _

omit [CharZero K] in
private lemma coords_aux (V : WeierstrassCurve K) [V.IsElliptic]
    (g : (grp V).Lie → K) (hg : ∀ v, On v.val (ε (-g v)) 0) :
    ∃ (c : (grp V).space.AffChart) (h : c.contains (0 : (grp V).pt (.id K))) (x z : c.S),
      (c.coord x (0 : (grp V).pt (.id K)) = 0 ∧ c.coord z (0 : (grp V).pt (.id K)) = 0) ∧
      (∀ v, c.dlie h x v = g v ∧ c.dlie h z v = 0) ∧
      ∀ (q : (grp V).pt (.id K)), c.contains q → On q (-c.coord x q) (c.coord z q) := by
  let c : (grp V).space.AffChart := Plane.xz.chart V
  have h : c.contains (0 : (grp V).pt (.id K)) :=
    (xz_iff (W := V) _).mpr ⟨_,_,on_zero⟩
  obtain ⟨x,z,hx⟩ := (xz_iff (W := V) (f := c.a) c.pt).mp c.contains_pt
  have mark {S : Type} [CommRing S] {f : K →+* S}
      (q : (grp V).pt f) (hq : c.contains q) :
      On q (-c.coord (-x) q) (c.coord z q) := by
    rw [c.coord_of_contains hq, c.coord_of_contains hq, map_neg, neg_neg]
    have h1 := hx.forward (c.lift hq) (c.lift_a hq)
    have e : (grp V).map (c.lift hq) (c.lift_a hq) c.pt = q := c.map_lift hq
    rwa [e] at h1
  refine ⟨c,h,-x,z,?_,?_,?_⟩
  · obtain ⟨a,b⟩ := (mark _ h).eq on_zero
    exact ⟨neg_eq_zero.mp a,b⟩
  · intro v
    have t := hg v
    obtain ⟨a,b⟩ := (mark v.val ((xz_iff (W := V) _).mpr ⟨_,_,t⟩)).eq t
    rw [c.dlie_apply,c.dlie_apply,b,neg_eq_iff_eq_neg.mp a]
    simp [ε]
  · exact fun q hq => mark q hq

variable [DecidableEq K]
lemma coords :
    ∃ (c : (gs W K).space.AffChart) (h : c.contains (0 : (gs W K).pt (.id K))) (x z : c.S),
      (c.coord x (0 : (gs W K).pt (.id K)) = 0 ∧ c.coord z (0 : (gs W K).pt (.id K)) = 0) ∧
      (∀ v, c.dlie h x v = adjust W * gauge E K v ∧ c.dlie h z v = 0) ∧
      ∀ (P : Points W K), let p : (gs W K).pt (.id K) := π W P
        c.contains p → chart P = some (c.coord x p, c.coord z p) := by
  obtain ⟨c,h,x,z,j,k,l⟩ := coords_aux K (W.map (algebraMap ℚ K))
    (fun v => adjust W * gauge E K v) (position W K)
  refine ⟨c,h,x,z,j,k,?_⟩
  intro P q hq
  exact chart_on W P _ _ (l q hq)
end

local notation "E" => ec W

def wave : ℂ →+ Points W ℂ :=
  (π W).symm.toAddMonoidHom.comp
    (((E).expOver ℂ).comp (gauge E ℂ).symm.toLinearMap.toAddMonoidHom)

lemma wave_eq (x : ℂ) : π W (wave W x) = (E).expOver ℂ ((gauge E ℂ).symm x) :=
  (π W).apply_symm_apply _

theorem wave_spec : IsExp (adjust W) (wave W) := by
  constructor
  · intro y
    obtain ⟨v,hv⟩ := OneMotive.HasEndpoints.exp_surjective (π W y)
    refine ⟨gauge E ℂ v, (π W).injective ?_⟩
    rwa [wave_eq,LinearEquiv.symm_apply_apply]
  intro a
  obtain ⟨c,h,x,z,-,d,t⟩ := coords W ℂ
  let v := (gauge E ℂ).symm a
  let f (r : ℝ) : (gs W ℂ).pt (.id _) := π W (wave W (r • a))
  have hvel : (gs W ℂ).HasVelocity f v := by
    have e : f = fun r => (gs W ℂ).exp (r • v) := by
      funext r
      dsimp [f]
      rw [wave_eq]
      exact congrArg _ (((gauge E ℂ).symm.restrictScalars ℝ).map_smul r a)
    rw [e]
    exact (gs W ℂ).isExp_exp v
  obtain ⟨-,hf,hd⟩ := (c.hasVelocity_iff h).mp hvel
  have dx := hd x
  have dz := hd z
  rw [(d v).1, show gauge E ℂ v = a from LinearEquiv.apply_symm_apply _ _] at dx
  rw [(d v).2] at dz
  exact ⟨_,_,dx,dz,hf.mono fun r hr => t _ hr⟩

section
variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [DecidableEq K]

open scoped Analytic in
theorem log_spec (p : Primes) (hp : ‖(p.val : K)‖ < 1) (P : (E).boundedOver K) :
    ∃ m : ℕ, 0 < m ∧ ∃ u v : ℕ → K,
      Tendsto (fun n => u n / p.val^n) atTop
        (𝓝 (m * (adjust W * (E).readingOver K ((E).padicLogOver K P)))) ∧
      Tendsto (fun n => v n / p.val^n) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, chart (p.val^n • m • (π W).symm P.val) = some (u n,v n) := by
  obtain ⟨m,hm,t⟩ := (gs W K).exists_tendsto_padicLog p hp
  obtain ⟨t0,t⟩ := t P
  obtain ⟨c,h,x,z,⟨x0,z0⟩,d,l⟩ := coords W K
  have tx := t c h x
  have tz := t c h z
  simp only [x0, sub_zero, (d _).1, nsmul_eq_mul, ← div_eq_inv_mul] at tx
  simp only [z0, sub_zero, (d _).2, smul_zero, ← div_eq_inv_mul] at tz
  refine ⟨m,hm,_,_,tx,tz,?_⟩
  filter_upwards [t0.eventually (c.eventually_contains h)] with n hn
  specialize l (p.val^n • m • (π W).symm P.val)
  dsimp at l
  rw [map_nsmul,map_nsmul,AddEquiv.apply_symm_apply] at l
  exact l hn

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato
