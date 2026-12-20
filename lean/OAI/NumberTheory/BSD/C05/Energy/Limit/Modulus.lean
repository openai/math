module
public import OAI.NumberTheory.BSD.C05.Energy.Limit.StaticAPI
import OAI.NumberTheory.BSD.C05.Energy.Limit.TailEnergy
import OAI.NumberTheory.BSD.Prob.Energy.Area

/-!
# Energy and call variation up to the PSD boundary

Quantitative modulus of continuity in test for matrix degrees with
Basic EI. We obtain it from the gap estimate for the scalar maximization,
plus EI against positive increments to prevent energy collapse.
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Paints.MatrixDegree

open HeckeWeil.AR Filter Topology

variable {P : Paint} {L : Type*} [RankLat L]
    {D : MatrixDegree P L} {e : P.Euler}
    {X Y : P.Swatch}

variable (D) in
/-- A quadratic bound on bare energy. -/
@[expose] public def Quadratic (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ ⦃X⦄, 0 ≤ X → (D.view X).energy ≤ C * ‖X‖^2

public lemma Basic.quadratic (h : D.Basic e) {T : P.Swatch} (hT : 0 ≤ T)
    {c M R : ℝ} (hc : 0 ≤ c) (hcT : 1 ≤ c • T)
    (hM : (D.view T).energy ≤ M) (hR : ‖e‖ ≤ R) :
    D.Quadratic (c^2*M + R*(c*‖T‖+1)) := by
  have hm := (h.finite hT).energy_nonneg.trans hM
  have hr := (norm_nonneg _).trans hR
  refine ⟨by positivity, fun X hx => ?_⟩
  let t := ‖X‖ * c
  let Y := t • T - X
  have ht : 0 ≤ t := mul_nonneg (norm_nonneg _) hc
  have hy : 0 ≤ Y := sub_nonneg.mpr ((P.le_norm_smul_one X).trans
    ((P.smul_mono_right (norm_nonneg X) hcT).trans_eq (smul_smul ..)))
  have ny : ‖Y‖ ≤ t*‖T‖ + ‖X‖ :=
    (norm_sub_le ..).trans_eq (by rw [norm_smul_of_nonneg ht])
  have eul : -e X Y ≤ R * ‖X‖ * (t*‖T‖ + ‖X‖) := by
    apply (neg_le_abs _).trans
    apply (e.abs_le ..).trans
    gcongr
  have k := h.dec_bare hx hy
  rw [show X + Y = t • T from add_sub_cancel .., bare_smul,
    (h.finite.ok (bare_nonneg hT)).energy_smul ht, energy_bare, energy_bare] at k
  unfold t at eul k
  linear_combination k + eul + (‖X‖ * c)^2 * hM

variable {C : ℝ}

public lemma Quadratic.d_le (h : D.Quadratic C) (fin : D.Finite)
    {M : ℝ} (hm : total L ≤ M) {x : L} (hx : D.reg x) :
    D.d x ≤ (C + M) • 1 := by
  apply P.le_of_unit_probe
  intro i y hy
  have p := P.probe_nonneg i y
  have b := ((fin p).tailDensity_le zero_le_one).trans (h.2 p)
  have k := (D.view (P.probe i y)).le_call hx 1
  rw [D.d_view p] at k
  rw [hy, one_pow, mul_one, one_mul, Degree.tailDensity] at b
  rw [Paint.dot_smul_right, P.probe_dot_one_eq_norm, hy, mul_one]
  exact le_trans (sub_le_iff_le_add.mp k) (add_le_add
    ((le_add_of_nonneg_right (Degree.put_nonneg ..)).trans b)
    ((one_mul _).trans_le ((len_le_total _).trans hm)))

/-- Quantitative gap estimate on perturbing by an additional request. -/
lemma gap_move {q r : Request P L} (h : D.OK q) (k : D.OK r) :
    D.energy (q+r) + dist (D.opt q) (D.opt (q+r)) ^ 2 / 2 ≤
      D.energy q + size (D.opt r) * size (D.opt (q+r)) := by
  obtain ⟨f,hf,t,e⟩ := (h.add k).approx_opt
  have ts := (continuous_size.tendsto _).comp t
  have tobj : Tendsto (fun i => D.obj (q+r) (f i)) atTop (𝓝 (D.energy (q+r))) := by
    rw [show D.energy (q+r) = size (D.opt (q+r))^2 - size (D.opt (q+r))^2 / 2 by
      rw [(h.add k).size_sq]; ring]
    exact e.sub ((ts.pow 2).div_const 2)
  apply le_of_tendsto_of_tendsto'
    (tobj.add (((tendsto_const_nhds.dist t).pow 2).div_const 2))
    ((ts.const_mul _).const_add _)
  intro i
  rw [D.obj_add, add_right_comm]
  exact add_le_add (h.gap (hf i).regular) (k.eval_le (hf i).regular)

lemma call_change {q r : Request P L} (h : D.OK q) (k : D.OK r) (s : ℝ) :
    (D.channel q).call s - (D.channel r).call s ≤
      Real.sqrt (total L) * dist (D.opt q) (D.opt r) := by
  rw [← h.finite.call_probe, ← k.finite.call_probe]
  have t := call_triangle 0 (D.opt r) (D.opt q) s 0
  rw [add_zero, call_zero] at t
  apply (sub_le_iff_le_add'.mpr t).trans
  apply ((gap_le_d1 ..).trans (d1_le ..)).trans
  rw [ShaFiniteness.rate_F]

variable {J : Type} [Fintype J]

/-- Modulus controlling the change in energy (also squared optimizer
distance), on passing from X to a larger Y with fixed fees.
m is total length; v are the degrees of the fee cuts. -/
@[expose] public def upError (C m : ℝ) (a : J → ℝ) (v : J → P.Swatch)
    (e : P.Euler) (X Y : P.Swatch) : ℝ :=
  Real.sqrt (2 * (C * ‖Y-X‖^2)) *
    Real.sqrt (2 * (2 * (C * ‖Y‖^2) + 4 * (Degree.volumeFee a)^2 * m)) +
  |e X (Y-X) + ∑ j, a j * ((Y-X) ⬝ₘ v j)|

@[simp] public lemma upError_self (m : ℝ) (a : J → ℝ) (v : J → P.Swatch)
    (e : P.Euler) (X : P.Swatch) : upError C m a v e X X = 0 := by simp [upError]

public lemma tendsto_upError (C : ℝ) (a : J → ℝ)
    {ι : Type*} {l : Filter ι} {m : ι → ℝ} {m'} (hm : Tendsto m l (𝓝 m'))
    {v : ι → J → P.Swatch} {v' : J → P.Swatch}
    (hv : ∀ j, Tendsto (fun i => v i j) l (𝓝 (v' j)))
    {f : ι → P.Euler} (he : Tendsto f l (𝓝 e))
    {x y : ι → P.Swatch} (hx : Tendsto x l (𝓝 X)) (hy : Tendsto y l (𝓝 Y)) :
    Tendsto (fun i => upError C (m i) a (v i) (f i) (x i) (y i)) l
      (𝓝 (upError C m' a v' e X Y)) :=
  ((((hy.sub hx).norm.pow 2 |>.const_mul C).const_mul 2).sqrt.mul
    (((((hy.norm.pow 2).const_mul C).const_mul 2).add (hm.const_mul _)).const_mul 2).sqrt).add
    ((Biform.tendsto he hx (hy.sub hx)).add (tendsto_finsetSum _ fun j _ =>
      (P.tendsto_dot (hy.sub hx) (hv j)).const_mul _)).abs

variable {a : J → ℝ} {V : J → L}

lemma product (h : D.Basic e) (g : D.Quadratic C)
    (hy : 0 ≤ Y) (hxy : X ≤ Y) (ha : 0 ≤ a) :
    size (D.opt (bare (Y-X))) * size (D.opt (bid Y V a)) ≤
      Real.sqrt (2 * (C * ‖Y-X‖^2)) *
        Real.sqrt (2 * (2 * (C * ‖Y‖^2) + 4 * (Degree.volumeFee a)^2 * total L)) := by
  apply mul_le_mul (Real.le_sqrt_of_sq_le ?_) (Real.le_sqrt_of_sq_le ?_)
    (size_nonneg _) (Real.sqrt_nonneg _)
  · rw [(h.finite.ok (bare_nonneg (sub_nonneg.mpr hxy))).size_sq, energy_bare]
    exact mul_le_mul_of_nonneg_left (g.2 (sub_nonneg.mpr hxy)) zero_le_two
  · rw [(h.finite.ok (bid_nonneg _ hy ha)).size_sq, D.energy_bid _ hy ha]
    exact mul_le_mul_of_nonneg_left (((h.finite hy).energy_fee_le V a).trans
      (add_le_add (mul_le_mul_of_nonneg_left (g.2 hy) zero_le_two) le_rfl)) zero_le_two

lemma combine {x y d p v : ℝ} (hv : 0 ≤ v) (h : x + p ≤ y) (k : y + d^2 / 2 ≤ x + v) :
    |x-y| ≤ v + |p| ∧ d ≤ Real.sqrt (2 * (v + |p|)) := by
  have l := neg_le_abs p
  refine ⟨abs_sub_le_iff.mpr ⟨?_,?_⟩, Real.le_sqrt_of_sq_le ?_⟩
  · linarith only [l,h,hv]
  · linarith only [k,sq_nonneg d,abs_nonneg p]
  · linarith only [k,l,h]

public lemma Basic.up_error (h : D.Basic e) (g : D.Quadratic C)
    (hx : 0 ≤ X) (hxy : X ≤ Y) (ha : 0 ≤ a) (hv : ∀ j, D.reg (V j)) :
    let δ := upError C (total L) a (fun j => D.d (V j)) e X Y
    |((D.view X).fee V a).energy - ((D.view Y).fee V a).energy| ≤ δ ∧
    ∀ s, ((D.view X).fee V a).call s - ((D.view Y).fee V a).call s ≤
      Real.sqrt (total L) * Real.sqrt (2 * δ) := by
  have hy := hx.trans hxy
  have z := sub_nonneg.mpr hxy
  have ox := h.finite.ok (bid_nonneg V hx ha)
  have oy := h.finite.ok (bid_nonneg V hy ha)
  have gap := gap_move ox (h.finite.ok (bare_nonneg z))
  rw [show bid X V a + bare (Y-X) = bid Y V a by
    rw [← bid_zero _ V, ← bid_add, add_sub_cancel, add_zero],
    D.energy_bid _ hx ha, D.energy_bid _ hy ha] at gap
  have gain := h.gain_fee hv hx z ha
  rw [add_sub_cancel, add_assoc] at gain
  have r := combine (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    gain (gap.trans (add_le_add le_rfl (product h g hy hxy ha)))
  refine ⟨r.1, fun s => ?_⟩
  rw [← D.channel_bid _ hx ha, ← D.channel_bid _ hy ha]
  exact (call_change ox oy s).trans (mul_le_mul_of_nonneg_left r.2 (Real.sqrt_nonneg _))

section Drift

variable {ι : Type*} {l : Filter ι} {K : ι → Type*} [∀ i, RankLat (K i)]
    {D : ∀ i, MatrixDegree P (K i)} {m : ℝ} {f : ι → P.Euler}
    (h : ∀ᶠ i in l, (D i).Basic (f i)) (g : ∀ᶠ i in l, (D i).Quadratic C)
    (hm : Tendsto (fun i => total (K i)) l (𝓝 m)) (he : Tendsto f l (𝓝 e))
    {x y : ι → P.Swatch} (hx : Tendsto x l (𝓝 X)) (hy : Tendsto y l (𝓝 X))
    (hx' : ∀ᶠ i in l, 0 ≤ x i)
include h g hm he hx hy hx'

lemma drift_energy_up (hxy : ∀ᶠ i in l, x i ≤ y i) :
    Tendsto (fun i => ((D i).view (x i)).energy - ((D i).view (y i)).energy) l (𝓝 0) := by
  have hv (j : Unit) : Tendsto (fun i => (D i).d ⊥) l (𝓝 (0 : P.Swatch)) := by
    simp only [d_bot]; exact tendsto_const_nhds
  have ht := tendsto_upError C 0 (v' := fun _ => 0) hm hv he hx hy
  rw [upError_self] at ht
  apply squeeze_zero_norm' _ ht
  filter_upwards [h,g,hx',hxy] with i hi gi xi ki
  simpa using (hi.up_error gi xi ki le_rfl (fun _ : Unit => (D i).reg_bot)).1

public lemma drift_energy_pair (hy' : ∀ᶠ i in l, 0 ≤ y i) :
    Tendsto (fun i => ((D i).view (x i)).energy - ((D i).view (y i)).energy) l (𝓝 0) := by
  let z i := y i + dist (x i) (y i) • 1
  have hz : Tendsto z l (𝓝 X) := by
    simpa using hy.add ((hx.dist hy).smul (tendsto_const_nhds (x := (1 : P.Swatch))))
  have a := drift_energy_up h g hm he hx hz hx'
    (.of_forall fun _ => P.le_add_smul_one le_rfl)
  have b := drift_energy_up h g hm he hy hz hy'
    (.of_forall fun _ => le_add_of_nonneg_right (P.smul_one_nonneg dist_nonneg))
  simpa using a.sub b

end Drift
end OAI.NumberTheory.BSD.Paints.MatrixDegree
