module
public import OAI.NumberTheory.BSD.RADCOM.C06.EPoly.Fit
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Decompose
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.TintDensity

/-!
# Positivity of shell polynomials

`Sunny W` is nonnegativity on the future cone W+PSD.

* This can be tested on widths (`Sunny.of_width`, `Sunny.of_mem`).
* It propagates to derivatives in any PSD directions.
* It implies monotonicity, and propagates to forward differences as well.
* Globally nonnegative implies constant; monotone implies affine.
* Scaling consequences in Weight.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open Filter Topology

variable {s : Finset ℕ} {W U V X Y : HMat ℕ}

namespace HMat

/-- Tinted matrices can be approximated from above by allowed widths. -/
lemma Tint.mem_closure_width_ge (hx : X.Tint) (hon : X.On s) :
    X ∈ closure {V | V.Width s ∧ X ≤ V} := by
  rw [mem_closure_iff]
  intro N ho hX
  have he : ∀ᶠ ε : ℝ in 𝓝[>] 0, X + ε • diagId s ∈ N :=
    (((by fun_prop :
      Continuous (fun ε : ℝ => X + ε • diagId s)).tendsto 0).mono_left
      nhdsWithin_le_nhds).eventually (ho.mem_nhds (by simpa))
  obtain ⟨ε, hN, hε⟩ := (he.and (eventually_mem_nhdsWithin)).exists
  let Y := X + ε • diagId s
  have ht : Y.Tint := hx.add ((Graded.diagId s).smul ε)
  have hs : Y.On s := hon.add ((on_diagId s).smul ε)
  obtain ⟨V, ⟨hv, hb⟩, hw⟩ := mem_closure_iff_nhds.mp (ht.mem_closure_width hs) _
    (inter_mem (ho.mem_nhds hN) (Metric.ball_mem_nhds Y (show 0 < ε from hε)))
  refine ⟨V, hv, hw, ?_⟩
  have hh : Y - V ≤ ε • diagId s := by
    refine (hs.sub hw.on).le_norm_smul_diagId.trans
      (smul_le_smul_of_nonneg_right ?_ (diagId_nonneg s))
    rw [← dist_eq_norm_sub, dist_comm]
    exact (Metric.mem_ball.mp hb).le
  rwa [sub_le_iff_le_add', show Y = X + ε • diagId s from rfl, add_le_add_iff_right] at hh

end HMat

namespace Eul.Poly

variable {p : Poly (HMat ℕ)}

namespace Sunny

lemma of_width (hp : p.Pins s) (h : ∀ X : HMat ℕ, X.Width s → 0 ≤ X → 0 ≤ p (W+X)) :
    p.Sunny W := by
  intro V hv
  let Y := HMat.tintProj s (V-W)
  have he : p V = p (W + Y) := hp.depends (by
    rw [map_add, show Y = HMat.tintProj s (V-W) from rfl, HMat.tintProj_idem,
      map_sub, add_sub_cancel])
  have hy : 0 ≤ Y := HMat.tintProj_nonneg s (sub_nonneg.mpr hv)
  rw [he]
  have hc : IsClosed {X | 0 ≤ p (W+X)} := isClosed_le continuous_const (by fun_prop)
  exact closure_minimal (fun X hX => h X hX.1 (hy.trans hX.2)) hc
    ((HMat.tint_tintProj ..).mem_closure_width_ge (HMat.on_tintProj ..))

lemma of_mem {D : Set (HMat ℕ)}
    (hp : p.Pins s) (hD : IsCone s D) (hw : W ∈ D) (h : ∀ V ∈ D, W ≤ V → 0 ≤ p V) :
    p.Sunny W :=
  of_width hp fun _ hx hn => h _ (hD.add hw hx hn) (le_add_of_nonneg_right hn)

lemma closed (p : Poly (HMat ℕ)) : IsClosed {W | p.Sunny W} := by
  have he (W : HMat ℕ) : p.Sunny W ↔ ∀ X, 0 ≤ X → 0 ≤ p (W+X) :=
    ⟨fun h _ hx => h (le_add_of_nonneg_right hx),
     fun h _ hv => by simpa using h _ (sub_nonneg.mpr hv)⟩
  simp_rw [he, Set.ofPred_forall]
  exact isClosed_iInter fun X => isClosed_iInter fun _ =>
    isClosed_le continuous_const (by fun_prop)

lemma of_eps (X : HMat ℕ) (h : ∀ ε : ℚ, 0 < ε → p.Sunny (W + ε • X)) :
    p.Sunny W := by
  have ht : Tendsto (fun ε : ℚ => W + (ε : ℝ) • X) (𝓝[>] 0) (𝓝 W) := by
    simpa using ((by fun_prop : Continuous (fun ε : ℚ => W + (ε : ℝ) • X)).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  apply (closed p).mem_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [Rat.cast_smul_eq_qsmul]
  exact h ε hε

lemma of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → Poly (HMat ℕ)}
    (hf : ∀ᶠ i in l, (f i).Sunny W) (ht : ∀ V, Tendsto (fun i => f i V) l (𝓝 (p V))) :
    p.Sunny W :=
  fun V hv => ge_of_tendsto (ht V) (hf.mono fun _ hi => hi hv)

lemma d_of_along (h : p.Sunny W) (ha : p.Along X) (hx : 0 ≤ X) :
    (d X • p).Sunny W :=
  fun _ hv => ha.d_nonneg fun _ ht => h (hv.trans (le_add_of_nonneg_right (smul_nonneg ht hx)))

/-- Permanence under derivatives in PSD directions. -/
lemma d (h : p.Sunny W) (hp : p.Shell s) (hx : 0 ≤ X) :
    (d X • p).Sunny W := by
  obtain ⟨v, q, hv, _, _, hq, he⟩ :=
    (HMat.tint_tintProj s X).exists_sum_sq (HMat.on_tintProj s X)
  rw [hp.pins.depends.d_eq (HMat.tintProj_idem s X).symm, he, map_sum, Finset.sum_smul]
  refine Sunny.sum fun i _ => h.d_of_along ((hp.along (hv i)).smul_dir _) ?_
  exact smul_nonneg (hq (HMat.tintProj_nonneg s hx) i) (v i).sq_nonneg

lemma ux (h : p.Sunny W) (hp : p.Shell s) (x : QRow ℕ) :
    (ux x • p).Sunny W := h.d hp x.sq_nonneg

lemma prod_d {ι : Type*} {I : Finset ι} {v : ι → HMat ℕ}
    (h : p.Sunny W) (hp : p.Shell s) (hv : ∀ i ∈ I, 0 ≤ v i) :
    ((∏ i ∈ I, Eul.d (v i)) • p).Sunny W := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa
  | @insert i I hi ih =>
    rw [Finset.prod_insert hi, mul_smul]
    exact (ih fun j hj => hv j (Finset.mem_insert_of_mem hj)).d (hp.op _) (hv _ (Finset.mem_insert_self ..))

lemma coeff_nonneg (h : p.Sunny W) (hp : p.Shell s) (hx : 0 ≤ X) (n : ℕ) :
    0 ≤ (line W X p).coeff n := by
  induction n generalizing p with
  | zero => rw [coeff_zero_line]; exact h.here
  | succ n ih =>
    have := ih (h.d hp hx) (hp.op _)
    rw [← derivative_line, Polynomial.coeff_derivative] at this
    exact nonneg_of_mul_nonneg_left this (by positivity)

lemma coeff_le (h : p.Sunny W) (hp : p.Shell s) (hx : 0 ≤ X) (n : ℕ) :
    (line W X p).coeff n ≤ p (W+X) := by
  rw [← one_smul ℝ X, ← eval_line, one_smul, Polynomial.eval_eq_sum]
  simp only [one_pow, mul_one, Polynomial.sum]
  by_cases hn : n ∈ (line W X p).support
  · exact Finset.single_le_sum (fun i _ => h.coeff_nonneg hp hx i) hn
  · rw [Polynomial.notMem_support_iff.mp hn]
    exact Finset.sum_nonneg fun i _ => h.coeff_nonneg hp hx i

/-- Monotonicity in the future cone. -/
lemma le (h : p.Sunny W) (hp : p.Shell s) (hv : W ≤ V) :
    p W ≤ p V := by
  simpa using h.coeff_le hp (sub_nonneg.mpr hv) 0

lemma monotoneOn (h : p.Sunny W) (hp : p.Shell s) : MonotoneOn p (Set.Ici W) :=
  fun _ hu _ _ huv => (h.mono hu).le hp huv

lemma d_le (h : p.Sunny W) (hp : p.Shell s) (hx : 0 ≤ X) :
    (Eul.d X • p) W ≤ p (W+X) := by
  rw [← coeff_one_line]
  exact h.coeff_le hp hx _

lemma shift_sub (h : p.Sunny W) (hp : p.Shell s) (hx : 0 ≤ X) :
    (Poly.shift X p - p).Sunny W := by
  intro V hv
  rw [sub_apply, shift_apply]
  exact sub_nonneg.mpr ((h.mono hv).le hp (le_add_of_nonneg_right hx))

end Sunny

lemma Pins.nonneg (hp : p.Pins s) (h : ∀ W : HMat ℕ, W.Width s → 0 ≤ p W) (W : HMat ℕ) :
    0 ≤ p W := by
  have hc : IsClosed {W | 0 ≤ p W} := isClosed_le continuous_const p.continuous
  rw [← hp.apply_tintProj W]
  exact closure_minimal (fun X => h X) hc
    ((HMat.tint_tintProj ..).mem_closure_width (HMat.on_tintProj ..))

lemma Pins.monotone (hp : p.Pins s) (h : MonotoneOn p {W | W.Width s}) :
    Monotone p := by
  intro U V huv
  have hs : (p - Algebra.algebraMap ℝ _ (p U)).Sunny U := by
    refine Sunny.of_width (hp.sub (.algebraMap _)) fun X hx hn => ?_
    have hz := ((hp.shift X).sub hp).nonneg (fun W hw => by
      simpa using h hw (hw.add hx) (le_add_of_nonneg_right hn)) U
    simpa using hz
  simpa using hs huv

lemma Pins.d_eq_zero (hp : p.Pins s)
    (h : ∀ (x : QRow ℕ) {c}, x.TintRay c → x.Cols s → d x.sq • p = 0)
    (X : HMat ℕ) : d X • p = 0 := by
  obtain ⟨v, q, hv, hs, _, _, he⟩ :=
    (HMat.tint_tintProj s X).exists_sum_sq (HMat.on_tintProj s X)
  rw [hp.depends.d_eq (HMat.tintProj_idem s X).symm, he, map_sum, Finset.sum_smul]
  exact Finset.sum_eq_zero fun i _ => by rw [map_smul, smul_assoc, h _ (hv i) (hs i), smul_zero]

lemma Shell.d_eq_zero (hp : p.Shell s) (h : ∀ W, 0 ≤ p W) (X : HMat ℕ) :
    d X • p = 0 := by
  refine hp.pins.d_eq_zero (fun x _ hx _ => ?_) X
  ext W
  rw [zero_apply]
  exact (hp.along hx).d_zero_of_nonneg fun t => h _

/-- A globally nonnegative shell polynomial is constant. -/
lemma Shell.eq_of_nonneg (hp : p.Shell s) (h : ∀ W, 0 ≤ p W) (W V : HMat ℕ) :
    p W = p V := by
  simpa using eval_add_of_d_zero (hp.d_eq_zero h (W-V)) V

lemma Shell.eq_of_nonneg_width (hp : p.Shell s)
    (h : ∀ W : HMat ℕ, W.Width s → 0 ≤ p W)
    (W V : HMat ℕ) : p W = p V :=
  hp.eq_of_nonneg (hp.pins.nonneg h) W V

lemma Shell.d₂_of_monotone (hp : p.Shell s) (h : Monotone p) (X Y : HMat ℕ) :
    d X • (d Y • p) = 0 := by
  refine (hp.pins.op _).d_eq_zero (fun x _ hx _ => ?_) X
  rw [smul_comm]
  refine (hp.op _).d_eq_zero (fun W => ?_) Y
  rw [(hp.along hx).d_eval]
  exact sub_nonneg.mpr (h (le_add_of_nonneg_right x.sq_nonneg))

/-- A monotone shell polynomial is affine. -/
lemma Shell.along_of_monotone (hp : p.Shell s) (h : Monotone p) (X : HMat ℕ) :
    p.Along X := by rw [Along, pow_two, mul_smul, hp.d₂_of_monotone h]

end Eul.Poly
end OAI.NumberTheory.BSD.RADCOM
