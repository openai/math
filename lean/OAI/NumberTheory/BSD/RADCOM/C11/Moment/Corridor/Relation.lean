module
public import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Corridor
public import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Corridor.RibbonRP
public import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Corridor.Transport
public import OAI.NumberTheory.BSD.RADCOM.C11.Score.ChartAPI
import OAI.NumberTheory.BSD.RADCOM.C05.EI.FormPos
import OAI.NumberTheory.BSD.RADCOM.C06.Label.Restrict

/-!
# Closing the ribbon argument

The setting: an exact decorated ribbon in a chart with auxiliary frame
X, related cuts in the sums with X, and collar inequalities charging the
kernel and cokernel of the relation at the first positive node. This lets
us compare X to Y:

* `fixed`: use a supermodularity estimate to transport competitors;
* `large`: the relation in fact is/is represented by an isometry.

Note: no fullness assumption on this chart. In the large case we directly
recognize a graph and read both pole bounds from separation at the axes.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Moment
open Sheet OAI.NumberTheory.HeckeWeil.AR
open Energy

/-- Collar at scaled inverse radius c. -/
structure Collar {C : Sheet} [C.Length] (P X : C.Ob) (U : C.Cut) (c : ℝ)
    (d : Deg C.Cut ℝ) : Prop where
  sub {x} : d.Reg x → x ≤ Lace.ker P X U → c * d.deg x + len x ≤ 0
  quot {x} : d.Reg x → Lace.ran P X U ≤ x → c * d.deg x + (X.rk - len x) ≤ 0

namespace Ribbon
variable {C : Sheet} [C.Length] [C.Complete] {S : Shell C}
variable {B : Blocks} {v : Dims B} {α : Type} [MeasurableSpace α]
variable {T : Trial v α}

structure Patched (R : Ribbon C S.F) (d : Chart S (Form v)) (T : Trial v α)
    (X : S.F) (RP RN : Bool → C.Cut) : Prop where
  valid : T.Valid
  decoration : R.Decoration d T
  patch (Z : Form v) (hZ : 0 ≤ Z) : R.Patch (d.test Z) X RP RN
  d_eq : d.d X = 0

namespace Patched
variable {R : Ribbon C S.F} {d : Chart S (Form v)} {X : S.F}
    {RP RN : Bool → C.Cut} (h : R.Patched d T X RP RN)

local notation "Γ" => R.central (S.η X) RP false
local notation "τ" => d.deg (S.plus R.Y X) Γ

include h

theorem patch_a : R.Patch (d.test T.a) X RP RN := h.patch _ h.valid.pd.nonneg

theorem ok_y : S.Ok R.Y := (h.patch_a.exact.tight_f false).ok_tgt

theorem rank : (S.η X).rk = T.rank := h.patch_a.rank.symm.trans h.decoration.rank

theorem length : len Γ = T.rank := (h.patch_a.len_central false).trans h.rank

theorem pd_b : T.b.PD := by
  apply h.valid.pd.mono
  rw [Trial.a, Trial.b, add_smul, one_smul]
  exact add_le_add le_rfl (le_add_of_nonneg_right (smul_nonneg h.valid.pos.le T.q.sq_nonneg))

theorem out_a : 0 ≤ T.a.dot τ := by
  obtain ⟨z, hz, hz'⟩ := h.decoration.neg
  rw [← hz, map_sum, LinearMap.sum_apply]
  exact Finset.sum_nonneg fun n _ => (h.patch _ (hz' n).1).neg_bound n (hz' n).2

theorem out_b : T.b.dot (d.d R.Y) ≤ T.b.dot τ := by
  obtain ⟨z, hz, hz'⟩ := h.decoration.pos
  rw [← hz, map_sum, LinearMap.sum_apply, LinearMap.sum_apply]
  exact Finset.sum_le_sum fun p _ => (h.patch _ (hz' p).1).pos_bound p (hz' p).2

theorem collar {c : ℝ} (hc : Collar (S.η (R.P false)) (S.η X) (RP false) c
    ((d.test T.a).D X)) : Collar (S.η R.Y) (S.η X) Γ c ((d.test T.a).D X) where
  sub hx := by rw [h.patch_a.ker_eq]; exact hc.sub hx
  quot hx := by rw [h.patch_a.ran_eq]; exact hc.quot hx

theorem mean (Z : Form v) (hZ : 0 ≤ Z) : T.μ Z = Z.dot (d.d R.Y) := by
  obtain ⟨J,hJ,hJ'⟩ := h.decoration.large
  have eq := (hJ' _ hZ).eq MeasurableSet.univ
  rw [J.cut_univ, MeasureTheory.setIntegral_univ, hJ] at eq
  exact eq.symm

private theorem call {x} (hx : d.Reg X x) (Z : Form v) (hZ : 0 ≤ Z) (r t : ℝ)
    (hr : r ≤ Z.dot τ) :
    let u := x ⊓ Lace.ker (S.η R.Y) (S.η X) Γ
    let w := x ⊔ Lace.ran (S.η R.Y) (S.η X) Γ
    Z.dot (d.deg X x - d.deg X u - d.deg X w) + r -
      t * (len x - len u + (T.rank - len w)) ≤ T.call Z t := by
  have hp := h.patch _ hZ
  obtain ⟨y,hy,hle,hlen⟩ := Lace.transport hp.law h.ok_y hp.ok (hp.reg false) hx
  obtain ⟨_, hJ, hJ'⟩ := h.decoration.large
  have bound := (hJ' _ hZ).bound hy t
  rw [hJ, Deg.score, hlen, h.length] at bound
  dsimp only
  rw [map_sub, map_sub]
  exact le_trans (sub_le_sub ((add_le_add le_rfl hr).trans hle) le_rfl) bound

omit h in
private theorem collar_mul {K d z : ℝ} (hK : 0 < K) (hd : K⁻¹ * d + z ≤ 0) :
    d ≤ -K * z := by
  rw [neg_mul, ← mul_neg, ← inv_mul_le_iff₀ hK]
  linarith

theorem fixed {K : ℝ} (hK : 0 < K)
    (hc : Collar (S.η (R.P false)) (S.η X) (RP false) (K⁻¹) ((d.test T.a).D X)) :
    T.Fixed K (d.lat X) := by
  have hp := h.patch_a
  have hg := hp.reg false
  rintro ⟨x,_⟩ hx
  change (d.test T.a).Reg X x at hx
  have hu := hp.law.inf hx (Lace.reg_ker hp.law h.ok_y hp.ok hg)
  have hw := hp.law.sup hx (Lace.reg_ran hp.law h.ok_y hp.ok hg)
  refine ⟨⟨_,hp.law.le hu⟩, ⟨_,hp.law.le hw⟩, hu, hw,
    collar_mul hK ((h.collar hc).sub hu inf_le_right), ?_, ?_, ?_⟩
  · rw [← h.rank]
    exact collar_mul hK ((h.collar hc).quot hw le_sup_right)
  · intro t
    have e := h.call hx _ h.valid.pd.nonneg 0 t h.out_a
    dsimp only at e
    rw [add_zero] at e
    exact e
  · intro t
    rw [h.mean _ h.pd_b.nonneg]
    exact h.call hx _ h.pd_b.nonneg _ t h.out_b

theorem clear (hc : Collar (S.η (R.P false)) (S.η X) (RP false) 0 ((d.test T.a).D X)) :
    Lace.Clear (S.η R.Y) (S.η X) Γ := by
  have hp := h.patch_a
  have hg := hp.reg false
  have hu := Lace.reg_ker hp.law h.ok_y hp.ok hg
  have hw := Lace.reg_ran hp.law h.ok_y hp.ok hg
  refine ⟨by rw [← S.eta_plus]; exact hp.law.le hg,
    h.length.trans h.decoration.rank.symm, hp.len_central false, ?_, ?_⟩
  · have e := (h.collar hc).sub hu le_rfl
    rw [zero_mul, zero_add] at e
    exact Cut.len_eq_zero.mp (le_antisymm e (Cut.len_nonneg _))
  · have e := (h.collar hc).quot hw le_rfl
    rw [zero_mul, zero_add] at e
    exact eq_of_len (hp.law.le hw) (sub_nonpos.mp e)

theorem equal (hG : Lace.Clear (S.η R.Y) (S.η X) Γ) :
    τ = d.d R.Y ∧ τ = d.d X := by
  have bounds (p : Probe v) :
      p.sq.dot τ ≤ p.sq.dot (d.d R.Y) ∧ p.sq.dot τ ≤ p.sq.dot (d.d X) := by
    have hp := h.patch _ p.sq_nonneg
    exact hG.bounds hp.law h.ok_y hp.ok (hp.reg false)
  refine ⟨h.pd_b.eq_of_le_of_dot (Form.le_iff_probe.mpr fun p => (bounds p).1) h.out_b,
    h.valid.pd.eq_of_le_of_dot (Form.le_iff_probe.mpr fun p => (bounds p).2) ?_⟩
  rw [h.d_eq, map_zero]
  exact h.out_a

theorem large [Label.Scored.ChartAPI] [Nonempty α] [C.Ab]
    (hc : Collar (S.η (R.P false)) (S.η X) (RP false) 0 ((d.test T.a).D X)) :
    T.Large (S.η X) (d.D X) := by
  have hG := h.clear hc
  obtain ⟨f,hf,hi,hg⟩ := hG.exists_iso
  obtain ⟨hY,hX⟩ := h.equal hG
  obtain ⟨J,hJ,hJ'⟩ := h.decoration.large
  refine ⟨_, (J.law_push_iso hf hi).trans hJ, fun Z hZ => ?_⟩
  have hp := h.patch _ hZ
  have hr : (d.test Z).Rational R.Y X f := ⟨h.ok_y,hp.ok,hf, hg ▸ hp.reg false⟩
  have hf' : (d.test Z).Isom R.Y X f := by
    refine (hr.integral_of_le hp.law ?_).isom hp.law hi ?_
    · rw [Chart.d_test, Chart.deg_test, hg, hY]
    · rw [Chart.d_test, Chart.d_test, ← hY, ← hX]
  exact Label.Scored.corr (hJ' _ hZ) hp.law hp.law (hf'.toMatch hp.law) (J.push_iso hf hi)

end Patched
end Ribbon
end OAI.NumberTheory.BSD.RADCOM.C11.Moment
