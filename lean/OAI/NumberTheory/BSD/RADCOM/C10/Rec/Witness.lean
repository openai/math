module

public import OAI.NumberTheory.BSD.RADCOM.C10.Rec.FreezeLaw
public import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Variation
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Law
import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Rank
import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Lift
import OAI.NumberTheory.BSD.RADCOM.HMat.Basic

/-!
# Strong witnesses

Combine wing lifting and freezing to get strong witnesses close to a target
regular on axes. We work in weak models omitting cofinality; this allows
arbitrary changes of probes (even across colors).

We also isolate the algebraic rigidity step: exactness of quadratic minorants
with axis contacts if minorants with axis contacts exist for arbitrary frames.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10

open Filter Topology

variable {s : Kit} {Ω : Samples} {D C : Type} {a : D → C}
section
variable [s.Law] [s.WingLift] [s.Freeze] [Fintype D] [Nonempty D] [Finite C]

namespace Stage

lemma exists_strong (S : Stage s Ω a) (U : S.Tpl)
    {j : ℝ} {k : D → ℝ} (hj : 0 ≤ j) (hk : ∀ i, 0 ≤ k i)
    (h : S.Ready U j k) {ε : ℝ} (hε : 0 < ε) :
    ∃ (T : Stage s Ω a) (e : S.Ext T) (V : T.Tpl) (Q : HMat D),
      T.Strong 0 V Q ∧ T.dist 0 V (e.lift U) ≤ j + ε ∧ -(∑ i, k i) - ε ≤ Q.tr := by
  have hc : ContinuousAt (fun δ => δ * ((∑ i, k i) + δ) + δ) (0 : ℝ) := by fun_prop
  obtain ⟨δ, hδ, hδ', hδ''⟩ : ∃ δ > (0 : ℝ), δ < ε / 2 ∧
      δ * ((∑ i, k i) + δ) + δ < ε := by
    apply Eventually.exists (f := 𝓝[>] 0)
    refine Eventually.and self_mem_nhdsWithin (nhdsWithin_le_nhds ?_)
    exact Eventually.and (gt_mem_nhds (half_pos hε))
      (hc.eventually (gt_mem_nhds (by simpa using hε)))
  obtain ⟨T, e, V, hd, t, ht, hl⟩ := S.exists_wing U hj hk h hδ
  have hL : 0 ≤ (∑ i, k i) + δ := add_nonneg (Finset.sum_nonneg fun i _ => hk i) hδ.le
  obtain ⟨T', e', V', Q, hQ, htr, hd'⟩ := Kit.Freeze.freeze T V ht.1 hL hl hδ
  refine ⟨T', e.trans e', V', Q, hQ, ?_, by linarith only [hδ', htr]⟩
  rw [e.trans_lift]
  apply (T'.dist_triangle T'.zero_mem_dom _ (e'.lift V) _).trans
  rw [e'.dist_lift T'.zero_mem_dom]
  linarith only [hd, hd', hδ'', mul_le_mul_of_nonneg_right ht.2.le hL]

end Stage
end

namespace Run

variable {G : Sheet} [G.Length] (r : Run s Ω a G.Cut)

/-- A weak realization model, at target A. -/
structure Model (h : QCol D → Deg G.Cut ℝ) (A : G.Cut) : Prop where
  nonpos {x} : (h x).Reg A → (h x).deg A ≤ 0
  cost_limit {x} : (h x).Reg A →
    Tendsto (fun t => (h x).pinCost A t t) atTop (𝓝 (-(h x).deg A))
  cost_detect {x c} : (∀ t, 0 ≤ t → (h x).pinCost A t t ≤ -c) →
    (h x).Reg A ∧ c ≤ (h x).deg A
  dist_eq (i U V) : (r.stage i).dist 0 U V = dist (r.eval i U) (r.eval i V)
  flat (i U x) {t} : 0 ≤ t →
    |(r.stage i).F 0 x U t t - (h x).pinCost A t t| ≤ t * dist (r.eval i U) A
  nonempty : Nonempty r.Idx
  fine (i : r.Idx) {ε} : 0 < ε → ∃ (j : r.Idx) (U : (r.stage j).Tpl),
    r.Le i j ∧ dist (r.eval j U) A < ε

def reprobe {E : Type} (M : QMat D E) : Run s Ω (fun _ : E => ()) G.Cut where
  Idx := r.Idx
  stage i := (r.stage i).reprobe M
  eval := r.eval

namespace Model

variable {r} {h : QCol D → Deg G.Cut ℝ} {A : G.Cut} (hr : r.Model h A)
include hr

lemma reprobe {E : Type} (M : QMat D E) :
    (r.reprobe M).Model (fun x => h (M * x)) A where
  nonpos := hr.nonpos
  cost_limit := hr.cost_limit
  cost_detect := hr.cost_detect
  dist_eq i U V := by
    change ((r.stage i).reprobe M).dist 0 U V = _
    rw [Stage.reprobe_dist, HMat.zero_push, hr.dist_eq]; rfl
  flat i U x t ht := by
    change |((r.stage i).reprobe M).F 0 x U t t - _| ≤ _
    rw [Stage.reprobe_F, HMat.zero_push]
    exact hr.flat i U _ ht
  nonempty := hr.nonempty
  fine i _ hε := by
    obtain ⟨j, U, ⟨e, he⟩, hd⟩ := hr.fine i hε
    exact ⟨j, U, ⟨e.reprobe M, he⟩, hd⟩

lemma close (i : r.Idx) (U : (r.stage i).Tpl) {d ε : ℝ}
    (hd : dist (r.eval i U) A < d) (hε : 0 < ε) :
    ∃ (j : r.Idx) (e : (r.stage i).Ext (r.stage j)) (V : (r.stage j).Tpl),
      (r.stage j).dist 0 V (e.lift U) ≤ d ∧ dist (r.eval j V) A < ε := by
  obtain ⟨j, V, ⟨e, he⟩, hd⟩ := hr.fine i (lt_min hε (sub_pos.mpr hd))
  refine ⟨j, e, V, ?_, (lt_min_iff.mp hd).1⟩
  rw [hr.dist_eq, he]
  exact (dist_triangle_right _ _ A).trans (le_sub_iff_add_le.mp (lt_min_iff.mp hd).2.le)

lemma ready [Finite D] (ha : ∀ d, (h (QMat.unitCol d)).Reg A)
    (i : r.Idx) (U : (r.stage i).Tpl) {j : ℝ} (hj : dist (r.eval i U) A < j) :
    (r.stage i).Ready U j (fun d => -(h (QMat.unitCol d)).deg A) := by
  intro η hη
  have hs : ∀ᶠ t : ℝ in atTop, ∀ d,
      |(h (QMat.unitCol d)).pinCost A t t - (-(h (QMat.unitCol d)).deg A)| < η / 2 := by
    refine eventually_all.mpr fun d => ?_
    exact Metric.tendsto_nhds.mp (hr.cost_limit (ha d)) (η / 2) (half_pos hη)
  obtain ⟨t, ht⟩ := eventually_atTop.mp ((eventually_gt_atTop 0).and hs)
  have ht0 := (ht t le_rfl).1
  refine ⟨t, ht0, fun δ hδ => ?_⟩
  obtain ⟨i', e, V, hd, hd'⟩ := hr.close i U hj hδ
  refine ⟨_, e, V, hd, ?_⟩
  intro t' htt
  have ht' := ht0.trans htt
  obtain ⟨i'', e', V', hd'', hd'''⟩ := hr.close i' V hd' (div_pos (half_pos hη) ht')
  have hs' (u : ℝ) (hl : t ≤ u) (hu : u ≤ t') (d : D) :
      |(r.stage i'').F 0 (QMat.unitCol d) V' u u - (-(h (QMat.unitCol d)).deg A)| ≤ η := by
    apply (abs_sub_le _ ((h (QMat.unitCol d)).pinCost A u u) _).trans
    apply (add_le_add _ ((ht u hl).2 d).le).trans (add_halves η).le
    exact (hr.flat i'' V' _ (ht0.le.trans hl)).trans
      ((mul_le_mul_of_nonneg_right hu dist_nonneg).trans ((lt_div_iff₀' ht').mp hd''').le)
  refine ⟨_, e', V', hd'', fun d => ?_, fun d => ?_⟩
  · exact sub_le_comm.mp (abs_sub_le_iff.mp (hs' _ le_rfl htt.le d)).2
  · exact sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (hs' _ htt.le le_rfl d)).1

end Model

/-- Witness at error ε; permits a further extension past the run. -/
def Witness (A : G.Cut) (Q : HMat D) (ε : ℝ) : Prop :=
  ∃ (i : r.Idx) (U : (r.stage i).Tpl),
    ∃ (T : Stage s Ω a) (e : (r.stage i).Ext T) (V : T.Tpl),
      T.Strong 0 V Q ∧ dist (r.eval i U) A + T.dist 0 V (e.lift U) ≤ ε

variable {r} {h : QCol D → Deg G.Cut ℝ} {A : G.Cut} {Q : HMat D} {ε : ℝ}

lemma Witness.nonpos (h : r.Witness A Q ε) : Q ≤ 0 :=
  let ⟨_, _, _, _, _, h, _⟩ := h
  h.nonpos

lemma Model.exists_witness
    [s.Law] [s.WingLift] [s.Freeze] [Fintype D] [Nonempty D] [Finite C]
    (hr : r.Model h A) (ha : ∀ d, (h (QMat.unitCol d)).Reg A) (hε : 0 < ε) :
    ∃ Q, r.Witness A Q ε ∧ (∑ d, (h (QMat.unitCol d)).deg A) - ε ≤ Q.tr := by
  have hε' : 0 < ε / 3 := by positivity
  obtain ⟨i, U, -, hd⟩ := hr.fine hr.nonempty.some hε'
  obtain ⟨T, e, V, Q, hQ, hd', htr⟩ := (r.stage i).exists_strong U hε'.le
    (fun d => neg_nonneg.mpr (hr.nonpos (ha d))) (hr.ready ha i U hd) hε'
  rw [Finset.sum_neg_distrib, neg_neg] at htr
  exact ⟨Q, ⟨i, U, T, e, V, hQ, by linarith only [hd, hd']⟩, by linarith only [htr, hε]⟩

end Run
end OAI.NumberTheory.BSD.RADCOM.C10


namespace OAI.NumberTheory.BSD.RADCOM.C10.Run

variable {D : Type}
open scoped Quaternion RealInnerProductSpace
open QMat

/-- A quadratic minorant in contact at frame axes. -/
structure Contact (f : QCol D → ℝ) (Q : HMat D) : Prop where
  minor (x) : Q.quad x ≤ f x
  axes (i) : Q.quad (unitCol i) = f (unitCol i)

def Framed (f : QCol D → ℝ) : Prop :=
  ∀ {E : Type} [Finite E] [Nonempty E] (M : QMat D E),
    ∃ Q, Contact (fun y : QCol E => f (M * y)) Q

variable {f : QCol D → ℝ} {Q : HMat D}

lemma Framed.sub (h : Framed f) (Q : HMat D) :
    Framed (fun x => f x - Q.quad x) := by
  intro E _ _ M
  obtain ⟨R, hR⟩ := h M
  exact ⟨R - Q.pull M, fun y => by
    rw [HMat.sub_quad, HMat.pull_quad]; exact sub_le_sub (hR.minor y) le_rfl,
    fun i => by rw [HMat.sub_quad, HMat.pull_quad, hR.axes]⟩

namespace Framed

variable (h : Framed f) (hn : ∀ x, 0 ≤ f x)
include h hn

lemma stretch (hz : f 0 = 0) {x} (hx : f x = 0) (a : QMat Unit Unit) :
    f (x * a) = 0 := by
  let p : ℍ := a () ()
  have ha : scalar p = a := scalar_entry_self a
  rw [← ha]
  by_cases hp : p = 0
  · simpa [hp] using hz
  by_contra he
  obtain ⟨R, hR⟩ := h (x * scalar p)
  have hid : unitCol () = 1 := QMat.ext fun | (), () => by simp [unitCol_apply, one_apply]
  have hr : R.PosDef := by
    rw [← R.scalar_diagonal (), HMat.posDef_scalar, ← HMat.quad_unitCol, hR.axes,
      hid, QMat.mul_one]
    exact lt_of_le_of_ne (hn _) (Ne.symm he)
  have hle := hR.minor (scalar p⁻¹)
  rw [QMat.mul_assoc, ← scalar_mul, mul_inv_cancel₀ hp, scalar_one, QMat.mul_one, hx] at hle
  exact (hr (by simpa using hp)).not_ge hle

lemma add (hz : f 0 = 0) {x y} (hx : f x = 0) (hy : f y = 0) : f (x + y) = 0 := by
  have dbl {z} (hz' : f z = 0) : f (z + z) = 0 := by
    simpa only [QMat.mul_add, QMat.mul_one] using h.stretch hn hz hz' (1 + 1)
  let M := (x + y) * unitRow true + (x - y) * unitRow false
  have h1 : M * unitCol true = x + y := by
    simp [M, QMat.add_mul, QMat.mul_assoc, unitRow_mul_unitCol]
  have h2 : M * unitCol false = x - y := by
    simp [M, QMat.add_mul, QMat.mul_assoc, unitRow_mul_unitCol]
  obtain ⟨R, hR⟩ := h M
  have hp := hR.minor (unitCol true + unitCol false)
  rw [QMat.mul_add, h1, h2, show x + y + (x - y) = x + x by abel, dbl hx] at hp
  have hn' := hR.minor (unitCol true - unitCol false)
  rw [QMat.mul_sub, h1, h2, show x + y - (x - y) = y + y by abel, dbl hy] at hn'
  have par (a b : QCol Bool) :
      R.quad (a + b) + R.quad (a - b) = 2 * (R.quad a + R.quad b) := by
    simp only [HMat.quad_eq_inner, QMat.mul_add, QMat.mul_sub,
      inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
    ring
  have hle := add_le_add hp hn'
  rw [par, hR.axes, hR.axes, h1, h2] at hle
  linarith only [hle, hn (x + y), hn (x - y)]

lemma zero [Finite D] (hz : f 0 = 0) (hax : ∀ i, f (unitCol i) = 0) (x) : f x = 0 := by
  let := Fintype.ofFinite D
  rw [← QMat.one_mul x, ← diagId_univ, diagId_eq_sum, QMat.sum_mul]
  exact Finset.sum_induction _ (fun y => f y = 0) (fun _ _ => h.add hn hz) hz (fun i _ => by
    rw [QMat.mul_assoc]
    exact h.stretch hn hz (hax i) _)

end Framed

/-- Contact forces exact agreement. Subtract Q; then f is nonnegative,
and one- and two-column tests make its zero set a quaternionic subspace. -/
lemma Contact.eq [Finite D] (h : Contact f Q) (hz : f 0 = 0)
    (hf : Framed f) (x) : Q.quad x = f x := by
  symm
  apply sub_eq_zero.mp
  exact Framed.zero (hf.sub Q) (fun y => sub_nonneg.mpr (h.minor y)) (by simp [hz])
    (fun i => sub_eq_zero.mpr (h.axes i).symm) x

end OAI.NumberTheory.BSD.RADCOM.C10.Run
