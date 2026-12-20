module
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.Appending
public import OAI.NumberTheory.BSD.RADCOM.Region.Theory
import OAI.NumberTheory.BSD.RADCOM.C05.Probe.Support
import OAI.NumberTheory.BSD.RADCOM.C05.EI.FormPos
import OAI.NumberTheory.BSD.RADCOM.C05.Post.Elimination

/-!
# Degree, asymptote and appending formulas

Discharges `Appending`. For degree, linearity on PSD inputs is
from `Variation`. Asymptote follows using that same one-sided
variation. Appending formulas then use `Variation.schur`.
-/

namespace OAI.NumberTheory.BSD.RADCOM.C05.Post

open OAI.NumberTheory.HeckeWeil.AR Energy HMat Filter Topology

namespace AppendingProof

private theorem functional {v : Dims kindBlocks}
    (f : Form v → ℝ)
    (add : ∀ X Y, 0 ≤ X → 0 ≤ Y → f (X+Y) = f X + f Y)
    (sm : ∀ (r : ℝ) X, 0 ≤ r → 0 ≤ X → f (r • X) = r * f X) :
    ∃ D, ∀ X : Form v, 0 ≤ X → X.dot D = f X := by
  choose p q hp hq he using Form.exists_sub (v := v)
  let g X := f (p X) - f (q X)
  have spec {X Y} (hx : 0 ≤ X) (hy : 0 ≤ Y) : g (X-Y) = f X - f Y := by
    rw [show g (X-Y) = _ from rfl, sub_eq_sub_iff_add_eq_add,
      ← add _ _ (hp _) hy, ← add _ _ hx (hq _)]
    exact congrArg f (sub_eq_sub_iff_add_eq_add.mp (he _).symm)
  have sm' (r : ℝ) (X) (hr : 0 ≤ r) : g (r • X) = r * g X := by
    obtain ⟨A, B, ha, hb, rfl⟩ := Form.exists_sub X
    rw [spec ha hb, smul_sub, spec (smul_nonneg hr ha) (smul_nonneg hr hb),
      sm _ _ hr ha, sm _ _ hr hb, mul_sub]
  have neg (X) : g (-X) = - g X := by
    obtain ⟨A, B, ha, hb, rfl⟩ := Form.exists_sub X
    rw [neg_sub, spec hb ha, spec ha hb, neg_sub]
  let l : Form v →ₗ[ℝ] ℝ :=
    { toFun := g
      map_add' := by
        intro X Y
        obtain ⟨A,B,ha,hb,rfl⟩ := Form.exists_sub X
        obtain ⟨C,D,hc,hd,rfl⟩ := Form.exists_sub Y
        rw [spec ha hb, spec hc hd, sub_add_sub_comm,
          spec (add_nonneg ha hc) (add_nonneg hb hd),
          add _ _ ha hc, add _ _ hb hd, sub_add_sub_comm]
      map_smul' := by
        intro r X
        rcases le_total 0 r with hr|hr
        · exact sm' _ _ hr
        · simpa [neg] using sm' (-r) X (neg_nonneg.mpr hr) }
  obtain ⟨D, hD⟩ := Form.dot_surjective l
  refine ⟨D, fun X hx => ?_⟩
  rw [Form.dot_comm, hD]
  have z : f 0 = 0 := by simpa using sm 0 0 le_rfl le_rfl
  change g X = _
  simpa [z] using spec hx le_rfl


variable {T : Tower} [T.Laws] {C : Sheet} [C.Length] [C.Ranked] [C.Ab]
  [C.Tensor] [C.Rectangle] [C.ProductLength] [C.Biexact] [C.Linear KB] [C.Compatible KB]
  {W : World T C} [hW : W.Good]
  {s r p : Finset ℕ} {c : Carrier C} {u : Ev C.Cut} {B : Border}

include hW

section degree
variable [Variation]

theorem dot_deg (hu : Term W s c u)
    {v} {P : ProbeCoords v} (hp : P.Fits W.k)
    (hB : B.Valid W.k s P.axes) {X : Form v} (hx : 0 ≤ X) :
    X.dot (B.deg P s u) = B.degree s u (P.lift X) := by
  have valid Y := hB.C.push (hp.valid Y)
  have pos {Y} (hy : 0 ≤ Y) := push_nonneg (P.lift_nonneg.mpr hy) B.C
  unfold Border.deg
  refine Classical.epsilon_spec (functional _ ?_ ?_) X hx
  · intro Y Z hy hz
    simp only [Border.degree, P.tr_lift_mul]
    rw [map_add P.lift, add_push, hu.dec_add hB.A (valid Y) (valid Z) (pos hy) (pos hz),
      map_add, LinearMap.add_apply]
    ring
  · intro a Y ha hy
    simp only [Border.degree, P.tr_lift_mul]
    rw [map_smul P.lift, smul_push, hu.dec_smul hB.A (valid Y) (pos hy) ha,
      map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring

theorem tendsto_ratio (hu : Term W s c u)
    (hB : B.Valid W.k s p)
    {b q} (hq : W.k.Pin p b q) :
    Tendsto (fun t => B.μ * B.ratio s u q t - t * B.mass s u)
      atTop (𝓝 (B.degree s u q.cov)) := by
  rw [Border.degree, ← inner_eq_tr, real_inner_comm, inner_cov,
    ← QMat.cov_mul]
  have h : Tendsto (fun t => t + B.D.quad q) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  have a := (hu.tendsto_dec hB.A (hB.C.mul_pin hq).cov
    (QMat.cov_nonneg _)).comp (tendsto_inv_atTop_nhdsGT_zero.comp h)
  apply ((a.const_mul B.μ).const_add _).congr'
  filter_upwards [h.eventually (eventually_ge_atTop 0)] with t ht
  simp only [Function.comp_apply, Border.ratio, Border.mass, max_eq_left ht, div_inv_eq_mul]
  ring

end degree

variable [RegionTheory]

section append
variable (hB : B.Valid W.k s p) (hd : Disjoint s r)
    {Z : QMat ℕ ℕ} (hz : W.k.Cross p r Z) {F : Face} {w : HMat ℕ} (hf : W.At r F w)

include hB hd hz hf

omit [T.Laws] [C.Ranked] [C.Ab] [C.Biexact] [C.Compatible KB] in
theorem lane {l : Lane C} (hl : l.Valid W s) :
    (l.X W (s ∪ r) F (B.appendWidth Z w)).rk = (l.X W s ∅ B.A).rk *
      (diagId r).capacity F.cost (w + (B.slope s l).pull Z) := by
  rw [Border.slope, sub_pull, ← add_sub_assoc, ← pull_mul]
  exact Elimination.lane_left ⟨_, _, _, _, _, hd, hl.has, hf.add (hz.pull hB.D),
    hB.A, hB.C.mul hz⟩ hl

variable [Variation] (hu : Term W s c u)
include hu

omit [RegionTheory] in
theorem schur :
    len (u (s ∪ r) F (B.appendWidth Z w)) =
      (diagId r).capacity F.cost (w + B.D.pull Z) *
      len (u s ∅ (B.A - ((diagId r).tinv F.cost (w + B.D.pull Z)).push (B.C * Z))) :=
  hu.schur hd (hf.add (hz.pull hB.D)) hB.A (hB.C.mul hz)

theorem point (card : F.card = r.card) :
    len (u (s ∪ r) F (B.appendWidth Z w)) =
      (diagId r).capacity F.cost (diagId r) * len (u s ∅ B.A) := by
  have hc := hf.face.kcost
  have hr := hf.face.rank.trans (card.trans (QMat.rank_diagId _).symm)
  rw [schur hB hd hz hf hu, hc.tinv_point hr, zero_push, sub_zero,
    hc.capacity_point hr, hc.capacity_point hr]

end append

variable [Variation]

theorem curve_schur (hu : Term W s c u)
    (hd : Disjoint s r) {F A D M}
    (hf : W.At r F D) (ha : W.Valid s A) (hm : W.k.Cross s r M)
    (card : F.card + 1 = r.card) {x : QCol ℕ}
    (hx : F.cost.mat * x = 0) (hi : (diagId r).quad x = 1) :
    len (u (s ∪ r) F (A + D + (2 : ℝ) • M.herm)) =
      (diagId r).capacity F.cost (diagId r) * max (D.quad x) 0 *
        len (u s ∅ (A - (D.quad x)⁻¹ • (M*x).cov)) := by
  have hc : (diagId r).IsCost F.cost := hf.face.kcost
  have hr : F.cost.mat.rank + 1 = (diagId r).mat.rank := by
    rw [hf.face.rank, mat_diagId, QMat.rank_diagId, card]
  have hp : 0 < (diagId r).quad x := hi.symm ▸ one_pos
  have hw := hf.valid.rowLE_diagId
  have e := hc.capacity_curve hr hw hx hp
  rw [hi, div_one] at e
  rw [← e, hu.schur hd hf ha hm]
  rcases (hc.capacity_nonneg D).eq_or_lt with h|h
  · rw [← h, zero_mul, zero_mul]
  · rw [← pull_adj, hc.pull_tinv_curve hr hw h hx hp (QMat.colLE_diagId.mpr hm.cols.adj),
      ← QMat.adj_mul, QMat.sq_adj]

theorem curve (hu : Term W s c u)
    (hB : B.Valid W.k s p)
    (hd : Disjoint s r) {Z} (hz : W.k.Cross p r Z) {F w} (hf : W.At r F w)
    (card : F.card + 1 = r.card) {x : QCol ℕ}
    (hx : F.cost.mat * x = 0) (hi : (diagId r).quad x = 1) :
    len (u (s ∪ r) F (B.appendWidth Z w)) =
      (diagId r).capacity F.cost (diagId r) * B.ratio s u (Z * x) (w.quad x) := by
  rw [Border.appendWidth, curve_schur hu hd (hf.add (hz.pull hB.D)) hB.A
    (hB.C.mul hz) card hx hi, add_quad, pull_quad, QMat.mul_assoc, mul_assoc]
  rfl


omit hW [RegionTheory] [Variation] in
private theorem spectator_algebra (x v : QCol ℕ) (A : HMat ℕ) (t a : ℝ) :
    a • v.cov + (A + t • (x + v).cov) =
      (A + t • x.cov) + (t+a) • v.cov + (2:ℝ) • (t • (x*v.adj)).herm := by
  apply HMat.ext
  simp only [mat_add, mat_cov, mat_smul, mat_herm, smul_smul,
    show (2:ℝ) * (2⁻¹ * t) = t by ring,
    QMat.adj_add, QMat.adj_smul, QMat.adj_mul, QMat.adj_adj,
    QMat.add_mul, QMat.mul_add, add_smul, smul_add]
  abel

theorem spectator (hu : Term W s c u)
    {e} (he : e ∈ W.pool) (hne : e ∉ s)
    {A x} (ha : W.Valid s A) (hx : W.k.Pin s (W.k e) x)
    {t a : ℝ} (pos : 0 < t + a) :
    len (u (insert e s) ∅
      (a • (QMat.unitCol e).cov + (A + t • (x + QMat.unitCol e).cov))) =
      (t + a) * len (u s ∅ (A + (a * t / (t + a)) • x.cov)) := by
  let v := QMat.unitCol e
  have hd : Disjoint s ({e} : Finset ℕ) := by simpa
  have hv : W.k.Pin {e} (W.k e) v := .unitCol (Finset.mem_singleton_self e)
  have hf : W.At {e} ∅ ((t+a) • v.cov) :=
    .empty (by simpa [World.Has]) (hv.cov.real_smul _)
  have hi : (diagId {e}).quad v = 1 := by simp [v, quad_unitCol, diagonal_diagId]
  have un : v.adj * v = 1 := by simp [v]
  have q : ((t+a) • v.cov).quad v = t+a := by simp [un, QMat.norm_sq_one]
  rw [← Finset.union_singleton, spectator_algebra,
    curve_schur hu hd hf (ha.add (hx.cov.real_smul _)) ((hx.mul_adj hv).smul _)
      (by simp) (by simp) hi, Face.cost_empty, capacity_zero_cost,
    relDelta_self (diagId_nonneg _), q, max_eq_left pos.le, one_mul,
    QMat.smul_mul, QMat.mul_assoc, un, QMat.mul_one, QMat.cov_smul, smul_smul, add_sub_assoc,
    ← sub_smul]
  rw [show t - (t+a)⁻¹ * t^2 = a * t / (t+a) by field_simp; ring]


theorem stabilize (hu : Term W s c u)
    {e} (he : e ∈ W.pool) (hne : e ∉ s)
    {A x} (ha : W.Valid s A) (hx : W.k.Pin s (W.k e) x)
    {t : ℝ} (ht : 0 < t) (μ : ℝ) :
    μ / t * len (u (insert e s) ∅ (A + t • (x + QMat.unitCol e).cov)) =
      μ * len (u s ∅ A) := by
  have e := spectator hu he hne ha hx (show 0 < t+0 by simpa)
  simp only [zero_smul, zero_add, add_zero, zero_mul, zero_div] at e
  rw [e, ← mul_assoc, div_mul_cancel₀ μ ht.ne']

theorem appended {I J : Stage} {work} (sub : work ⊆ W.pool)
    (hi : I.Valid W.k work p) (h : I.To W.k work p J)
    {Z w} (hd : Disjoint J.axes r) (hz : W.k.Cross p r Z) (hw : W.Valid r w)
    (hu : Term W (I.axes ∪ r) c u) :
    J.border.μ * len (u (J.axes ∪ r) ∅ (J.border.appendWidth Z w)) =
      I.border.μ * len (u (I.axes ∪ r) ∅ (I.border.appendWidth Z w)) := by
  have hr := hu.valid.has.subset Finset.subset_union_right
  induction h with
  | refl => rfl
  | @tail J e x y t h step ih =>
    have hj := h.valid hi
    have habove : W.Above (I.axes ∪ r) (J.axes ∪ r) :=
      ⟨World.Has.union (hj.sub.trans sub) hr, Finset.union_subset_union h.axes le_rfl⟩
    rw [Stage.extend_axes, Finset.disjoint_insert_left] at hd
    rw [Stage.extend_axes, Stage.extend_border, Border.extend_appendWidth, Border.extend_μ,
      Finset.insert_union, ← ih hd.2]
    have ne : e ∉ J.axes ∪ r := by simp [step.fresh, hd.1]
    exact stabilize (hu.mono habove) (sub step.mem) ne (hj.border.appendWidth hz hw)
      ((step.left.mono Finset.subset_union_left).add
        ((hz.adj.mul_pin step.right).mono Finset.subset_union_right))
      step.pos _

theorem stable {I J : Stage} {work} (sub : work ⊆ W.pool)
    (hi : I.Valid W.k work p) (h : I.To W.k work p J)
    (hu : Term W I.axes c u) :
    J.border.mass J.axes u = I.border.mass I.axes u := by
  have v : Term W (I.axes ∪ ∅) c u := by simpa
  have zero : QMat.herm (0 : QMat ℕ ℕ) = 0 := by apply HMat.ext; simp [mat_herm]
  simpa [Border.appendWidth, Border.mass, zero] using
    appended sub hi h (by simp) Kinds.Cross.zero Kinds.Valid.zero v

end AppendingProof

open AppendingProof

public theorem appending [Variation] [RegionTheory] : Appending where
  dot_deg hu _ _ hp _ hB := dot_deg hu hp hB
  tendsto_ratio hu := tendsto_ratio hu
  append_lane hl _ _ hB _ hd _ hz _ _ hf := lane hB hd hz hf hl
  append_point hu _ _ hB _ hd _ hz _ _ hf := point hB hd hz hf hu
  append_curve hu _ _ hB _ hd _ hz := curve hu hB hd hz
  spectator hu := spectator hu
  mass_stable sub hi h _ _ hu := stable sub hi h hu
  appended_stable sub hi h _ _ _ hd hz hw _ _ hu := appended sub hi h hd hz hw hu

end OAI.NumberTheory.BSD.RADCOM.C05.Post
