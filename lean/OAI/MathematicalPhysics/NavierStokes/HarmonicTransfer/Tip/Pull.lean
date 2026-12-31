module

public import OAI.Analysis.AsymptoticField.VectorOps
public import OAI.Analysis.AsymptoticField.MatrixJet
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.BoxCoordinateEstimates
public import OAI.Analysis.AsymptoticField.ConormalBounds.Algebra

/-!
# Conormal transfer on the boxes

Tangencies let us expand transported conormal words with bounded
coefficients, even for transports with large inverse derivative *in box
units*. Such transport occurs for the back maps in the horizontal stretches
across large ranges, when they contract strongly in the radial direction.

`Mask` denotes a patch together with an activation flag for tangent estimates.
We use the same proof with finite-order regularity on the mask, to avoid a
circular dependency later when proving conormal estimates on the tangent itself.
-/

open OAI.Analysis.AsymptoticField.ConormalBounds
open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Tip
open Analysis.AsymptoticField Set
variable [Scale]

open Filter
open scoped Topology FastCol

lemma expand_asymptoticUnitVec (a : 𝓡) (ha : a ≠ 0) (v : AsymptoticVector3) :
    v = ∑ i, (a⁻¹ * v i) • (a • asymptoticUnitVec i) := by
  simp_rw [smul_smul, mul_right_comm _ _ a, inv_mul_cancel₀ ha, one_mul, sum_smul_asymptoticUnitVec]

/-- Change to any alphabet whose letters (and the conormal derivatives
needed for the expansion) are no larger than the given basis fields. -/
lemma expand_id (a : 𝓡) (ha : a ≠ 0) {P Q : Set (AsymptoticVector3 → AsymptoticVector3)} {k v}
    (h : ∀ w ∈ P, CoLe k P w v ‖a‖) (g : ∀ i, (fun _ => a • asymptoticUnitVec i) ∈ Q) :
    CoExpansion k P Q id v := by
  refine ⟨RegularAt.id, fun w hw => ?_⟩
  refine ⟨Fin 3, inferInstance, fun i z => a⁻¹ * w z i, _, fun i => ?_, g, ?_⟩
  · exact (((coAt_const le_rfl).coLe k).mul ((h w hw).apply i)).mono (by trop)
  filter_upwards with z
  simpa [cv] using expand_asymptoticUnitVec a ha (w z)

/-! ## Letter expansion and pull -/

lemma Patch.split_tg (p : Patch) (w u : AsymptoticVector3) :
    u = (∑ i, u i • p.tg i w) + (p.n w ⬝ᵥ u) • asymptoticUnitVec p.i := by
  rw [dotProduct_comm]
  simp only [Patch.tg, smul_sub, smul_smul,
    Finset.sum_sub_distrib, ← Finset.sum_smul, sum_smul_asymptoticUnitVec,
    dotProduct, sub_add_cancel]

lemma Patch.sum_tg (p : Patch) {v} (x : AsymptoticVector3) (h : p.n v ⬝ᵥ x = 0) :
    ∑ i, x i • p.tg i v = x := by
  simpa [h] using (p.split_tg v x).symm

section
variable [Params]

namespace Mask

/-- Through this order the tangent coefficients are already known. -/
def Through (m : Mask) (k : ℕ) (v : AsymptoticVector3) : Prop :=
  ¬m.cap → CoLe k m.fields m.patch.n v 1

variable {m p : Mask} {k : ℕ} {v : AsymptoticVector3}

private lemma co_asymptoticUnitVec (i : Fin 3) : CoLe k m.fields (fun _ => asymptoticUnitVec i) v 1 :=
  (coAt_const (norm_asymptoticUnitVec i).le).coLe k

variable [FarApart]

lemma Through.letters (h : m.Through k v) {w} (hw : w ∈ m.fields) :
    CoLe k m.fields w v (te (-1)) := by
  rcases cases_fields hw with ⟨i, rfl⟩ | ⟨hc, i, rfl⟩
  · exact (coAt_const (by trop [norm_asymptoticUnitVec i])).coLe _
  have hcst : CoLe k m.fields (fun _ => ts (-1)) v (te (-1)) :=
    (coAt_const (by trop)).coLe k
  exact (hcst.smul ((co_asymptoticUnitVec _).sub
    (((h hc).apply _).smul (co_asymptoticUnitVec _)))).mono (by simp)

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
    [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]

lemma Through.of_jet (h : m.Through k v) {f : AsymptoticVector3 → Y} {A}
    (hf : JetBound {w | ‖w‖ ≤ te (-1)} f v A) : CoLe (k + 1) m.fields f v A := by
  have hid : CoExpansion k m.fields (constFields {w | ‖w‖ ≤ te (-1)}) id v :=
    expand_id (ts (-1)) (norm_ne_zero_iff.mp (by trop []))
      (fun _ hw => (h.letters hw).mono (by trop []))
      (fun i => ⟨_, show ‖_‖ ≤ _ by trop [norm_asymptoticUnitVec i], rfl⟩)
  exact ((CJet.coAt hf).coLe _).comp_expansion hid

omit [Params] [FarApart] in
private lemma normal_tg (p : Patch) (i) (h : p.n v p.i = 1) :
    p.n v ⬝ᵥ p.tg i v = 0 := by simp [Patch.tg, asymptoticUnitVec, h]

/-- The main transfer. Expand `Dφ` of a source letter (mask `m`)
into target letters (mask `p`). For a short letter this is
immediate with coefficients entries of `Dφ`. For a long (tangent)
letter use the transversality hypothesis `ht`: the transported vector
is tangent, so `sum_tg` lets us use coefficients given again just by
the components, after undoing the step size. Crucially, estimating
these coefficients only needs the given unit jets of `φ` and the
source normal costs through `k`. Thus we can bootstrap
the cost of a new source normal pulled through `φ`. -/
lemma Through.expansion {φ : AsymptoticVector3 → AsymptoticVector3} (h : m.Through k v) (hv : ‖v‖ < 1)
    (hj : JetBound {w | ‖w‖ ≤ 1} φ v 1)
    (hn : ¬m.cap → ∀ ⦃z⦄, ‖z‖ < 1 → m.patch.n z m.patch.i = 1)
    (hc : p.cap → m.cap) (ht : ¬m.cap → p.patch.Pull m.patch φ) :
    CoExpansion k m.fields p.fields φ v := by
  have hd i : CoLe k m.fields (dirDerivWithin univ (asymptoticUnitVec i) φ) v 1 :=
    (h.of_jet ((hj.cd (norm_asymptoticUnitVec i).le).mono_ball (by trop []))).pred
  refine ⟨hj.reg, fun w hw => ?_⟩
  rcases cases_fields hw with ⟨i, rfl⟩ | ⟨hcap, i, rfl⟩
  · refine ⟨Fin 3, inferInstance, _, _, fun j => (hd i).apply j, fun j => p.fin j, ?_⟩
    filter_upwards with z
    simp only [cv, dirDerivWithin, fderivWithin_univ, map_smul]
    simp_rw [smul_comm _ fineAxis]
    rw [← Finset.smul_sum, sum_smul_asymptoticUnitVec]
  let t z := dirDerivWithin univ (m.patch.tg i z) φ z
  have t_eq : t = fun z =>
      dirDerivWithin univ (asymptoticUnitVec i) φ z -
        m.patch.n z i • dirDerivWithin univ (asymptoticUnitVec m.patch.i) φ z := by
    funext z
    simp [t, Patch.tg, dirDerivWithin]
  have ht_co : CoLe k m.fields t v 1 := by
    rw [t_eq]
    exact ((hd i).sub (((h hcap).apply _).smul (hd _))).mono (by simp)
  refine ⟨Fin 3, inferInstance, _, _, fun j => ht_co.apply j,
    fun j => tg (mt hc hcap) j, ?_⟩
  filter_upwards [Metric.isOpen_ball.mem_nhds (mem_small.mpr hv)] with z hz
  have hz0 : p.patch.n (φ z) ⬝ᵥ t z = 0 := by
    rw [← norm_eq_zero, (ht hcap).norm (mem_small.mp hz),
      normal_tg _ _ (hn hcap (mem_small.mp hz)), norm_zero]
  simp only [cv, map_smul]
  simp_rw [smul_comm _ (ts (-1))]
  rw [← Finset.smul_sum, Patch.sum_tg _ _ hz0]
  simp [t, dirDerivWithin]

end Mask

namespace Shape

variable {s t : Shape} {x y v : AsymptoticVector3}

lemma Good.through (hs : s.Good) (hx : s.mark x) (hv : ‖v‖ < 1) (k) :
    (s.mask x).Through k v := by
  intro hc
  rw [Mask.fields, ite_eq_right hc]
  exact ((hs.slope hx hc).co hv).coLe _

variable [FarApart]
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
    [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]

lemma Co.pull {f : AsymptoticVector3 → Y} {A} {back : AsymptoticVector3 → AsymptoticVector3}
    (hf : s.Co x f A) (hx : Spot x)
    (ht : t.Good) (hy : t.mark y) (hp : s.Pull t x y back) :
    t.Co y (fun z => f (back z)) A := by
  have he : (fun w => f (back (pos y w))) = fun w => f (pos x (boxMap x y back w)) := by
    simp [boxMap, hx.pos_coord]
  constructor
  · rw [he]
    exact hf.reg.comp hp.reg hp.maps
  · intro v hv
    rw [he]
    apply coAt_iff_coLe.mpr
    intro k
    have hm := (ht.through hy hv k).expansion (p := s.mask x) hv (hp.jet hv)
      (fun hc _ hz => (ht.slope hy hc).normed hz) hp.cap hp.transverse
    exact hm.push ((hf.jets (mem_small.mp (hp.maps (mem_small.mpr hv)))).coLe k) (Nat.le_succ k)

end Shape

/-! ## Changing the box center -/

/-- A unit covector, attested by taking value one. -/
structure UnitCov (u : AsymptoticVector3 →L[𝓡] 𝓡) : Prop where
  le : ∀ v, ‖u v‖ ≤ ‖v‖
  one : ∃ v, ‖v‖ ≤ 1 ∧ u v = 1

section

omit [Params]

lemma minor_of_kernel {n m : AsymptoticVector3 →L[𝓡] 𝓡}
    (h : ∀ w, n w = 0 ↔ m w = 0) (a b) : n a * m b = m a * n b := by
  have e := (h (n a • b - n b • a)).mp (by simp [mul_comm])
  simpa only [map_sub, map_smul, sub_eq_zero, smul_eq_mul, mul_comm (n b)] using e

lemma ratio_of_kernel (n m : AsymptoticVector3 →L[𝓡] 𝓡)
    (h : ∀ w, n w = 0 ↔ m w = 0) (a b) : n a / n b = m a / m b := by
  by_cases l : n b = 0
  · simp [l, (h b).mp l]
  exact (div_eq_div_iff l (mt (h b).mpr l)).mpr (minor_of_kernel h a b)

lemma UnitCov.norm_eq {u w : AsymptoticVector3 →L[𝓡] 𝓡} (hu : UnitCov u) (hw : UnitCov w)
    (hk : ∀ v, u v = 0 ↔ w v = 0) (v) : ‖u v‖ = ‖w v‖ := by
  obtain ⟨y, hy, hy'⟩ := hw.one
  obtain ⟨x, hx, hx'⟩ := hu.one
  have a := congrArg norm (minor_of_kernel hk v x)
  have b := congrArg norm (minor_of_kernel hk v y)
  rw [hx', mul_one] at a
  rw [hy', mul_one] at b
  trop [hx, hy, hw.le x, hu.le y, a, b]

end

lemma Patch.Good.unitCov {p : Patch} (hp : p.Good) {v} (hv : ‖v‖ < 1) :
    UnitCov (dotBiLinear (p.n v)) where
  le z := (norm_dotProduct_le (p.n v) z).trans (by trop [(hp.co hv).le])
  one := by
    refine ⟨asymptoticUnitVec p.i, (norm_asymptoticUnitVec _).le, ?_⟩
    change p.n v ⬝ᵥ asymptoticUnitVec p.i = 1
    simp [asymptoticUnitVec, hp.normed hv]

omit [Params] in
lemma dirDerivWithin_boxMap {back} {x y} (hb : Regular back) (u v) :
    dirDerivWithin univ u (boxMap x y back) v = Sinv x
      (dirDerivWithin univ (S y u) back (pos y v)) := by
  unfold boxMap
  rw [(regular_coord x).gcdr.dirDerivWithin_after
    (hb.after (regular_pos y)).gcdr, dirDerivWithin_coord,
    hb.gcdr.dirDerivWithin_after (regular_pos y).gcdr, dirDerivWithin_pos]

namespace Shape.Good

variable {s : Shape} (hs : s.Good) {x v : AsymptoticVector3} (hx : s.mark x) (hc : ¬s.cap x)

include hs hx hc

lemma norm_normal (d : AsymptoticVector3) :
    ‖s.normal x v d‖ = shortLen x * ‖s.row x v d‖ := by
  rw [normal_apply, norm_mul, hs.pivot hx hc]

lemma normal_bound (hv : ‖v‖ < 1) (d) :
    ‖s.normal x v d‖ ≤ ‖d‖ := by
  rw [hs.norm_normal hx hc]
  have h : ‖s.row x v d‖ ≤ ‖Sinv x d‖ :=
    ((hs.slope hx hc).unitCov hv).le (Sinv x d)
  trop [h, (Sinv x).le_opNorm d, (hs.box hx).norm_Sinv_le]

lemma normal_unit (hv : ‖v‖ < 1) : UnitCov (s.normal x v) where
  le := hs.normal_bound hx hc hv
  one := by
    refine ⟨asymptoticUnitVec (s.patch x).i, (norm_asymptoticUnitVec _).le, ?_⟩
    rw [normal_apply, ← smul_eq_mul, ← map_smul, ← S_asymptoticUnitVec, row_apply, (hs.box hx).Sinv_S]
    simp [asymptoticUnitVec, (hs.slope hx hc).normed hv]

omit hc in
lemma normal_zero (d : AsymptoticVector3) :
    s.normal x v d = 0 ↔ (s.patch x).n v ⬝ᵥ Sinv x d = 0 := by
  rw [normal_apply, row_apply]
  exact mul_eq_zero_iff_left ((hs.box hx).len_pos _).ne'

lemma normal_rebase (hv : ‖v‖ < 1) (d) :
    ‖s.normal (pos x v) 0 d‖ = ‖s.normal x v d‖ := by
  have hy := hs.full hx hv
  have c := mt (hs.cap_pos hx hv).mp hc
  apply (hs.normal_unit hy c (by simp)).norm_eq (hs.normal_unit hx hc hv)
  intro u
  rw [hs.normal_zero hx, hs.normal_zero hy, ← hs.tan_pos hx hc hv]
  rfl

lemma row_pos (hv : ‖v‖ < 1) (d) :
    ‖s.row (pos x v) 0 d‖ = ‖s.row x v d‖ := by
  have h := hs.normal_rebase hx hc hv d
  have m := (hs.box hx).pos_mem_cell.mpr hv
  have sh : shortLen (pos x v) = shortLen x := by
    rw [shortLen, (hs.box hx).norm_L_eq m, (hs.box hx).norm_K_eq m]
  rw [hs.norm_normal (hs.full hx hv) (mt (hs.cap_pos hx hv).mp hc),
    hs.norm_normal hx hc, sh] at h
  exact mul_left_cancel₀ (hs.box hx).short_pos.ne' h

end Shape.Good

end

/-!
## Finite conormal estimates plus first derivatives

A little algebra for the transported tangent estimates
and the terminal slope.
-/

section
variable {Y : Type} {Y₀ : ℕ → Type}
  [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

/-- Through `k` conormal derivatives, also on every first derivative
(in box coordinates). -/
structure Plus (k : ℕ) (P : Set (AsymptoticVector3 → AsymptoticVector3))
    (f : AsymptoticVector3 → Y) (x : AsymptoticVector3) (A : ℝ) : Prop where
  co : CoLe k P f x A
  dif : ∀ i, CoLe k P (dirDerivWithin univ (asymptoticUnitVec i) f) x A

variable {k : ℕ} {P : Set (AsymptoticVector3 → AsymptoticVector3)} {x : AsymptoticVector3} {A B : ℝ}

namespace Plus

variable {f g : AsymptoticVector3 → Y}

lemma mono (h : Plus k P f x A) (hab : A ≤ B) : Plus k P f x B :=
  ⟨h.co.mono hab, fun i => (h.dif i).mono hab⟩

lemma congr (h : Plus k P f x A) (e : g =ᶠ[𝓝 x] f) : Plus k P g x A := by
  refine ⟨h.co.congr e, fun i => (h.dif i).congr ?_⟩
  filter_upwards [e.fderiv (𝕜 := 𝓡)] with y hy
  simp [dirDerivWithin, hy]

lemma const (y : Y) : Plus k P (fun _ => y) x ‖y‖ := by
  refine ⟨(coAt_const le_rfl).coLe _, fun i => ?_⟩
  rw [show dirDerivWithin univ (asymptoticUnitVec i)
    (fun _ => y) = fun _ => 0 from funext fun _ => dirDerivWithin_const ..]
  exact (coAt_const (by simp)).coLe _

lemma sum [ModelVectorSpace Y Y₀] {ι : Type} [Fintype ι] {f : ι → AsymptoticVector3 → Y}
    (nn : 0 ≤ A) (h : ∀ i, Plus k P (f i) x A) :
    Plus k P (fun x => ∑ i, f i x) x A := by
  refine ⟨.sum nn fun i _ => (h i).co, fun j => ?_⟩
  apply (CoLe.sum (s := Finset.univ) nn fun i _ => (h i).dif j).congr
  filter_upwards [eventually_all.mpr fun i => (h i).co.reg.eventually] with y hy
  exact dirDerivWithin_sum (fun i _ => (hy i).cdr) _

section
variable {a b : AsymptoticVector3 → 𝓡}

lemma smul [ModelVectorSpace Y Y₀] (ha : Plus k P a x A) (hf : Plus k P f x B) :
    Plus k P (fun x => a x • f x) x (A * B) := by
  refine ⟨ha.co.smul hf.co, fun i => ?_⟩
  apply (((ha.dif i).smul hf.co).add_same (ha.co.smul (hf.dif i))).congr
  filter_upwards [ha.co.reg.eventually, hf.co.reg.eventually] with y h g
  exact h.cdr.dirDerivWithin_smul g.cdr _

lemma mul (ha : Plus k P a x A) (hb : Plus k P b x B) :
    Plus k P (fun x => a x * b x) x (A * B) := ha.smul hb

lemma unit_inv (ha : Plus k P a x 1) (n : ‖a x‖ = 1) :
    Plus k P (fun x => (a x)⁻¹) x 1 := by
  have nz := norm_ne_zero_iff.mp (n.symm ▸ one_ne_zero)
  have p := ha.co.inv nz n.ge
  rw [inv_one] at p
  refine ⟨p, fun i => ?_⟩
  have q := ((ha.dif i).mul (p.mul p)).neg
  simp only [mul_one] at q
  apply q.congr
  filter_upwards [ha.co.reg.eventually, ha.co.reg.diff.continuousAt.eventually_ne nz] with y h n
  rw [h.cdr.dirDerivWithin_inv n, div_eq_mul_inv, sq, mul_inv]

end

variable {d : ℕ} {p : AsymptoticVector3 → AsymptoticVector d}

lemma apply (h : Plus k P p x A) (i) : Plus k P (fun y => p y i) x A := by
  refine ⟨h.co.apply _, fun j => ((h.dif j).apply i).congr ?_⟩
  filter_upwards [h.co.reg.eventually] with y hy
  exact hy.cdr.dirDerivWithin_apply _ _

lemma pi (nn : 0 ≤ A) (h : ∀ i, Plus k P (fun y => p y i) x A) : Plus k P p x A := by
  have c : CoLe k P p x A := .pi nn fun i => (h i).co
  refine ⟨c, fun j => .pi nn fun i => ((h i).dif j).congr ?_⟩
  filter_upwards [c.reg.eventually] with y hy
  exact (hy.cdr.dirDerivWithin_apply _ _).symm

lemma dot {q : AsymptoticVector3 → AsymptoticVector d} (h : Plus k P p x 1) (g : Plus k P q x 1) :
    Plus k P (fun y => p y ⬝ᵥ q y) x 1 :=
  sum zero_le_one (fun i => ((h.apply i).mul (g.apply i)).mono (mul_one _).le)

lemma comp [ModelVectorSpace Y Y₀] {Q}
    {φ : AsymptoticVector3 → AsymptoticVector3} (hf : Plus k Q f (φ x) A)
    (hp : Plus k P φ x 1) (hex : ∀ j, k = j + 1 → CoExpansion j P Q φ x) :
    Plus k P (fun y => f (φ y)) x A := by
  have pull {g : AsymptoticVector3 → Y} (h : CoLe k Q g (φ x) A) :
    CoLe k P (fun y => g (φ y)) x A := by
    cases k with
    | zero => exact coLe_step (h.reg.comp hp.co.reg) h.le (by simp)
    | succ j => exact h.comp_expansion (hex _ rfl)
  refine ⟨pull hf.co, fun i => ?_⟩
  have j : CoLe k P (fun y => ∑ j, dirDerivWithin univ
    (asymptoticUnitVec i) φ y j • dirDerivWithin univ (asymptoticUnitVec j) f (φ y)) x A :=
    .sum hf.co.nonneg fun j _ =>
      (((hp.dif i).apply j).smul (pull (hf.dif j))).mono (one_mul _).le
  apply j.congr
  filter_upwards [hp.co.reg.eventually,
    hp.co.reg.diff.continuousAt.eventually hf.co.reg.eventually] with y py fy
  rw [fy.cdr.dirDerivWithin_after py.cdr, dirDerivWithin_eq_sum_asymptoticUnitVec]

lemma dirDerivWithin_le [IsUltrametricDist Y] (hf : Plus k P f x A) (v) :
    ‖dirDerivWithin univ v f x‖ ≤ ‖v‖ * A :=
  norm_dirDerivWithin_le_of_asymptoticUnitVec (fun i => (hf.dif i).le) v

lemma from_jet [ModelVectorSpace Y Y₀] [Params] [FarApart] {m : Mask}
    (h : ∀ j, k = j + 1 → m.Through j x)
    (hf : JetBound {v | ‖v‖ ≤ 1} f x A) : Plus k m.fields f x A := by
  have lift {g : AsymptoticVector3 → Y}
    (hg : JetBound {v | ‖v‖ ≤ 1} g x A) : CoLe k m.fields g x A := by
    cases k
    · exact coLe_step hg.reg (CJet.coAt hg).le (by simp)
    · exact (h _ rfl).of_jet (hg.mono_ball (by trop []))
  exact ⟨lift hf, fun i => lift (hf.cd (norm_asymptoticUnitVec i).le)⟩

end Plus

lemma lip_origin [ModelVectorSpace Y Y₀] {f : AsymptoticVector3 → Y} (reg : RegularOn f small)
    (h : ∀ y, ‖y‖ < 1 → ∀ v, ‖dirDerivWithin univ v f y‖ ≤ ‖v‖) (hx : ‖x‖ < 1) :
    ‖f x - f 0‖ ≤ ‖x‖ := by
  have seg : ∀ t ∈ Icc (0 : 𝓡) 1, (0 : AsymptoticVector3) + t • x ∈ small := fun t ht =>
    mem_small.mpr (by rw [zero_add]; trop [hx, col_unit_le ht])
  conv_lhs => rw [← zero_add x]
  exact reg.step Metric.isOpen_ball seg fun t ht => h _ (mem_small.mp (seg t ht)) _

lemma lip_origin_jet [ModelVectorSpace Y Y₀] {f : AsymptoticVector3 → Y} (reg : RegularOn f small)
    (h : ∀ y, ‖y‖ < 1 → JetBound {w | ‖w‖ ≤ 1} f y 1) (hx : ‖x‖ < 1) :
    ‖f x - f 0‖ ≤ ‖x‖ :=
  lip_origin reg
    (fun _ hy v => by simpa using ((h _ hy).map.dirDerivWithin_ball zero_lt_one v).norm) hx

lemma Plus.lip [ModelVectorSpace Y Y₀] [IsUltrametricDist Y]
    {f : AsymptoticVector3 → Y} (reg : RegularOn f small)
    (h : ∀ y, ‖y‖ < 1 → Plus k P f y 1) (hx : ‖x‖ < 1) :
    ‖f x - f 0‖ ≤ ‖x‖ :=
  lip_origin reg (fun y hy v => by simpa using (h y hy).dirDerivWithin_le v) hx

variable [Params]

lemma Patch.Good.plus {p : Patch} (h : p.Good) (hx : ‖x‖ < 1) (k) :
    Plus k p.fields p.n x 1 :=
  ⟨(h.co hx).coLe _, fun i => (h.co_dirDerivWithin i hx).coLe _⟩

end

/-!
## Making patches by pulling back the normal

A single local construction applicable also when the map highly contracts
some directions. Start with a good patch. Assume the pullback normal
(row of covector components in the source box) has a unit pivot at
the center. Then just normalize it by the pivot function.

First get same pivot size everywhere by Lip control. Thus pull criterion;
bootstrap conormal bounds using Mask through each order.
-/

namespace Patch

/-- Pull back the box normal to a box covector. -/
def row (p : Patch) (φ : AsymptoticVector3 → AsymptoticVector3)
    (v : AsymptoticVector3) (i : Fin 3) : 𝓡 :=
  p.n (φ v) ⬝ᵥ dirDerivWithin univ (asymptoticUnitVec i) φ v

def repatch (p : Patch) (φ : AsymptoticVector3 → AsymptoticVector3) (i : Fin 3) : Patch :=
  ⟨i, fun v => (p.row φ v i)⁻¹ • p.row φ v⟩

variable {p q : Patch} {φ : AsymptoticVector3 → AsymptoticVector3} {v : AsymptoticVector3}

lemma row_dot (p : Patch) (φ : AsymptoticVector3 → AsymptoticVector3) (v u) :
    p.row φ v ⬝ᵥ u = p.n (φ v) ⬝ᵥ dirDerivWithin univ u φ v := by
  rw [dirDerivWithin_eq_sum_asymptoticUnitVec, dotProduct_sum]
  simp only [dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm]
  rfl

variable [Params]

lemma Good.row_reg (hp : p.Good) (h : Local φ) : RegularOn (p.row φ) small :=
  RegularOn.pi fun i => (hp.reg.comp h.reg h.maps).dot
    (h.reg.cds_univ Metric.isOpen_ball [asymptoticUnitVec i])

variable [FarApart]

namespace Good

variable (g : p.Good) (h : Local φ) {x : AsymptoticVector3}
include g h

lemma row_plus (hx : ‖x‖ < 1) {m : Mask} {k}
    (ht : ∀ j, k = j + 1 → m.Through j x)
    (hex : ∀ j, k = j + 1 → CoExpansion j m.fields p.mask.fields φ x) :
    Plus k m.fields (p.row φ) x 1 := by
  have hp := h.jet hx
  have gn := (g.plus (mem_small.mp (h.maps (mem_small.mpr hx))) k).comp
    (.from_jet ht hp) hex
  exact .pi zero_le_one fun i => gn.dot (.from_jet ht (hp.cd (norm_asymptoticUnitVec i).le))

lemma row_base (hx : ‖x‖ < 1) :
    Plus 0 p.mask.fields (p.row φ) x 1 :=
  g.row_plus h hx (by simp) (by simp)

lemma row_le (hx : ‖x‖ < 1) : ‖p.row φ x‖ ≤ 1 := (g.row_base h hx).co.le

variable {i : Fin 3} (hi : ‖p.row φ 0 i‖ = 1)
include hi

lemma row_unit (hx : ‖x‖ < 1) : ‖p.row φ x i‖ = 1 := by
  have l := Plus.lip (g.row_reg h) (fun _ hy => g.row_base h hy) hx
  have d : ‖p.row φ x i - p.row φ 0 i‖ < 1 :=
    (norm_le_pi_norm _ i).trans_lt (l.trans_lt hx)
  exact um_eq hi d

lemma row_ne (hx : ‖x‖ < 1) : p.row φ x i ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [g.row_unit h hi hx]; exact one_ne_zero)

lemma pivot_repatch (hx : ‖x‖ < 1) : (p.repatch φ i).n x i = 1 :=
  inv_mul_cancel₀ (g.row_ne h hi hx)

lemma pull : p.Pull (p.repatch φ i) φ where
  norm {v} hv u := by
    simp only [repatch, smul_dotProduct, row_dot, norm_smul, norm_inv, g.row_unit h hi hv,
      inv_one, one_mul]

lemma plus_repatch (hx : ‖x‖ < 1) (k) :
    Plus k (p.repatch φ i).fields (p.repatch φ i).n x 1 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have t j (eq : k = j + 1) : (p.repatch φ i).mask.Through j x :=
      fun _ => (ih _ (by omega)).co
    have r := g.row_plus h hx t fun j eq =>
      (t j eq).expansion hx (h.jet hx) (fun _ _ hz => g.pivot_repatch h hi hz) id
        (fun _ => g.pull h hi)
    exact (((r.apply i).unit_inv (g.row_unit h hi hx)).smul r).mono (mul_one _).le

lemma good_repatch : (p.repatch φ i).Good where
  reg :=
    (((g.row_reg h).apply i).inv (fun _ hy => g.row_ne h hi (mem_small.mp hy))).smul (g.row_reg h)
  normed _ := g.pivot_repatch h hi
  co _ hx := coAt_iff_coLe.mpr fun k => (g.plus_repatch h hi hx k).co
  co_dirDerivWithin j _ hx := coAt_iff_coLe.mpr fun k => (g.plus_repatch h hi hx k).dif j

end Good

/-- Make a patch (with conormal estimates) from one central test
on the pulled back normal. We want to normalize on a *short* box
axis, so we test on a displacement `v` no bigger than that scale. -/
lemma Good.exists_patch (hp : p.Good) (h : Local φ) {y}
    (hv : ‖v‖ ≤ shortLen y) (full : 1 ≤ ‖p.row φ 0 ⬝ᵥ Sinv y v‖) :
    ∃ q : Patch, q.Good ∧ p.Pull q φ ∧ ‖len y q.i‖ = shortLen y := by
  obtain ⟨i, _, a⟩ := IsUltrametricDist.exists_norm_finsetSum_le Finset.univ
    (fun i => p.row φ 0 i * Sinv y v i)
  rw [← dotProduct, Sinv_apply] at a
  have b := (norm_le_pi_norm _ i).trans (hp.row_le h (x := 0) (by simp))
  have c := (norm_le_pi_norm v i).trans hv
  have d := le_norm_len y i
  have hi : ‖p.row φ 0 i‖ = 1 := by trop
  have hl : ‖len y i‖ = shortLen y := by trop
  exact ⟨_, hp.good_repatch h hi, hp.pull h hi, hl⟩

lemma Pull.cost {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
    [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]
    (hp : p.Pull q φ) (hq : q.Good) (h : Local φ) (hv : ‖v‖ < 1)
    {f : AsymptoticVector3 → Y} {A} (hf : CoAt p.fields f (φ v) A) :
    CoAt q.fields (fun z => f (φ z)) v A := by
  apply coAt_iff_coLe.mpr
  intro k
  have t : q.mask.Through k v := by
    intro _
    exact (hq.co hv).coLe _
  have e := t.expansion (p := p.mask) hv (h.jet hv) (fun _ _ m => hq.normed m) id (fun _ => hp)
  exact e.push (hf.coLe k) (Nat.le_succ _)

end Patch
end HarmonicTransfer.Tip

end

end OAI.MathematicalPhysics.NavierStokes
