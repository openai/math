module
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.PairData
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.PairsBasic
import OAI.NumberTheory.BSD.RADCOM.HMat.DetBlock
import OAI.NumberTheory.BSD.RADCOM.HMat.SpanBasic

/-!
# Rank calculation for collapse

At the prescribed widths, using the pitch form and scaling.
Substitute by a matrix updating the R-packet coordinates. This
makes the limit direct, including off the positive definite cone.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.PairData

open Filter Topology

variable (a : PairData)

private abbrev f := a.p.proj false a.b
private abbrev g := a.p.proj true a.b

private def trunk (t : ℝ) := t⁻¹ • a.f + t • a.g

private def update (t : ℝ) := (t⁻¹ - 1) • a.g - t⁻¹^2 • a.f

private def shear (s : Finset ℕ) (t : ℝ) :=
  QMat.diagId (a.input s) + a.g.adj * a.update t

variable {t : ℝ} {s : Finset ℕ}



private theorem trunk_sq (ht : t ≠ 0) :
    (a.trunk t).sq =
      (t⁻¹^2 • HMat.diagId a.L + t^2 • HMat.diagId a.R) + a.p.form a.b := by
  apply HMat.ext
  simp only [trunk, f, g, HMat.mat_sq, HMat.mat_add, HMat.mat_smul, HMat.mat_diagId,
    Pairs.mat_form, Pairs.pairing, QMat.adj_add, QMat.adj_smul, QMat.adj_mul,
    QMat.adj_adj, QMat.add_mul, QMat.mul_add, QMat.mul_smul, QMat.smul_mul,
    a.valid.adj_mul_proj, smul_add, smul_smul, mul_inv_cancel₀ ht, inv_mul_cancel₀ ht,
    one_smul, pow_two, L, R]
  abel

private theorem fc : a.f.Cols (a.input s) := (a.p.cols_proj ..).mono a.L_sub
private theorem gc : a.g.Cols (a.input s) := (a.p.cols_proj ..).mono (a.R_sub (s := s))

private theorem fg : a.f * a.g.adj = 0 :=
  a.valid.proj_mul_adj_of_ne (by decide) _ _
private theorem gg : a.g * a.g.adj = 1 := a.valid.proj_mul_adj ..

private theorem f_shear : a.f * a.shear s t = a.f := by
  rw [shear, QMat.mul_add, a.fc.mul_diagId, ← QMat.mul_assoc, a.fg, QMat.zero_mul, add_zero]

private theorem g_shear :
    a.g * a.shear s t = t⁻¹ • a.g - t⁻¹^2 • a.f := by
  rw [shear, QMat.mul_add, a.gc.mul_diagId, ← QMat.mul_assoc, a.gg, QMat.one_mul,
    update, sub_smul, one_smul]
  abel

private theorem trunk_shear (ht : t ≠ 0) :
    (a.trunk t).sq.pull (a.shear s t) = HMat.diagId a.R := by
  rw [← QMat.sq_mul, trunk, QMat.add_mul, QMat.smul_mul, a.f_shear, QMat.smul_mul,
    a.g_shear, smul_sub, smul_smul, mul_inv_cancel₀ ht, one_smul, smul_smul,
    pow_two, ← mul_assoc, mul_inv_cancel₀ ht, one_mul, add_sub_cancel]
  exact HMat.ext (a.valid.adj_mul_proj ..)


variable {A : HMat ℕ}

private theorem L_shear (hs : s ⊆ a.pad) (ha : A.On (a.output s)) :
    A.pull (a.shear s t) = A := by
  rw [← ha.pull_diagId, ← HMat.pull_mul, shear, QMat.mul_add,
    ((QMat.on_diagId _).2.mono a.out_sub).mul_diagId, ← QMat.mul_assoc,
    QMat.mul_eq_zero_of_disjoint_support (QMat.on_diagId _).2
      (a.p.cols_proj true a.b).adj (a.disjoint hs), QMat.zero_mul, add_zero]

private theorem pull_coe (x : ℝ) (M : QMat ℕ ℕ) :
    x^2 • A.pull M = A.pull (x • M) := HMat.ext (by simp [pow_two, smul_smul])

private theorem R_shear (ha : A.On a.R) (ht : t ≠ 0) :
    ((t^2)^2 • A).pull (a.shear s t) =
      A.pull (a.P.adj - t • QMat.diagId a.R) := by
  rw [HMat.smul_pull, ← neg_sq, pull_coe]
  conv_lhs => rw [← ha.pull_diagId]
  have d : a.g.adj * a.g = QMat.diagId a.R := a.valid.adj_mul_proj ..
  have p : a.g.adj * a.f = a.P.adj := by simp [f,g,P, Pairs.pairing]
  rw [← HMat.pull_mul, QMat.mul_smul, ← d, QMat.mul_assoc, a.g_shear, QMat.mul_sub,
    QMat.mul_smul, QMat.mul_smul, p, neg_smul, smul_sub, neg_sub, smul_smul,
    smul_smul, ← mul_pow, mul_inv_cancel₀ ht, one_pow, one_smul, pow_two,
    mul_assoc, mul_inv_cancel₀ ht, mul_one]

private def after (A : HMat ℕ) (c t : ℝ) :=
  a.half A false + (a.half A true).pull (a.P.adj - t • QMat.diagId a.R) + c • HMat.diagId a.R

private theorem pull_shear (hs : s ⊆ a.pad) (ha : A.On (a.input s))
    (c : ℝ) (ht : t ≠ 0) :
    (a.pitch c (a.zoom t c A)).pull (a.shear s t) = a.after A c t := by
  rw [pitch, zoom, add_assoc, ← smul_add, ← a.trunk_sq ht, HMat.add_pull, HMat.add_pull,
    a.L_shear hs (a.half_L hs ha), a.R_shear (a.half_R hs ha) ht, HMat.smul_pull, a.trunk_shear ht]
  rfl

private theorem jacobian (s : Finset ℕ) (t : ℝ) :
    let K := QMat.pick (a.input s)
    (K * a.shear s t * K.adj).gdet = |t⁻¹| ^ a.b := by
  dsimp only
  rw [shear, QMat.mul_add, QMat.add_mul, (QMat.cols_pick _).mul_diagId, QMat.pick_mul_adj,
    ← QMat.mul_assoc _ a.g.adj, QMat.mul_assoc _ (a.update t),
    QMat.gdet_add_mul isUnit_one, QMat.gdet_one, one_mul,
    QMat.inv_one, QMat.mul_one, QMat.mul_assoc, ← QMat.mul_assoc _ (QMat.pick _),
    QMat.adj_mul_pick, a.gc.adj.diagId_mul, update, QMat.sub_mul, QMat.smul_mul,
    QMat.smul_mul, a.fg, a.gg, smul_zero, sub_zero, sub_smul, one_smul, add_sub_cancel,
    QMat.gdet_smul, QMat.gdet_one, mul_one, Nat.card_fin]

private theorem delta (ha : A.On (a.input s)) :
    ((A.pull (a.shear s t)).restr (a.input s)).detP =
      (A.restr (a.input s)).detP * (|t⁻¹| ^ a.b)^2 := by
  rw [← a.jacobian s t, ← HMat.detP_pull_square, HMat.restr_eq (A.pull ..),
    ← HMat.pull_adj, HMat.pull_mul, HMat.pull_mul, ha.restr_pull_pick]

private theorem before_on (hs : s ⊆ a.pad) (ha : A.On (a.input s)) (c : ℝ) :
    (a.pitch c (a.zoom t c A)).On (a.input s) := by
  have f := (a.half_L hs ha).mono a.out_sub
  have g := (a.half_R hs ha).mono (a.R_sub (s := s))
  exact ((f.add (g.smul _)).add
    ((((HMat.on_diagId _).mono a.L_sub).smul _).add
      (((HMat.on_diagId _).mono a.R_sub).smul _) |>.smul _)).add
    (((a.p.on_form _).mono Finset.subset_union_left).smul _)

private theorem after_zero (hs : s ⊆ a.pad) (ha : A.On (a.input s)) {c : ℝ} (hc : 0 < c) :
    ((a.after A c 0).restr (a.input s)).detP =
      ((a.fold A).restr (a.output s)).detP * c ^ a.b := by
  rw [after, zero_smul, sub_zero, ← fold, ← a.axes, (a.fold_on hs ha).detP_restr_add_union
    ((HMat.on_diagId _).smul _) (a.disjoint hs), HMat.smul_restr, HMat.restr_diagId,
    HMat.detP_smul hc.le, HMat.detP_one, mul_one, Nat.card_eq_finsetCard, a.valid.card_axisSet]

/-- Collapse limit. For any supported width. -/
public theorem delta_limit (hs : s ⊆ a.pad) (ha : A.On (a.input s))
    {c : ℝ} (hc : 0 < c) {ι : Type*} {u : ι → ℝ} {l : Filter ι}
    (hn : ∀ i, u i ≠ 0) (hu : Tendsto u l (𝓝 0)) :
    Tendsto (fun i => ((|(u i)⁻¹| ^ a.b)^2 / c ^ a.b) *
      ((a.pitch c (a.zoom (u i) c A)).restr (a.input s)).detP) l
      (𝓝 (((a.fold A).restr (a.output s)).detP)) := by
  have C : Continuous (fun t => ((a.after A c t).restr (a.input s)).detP / c ^ a.b) := by
    unfold after
    fun_prop
  have q := (C.tendsto 0).comp hu
  rw [a.after_zero hs ha hc, mul_div_cancel_right₀ _ (pow_ne_zero _ hc.ne')] at q
  refine q.congr (fun i => ?_)
  rw [Function.comp_apply, ← a.pull_shear hs ha c (hn i), a.delta (a.before_on hs ha c)]
  ring

end OAI.NumberTheory.BSD.RADCOM.C05.PairData
