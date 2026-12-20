module
public import OAI.NumberTheory.BSD.RADCOM.C15.Propagation.Mesh
public import OAI.NumberTheory.BSD.RADCOM.C15.Propagation
public import OAI.NumberTheory.BSD.RADCOM.C15.AlignWidth
public import OAI.NumberTheory.BSD.RADCOM.Cat.Back.API
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Integral
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor
import OAI.NumberTheory.BSD.RADCOM.Mix.Incidence
import OAI.NumberTheory.BSD.RADCOM.HMat.Scale
import OAI.NumberTheory.BSD.RADCOM.HMat.Cross

/-!
# A diagonal price reduction: geometry of widths

We restore to two specified smaller widths after a diagonal
shortening. Weighted-CS gives an intermediate PSD decrement up to
an auxiliary difference square. The latter is free by twinness.
Then we reduce alignment to vanishing along all resulting relays.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Mix.Market
variable {T : Tower} {W : Coh} {a : ℕ} {M : Mix T W a} {S : Market M}

/-- Data for one use of price reduction. Widths w,z to w',z'. -/
structure Move (S : Market M) where
  p : Post a
  q : Post a
  twins : p.Twin q
  e : ℚ
  w : ℚ
  z : ℚ
  w' : ℚ
  z' : ℚ
  pos : 0 < e
  posW' : 0 < w'
  posZ' : 0 < z'
  decW : w' < w
  decZ : z' < z
  room : e / (w-w') + e / (z-z') < 1

namespace Move
variable (m : S.Move)

lemma posW : 0 < m.w := m.posW'.trans m.decW
lemma posZ : 0 < m.z := m.posZ'.trans m.decZ

lemma eW : m.e < m.w-m.w' :=
  (div_lt_one (sub_pos.mpr m.decW)).mp
    ((lt_add_of_pos_right _ (div_pos m.pos (sub_pos.mpr m.decZ))).trans m.room)

lemma eZ : m.e < m.z-m.z' :=
  (div_lt_one (sub_pos.mpr m.decZ)).mp
    ((lt_add_of_pos_left _ (div_pos m.pos (sub_pos.mpr m.decW))).trans m.room)

lemma okW : m.p.OK (S.form m.p m.w) m.w := S.ok m.p m.posW
lemma okZ : m.q.OK (S.form m.q m.z) m.z := S.ok m.q m.posZ
lemma okW' : m.p.OK (S.form m.p m.w') m.w' := S.ok m.p m.posW'
lemma okZ' : m.q.OK (S.form m.q m.z') m.z' := S.ok m.q m.posZ'

abbrev block := m.p.fr ⊔ m.q.fr
abbrev src := S.form m.p m.w + S.form m.q m.z
abbrev dst := S.form m.p m.w' + S.form m.q m.z'
abbrev diff := m.p.diff m.q
abbrev diag := m.e • m.diff.sq
abbrev mid := m.src - m.diag

lemma apart : m.p.fr.Apart m.q.fr := m.twins.apart.fr

lemma row : m.block.Row m.diff := m.twins.apart.row_diff

lemma okSrc : m.block.OK m.src := m.okW.ok.add m.okZ.ok m.apart
lemma okDst : m.block.OK m.dst := m.okW'.ok.add m.okZ'.ok m.apart
lemma width : m.diag.Width m.block.mark := m.row.width.rat_smul _

private lemma fee {b e : ℝ} (hb : 0 < b) (x d : ℝ) :
    2*e*d*x ≤ b*x^2 + e/b*e*d^2 := by
  field_simp
  linear_combination sq_nonneg (b*x-e*d)

private lemma fees {b n t e : ℝ} (hb : 0 < b) (hn : 0 < n) (ht : 0 < t) (he : 0 < e)
    (sum : e/b + e/n + e/t = 1) {x y z d : ℝ} (hd : 0 ≤ d) (h : d ≤ x+y+z) :
    e*d^2 ≤ b*x^2 + n*y^2 + t*z^2 := by
  linear_combination
    fee (e := e) hb x d + fee (e := e) hn y d + fee (e := e) ht z d +
    2*e*d*h + e*d^2*sum

private lemma squares {b n e : ℚ} (hb : 0 < b) (hn : 0 < n) (he : 0 < e)
    (h : e/b + e/n < 1)
    {D : QRow ℕ} (X Y Z : QRow ℕ) (d : D = X-Y+Z) :
    ∃ t : ℚ, 0 < t ∧ e • D.sq ≤ b • X.sq + n • Y.sq + t • Z.sq := by
  let t := e / (1-(e/b+e/n))
  have ht : 0 < t := div_pos he (sub_pos.mpr h)
  have sum : e/b + e/n + e/t = 1 := by
    dsimp [t]
    rw [div_div_cancel₀ he.ne', add_sub_cancel]
  refine ⟨t,ht,HMat.le_iff.mpr fun v => ?_⟩
  simp only [← Rat.cast_smul_eq_qsmul ℝ, HMat.add_quad, HMat.smul_quad, QMat.sq_quad]
  refine fees (by positivity) (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast sum) (norm_nonneg _) ?_
  rw [d, QMat.add_mul, QMat.sub_mul]
  exact (norm_add_le ..).trans (add_le_add_left (norm_sub_le ..) _)

open scoped RealInnerProductSpace

private lemma cushion :
    ∃ L : HMat ℕ, L.Step ∧ L.On m.block.aux ∧ ⟪L, m.block.gram⟫ = 0 ∧ m.dst - L ≤ m.mid := by
  let j := S.c • (QMat.unitRow m.p.u - QMat.unitRow m.q.u)
  obtain ⟨t,ht,h⟩ := squares (sub_pos.mpr m.decW) (sub_pos.mpr m.decZ) m.pos m.room
    (D := m.diff)
    (QMat.unitRow m.p.z - S.c • QMat.unitRow m.p.u)
    (QMat.unitRow m.q.z - S.c • QMat.unitRow m.q.u) j
    (by rw [diff, Post.diff, show j = _ from smul_sub ..]; abel)
  have mp : m.p.lane ∈ m.block.slots := Finset.mem_union_left _ (by simp)
  have mq : m.q.lane ∈ m.block.slots := Finset.mem_union_right _ (by simp)
  refine ⟨t • j.sq, ?_, ?_, ?_, ?_⟩
  · have hp : (QMat.unitRow m.p.u).Ray .E := m.p.color_u ▸ QMat.Graded.unitRow _
    have hq : (QMat.unitRow m.q.u).Ray .E := m.q.color_u ▸ QMat.Graded.unitRow _
    exact (HMat.Step.sq ((hp.sub hq).rat_smul _)).rat_smul ht.le
  · dsimp only [j]
    rw [QMat.sq_rat_smul]
    exact (((QMat.cols_unitRow (Frame.μ_mem_aux.mpr mp)).sub
      (QMat.cols_unitRow (Frame.μ_mem_aux.mpr mq))).sq.rat_smul _).rat_smul t
  · dsimp only [j, Post.u]
    simp only [← Rat.cast_smul_eq_qsmul ℝ, real_inner_smul_left, Frame.inner_sq_gram,
      QMat.smul_mul, QMat.sub_mul, Frame.unitRow_mul_incidence _ mp,
      Frame.unitRow_mul_incidence _ mq, m.twins.axis, sub_self, smul_zero, norm_zero]
    ring
  · rw [mid, le_sub_comm]
    refine h.trans_eq ?_
    rw [sub_smul, sub_smul]
    unfold dst src form Post.ray
    abel

private lemma mark_le :
    m.dst.onSet m.block.mark ≤ m.mid.onSet m.block.mark := by
  obtain ⟨_,_,u,_,h⟩ := m.cushion
  simpa only [HMat.onSet_sub, u.onSet_eq_zero m.okSrc.valid.disj.symm, sub_zero] using
    HMat.onSet_mono (m.block.mark : Set ℕ) h

private lemma mid_width : m.mid.Width m.block.axes :=
  m.okSrc.width.sub (m.width.mono m.block.mark_sub)

lemma fit : m.block.Fits m.src m.diag :=
  ⟨m.okSrc, m.okDst.of_mark_le m.mid_width m.mark_le, m.width.on⟩

lemma mid_test {D} (h : m.block.Fits m.dst D) : m.block.Fits m.mid D :=
  h.of_mark_le m.mid_width m.mark_le

lemma after {D} (h : m.block.Fits m.dst D) : m.block.Fits (m.src-D) m.diag := by
  convert (m.mid_test h).sub.fits_add m.width (smul_nonneg m.pos.le m.diff.sq_nonneg) using 1
  rw [mid]
  abel

lemma tails [M.Restores] : ∃ s, M.Reaches m.block m.mid m.dst s := by
  obtain ⟨_,d,u,z,h⟩ := m.cushion
  exact M.reaches m.fit.sub m.okDst d u z h

/-! ### Reduction to relays -/

open Sheet LitMult

abbrev theta := wall T.E .E m.diff 0 m.e
abbrev toll : ℝ := m.e * wallCost T.E

abbrev srcBundle := S.aob m.p m.w * S.aob m.q m.z
abbrev dstBundle := S.aob m.p m.w' * S.aob m.q m.z'
abbrev srcX := S.xob m.p m.w * S.xob m.q m.z
abbrev dstX := S.xob m.p m.w' * S.xob m.q m.z'

lemma good [Arithmetic] : Good m.diag m.theta m.toll :=
  good_wall _ m.row.integral .zero m.pos.le

variable [W.Here]

/-- The restoration and diagonal shortening give relays.
An image bound after tests suffices in place of explicit commutation. -/
structure Relay (f : W.G.Arr) : Prop where
  typed : f :ₒ m.dstX ⟶ m.srcX
  integral : W.Integral m.dstBundle ((W.place none).shift m.toll m.srcBundle) f
  test {d u} : m.block.Fits m.dst d → m.block.Fits m.src d → Adm d u →
    f.map (M.mult m.block m.dst d u).im ≤
      (M.mult m.block m.src d u).map
        (M.mult m.block (m.src-d) m.diag m.theta).im

variable [M.Laws]

lemma obj_src : M.obj m.block m.src = m.srcBundle :=
  M.obj_add m.apart m.okW.ok m.okZ.ok

lemma obj_dst : M.obj m.block m.dst = m.dstBundle :=
  M.obj_add m.apart m.okW'.ok m.okZ'.ok

lemma eta_src : W.η.ob (M.obj m.block m.src) = m.srcX := by
  rw [m.obj_src]; exact W.η.ob_mulT ..

lemma eta_dst : W.η.ob (M.obj m.block m.dst) = m.dstX := by
  rw [m.obj_dst]; exact W.η.ob_mulT ..

variable [Arithmetic] [BackAPI] [M.Action]

private lemma relay {s} (h : M.Reaches m.block m.mid m.dst s)
    {f} (hf : f ∈ s) :
    m.Relay (M.mult m.block m.src m.diag m.theta ⊚ f.front) where
  typed := by
    rw [← m.eta_src, ← m.eta_dst]
    exact (M.mult_on ..).comp (h.typed hf).front_eq
  integral := by
    rw [← m.obj_src, ← m.obj_dst]
    exact (M.integral m.fit m.good).comp (h.integral hf)
  test {d u} hd hs adm := by
    have hm := m.mid_test hd
    have pass : f.front.map (M.mult m.block m.dst d u).im ≤
        (M.mult m.block m.mid d u).im := by
      rw [← (h.typed hf).front_eq.back_map_le_iff, (M.mult_on ..).perp_im, (M.mult_on ..).perp_im,
        Arr.back_front]
      exact h.map_ker hf hm hd adm
    rw [Arr.map_comp]
    refine (Arr.map_mono _ pass).trans ?_
    rw [← Arr.im_comp, ← Arr.im_comp, ← M.mult_mul m.fit hm m.good.adm adm,
      ← M.mult_mul hs (m.after hd) adm m.good.adm, add_comm, mul_comm]

/-- Relay vanishing implies alignment via joint kernel. -/
lemma stripe [M.Restores] {U V : W.G.Back.Cut}
    (u : U ≤ (S.xob m.p m.w).back.full)
    (v : V ≤ (S.xob m.q m.z).back.full)
    (vanish : ∀ f, m.Relay f → f.back.map (U*V) = ⊥) :
    M.Stripe S.c m.p m.q m.w m.z U V m.e := by
  refine ⟨m.twins.apart, u, v, ?_⟩
  let g := M.short m.block m.src m.diag m.theta
  have t : g :ₒ m.srcX.back ⟶ M.H m.block m.mid := by
    rw [← m.eta_src]
    exact M.short_on ..
  have uv : U*V ≤ g.src.full := by
    rw [t.src, srcX, Ob.back_mul, Ob.full_mul]
    exact mul_le_mul' u v
  change U*V ≤ g.ker
  rw [← Arr.map_eq_bot_iff uv]
  obtain ⟨_,h⟩ := m.tails
  have l : g.map (U*V) ≤ (M.H m.block m.mid).full := by wt
  refine h.joint l fun f hf => ?_
  rw [← Arr.map_eq_bot_iff (by rwa [(h.typed hf).src])]
  have e := vanish _ (m.relay h hf)
  rwa [Arr.back_comp, Arr.back_front, Arr.map_comp] at e

end Move
end OAI.NumberTheory.BSD.RADCOM.Mix.Market
