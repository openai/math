module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.LocalCoordinatesAndGeometricData
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Basic
import OAI.Analysis.AsymptoticField.Taylor
import OAI.Analysis.AsymptoticField.Integral
import OAI.Analysis.AsymptoticField.MatrixNorm


open OAI.Analysis.AsymptoticField.ConormalBounds
open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.Tip.Weak
open Analysis.AsymptoticField Set Metric
open scoped FastCol Topology

variable [Scale]

/-! ## Transfer -/

section
attribute [local instance low] ModelVectorSpace.ultraDist
variable {Y : Type} {F : ℕ → Type} [Model Y F] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

section
variable [ModelVectorSpace Y F] {f : AsymptoticVector3 → Y} {A : ℝ}

theorem short_one (hr : RegularOn f small) (hv : ∀ x ∈ small, ‖f x‖ ≤ A)
    (hd : ∀ x ∈ small, ∀ j, ‖dirDerivWithin univ (asymptoticUnitVec j) f x‖ ≤ A) :
      Short 1 small f A := by
  have hn : 0 ≤ A := (norm_nonneg _).trans (hv 0 (by simp [small]))
  apply Short.intro isOpen_ball hr hn hv
  intro j hj v h
  obtain rfl : j = 0 := by omega
  exact Short.intro isOpen_ball (hr.cds_univ isOpen_ball [v]) hn
    (fun x hx => (norm_dirDerivWithin_le_of_asymptoticUnitVec (hd x hx) v).trans
      (mul_le_of_le_one_left hn h))
    (by simp)

end

variable [Params] {p : Patch}

theorem n_short (hp : p.Good) : Short 1 small p.n 1 :=
  short_one hp.reg (fun _ hx => (hp.co (mem_ball_zero_iff.mp hx)).le)
    (fun _ hx j => (hp.co_dirDerivWithin j (mem_ball_zero_iff.mp hx)).le)

theorem n_close (hp : p.Good) {x : AsymptoticVector3} (hx : x ∈ small) :
    ‖p.n x - p.n 0‖ < 1 := by
  have hx' := mem_ball_zero_iff.mp hx
  rw [← zero_add x]
  refine (hp.reg.step isOpen_ball (fun _ ht => step_ball hx' (col_unit_le ht)) ?_).trans_lt hx'
  intro t ht
  have hs : 0 + t • x ∈ small := step_ball hx' (col_unit_le ht)
  exact (norm_dirDerivWithin_le_of_asymptoticUnitVec
    (fun j => (hp.co_dirDerivWithin j (mem_ball_zero_iff.mp hs)).le) x).trans_eq (mul_one _)

omit [Params] in
theorem lower {a b v : AsymptoticVector3} {r : ℝ} (hv : ‖v‖ ≤ r) (he : ‖a - b‖ < 1)
    (ha : r ≤ ‖a ⬝ᵥ v‖) : r ≤ ‖b ⬝ᵥ v‖ := by
  have e : ‖b ⬝ᵥ v‖ = ‖a ⬝ᵥ v‖ := um_eq_rel he (by
    rw [norm_sub_rev, ← sub_dotProduct]
    exact (norm_dotProduct_ultra _ _).trans
      (mul_le_mul_of_nonneg_left (hv.trans ha) (norm_nonneg _)))
  exact ha.trans_eq e.symm

theorem transverse_iff (hp : p.Good) {x v : AsymptoticVector3} (hx : x ∈ small) {r : ℝ}
    (hv : ‖v‖ ≤ r) :
    r ≤ ‖p.n 0 ⬝ᵥ v‖ ↔ r ≤ ‖p.n x ⬝ᵥ v‖ :=
  ⟨lower hv (by rw [norm_sub_rev]; exact n_close hp hx), lower hv (n_close hp hx)⟩

public theorem comp_patch {f : AsymptoticVector3 → Y} {A : ℝ}
    {q : Patch} {φ : AsymptoticVector3 → AsymptoticVector3}
    (hf : Weak (p.n 0) f A) (hp : p.Good) (hq : q.Good)
    (hloc : Patch.Local φ)
    (pull : p.Pull q φ) : Weak (q.n 0) (fun v => f (φ v)) A := by
  have hj := hloc.jet
  rw [um_box_eq] at hj
  have hb : Short 3 small φ 1 :=
    .of_cjet isOpen_ball hloc.reg zero_le_one (fun _ h => hj (mem_ball_zero_iff.mp h))
  refine hf.comp hb hloc.maps (fun z hz v r hv ht => ?_)
  have hd := norm_dirDerivWithin_le_of_asymptoticUnitVec
    (fun j => (hb.deriv (norm_asymptoticUnitVec j).le).norm_le hz) v
  rw [mul_one] at hd
  rw [transverse_iff hp (hloc.maps hz) (hd.trans hv), pull.norm (mem_ball_zero_iff.mp hz)]
  exact (transverse_iff hq hz hv).mp ht

variable {s t : Shape} {x y : AsymptoticVector3} {back : AsymptoticVector3 → AsymptoticVector3}

public theorem pull {f : AsymptoticVector3 → Y} {A : ℝ}
    (hf : Weak ((s.patch x).n 0) (f ∘ pos x) A)
    (hs : s.Good) (ht : t.Good) (hx : s.mark x) (hy : t.mark y) (hc : ¬ t.cap y)
    (hp : s.Pull t x y back) :
    Weak ((t.patch y).n 0) ((f ∘ back) ∘ pos y) A := by
  refine (hf.comp_patch (hs.slope hx (mt hp.cap hc)) (ht.slope hy hc)
    hp.toLocal (hp.transverse hc)).congr (fun z _ => ?_)
  simp only [Function.comp_apply, boxMap, (hs.box hx).pos_coord]

end

/-! ## Line-test duality -/

variable {A B : ℝ}

abbrev I : Set 𝓡 := closedBall (0 : 𝓡) 1
theorem op : IsOpen I := IsUltrametricDist.isOpen_closedBall _ one_ne_zero

abbrev d := dirDerivWithin univ (1 : 𝓡) (Y := 𝓡)

/-- Dual bound against tests of order k on one fixed line. -/
structure Dual (k : ℕ) (f : 𝓡 → 𝓡) (A : ℝ) : Prop where
  reg : RegularOn f I
  test {ψ B} (ht : Test k ψ B) : ‖intervalIntegral 0 1 (fun t => ψ t * f t)‖ ≤ B * A

section
variable {k : ℕ} {f g : 𝓡 → 𝓡}

theorem Dual.congr (hf : Dual k f A) (h : EqOn g f I) : Dual k g A where
  reg := hf.reg.congr h
  test ht := by
    refine le_trans ?_ (hf.test ht)
    exact le_of_eq
      (congrArg _ (intervalIntegral_congr (fun _ hs => congrArg _ (h (interval_sub hs)))))

theorem Dual.mono (hf : Dual k f A) (h : A ≤ B) : Dual k f B where
  reg := hf.reg
  test ht := (hf.test ht).trans (mul_le_mul_of_nonneg_left h ht.nonneg)

theorem Dual.raise (hf : Dual k f A) : Dual (k + 1) f A where
  reg := hf.reg
  test ht := hf.test ⟨ht.toShort.pred, ht.left, ht.right⟩

theorem ni (hf : RegularOn f I) : NearlyInternalOn f (uIcc 0 1) := hf.ni.mono interval_sub

theorem Dual.of_sup (hf : Short 0 I f A) : Dual k f A where
  reg := hf.reg
  test ht := by
    refine intervalIntegral_le (ni (ht.reg.mul hf.reg)) fun t hs => ?_
    rw [norm_mul]
    exact mul_le_mul (ht.toShort.norm_le hs) (hf.norm_le hs) (norm_nonneg _) ht.nonneg

theorem Dual.mul (hf : Dual k f A) (hg : Short k I g B) :
    Dual k (fun t => g t * f t) (B * A) where
  reg := hg.reg.mul hf.reg
  test ht := by simpa only [mul_assoc] using hf.test (ht.mul hg)

theorem Dual.add (hf : Dual k f A) (hg : Dual k g A) :
    Dual k (fun t => f t + g t) A where
  reg := hf.reg.add hg.reg
  test ht := by
    simp only [mul_add, intervalIntegral_add (ni (ht.reg.mul hf.reg)) (ni (ht.reg.mul hg.reg))]
    exact um_add (hf.test ht) (hg.test ht)

theorem Dual.sub (hf : Dual k f A) (hg : Dual k g A) :
    Dual k (fun t => f t - g t) A := by
  simp only [sub_eq_add_neg]
  apply hf.add
  simpa using hg.mul (Short.const op (-1))

theorem Dual.sum {f : Fin 3 → 𝓡 → 𝓡} (h : ∀ i, Dual k (f i) A) :
    Dual k (fun t => ∑ i, f i t) A := by
  simp only [Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

theorem has (hf : RegularOn f I) (t : 𝓡) (ht : t ∈ uIcc 0 1) :
    HasDerivWithinAt f (d f t) (uIcc 0 1) t :=
  (hasDerivAt_dirDerivWithin (hf.regAt (op.mem_nhds (interval_sub ht))).diff).hasDerivWithinAt

theorem Dual.deriv (hf : Dual k f A) : Dual (k + 1) (d f) A := by
  have r : RegularOn (d f) I := hf.reg.cds_univ op [1]
  refine ⟨r, fun {ψ B} ht => ?_⟩
  have hd : Test k (d ψ) B := test_deriv ht.toShort ht.left ht.right
  change ‖intervalIntegral 0 1 (fun t => ψ t • d f t)‖ ≤ _
  rw [intervalIntegral_parts (ni ht.reg) (ni hd.reg) (ni hf.reg) (ni r) (has ht.reg) (has hf.reg),
    ht.left.self_of_nhds, ht.right.self_of_nhds, zero_smul, zero_smul, sub_self, zero_sub, norm_neg]
  exact hf.test hd

end

theorem short_zero {f : 𝓡 → 𝓡} (hr : RegularOn f I)
    (h : ∀ t ∈ I, ‖f t‖ ≤ A) : Short 0 I f A :=
  Short.intro op hr ((norm_nonneg _).trans (h 0 (by simp))) h (by simp)

theorem short_inv {f : 𝓡 → 𝓡} (hf : Short 1 I f A)
    (h : ∀ t ∈ I, A ≤ ‖f t‖) (ha : 0 < A) :
    Short 1 I (fun t => (f t)⁻¹) A⁻¹ := by
  have he t ht := (hf.norm_le ht).antisymm (h t ht)
  have hn t ht := norm_pos_iff.mp (ha.trans_le (h t ht))
  have hr := hf.reg.inv hn
  apply Short.intro_speed op hr (fun t ht => by rw [norm_inv, he t ht])
  refine short_zero (hr.cds_univ op [1]) (fun t ht => ?_)
  rw [(hf.regAt ht).cdr.dirDerivWithin_inv (hn t ht), norm_neg, norm_div, norm_pow, he t ht]
  apply (div_le_div_of_nonneg_right ((hf.deriv norm_one.le).norm_le ht) (sq_nonneg _)).trans
  exact le_of_eq (by field_simp)

/-! ## Patch scalar estimates and tangential derivatives -/

abbrev ax (j : Fin 3) := dirDerivWithin univ (asymptoticUnitVec j) (Y := 𝓡)
def n (p : Patch) (l : Fin 3) (v : AsymptoticVector3) := p.n v l
def tang (p : Patch) (k : Fin 3) (f : AsymptoticVector3 → 𝓡) (v : AsymptoticVector3) :=
  ax k f v - n p k v * ax p.i f v

variable {f : AsymptoticVector3 → 𝓡} {p : Patch}

theorem axReg (hf : RegularOn f small) (j : Fin 3) : RegularOn (ax j f) small :=
  hf.cds_univ isOpen_ball [_]

variable [Params]

theorem tangReg (hp : p.Good) (hf : RegularOn f small) (k : Fin 3) :
    RegularOn (tang p k f) small :=
  (axReg hf k).sub ((hp.reg.apply k).mul (axReg hf p.i))

theorem commute (hp : p.Good) (hf : RegularOn f small) (k j : Fin 3)
    {v} (hv : v ∈ small) :
    tang p k (ax j f) v =
      ax j (tang p k f) v + ax j (n p k) v * ax p.i f v := by
  have hn : RegularAt (n p k) v := (n_short hp |>.apply k).regAt hv
  have hv' := isOpen_ball.mem_nhds hv
  have ha l := (axReg hf l).regAt hv'
  rw [show ax j (tang p k f) v = _ from
    (ha k).cdr.dirDerivWithin_sub (hn.mul (ha p.i)).cdr (asymptoticUnitVec j),
    hn.cdr.dirDerivWithin_mul (ha p.i).cdr]
  unfold tang ax
  have hr := hf.regAt hv'
  rw [hr.dirDerivWithin_comm (asymptoticUnitVec k), hr.dirDerivWithin_comm (asymptoticUnitVec p.i)]
  ring

structure Box (p : Patch) (f : AsymptoticVector3 → 𝓡) (A : ℝ) : Prop where
  reg : RegularOn f small
  co {v} (hv : v ∈ small) : CoAt p.fields f v A

theorem Box.nonneg (hf : Box p f A) : 0 ≤ A :=
  (hf.co (v := 0) (by simp [small])).nonneg

theorem Box.mono (hf : Box p f A) (le : A ≤ B) : Box p f B :=
  ⟨hf.reg, fun hv => (hf.co hv).mono le⟩

theorem Box.tangent (hf : Box p f A) (hp : p.Good) (j : Fin 3) :
    Box p (tang p j f) (te 1 * A) where
  reg := tangReg hp hf.reg j
  co hv := by
    have hm : (fun v => ts (-1) • p.tg j v) ∈ p.fields := Or.inr ⟨j, rfl⟩
    have hc : ‖ts 1‖ ≤ te 1 := (norm_cpowN _).le
    apply ((coAt_const hc).mul ((hf.co hv).cv hm)).congr
    filter_upwards with v
    unfold cv tang Patch.tg n ax dirDerivWithin
    rw [map_smul, map_sub, map_smul, fderivWithin_univ]
    simp only [smul_eq_mul, ← mul_assoc, ts, ← cpowN_add,
      mul_neg, add_neg_cancel, cpowN_zero, one_mul]

theorem normal (hp : p.Good) (l : Fin 3) : Box p (n p l) 1 :=
  ⟨hp.reg.apply l, fun hv => (hp.co (mem_ball_zero_iff.mp hv)).apply l⟩

theorem normal_ax (hp : p.Good) (j l : Fin 3) : Box p (ax j (n p l)) 1 where
  reg := axReg (normal hp l).reg j
  co hv := by
    apply ((hp.co_dirDerivWithin j (mem_ball_zero_iff.mp hv)).apply l).congr
    filter_upwards [isOpen_ball.mem_nhds hv] with v hv'
    exact ((n_short hp).regAt hv').cdr.dirDerivWithin_apply ..

omit [Scale] in
theorem budget : 1 ≤ te 1 :=
  Real.one_le_exp (mul_nonneg (Params.S_pos _ _).le zero_le_one)

/-- Tangential derivatives of slopes are still Lipschitz in all directions. -/
theorem normal_tang (hp : p.Good) (k l : Fin 3) :
    Short 1 small (tang p k (n p l)) (te 1) := by
  have h := (normal hp l).tangent hp k
  rw [mul_one] at h
  refine short_one h.reg (fun _ hv => (h.co hv).le) (fun v hv j => ?_)
  rw [← ax, eq_sub_iff_add_eq.mpr (commute hp (normal hp l).reg k j hv).symm]
  refine um_sub ?_ ?_
  · simpa only [mul_one] using (((normal_ax hp j l).tangent hp k).co hv).le
  · rw [norm_mul]
    exact (ProductBound.le_one ((normal_ax hp j k).co hv).le (norm_nonneg _)
      ((normal_ax hp p.i l).co hv).le).trans budget

/-! ## Along a transverse curve: elementary decomposition and first order -/

structure Line (p : Patch) where
  hp : p.Good
  γ : 𝓡 → AsymptoticVector3
  h : ℝ
  c : Curve (p.n 0) γ h

namespace Line

variable (r : Line p)

/-- Budget for one order of weak differentiation (tangential cost and inverse length). -/
def R := te 1 * r.h⁻¹

theorem budget_R : te 1 ≤ r.R :=
  le_mul_of_one_le_right (Real.exp_pos _).le
    (one_le_inv₀ r.c.pos |>.mpr r.c.small.le)

theorem one_R : 1 ≤ r.R := budget.trans r.budget_R
theorem pos_R : 0 ≤ r.R := zero_le_one.trans r.one_R

theorem box_tang (hf : Box p f A) (l : Fin 3) :
    Box p (tang p l f) (r.R * A) :=
  (hf.tangent r.hp l).mono (mul_le_mul_of_nonneg_right r.budget_R hf.nonneg)

theorem along (hf : RegularOn f small) : RegularOn (f ∘ r.γ) I :=
  hf.comp r.c.reg r.c.maps

theorem box (hf : Box p f A) : Short 0 I (f ∘ r.γ) A :=
  short_zero (r.along hf.reg) (fun _ ht => (hf.co (r.c.maps ht)).le)

theorem short (hf : Short 1 small f A) : Short 1 I (f ∘ r.γ) A :=
  hf.comp r.c.short.pred.pred r.c.maps

def N (l : Fin 3) := n p l ∘ r.γ
def v (l : Fin 3) (t) := dirDerivWithin univ 1 r.γ t l

def ν (t) := ∑ l, r.v l t * r.N l t
-- Split axis k into multiple a of the velocity and a tangential vector w.
def a (k : Fin 3) (t) := r.N k t / r.ν t
def w (k l : Fin 3) (t) := asymptoticUnitVec k l - r.a k t * r.v l t

theorem N_short (l) : Short 1 I (r.N l) 1 :=
  r.short ((n_short r.hp).apply l)

theorem v_short (l) : Short 2 I (r.v l) r.h := r.c.speed.apply l

theorem ν_short : Short 1 I r.ν r.h :=
  Short.sum op r.c.pos.le fun l _ =>
    ((r.v_short l).pred.mul (r.N_short l)).mono (mul_one _).le

theorem ν_lower (t) (ht : t ∈ I) : r.h ≤ ‖r.ν t‖ := by
  change r.h ≤ ‖_ ⬝ᵥ _‖
  rw [dotProduct_comm]
  exact (transverse_iff r.hp (r.c.maps ht) (r.c.speed.norm_le ht)).mp (r.c.transverse ht)

variable {t : 𝓡}

theorem ν_ne (ht : t ∈ I) : r.ν t ≠ 0 :=
  norm_pos_iff.mp (r.c.pos.trans_le (r.ν_lower t ht))

theorem inv_short : Short 1 I (fun t => (r.ν t)⁻¹) r.h⁻¹ :=
  short_inv r.ν_short r.ν_lower r.c.pos

theorem a_short (k) : Short 1 I (r.a k) r.h⁻¹ := by
  unfold a
  simp only [div_eq_mul_inv]
  exact ((r.N_short k).mul r.inv_short).mono (one_mul _).le

theorem a_R (k) : Short 1 I (r.a k) r.R :=
  (r.a_short k).mono (le_mul_of_one_le_left (inv_nonneg.mpr r.c.pos.le) budget)

theorem w_short (k l) : Short 1 I (r.w k l) 1 :=
  ((Short.const op _).sub ((r.a_short k).mul (r.v_short l).pred)).mono
    (max_le ((norm_le_pi_norm _ _).trans (norm_asymptoticUnitVec _).le)
      (inv_mul_cancel₀ r.c.pos.ne').le)

theorem w_dot (k) (t) (g : Fin 3 → 𝓡) :
    ∑ l, r.w k l t * g l = g k - r.a k t * ∑ l, r.v l t * g l := by
  change (asymptoticUnitVec k - r.a k t • (fun l => r.v l t)) ⬝ᵥ g = _
  rw [sub_dotProduct, smul_dotProduct, asymptoticUnitVec_dotProduct]
  rfl

def vt (f : AsymptoticVector3 → 𝓡) (t) := ∑ l, r.v l t * tang p l f (r.γ t)

theorem along_d (hf : RegularOn f small) (ht : t ∈ I) :
    d (f ∘ r.γ) t = r.vt f t + r.ν t * ax p.i f (r.γ t) := by
  have hr := hf.regAt (isOpen_ball.mem_nhds (r.c.maps ht))
  change dirDerivWithin _ _ (fun t => f (r.γ t)) t = _
  rw [Short.dirDerivWithin_comp hr (r.c.short.regAt ht),
    vt, ν, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  simp only [N, Function.comp_apply, tang, mul_sub, ← mul_assoc, sub_add_cancel]
  rfl

theorem aν (k) (ht : t ∈ I) : r.a k t * r.ν t = n p k (r.γ t) :=
  div_mul_cancel₀ _ (r.ν_ne ht)

theorem decomp (hf : RegularOn f small) (k : Fin 3) (ht : t ∈ I) :
    ax k f (r.γ t) =
      r.a k t * d (f ∘ r.γ) t + ∑ l, r.w k l t * tang p l f (r.γ t) := by
  rw [r.along_d hf ht, mul_add, ← mul_assoc _ (r.ν _), r.aν k ht,
    r.w_dot k t (fun l => tang p l f _), ← vt, tang]
  ring

/-- First-order cancellation. -/
theorem first (hf : Box p f A) (k : Fin 3) :
    Dual 1 (ax k f ∘ r.γ) (r.R * A) := by
  have h₁ := ((Dual.of_sup (k := 0) (r.box hf)).deriv.mul (r.a_R k))
  have h₂ := Dual.sum (fun l => Dual.of_sup (k := 1)
    (((r.w_short k l).pred.mul (r.box (r.box_tang hf l))).mono (one_mul _).le))
  exact (h₁.add h₂).congr (fun _ ht => r.decomp hf.reg k ht)

/-! ## The good (Lipschitz) part of d a -/

def acc (t) := ∑ l, d (r.v l) t * r.N l t

def g (k : Fin 3) (t) :=
  ((∑ l, r.w k l t * r.vt (n p l) t) - r.a k t * r.acc t) / r.ν t

theorem g_short (k) : Short 1 I (r.g k) r.R := by
  have ha : Short 1 I r.acc r.h :=
    Short.sum op r.c.pos.le fun l _ =>
      (((r.v_short l).deriv norm_one.le).mul (r.N_short l)).mono (mul_one _).le
  have hb : 0 ≤ te 1 := (Real.exp_pos _).le
  have hvt (l) : Short 1 I (r.vt (n p l)) (te 1) :=
    Short.sum op hb fun j _ =>
      ((r.v_short j).pred.mul (r.short (normal_tang r.hp j l))).mono
        (mul_le_of_le_one_left hb r.c.small.le)
  have hs := Short.sum (s := Finset.univ) op hb
    (fun l _ => ((r.w_short k l).mul (hvt l)).mono (one_mul _).le)
  unfold g
  simp only [div_eq_mul_inv]
  have he : r.h⁻¹ * r.h ≤ te 1 := (inv_mul_cancel₀ r.c.pos.ne').trans_le budget
  exact ((hs.sub ((r.a_short k).mul ha)).mono (max_le le_rfl he)).mul r.inv_short

theorem dν (ht : t ∈ I) :
    d r.ν t = r.acc t + ∑ l, r.v l t * d (r.N l) t := by
  have hv l := (r.v_short l).regAt ht
  have hn l := (r.N_short l).regAt ht
  rw [acc, ← Finset.sum_add_distrib]
  exact (dirDerivWithin_sum (fun l _ => ((hv l).mul (hn l)).cdr) _).trans
    (Finset.sum_congr rfl fun l _ => (hv l).cdr.dirDerivWithin_mul (hn l).cdr _)

theorem da_aux (k) (ht : t ∈ I) :
    d (r.a k) t =
      ((∑ l, r.w k l t * d (r.N l) t) - r.a k t * r.acc t) / r.ν t := by
  rw [r.w_dot k t (fun l => d (r.N l) t), sub_sub, ← mul_add, add_comm _ (r.acc _),
    ← r.dν ht]
  refine (((r.N_short k).regAt ht).cdr.dirDerivWithin_div (r.ν_short.regAt ht).cdr
    (r.ν_ne ht) _).trans ?_
  unfold a d
  field_simp [r.ν_ne ht]

/-- When a is differentiated, only the indicated normal derivative term
can be expensive in the Lipschitz norm. -/
theorem da (k) (ht : t ∈ I) :
    d (r.a k) t = r.g k t + ∑ l, r.w k l t * ax p.i (n p l) (r.γ t) := by
  have e l : r.w k l t * d (r.N l) t =
      r.w k l t * r.vt (n p l) t + r.w k l t * ax p.i (n p l) (r.γ t) * r.ν t := by
    rw [N, r.along_d (normal r.hp l).reg ht, mul_add,
      mul_comm (r.ν _), ← mul_assoc _ _ (r.ν _)]
  rw [r.da_aux k ht, g]
  simp only [e, Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [add_sub_right_comm, add_div, mul_div_cancel_right₀ _ (r.ν_ne ht)]

/-! ## Second order -/

/-- Tangential divergence: `div (f • p.tg l)` on a regular scalar. -/
def D (p : Patch) (l : Fin 3) (f : AsymptoticVector3 → 𝓡) (v : AsymptoticVector3) :=
  tang p l f v - ax p.i (n p l) v * f v

/-- Divergence-form decomposition, using cancellation of the bad part of d a. -/
theorem flux (hf : RegularOn f small) (k : Fin 3) (ht : t ∈ I) :
    ax k f (r.γ t) =
      d (fun s => r.a k s * (f ∘ r.γ) s) t - r.g k t * f (r.γ t) +
        ∑ l, r.w k l t * D p l f (r.γ t) := by
  have hf' := (r.along hf).regAt (op.mem_nhds ht)
  rw [r.decomp hf k ht]
  unfold d
  rw [((r.a_short k).regAt ht).cdr.dirDerivWithin_mul hf'.cdr,
    show dirDerivWithin univ 1 (r.a k) t = _ from r.da k ht, Function.comp_apply]
  simp only [D, mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul]
  ring

theorem pay_second (hf : Box p f A) :
    r.R * A ≤ r.R * (r.R * A) :=
  le_mul_of_one_le_left (mul_nonneg r.pos_R hf.nonneg) r.one_R

theorem comm_bound (hf : Box p f A) (j l : Fin 3) :
    Dual 1 (D p l (ax j f) ∘ r.γ) (r.R * (r.R * A)) := by
  have h₁ := r.first (r.box_tang hf l) j
  have h₂ := (r.first hf p.i).mul ((r.short (normal_tang r.hp j l)).mono r.budget_R)
  have h₃ := (r.box (normal_ax r.hp p.i l)).mul (r.box (r.box_tang hf j))
  rw [one_mul] at h₃
  refine ((h₁.add h₂).sub (.of_sup (h₃.mono (r.pay_second hf)))).congr ?_
  intro t ht
  simp only [Function.comp_apply, D]
  rw [commute r.hp hf.reg l j (r.c.maps ht)]
  unfold tang
  ring

theorem second (hf : Box p f A) (k j : Fin 3) :
    Dual 2 (ax k (ax j f) ∘ r.γ) (r.R * (r.R * A)) := by
  have h₁ := ((r.first hf j).mul (r.a_R k)).deriv
  have h₂ := ((r.first hf j).mul (r.g_short k)).raise
  have h₃ := (Dual.sum (fun l =>
    ((r.comm_bound hf j l).mul (r.w_short k l)).mono (one_mul _).le)).raise
  exact ((h₁.sub h₂).add h₃).congr (fun _ ht => r.flux (axReg hf.reg j) k ht)

end Line

/-! ## Collect the estimates -/

theorem finish (hp : p.Good) (hf : RegularOn f small) (ha : 0 ≤ A)
    (h : ∀ r : Line p, Dual 2 (f ∘ r.γ) (r.R * (r.R * A))) :
    Weak (p.n 0) f (A * te 10) where
  reg := hf
  nonneg := mul_nonneg ha (Real.exp_pos _).le
  test {γ s B ψ} hc ht := by
    have hb : te 1 * te 1 ≤ te 10 := by
      rw [te, ← Real.exp_add, ← mul_add]
      exact Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (by norm_num) (Params.S_pos _ _).le)
    apply ((h ⟨hp, γ, s, hc⟩).test ht).trans
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ ht.nonneg
    calc
      _ = A * (te 1 * te 1) / s ^ 2 := by
        change te 1 * s⁻¹ * (te 1 * s⁻¹ * A) = _
        rw [div_eq_mul_inv, ← inv_pow]
        ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb ha) (sq_nonneg _)

public theorem generate_one (hp : p.Good)
    (hf : RegularOn f small) (h : ∀ v, ‖v‖ < 1 → CoAt p.fields f v A)
    (j : Fin 3) :
    Weak (p.n 0) (dirDerivWithin univ (asymptoticUnitVec j) f) (A * te 10) := by
  have hb : Box p f A := ⟨hf, fun hv => h _ (mem_ball_zero_iff.mp hv)⟩
  exact finish hp (axReg hf j) hb.nonneg (fun r => (r.first hb j).raise.mono (r.pay_second hb))

/-- Two orders of cancellation from two derivatives, locally in a good patch. -/
public theorem generate (hp : p.Good)
    (hf : RegularOn f small) (h : ∀ v, ‖v‖ < 1 → CoAt p.fields f v A)
    (k j : Fin 3) :
    Weak (p.n 0) (dirDerivWithin univ (asymptoticUnitVec k)
      (dirDerivWithin univ (asymptoticUnitVec j) f)) (A * te 10) := by
  have hb : Box p f A := ⟨hf, fun hv => h _ (mem_ball_zero_iff.mp hv)⟩
  exact finish hp (axReg (axReg hf j) k) hb.nonneg (fun r => r.second hb k j)

end HarmonicTransfer.Tip.Weak

end

end OAI.MathematicalPhysics.NavierStokes
