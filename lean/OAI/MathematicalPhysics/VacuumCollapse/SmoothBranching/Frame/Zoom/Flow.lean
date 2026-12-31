module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.ComoveAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Hamilton
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Zoom.Squeeze
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEParam

/-!
# Hamiltonian zoom flow
-/

/-!
# Hamiltonian motion in the comoving frame

We use the change-of-coordinates law for the extended canonical
one-form, then take exterior derivatives.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Zoom

set_option autoImplicit false

@[expose] public section

noncomputable section
section
open SmoothBranching.Extensions Zoom.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter Bichar
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

section
open scoped RealArith

/-! ## Exterior derivative -/

abbrev Event := ℝ × Phase

def tautPlus : Event →L[ℝ] Event →L[ℝ] ℝ :=
  tautB.bilinearComp (.snd ..) (.snd ..)

def form (H : Event → ℝ) (x : Event) : Event →L[ℝ] ℝ :=
  tautPlus x - H x • .fst ..

def slopeForm (H : Event → ℝ) (x : Event) : Event →L[ℝ] Event →L[ℝ] ℝ :=
  tautPlus - (fderiv ℝ H x).smulRight (.fst ..)

section
variable {H : Event → ℝ} {x : Event}

lemma form_app (v : Event) :
    form H x v = taut x.2 v.2 - H x * v.1 := rfl

lemma derivative_form (d : DifferentiableAt ℝ H x) :
    HasFDerivAt (form H) (slopeForm H x) x :=
  tautPlus.hasFDerivAt.sub (d.hasFDerivAt.smul_const _)

lemma skew (v w : Phase) :
    slopeForm H x (1, v) (0, w) - slopeForm H x (0, w) (1, v) =
      dtaut v w + fderiv ℝ H x (0, w) := by
  change (taut v w - _ * 0) - (taut w v - fderiv ℝ H x (0, w) * 1) = _
  rw [mul_zero, mul_one, sub_zero, sub_sub_eq_add_sub, dtaut]
  rarith
end

def rootH (g : Met) (z : Event) := ham (g (tx z.1 z.2.1)) z.2.2

section
variable {g : Met} {z : Event}

lemma d_root (h : z ∈ domain g) : DifferentiableAt ℝ (rootH g) z :=
  ((((contDiffAt_fst.tx contDiffAt_snd.fst).followZ h.1.cd).prodMk contDiffAt_snd.snd).followZ
    (cd_ham h.1.sliced h.2)).differentiableAt (by simp)

lemma skew_root (h : z ∈ domain g) (w : Phase) :
    dtaut (Bichar.field g z) w + fderiv ℝ (rootH g) z (0, w) = 0 := by
  let X : Event →L[ℝ] V 4 := (txCLE 3).toContinuousLinearMap.comp
    ((ContinuousLinearMap.fst ..).prod ((ContinuousLinearMap.fst ..).comp (.snd ..)))
  let q : Event →L[ℝ] V 3 := (ContinuousLinearMap.snd ..).comp (.snd ..)
  have g' : HasFDerivAt g (fderiv ℝ g (X z)) (X z) :=
    (h.1.cd.differentiableAt (by simp)).hasFDerivAt
  have d := g'.comp z X.hasFDerivAt
  have e := fderiv_ham_apply d.differentiableAt q.differentiableAt
    (X.continuous.continuousAt.eventually h.1.sliced_near) h.2 (0, w)
  rw [d.fderiv, q.fderiv] at e
  change fderiv ℝ (rootH g) z (0, w) = _ at e
  rw [e, dtaut]
  change (force g (tx z.1 z.2.1) z.2.2 ⬝ᵥ w.1 - taut w (Bichar.field g z)) + _ = 0
  rw [h.1.force h.2]
  exact (show ∀ a b : ℝ, (-a - b) + (a + b) = 0 from fun a b => by rarith) _ _

lemma dtaut_pull
    {F : Event → Phase} {K : Event → ℝ} {v : Phase}
    (h : (z.1, F z) ∈ domain g)
    (c : ContDiffAt ℝ 1 F z)
    (d : DifferentiableAt ℝ K z)
    (he : ∀ᶠ y in 𝓝 z, ∀ w : Event,
      taut (F y) (fderiv ℝ F y w) - rootH g (y.1, F y) * w.1 = form K y w)
    (hv : fderiv ℝ F z (1, v) = Bichar.field g (z.1, F z)) (w : Phase) :
    dtaut v w + fderiv ℝ (fun p => K (z.1, p)) z.2 w = 0 := by
  have a := pullback_skew (derivative_form d) (derivative_form (d_root h))
    (contDiffAt_fst.prodMk c) ?_ (1, v) (0, w)
  · rw [(hasFDerivAt_fst.prodMk (c.differentiableAt one_ne_zero).hasFDerivAt).fderiv] at a
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst'] at a
    rw [hv, skew, skew, skew_root h] at a
    have dk := d.hasFDerivAt
    change HasFDerivAt K (fderiv ℝ K z) (z.1, z.2) at dk
    have dv := (dk.comp z.2 ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id _))).fderiv
    change fderiv ℝ (fun p => K (z.1, p)) z.2 = _ at dv
    rw [dv]
    exact a.symm
  · filter_upwards [c.eventually (by simp), he] with y c' e w
    rw [(hasFDerivAt_fst.prodMk (c'.differentiableAt one_ne_zero).hasFDerivAt).fderiv]
    exact e w
end

/-! ## Frames at one instant -/

variable {a : ℕ}

lemma dil_trans (r : Rates) (t t' : ℝ) (e : Phase) :
    r.dilPhase (t+t') e = r.dilPhase t (r.dilPhase t' e) := by
  simp [Rates.dilPhase, Rates.dil_add, mul_assoc, mul_left_comm]

lemma dil_id (r : Rates) (e : Phase) : r.dilPhase 0 e = e := by
  simp [Rates.dilPhase, Rates.dil_zero]

section
variable {s : Slot a}

lemma push_mom (hs : s.OK) (e : Phase) : (s.DX e.1)ᵀ *ᵥ (s.push e).2 = e.2 := by
  simp only [Slot.push, Matrix.mulVec_mulVec, ← Matrix.transpose_mul]
  rw [Matrix.nonsing_inv_mul _ (hs.unit_DX _), Matrix.transpose_one, Matrix.one_mulVec]

lemma back_push (hs : s.OK) (e : Phase) : s.back (s.push e) = e := by
  have c : s.inv (s.push e).1 = e.1 := hs.inv_X _
  simp only [Slot.back, c, push_mom hs]

lemma push_back (hs : s.OK) (e : Phase) : s.push (s.back e) = e := by
  simp only [Slot.back, Slot.push, hs.X_inv, Matrix.mulVec_mulVec, ← Matrix.transpose_mul]
  rw [Matrix.mul_nonsing_inv _ (hs.unit_DX _), Matrix.transpose_one, Matrix.one_mulVec]

end

def out (y : Rates × Slot a × ℝ × Phase) : Phase :=
  y.2.1.push (y.1.dilPhase y.2.2.1 y.2.2.2)

def into (y : Rates × Slot a × ℝ × Phase) : Phase :=
  y.1.dilPhase (-y.2.2.1) (y.2.1.back y.2.2.2)

section
variable {s : Slot a} {r : Rates} {t : ℝ} {n : ℕ∞ω}

lemma cd_out (hs : s.OK) (e : Phase) : ContDiffAt ℝ n out (r, s, t, e) := by
  have i := contDiffAt_id (𝕜 := ℝ) (n := n) (x := (r, s, t, e))
  have d := (i.fst.prodMk i.snd.snd).followZ cd_dilPhase.contDiffAt
  have m := (Slot.cd_DX i.snd.fst d.fst).matrix_inv (hs.unit_DX _).ne_zero
  exact (Slot.cd_X i.snd.fst d.fst).prodMk (m.matrix_transpose.matrix_mulVec d.snd)

lemma cd_into (hs : s.OK) (e : Phase) : ContDiffAt ℝ n into (r, s, t, e) := by
  have i := contDiffAt_id (𝕜 := ℝ) (n := n) (x := (r, s, t, e))
  have x := Slot.cd_inv i.snd.fst i.snd.snd.snd.fst hs
  have b := x.prodMk ((Slot.cd_DX i.snd.fst x).matrix_transpose.matrix_mulVec i.snd.snd.snd.snd)
  exact (i.fst.prodMk (i.snd.snd.fst.neg.prodMk b)).followZ cd_dilPhase.contDiffAt

end

/-! ## Taut pullback -/

lemma dil_dot (r : Rates) (t : ℝ) (e : Phase) (v : V 3) :
    (r.dilPhase t e).2 ⬝ᵥ (r.dil t * v) = e.2 ⬝ᵥ v := by
  refine Finset.sum_congr rfl fun i _ => ?_
  change ((r.dil t i)⁻¹ * e.2 i) * (r.dil t i * v i) = _
  rarith [inv_mul_cancel₀ (r.dil_pos t i).ne' * (e.2 i * v i)]

lemma dil_deriv (r : Rates) {t : ℝ → ℝ} {x : ℝ → V 3} {u h : ℝ} {v : V 3}
    (ht : HasDerivAt t h u) (hx : HasDerivAt x v u) :
    HasDerivAt (fun w => r.dil (t w) * x w)
      (r.dil (t u) * (v + h • (r.speed * x u))) u := by
  refine hasDerivAt_pi.mpr fun i => ?_
  have d := ((ht.mul_const (r.speed i)).exp).mul (hasDerivAt_pi.mp hx i)
  convert! d using 1
  simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Rates.dil]
  rarith

lemma X_deriv {s : ℝ → Slot a} {t : ℝ → ℝ} {x : ℝ → V 3} {u h : ℝ} {v : V 3}
    {w : Slot a} (ht : HasDerivAt t h u) (hx : HasDerivAt x v u)
    (hs : HasDerivAt s w (t u)) :
    HasDerivAt (fun q => (s (t q)).X (x q))
      (h • w.X (x u) + (s (t u)).DX (x u) *ᵥ v) u := by
  have d : DifferentiableAt ℝ (chart s) (tx (t u) (x u)) :=
    diff_chart hs.differentiableAt
  have e := (d.hasFDerivAt.comp_hasDerivAt (f := fun q => tx (t q) (x q)) u (ht.tx hx)).sp
  simpa only [← jacmat_mulVec, jac_chart_tx hs, Function.comp_apply, chart_tx,
    Slot.Xjet_mulVec, sp_tx, tx_zero] using e

variable {s : ℝ → Slot a} {r : Rates} {t : ℝ} {e : Phase}

def launch (r : Rates) (s : ℝ → Slot a) (z : Event) := ofComoving r s z.1 z.2

lemma cd_launch {n : ℕ∞ω} (hc : ContDiffAt ℝ n s t) (ho : (s t).OK) :
    ContDiffAt ℝ n (launch r s) (t, e) :=
  ((contDiffAt_const (x := (t, e)) (c := r)).prodMk
    ((contDiffAt_fst.followZ hc).prodMk contDiffAt_id)).followZ (cd_out ho _)

section
variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] {f : ℝ → A × B} {v : A × B}

lemma Extensions.HasDerivAt.fstZ (h : HasDerivAt f v t) : HasDerivAt (fun u => (f u).1) v.1 t :=
  (ContinuousLinearMap.fst ℝ A B).hasFDerivAt.comp_hasDerivAt _ h
lemma Extensions.HasDerivAt.sndZ (h : HasDerivAt f v t) : HasDerivAt (fun u => (f u).2) v.2 t :=
  (ContinuousLinearMap.snd ℝ A B).hasFDerivAt.comp_hasDerivAt _ h
end

lemma launch_taut {z : Event} {w : Slot a}
    (hs : HasDerivAt s w z.1) (ho : (s z.1).OK)
    (d : DifferentiableAt ℝ (launch r s) z) (v : Event) :
    taut (launch r s z) (fderiv ℝ (launch r s) z v) =
      taut z.2 v.2 + v.1 * ((launch r s z).2 ⬝ᵥ w.X (r.dilPhase z.1 z.2).1 +
        z.2.2 ⬝ᵥ (r.speed * z.2.1)) := by
  obtain ⟨c, rfl, hc⟩ := exists_curve z v
  have dp := (d.hasFDerivAt.comp_hasDerivAt 0 hc).fstZ.unique
    (X_deriv hc.fstZ (dil_deriv r hc.fstZ hc.sndZ.fstZ) hs)
  rw [taut, dp, dotProduct_add, dotProduct_smul, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]
  have e := push_mom ho (r.dilPhase (c 0).1 (c 0).2)
  change ((s (c 0).1).DX (r.dilPhase (c 0).1 (c 0).2).1)ᵀ *ᵥ
    (launch r s (c 0)).2 = _ at e
  rw [e, dil_dot, dotProduct_add, dotProduct_smul, taut]
  simp only [Rates.dilPhase, smul_eq_mul]
  rarith

/-! ## Motion -/

namespace Al

variable {P : ℝ} {g : Met} (h : Aligned P g r s)
include h

lemma go (t : ℝ) (e : Phase) : ofComoving r s t (comoving r s t e) = e := by
  rw [ofComoving, comoving, ← dil_trans, add_neg_cancel, dil_id, push_back (h.good t).ok]

lemma undo (t : ℝ) (l : Phase) : comoving r s t (ofComoving r s t l) = l := by
  rw [ofComoving, comoving, back_push (h.good t).ok, ← dil_trans, neg_add_cancel, dil_id]

lemma domain_iff (t : ℝ) (l : Phase) :
    (t, ofComoving r s t l) ∈ domain g ↔
      Regular g (tx t (ofComoving r s t l).1) ∧ l.2 ≠ 0 := by
  refine and_congr_right fun _ => ?_
  constructor
  · intro a b; apply a
    simp [ofComoving, Slot.push, Rates.dilPhase, b]
  · intro a b
    have d := push_mom (h.good t).ok (r.dilPhase t l)
    unfold ofComoving at b
    rw [b, Matrix.mulVec_zero] at d
    exact dilPhase_nonzero a _ _ d.symm

variable [ReadingAPI]

lemma cd1 (z : Event) : ContDiffAt ℝ 1 (launch r s) z :=
  cd_launch (h.facts.cd.contDiffAt.of_le (by decide)) (h.good _).ok

lemma cd2 (z : Event) :
    ContDiffAt ℝ 1 (Function.uncurry (comoving r s)) z :=
  ((contDiffAt_const (x := z) (c := r)).prodMk
    ((contDiffAt_fst.followZ (h.facts.cd.contDiffAt.of_le (by decide))).prodMk contDiffAt_id)
    ).followZ (cd_into (h.good _).ok _)

def offset (r : Rates) (s : ℝ → Slot a) (z : Event) :=
  (launch r s z).2 ⬝ᵥ (deriv s z.1).X (r.dilPhase z.1 z.2).1 +
        z.2.2 ⬝ᵥ (r.speed * z.2.1)

omit [ReadingAPI] in
lemma root_eq (z : Event) (hz : (z.1, launch r s z) ∈ domain g) :
    movingH g r s z.1 z.2 =
      rootH g (z.1, launch r s z) - offset r s z := by
  let t := z.1
  let u := field g r t (s t)
  let e := r.dilPhase t z.2
  let m := (launch r s z).2
  have gs : Sliced (g (tx t ((s t).X e.1))) := hz.1.sliced
  have a := (h.good t).ok
  have M : ham ((s t).metric u g t e.1) (((s t).DX e.1)ᵀ *ᵥ m) =
      rootH g (z.1, launch r s z) - m ⬝ᵥ u.X e.1 :=
    a.ham_map u gs m
  have d : ((s t).DX e.1)ᵀ *ᵥ m = e.2 := push_mom a e
  rw [d] at M
  rw [offset, (h.hasDerivAt z.1).deriv]
  change ham ((s t).metric u g t e.1) e.2 - _ = _ - (m ⬝ᵥ u.X e.1 + _)
  rw [M, sub_sub]

lemma region (z : Event) (hz : (z.1, launch r s z) ∈ domain g) :
    ∀ᶠ y in 𝓝 z, (y.1, launch r s y) ∈ domain g :=
  (continuousAt_fst.prodMk (cd1 h z).continuousAt).eventually ((isOpen_domain g).mem_nhds hz)

lemma cd_H (z : Event) (hz : (z.1, launch r s z) ∈ domain g) :
    ContDiffAt ℝ 2 (Function.uncurry (movingH g r s)) z := by
  have c := contDiffAt_id (𝕜 := ℝ) (x := z) (n := 2)
  have f : ContDiffAt ℝ 2 (launch r s) z :=
    cd_launch (h.facts.cd.contDiffAt.of_le (by decide)) (h.good _).ok
  have b := ((((c.fst.tx f.fst).followZ hz.1.cd).prodMk f.snd).followZ
    (cd_ham hz.1.sliced hz.2))
  have d := ((contDiffAt_const (c := r)).prodMk c).followZ cd_dilPhase.contDiffAt
  have d' : ContDiffAt ℝ 2 (deriv s) z.1 := h.facts.cd.contDiffAt.derivWithin (by decide)
  have o : ContDiffAt ℝ 2 (offset r s) z :=
    (f.snd.dotProduct (Slot.cd_X (c.fst.followZ d') d.fst)).add
      (c.snd.snd.dotProduct (contDiffAt_const.mul c.snd.fst))
  exact (b.sub o).congr_of_eventuallyEq ((region h z hz).mono fun y hy => root_eq h y hy)

lemma via (z : Event) (hz : (z.1, launch r s z) ∈ domain g) {v : Phase}
    (hv : fderiv ℝ (launch r s) z (1, v) = Bichar.field g (z.1, launch r s z)) :
    v = movingField g r s z.1 z.2 := by
  have he : ∀ᶠ y in 𝓝 z, ∀ w : Event,
      taut (launch r s y) (fderiv ℝ (launch r s) y w) -
          rootH g (y.1, launch r s y) * w.1 =
        form (Function.uncurry (movingH g r s)) y w := by
    filter_upwards [region h z hz] with y hy w
    rw [launch_taut (h.hasDerivAt _) (h.good _).ok ((cd1 h y).differentiableAt one_ne_zero),
      form_app, Function.uncurry_apply_pair, root_eq h y hy, offset, (h.hasDerivAt _).deriv]
    rarith
  let d := fderiv ℝ (movingH g r s z.1) z.2
  have key (w : Phase) : v.2 ⬝ᵥ w.1 - w.2 ⬝ᵥ v.1 + d w = 0 :=
    dtaut_pull hz (cd1 h z) ((cd_H h z hz).differentiableAt (by decide)) he hv w
  change v = hamVec d
  apply Prod.ext <;> funext i
  · simpa [neg_add_eq_zero, hamVec] using key (0, Pi.single i 1)
  · simpa [hamVec, ← eq_neg_iff_add_eq_zero] using key (Pi.single i 1, 0)

lemma along {t₀ : ℝ} (u : Lives g t₀ e t) :
    HasDerivAt (fun y => comoving r s y (ray g t₀ e y)) (movingField g r s t
      (comoving r s t (ray g t₀ e t))) t := by
  let C y := comoving r s y (ray g t₀ e y)
  have d := ((cd2 h (t, ray g t₀ e t)).differentiableAt one_ne_zero).hasFDerivAt
  obtain ⟨v, hv⟩ : ∃ v, HasDerivAt C v t :=
    ⟨_, d.comp_hasDerivAt (f := fun y => (y, ray g t₀ e y)) t ((hasDerivAt_id _).prodMk u.deriv)⟩
  have eq (y) : launch r s (y, C y) = ray g t₀ e y := go h y _
  have dp := ((cd1 h (t, C t)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt
    (f := fun y => (y, C y)) t ((hasDerivAt_id _).prodMk hv)
  rw [show launch r s ∘ (fun y => (y, C y)) = _ from funext eq] at dp
  have a := via h (t, C t) (by rw [eq]; exact u.finish) (v := v) (by rw [eq]; exact dp.unique u.deriv)
  rwa [a] at hv

lemma taut_out {l : Phase} (v : Phase) :
    taut (ofComoving r s t l) (fderiv ℝ (launch r s) (t, l) (0, v)) = taut l v := by
  simpa only [launch, zero_mul, add_zero] using
    launch_taut (h.hasDerivAt t) (h.good t).ok ((cd1 h (t, l)).differentiableAt one_ne_zero) (0, v)

lemma diff_comoving (t : ℝ) (e : Phase) : DifferentiableAt ℝ (comoving r s t) e :=
  ((cd2 h (t, e)).differentiableAt one_ne_zero).comp (f := fun y => (t, y)) _
    ((differentiableAt_const t).prodMk differentiableAt_id)

lemma taut_comoving (t : ℝ) (e v : Phase) :
    taut (comoving r s t e) (fderiv ℝ (comoving r s t) e v) = taut e v := by
  let C := comoving r s t
  have d := ((cd1 h (t, C e)).differentiableAt one_ne_zero).hasFDerivAt.comp
    (f := fun y => (t, C y)) e ((hasFDerivAt_const t e).prodMk (diff_comoving h t e).hasFDerivAt)
  rw [show launch r s ∘ (fun y => (t, C y)) = id from funext (go h t)] at d
  have eq := congrArg (fun f : Phase →L[ℝ] Phase => f v) (d.unique (hasFDerivAt_id _))
  change fderiv ℝ (launch r s) (t, C e) (0, fderiv ℝ C e v) = v at eq
  rw [← taut_out h (t := t), eq, go h]

lemma send [ComoveAPI] {c : ℝ → Phase} (hd : HasDerivAt c (movingField g r s t (c t)) t)
    (hs : (t, ofComoving r s t (c t)) ∈ domain g) :
    HasDerivAt (fun y => ofComoving r s y (c y))
      (Bichar.field g (t, ofComoving r s t (c t))) t := by
  let e := ofComoving r s t (c t)
  let b := fun y => comoving r s y (ray g t e y)
  have l : Lives g t e t := lives_refl hs
  have hbe : b t = c t := by unfold b; rw [ray_self]; exact undo h _ _
  have hb : HasDerivAt b (movingField g r s t (b t)) t := (ComoveAPI.motion h).deriv l
  have p := ((cd1 h (t, b t)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt
    (f := fun y => (y, b y)) t ((hasDerivAt_id _).prodMk hb)
  rw [show launch r s ∘ (fun y => (y, b y)) = ray g t e from funext fun y => go h y _] at p
  have eq := p.unique l.deriv
  rw [ray_self, hbe] at eq
  rw [← show e = ofComoving r s t (c t) from rfl, ← eq]
  exact ((cd1 h (t, c t)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt
    (f := fun y => (y, c y)) t ((hasDerivAt_id _).prodMk hd)

end Al

theorem provideMotion [ReadingAPI] : ComoveAPI :=
  ⟨fun h => ⟨Al.go h, Al.undo h, Al.domain_iff h, fun {t l} => Al.cd_H h (t, l), Al.along h⟩⟩

end

/-!
# Integrating through the compressed end

V.F1.4–5. Use ordinary finite-interval ODE in the compressed time.
The correspondence works in both directions, wherever the trajectory
is in the regular region (no smallness or staying in a fixed beam needed).
For families the compressed ODE theorem covers precisely the plotted
neighborhoods of that trajectory; for quantitative errors we integrate
the compressed field along its flow with a constant weight.

Results toward ZoomAPI: `Window.labeled`, `Window.tail`, `Late.tail`, `facts`.
-/

variable {ι E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : Filter ι} {x : E} {k : ℕ}
variable {a : ℕ} {e l : Phase}
namespace Stage

def Vect (d : Stage a) (z : ℝ × Phase) : Phase :=
  hamVec (fderiv ℝ (fun l => d.H (z.1, l)) z.2)

def dom (d : Stage a) : Set (ℝ × Phase) :=
  interior {z | d.Gate z ∧ ContDiffAt ℝ 2 d.H z}

def odeZ (d : Stage a) := ode d.dom d.Vect

variable {u v t : ℝ} {d : Stage a}

def vecL : (Phase →L[ℝ] ℝ) →L[ℝ] Phase :=
  LinearMap.toContinuousLinearMap {
    toFun := hamVec
    map_add' := by
      intros; apply Prod.ext
      · rfl
      · funext _; exact neg_add _ _
    map_smul' := by
      intros; apply Prod.ext
      · rfl
      · funext _; exact (mul_neg (α := ℝ) ..).symm
  }

lemma gate {z : ℝ × Phase} (hz : z ∈ d.dom) : d.Gate z :=
  (interior_subset hz).1

lemma cdH {z : ℝ × Phase} (hz : z ∈ d.dom) : ContDiffAt ℝ 2 d.H z :=
  (interior_subset hz).2

lemma cdV {z : ℝ × Phase} (hz : z ∈ d.dom) : ContDiffAt ℝ 1 d.Vect z :=
  (((cdH hz).tendsCAt (l := (⊤ : Filter ℝ))).fderiv2 (m := 1)
    (by norm_num) |>.clm vecL).contDiffAt

lemma good (d : Stage a) : d.odeZ.Good :=
  ode_good isOpen_interior fun _ hz => OdeAt.of_contDiffAt (cdV hz)

lemma knob_pos (d : Stage a) (t : ℝ) : 0 < d.knob t := Real.exp_pos _

lemma time_knob (hp : 0 < d.N) (t : ℝ) : d.time (d.knob t) = t := by
  unfold time knob
  rw [Real.log_exp, mul_div_cancel₀ _ hp.ne', add_sub_cancel]

lemma knob_time (hp : 0 < d.N) (hu : 0 < u) : d.knob (d.time u) = u := by
  unfold time knob
  rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hp.ne', Real.exp_log hu]

lemma knob_mono (hp : 0 < d.N) : Monotone d.knob :=
  fun _ _ h => Real.exp_le_exp.mpr ((div_le_div_iff_of_pos_right hp).mpr
    (sub_le_sub_right h d.T))

lemma knob_limit (hp : 0 < d.N) : Tendsto d.knob atBot (𝓝 0) :=
  Real.tendsto_exp_atBot.comp ((tendsto_atBot_add_const_right atBot (-d.T)
    tendsto_id).atBot_div_const hp)

lemma time_mono (hp : 0 < d.N) (hu : 0 < u) (hv : u ≤ v) : d.time u ≤ d.time v :=
  add_le_add_right (mul_le_mul_of_nonneg_left (Real.log_le_log hu hv) hp.le) _

lemma time_cd (d : Stage a) {n : ℕ∞ω} (hu : 0 < u) : ContDiffAt ℝ n d.time u :=
  contDiffAt_const.add (contDiffAt_const.mul (Real.contDiffAt_log.mpr hu.ne'))

lemma time_deriv (d : Stage a) (hu : 0 < u) : HasDerivAt d.time (d.N / u) u := by
  rw [div_eq_mul_inv]
  exact ((Real.hasDerivAt_log hu.ne').const_mul _).const_add _

lemma knob_deriv (d : Stage a) (t : ℝ) : HasDerivAt d.knob (d.knob t / d.N) t := by
  have h := (((hasDerivAt_id' t).sub_const d.T).div_const d.N).exp
  rw [← mul_one_div (d.knob t) d.N]
  exact h

lemma vec (d : Stage a) (hu : 0 < u) (l : Phase) :
    d.Vect (u, l) = (d.N/u) • movingField d.g d.r d.s (d.time u) l := by
  have he : (fun y => d.H (u, y)) =
      (d.N/u) • movingH d.g d.r d.s (d.time u) :=
    funext fun _ => ite_eq_left hu
  unfold Vect
  dsimp only
  rw [he, fderiv_const_smul_field, Pi.smul_apply]
  exact vecL.map_smul ..

/-! ## Dictionary -/

structure SetUp (d : Stage a) (P : ℝ) : Prop where
  pos : 0 < d.N
  align : Aligned P d.g d.r d.s

namespace SetUp

variable {P : ℝ} (h : d.SetUp P)
include h

lemma gate_iff (hu : 0 < u) :
    d.Gate (u, l) ↔ (d.time u, ofComoving d.r d.s (d.time u) l) ∈ domain d.g := by
  rw [Al.domain_iff h.align]
  exact ⟨fun hh => ⟨hh.safe hu, hh.momentum⟩,
    fun hh => ⟨hh.2, fun h' => (hu.not_ge h').elim, fun _ => hh.1⟩⟩

variable [ReadingAPI] [ComoveAPI]

lemma dom_of (hu : 0 < u)
    (hh : (d.time u, ofComoving d.r d.s (d.time u) l) ∈ domain d.g) :
    (u, l) ∈ d.dom := by
  have i := contDiffAt_id (𝕜 := ℝ) (n := 2) (x := (u, l))
  have j := (i.fst.followZ (time_cd d hu)).prodMk i.snd
  have ep : ∀ᶠ y in 𝓝 (u, l), 0 < y.1 :=
    i.fst.continuousAt.eventually (eventually_gt_nhds hu)
  have hc : ContDiffAt ℝ 2 d.H (u, l) :=
    ((contDiffAt_const (c := d.N) |>.div i.fst hu.ne').mul
      (j.followZ (h.align.motion.cd hh))).congr_of_eventuallyEq
        (ep.mono fun _ hy => ite_eq_left hy)
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [ep, hc.eventually (by decide),
    j.continuousAt.eventually (Al.region h.align _ hh)]
    with y hy hd hg
  exact ⟨(h.gate_iff hy).mpr hg, hd⟩

/-- Past physical lives give compressed lives up to the corresponding knob times. -/
lemma earlier (hle : u ≤ t) (hl : Lives d.g t e u) :
    d.odeZ.Lives (d.knob t) (comoving d.r d.s t e) (d.knob u) ∧
    d.odeZ.flow (d.knob t) (comoving d.r d.s t e) (d.knob u) =
      comoving d.r d.s u (ray d.g t e u) := by
  let f z := comoving d.r d.s z (ray d.g t e z)
  have hs : d.odeZ.Sol (f ∘ d.time) (uIcc (d.knob t) (d.knob u)) := by
    rw [uIcc_of_ge (knob_mono h.pos hle)]
    rintro w ⟨hu, ht⟩
    have hw := (knob_pos d u).trans_le hu
    have live : Lives d.g t e (d.time w) := by
      apply (Bichar.good d.g).uIcc_life hl
      rw [uIcc_of_ge hle]
      exact ⟨(time_knob h.pos u) ▸ time_mono h.pos (knob_pos d u) hu,
        (time_mono h.pos hw ht).trans_eq (time_knob h.pos t)⟩
    constructor
    · apply h.dom_of hw
      dsimp only [Function.comp_apply, f]
      rw [Al.go h.align]
      exact live.finish
    · rw [vec d hw]
      exact ((h.align.motion.deriv live).scomp _ (time_deriv d hw)).hasDerivWithinAt
  have eq := d.good.eq_of_sol isPreconnected_uIcc hs left_mem_uIcc right_mem_uIcc
  have val : (f ∘ d.time) (d.knob t) = comoving d.r d.s t e := by
    rw [Function.comp_apply, time_knob h.pos]
    unfold f
    rw [ray_self]
  rw [val, Function.comp_apply, time_knob h.pos] at eq
  exact ⟨⟨_, hs, val⟩, eq⟩

lemma of_label (hl : Label d.g d.r d.s t e l) (hs : (0, l) ∈ d.dom) :
    d.odeZ.Lives (d.knob t) (comoving d.r d.s t e) 0 ∧
    d.odeZ.flow (d.knob t) (comoving d.r d.s t e) 0 = l := by
  have ht : Tendsto (d.odeZ.flow (d.knob t) (comoving d.r d.s t e) ∘ d.knob)
      atBot (𝓝 l) := by
    apply hl.tendsto.congr'
    filter_upwards [eventually_le_atBot t] with u hu
    exact (h.earlier hu (hl.lives u hu)).2.symm
  have lives := d.good.lives_of_mapClusterPt
    ((eventually_le_atBot t).mono fun u hu => (h.earlier hu (hl.lives u hu)).1)
    (knob_limit h.pos) ht.mapClusterPt hs
  exact ⟨lives, tendsto_nhds_unique
    ((d.good.continuousAt_flow lives).tendsto.comp (knob_limit h.pos)) ht⟩

lemma to_label (hl : d.odeZ.Lives (d.knob t) (comoving d.r d.s t e) 0) :
    Label d.g d.r d.s t e (d.odeZ.flow (d.knob t) (comoving d.r d.s t e) 0) := by
  let f := d.odeZ.flow (d.knob t) (comoving d.r d.s t e)
  let traj u := ofComoving d.r d.s u (f (d.knob u))
  have init : traj t = e := by
    unfold traj f
    rw [Evolution.flow_self, Al.go h.align]
  have sol : (rays d.g).Sol traj (Iic t) := by
    intro u hu
    have lives : d.odeZ.Lives (d.knob t) (comoving d.r d.s t e) (d.knob u) := by
      apply d.good.uIcc_life hl
      rw [uIcc_of_ge (knob_pos d t).le]
      exact ⟨(knob_pos d u).le, knob_mono h.pos hu⟩
    have dom := (h.gate_iff (knob_pos d u)).mp (gate (d.good.finish lives))
    rw [time_knob h.pos] at dom
    have der := (d.good.hasDerivAt lives).scomp u (knob_deriv d u)
    rw [vec d (knob_pos d u), smul_smul, div_mul_div_cancel₀ h.pos.ne',
      div_self (knob_pos d u).ne', one_smul, time_knob h.pos] at der
    exact ⟨dom, (Al.send h.align (c := f ∘ d.knob) der dom).hasDerivWithinAt⟩
  have lives (u : ℝ) (hu : u ≤ t) : Lives d.g t e u := by
    have lives := (Bichar.good d.g).lives_of_sol isPreconnected_Iic sol
      self_mem_Iic (mem_Iic.mpr hu)
    rwa [init] at lives
  refine ⟨(gate (d.good.finish hl)).positive le_rfl, lives, ?_⟩
  apply ((d.good.continuousAt_flow hl).tendsto.comp (knob_limit h.pos)).congr'
  filter_upwards [eventually_le_atBot t] with u hu
  exact (h.earlier hu (lives u hu)).2

lemma of_label_rev (hl : Label d.g d.r d.s t e l) (hs : (0, l) ∈ d.dom) :
    d.odeZ.Lives 0 l (d.knob t) ∧
    d.odeZ.flow 0 l (d.knob t) = comoving d.r d.s t e := by
  obtain ⟨hv, rfl⟩ := h.of_label hl hs
  exact ⟨hv.symm, d.good.flow_back hv⟩

lemma to_label_rev (hv : d.odeZ.Lives 0 l (d.knob t)) :
    Label d.g d.r d.s t (ofComoving d.r d.s t (d.odeZ.flow 0 l (d.knob t))) l := by
  have v := hv.symm
  have f := d.good.flow_back hv
  rw [← Al.undo h.align t (d.odeZ.flow 0 l (d.knob t))] at v f
  simpa only [f] using h.to_label v

lemma reached (hv : d.odeZ.Lives 0 l (d.knob t)) :
    Reaches d.g d.r d.s t l ∧
    ofLabel d.g d.r d.s t l = ofComoving d.r d.s t (d.odeZ.flow 0 l (d.knob t)) := by
  have r := (h.to_label_rev hv).reaches
  refine ⟨r, ?_⟩
  rw [(h.of_label_rev r.spec (d.good.start hv)).2, Al.go h.align]

lemma ofLabel_eq (hl : Label d.g d.r d.s t e l) (hs : (0, l) ∈ d.dom) :
    ofLabel d.g d.r d.s t l = e := by
  obtain ⟨hv, f⟩ := h.of_label_rev hl hs
  rw [(h.reached hv).2, f, Al.go h.align]

end SetUp

/-! ## Continuous solution operator -/

lemma dom_in (d : Stage a) {z : ℝ × Phase}
    (hg : ∀ᶠ y in 𝓝 z, d.Gate y) (hc : ContDiffAt ℝ 2 d.H z) :
    z ∈ d.dom :=
  mem_interior_iff_mem_nhds.mpr (hg.and (hc.eventually (by decide)))

end Stage

lemma order1 (hk : 1 ≤ k) : 1 ≤ (k : ℕ∞ω) := by exact_mod_cast hk
lemma order2 (hk : 1 ≤ k) : 2 ≤ ((k+1 : ℕ) : ℕ∞ω) := by
  exact_mod_cast Nat.succ_le_succ hk

namespace Stage

variable {u v : ℝ} {di : ι → E → Stage a} {d : E → Stage a}

lemma Slide.dom (h : Slide k L di d x u l) (hk : 1 ≤ k) :
    ∀ᶠ y in 𝓝 (x, u, l), y.2 ∈ (d y.1).dom := by
  filter_upwards [h.gate.eventually_nhds,
    (h.ham.contDiffAt.of_le (order2 hk)).eventually (by decide)] with y hg hc
  have j := (contDiffAt_const (𝕜 := ℝ) (c := y.1) (x := y.2) (n := 2)).prodMk contDiffAt_id
  exact dom_in _ (j.continuousAt.eventually hg) (j.followZ hc)

lemma Slide.doms (h : Slide k L di d x u l) (hk : 1 ≤ k) :
    ∀ᶠ y in L ×ˢ 𝓝 (x, u, l), y.2.2 ∈ (di y.1 y.2.1).dom := by
  filter_upwards [spread h.gates, h.ham.eventually_contDiffAt (order2 hk) (by decide)]
    with y hg hc
  have j := (contDiffAt_const (𝕜 := ℝ) (c := y.2.1) (x := y.2.2) (n := 2)).prodMk contDiffAt_id
  exact dom_in _ (j.continuousAt.eventually hg) (j.followZ hc)

lemma Slide.vect (h : Slide k L di d x u l) :
    TendsCAt k L (fun i y => (di i y.1).Vect y.2) (fun y => (d y.1).Vect y.2) (x, u, l) := by
  have i := tendsCAt_id (n := (k+1 : ℕ)) (l := L) (x := ((x, u), l))
  have q := (i.fst.fst.prodMk (i.fst.snd.prodMk i.snd)).andThen h.ham
  have r := (q.fderiv2 (m := k) (by simp)).clm vecL
  have j := tendsCAt_id (n := k) (l := L) (x := (x, u, l))
  exact ((j.fst.prodMk j.snd.fst).prodMk j.snd.snd).andThen r

structure Strip (k : ℕ) (L : Filter ι) (di : ι → E → Stage a) (d : E → Stage a)
    (x : E) (u : ℝ) (l : Phase) (v : ℝ) (e : Phase) : Prop where
  lives : (d x).odeZ.Lives u l v
  end_eq : (d x).odeZ.flow u l v = e
  slide (w : ℝ) : w ∈ uIcc u v → Slide k L di d x w ((d x).odeZ.flow u l w)

lemma Strip.rev (h : Strip k L di d x u l v e) :
    Strip k L di d x v e u l := by
  rw [← h.end_eq]
  have g := (d x).good
  refine ⟨h.lives.symm, g.flow_back h.lives, ?_⟩
  rw [uIcc_comm]
  intro w hw
  rw [g.flow_flow h.lives (g.uIcc_life h.lives hw)]
  exact h.slide w hw

theorem Strip.tends [CompleteSpace E] (h : Strip k L di d x u l v e) (hk : 1 ≤ k) :
    TendsCAt k L (fun i y => (di i y.1).odeZ.flowMap y.2)
        (fun y => (d y.1).odeZ.flowMap y.2) (x, u, l, v) ∧
    (∀ᶠ y in L ×ˢ 𝓝 (x, u, l, v), y.2.2 ∈ (di y.1 y.2.1).odeZ.flowSet) ∧
    (∀ᶠ y in 𝓝 (x, u, l, v), y.2 ∈ (d y.1).odeZ.flowSet) :=
  tendsCAt_flowMap_param (a := x)
    (D := fun y => (d y).dom) (v := fun y => (d y).Vect)
    (D' := fun i y => (di i y).dom) (w := fun i y => (di i y).Vect)
    h.lives (.of_forall fun _ => good _) (.of_forall fun _ => good _)
    (order1 hk) (by simp) (fun _ hw => (h.slide _ hw).dom hk)
    (fun _ hw => (h.slide _ hw).doms hk) (fun _ hw => (h.slide _ hw).vect)

end Stage

section
variable {P : ℝ} {g : Met} {r : Rates} {s : ℝ → Slot a} {t : ℝ}

lemma set (h : Ready P g r s) {M : ℝ} (hm : 0 < M) :
    (scene P g r s M).SetUp P :=
  ⟨mul_pos h.pos hm, h.toAligned⟩

variable [ReadingAPI]

lemma still (h : Ready P g r s) (L : Filter ι) :
    ZoomPlot 1 L (fun _ _ => P) (fun _ _ => g) (fun _ _ => r) (fun _ _ => s)
      (fun _ => P) (fun _ => g) (fun _ => r) (fun _ => s) (0 : ℝ) :=
  h.toAligned.zoomPlot_const le_rfl (h.reg.mono (Nat.cast_le.mpr (by omega)))

variable [ComoveAPI] [InstantAPI]

lemma unique (h : Ready P g r s) (hl : Label g r s t e l) :
    ofLabel g r s t l = e := by
  obtain ⟨M, d⟩ := deep_exists h.pos h.valid 1
  have s := Window.origin (still h (⊤ : Filter ℝ)) hl.pos tendsto_const_nhds d
  exact (set h d.pos).ofLabel_eq hl (s.dom le_rfl).self_of_nhds

end

namespace Window

variable {t : ℝ}
variable {Pi : ι → E → ℝ} {gi : ι → E → Met} {ri : ι → E → Rates} {si : ι → E → ℝ → Slot a}
    {P : E → ℝ} {g : E → Met} {r : E → Rates} {s : E → ℝ → Slot a}
    (h : ZoomPlot k L Pi gi ri si P g r s x)
include h

section
variable [ReadingAPI] [ComoveAPI] [InstantAPI]

theorem strip (hk : 1 ≤ k) (hl : Label (g x) (r x) (s x) t e l)
    (hp : ∀ u ≤ t, PlotAt (k+1 : ℕ) L gi g (x, tx u (ray (g x) t e u).1))
    {Mi : ι → ℝ} {M : ℝ} (hm : Tendsto Mi L (𝓝 M)) (d : Deep k a (P x) (r x) M) :
    Stage.Strip k L (fun i y => scene (Pi i y) (gi i y) (ri i y) (si i y) (Mi i))
      (fun y => scene (P y) (g y) (r y) (s y) M) x
      ((scene (P x) (g x) (r x) (s x) M).knob t) (comoving (r x) (s x) t e) 0 l := by
  let D := scene (P x) (g x) (r x) (s x) M
  have start : D.SetUp (P x) := set (base h) d.pos
  have end_ := origin h hl.pos hm d
  change Label D.g D.r D.s _ _ _ at hl
  obtain ⟨lives, finish⟩ := start.of_label hl (end_.dom hk).self_of_nhds
  refine ⟨lives, finish, fun w hw => ?_⟩
  change Stage.Slide _ _ _ _ _ _ (D.odeZ.flow (D.knob t) (comoving D.r D.s t e) w)
  have dom := D.good.finish (D.good.uIcc_life lives hw)
  rw [uIcc_of_ge (D.knob_pos t).le] at hw
  rcases hw.1.eq_or_lt with hw0 | hw0
  · subst w
    rwa [finish]
  apply Window.interior h hw0 (Stage.gate dom).momentum hm
  have ht := (Stage.time_mono start.pos hw0 hw.2).trans_eq (Stage.time_knob start.pos t)
  have val := (start.earlier ht (hl.lives _ ht)).2
  rw [Stage.knob_time start.pos hw0] at val
  change PlotAt _ _ _ _ (_, scenePt D w _)
  rw [val, scenePt, Al.go start.align]
  exact hp _ ht

end

lemma package (t : ℝ) (e : Phase) :
    TendsCAt k L (fun i y => (ri i y.1, si i y.1 y.2.1, y.2))
      (fun y => (r y.1, s y.1 y.2.1, y.2)) (x, t, e) := by
  have j := tendsCAt_id (n := (k+1 : ℕ)) (l := L) (x := (x, t, e))
  exact ((j.fst.andThen h.tends_r).prodMk
    (((j.fst.prodMk j.snd.fst).andThen (h.tends_s t)).prodMk j.snd)).of_le
    (Nat.cast_le.mpr (Nat.le_succ _))

lemma goes (t : ℝ) (e : Phase) :
    TendsCAt k L (fun i y => comoving (ri i y.1) (si i y.1) y.2.1 y.2.2)
      (fun y => comoving (r y.1) (s y.1) y.2.1 y.2.2) (x, t, e) :=
  (package h t e).andThen (cd_into ((base h).good t).ok e).tendsCAt

lemma returns (t : ℝ) (e : Phase) :
    TendsCAt k L (fun i y => ofComoving (ri i y.1) (si i y.1) y.2.1 y.2.2)
      (fun y => ofComoving (r y.1) (s y.1) y.2.1 y.2.2) (x, t, e) :=
  (package h t e).andThen (cd_out ((base h).good t).ok e).tendsCAt

lemma knob {M : ℝ} (hm : 0 < M) (t : ℝ) (e : Phase) :
    TendsCAt k L (fun i y =>
        (scene (Pi i y.1) (gi i y.1) (ri i y.1) (si i y.1) M).knob y.2.1)
      (fun y => (scene (P y.1) (g y.1) (r y.1) (s y.1) M).knob y.2.1) (x, t, e) := by
  have j := tendsCAt_id (n := k) (l := L) (x := (x, t, e))
  have p := (periodC h).of_le (Nat.cast_le.mpr (Nat.le_succ _))
  exact ((j.snd.fst.sub (tendsCAt_const (c₀ := (0 : ℝ)) tendsto_const_nhds)).div
    ((j.fst.andThen p).mul (tendsCAt_const (c₀ := M) tendsto_const_nhds))
    (mul_pos (base h).pos hm).ne').andThen Real.contDiff_exp.contDiffAt.tendsCAt

lemma knob_limit {M : ℝ} (hm : 0 < M) {T : ι → ℝ} (hT : Tendsto T L atBot) :
    Tendsto (fun i => (scene (Pi i x) (gi i x) (ri i x) (si i x) M).knob (T i)) L (𝓝 0) := by
  apply Real.tendsto_exp_atBot.comp
  simp only [scene, sub_zero, div_eq_mul_inv]
  have p := h.tends_P.tendsto.comp (tendsto_id.prodMk tendsto_const_nhds)
  have pos := mul_pos (base h).pos hm
  exact hT.atBot_mul_pos (inv_pos.mpr pos) ((p.mul_const M).inv₀ pos.ne')

variable [ReadingAPI] [ComoveAPI] [InstantAPI] [CompleteSpace E]

theorem labeled (hk : 1 ≤ k) (hl : Label (g x) (r x) (s x) t e l)
    (hp : ∀ u ≤ t, PlotAt (k+1 : ℕ) L gi g (x, tx u (ray (g x) t e u).1)) :
    LabelPlotFacts k L gi ri si g r s x t e l := by
  obtain ⟨M, d⟩ := deep_exists (base h).pos (base h).valid k
  have S := strip h hk hl hp tendsto_const_nhds d
  obtain ⟨tf, li, l0⟩ := S.tends hk
  obtain ⟨tr, ri', r0⟩ := S.rev.tends hk
  have j := tendsCAt_id (n := k) (l := L) (x := (x, t, e))
  have c := goes h t e
  have u := knob h d.pos t e
  have input := j.fst.prodMk (u.prodMk (c.prodMk
    (tendsCAt_const (c₀ := (0 : ℝ)) tendsto_const_nhds)))
  have ready := (tendsto_fst.prodMk j.fst.tendsto).eventually h.eventually_ready
  have hi := (ready.and ((tendsto_fst.prodMk input.tendsto).eventually li)).mono
    fun y hy => (set hy.1 d.pos).to_label hy.2
  have h0 := ((j.fst.contDiffAt.continuousAt.eventually h.ready).and
    (input.contDiffAt.continuousAt.eventually l0)).mono
    fun y hy => (set hy.1 d.pos).to_label hy.2
  have n := tendsCAt_id (n := k) (l := L) (x := (x, t, l))
  have rev := n.fst.prodMk ((tendsCAt_const (c₀ := (0 : ℝ)) tendsto_const_nhds).prodMk
    (n.snd.snd.prodMk (knob h d.pos t l)))
  have ei := (((tendsto_fst.prodMk n.fst.tendsto).eventually h.eventually_ready).and
    ((tendsto_fst.prodMk rev.tendsto).eventually ri')).mono
    fun y hy => (set hy.1 d.pos).reached hy.2
  have e0 := ((n.fst.contDiffAt.continuousAt.eventually h.ready).and
    (rev.contDiffAt.continuousAt.eventually r0)).mono
    fun y hy => (set hy.1 d.pos).reached hy.2
  refine ⟨h0.mono (fun _ hy => hy.hasLabel), hi.mono (fun _ hy => hy.hasLabel),
    (input.andThen tf).congr (hi.mono fun _ hy => hy.label_eq.symm)
      (h0.mono fun _ hy => hy.label_eq.symm),
    e0.mono (fun _ => And.left), ei.mono (fun _ => And.left), ?_, ?_⟩
  · exact ((n.fst.prodMk (n.snd.fst.prodMk (rev.andThen tr))).andThen
      (returns h t _)).congr (ei.mono fun _ hy => hy.2.symm)
        (e0.mono fun _ hy => hy.2.symm)
  · intro T hT
    have w := j.fst.prodMk (u.prodMk (c.prodMk (tendsCAt_const (knob_limit h d.pos hT))))
    have z := tendsCAt_id (n := k) (l := L) (x := (t, e))
    have p := (tendsCAt_const (c₀ := x) tendsto_const_nhds).prodMk z
    apply (p.andThen (w.andThen tf)).congr
    · obtain ⟨q, hq⟩ := exists_lt t
      filter_upwards [(tendsto_fst.prodMk p.tendsto).eventually (ready.and hi),
        z.fst.tendsto.eventually (eventually_ge_nhds hq),
        tendsto_fst.eventually (hT.eventually (eventually_le_atBot q))]
        with y hy ht hle
      exact ((set hy.1 d.pos).earlier (hle.trans ht) (hy.2.lives _ (hle.trans ht))).2
    · exact (p.contDiffAt.continuousAt.eventually h0).mono fun _ hy => hy.label_eq.symm

end Window

/-! ## Quantitative version -/

namespace Stage

structure Soft (k : ℕ) (L : Filter ι) (d : ι → Stage a) (wt : ι → ℝ) (l : Phase) : Prop where
  hk : 1 ≤ k
  doms {u : ℝ} (hu : 0 ≤ u) : ∀ᶠ y in L ×ˢ 𝓝 (u, l), y.2 ∈ (d y.1).dom
  vec {u : ℝ} (hu : 0 ≤ u) : TendsCAt k L (fun i => (d i).Vect) (fun _ => 0) (u, l)
  paid {u : ℝ} (hu : 0 ≤ u) :
    TendsCAt k L (fun i z => wt i • (d i).Vect z) (fun _ => 0) (u, l)

variable {u v : ℝ} {d : ι → Stage a} {wt : ι → ℝ}

lemma seg_nonneg (hu : 0 ≤ u) (hv : 0 ≤ v) {w : ℝ} (hw : w ∈ uIcc u v) : 0 ≤ w :=
  (le_min hu hv).trans hw.1

lemma Soft.flow (h : Soft k L d wt l) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    TendsCAt k L (fun i => (d i).odeZ.flowMap) (fun y => y.2.1) (u, l, v) ∧
    ∀ᶠ y in L ×ˢ 𝓝 (u, l, v), y.2 ∈ (d y.1).odeZ.flowSet := by
  let B := ode univ (fun _ => (0 : Phase))
  have g : B.Good := ode_good_of_contDiff isOpen_univ contDiff_const
  have sol (p : Phase) : B.Sol (fun _ => p) univ :=
    fun _ _ => ⟨trivial, (hasDerivAt_const ..).hasDerivWithinAt⟩
  have eq (u : ℝ) (p : Phase) (v : ℝ) : B.flow u p v = p :=
    g.eq_of_sol isPreconnected_univ (sol p) (mem_univ u) (mem_univ v)
  have eq' : (fun y => y.2.1) = B.flowMap := funext fun _ => (eq ..).symm
  rw [eq']
  apply g.tendsCAt_flowMap
    (g.lives_of_sol isPreconnected_univ (sol l) (mem_univ u) (mem_univ v))
    (.of_forall fun _ => good _) (order1 h.hk) (by simp)
  · exact fun w hw => (eq u l w).symm ▸ h.doms (seg_nonneg hu hv hw)
  · exact fun w hw => (eq u l w).symm ▸ h.vec (seg_nonneg hu hv hw)

lemma integral {D : Stage a} (hl : D.odeZ.Lives u l v) :
    ∫ w in u..v, D.Vect (w, D.odeZ.flow u l w) = D.odeZ.flow u l v - l := by
  have g := D.good
  unfold odeZ
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun _ hw => g.hasDerivAt (g.uIcc_life hl hw)), Evolution.flow_self]
  apply ContinuousOn.intervalIntegrable
  intro w hw
  have hw := g.uIcc_life hl hw
  exact ((cdV (g.finish hw)).continuousAt.comp (f := fun t => (t, D.odeZ.flow u l t))
    (continuousAt_id.prodMk (g.continuousAt_flow hw))).continuousWithinAt

lemma Soft.error (h : Soft k L d wt l) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    TendsCAt k L (fun i y => wt i • ((d i).odeZ.flowMap y - y.2.1))
      (fun _ => 0) (u, l, v) := by
  have integrand (w : ℝ) (hw : w ∈ uIcc u v) :
      TendsCAt k L (fun i y =>
        wt i • (d i).Vect (y.2, (d i).odeZ.flow y.1.1 y.1.2.1 y.2))
        (fun _ => 0) ((u, l, v), w) := by
    have hw := seg_nonneg hu hv hw
    have j := tendsCAt_id (n := k) (l := L) (x := ((u, l, v), w))
    exact (j.snd.prodMk ((j.fst.fst.prodMk (j.fst.snd.fst.prodMk j.snd)).andThen
      (h.flow hu hw).1)).andThen (h.paid hw)
  have j := tendsCAt_id (n := k) (l := L) (x := (u, l, v))
  apply (j.fst.integral j.snd.snd integrand (by simp)).congr
  · filter_upwards [(h.flow hu hv).2] with y hy
    rw [intervalIntegral.integral_smul, integral hy]
    rfl
  · exact .of_forall fun _ => intervalIntegral.integral_zero ..

lemma weighted (hk : 1 ≤ k)
    (hg : ∀ u : ℝ, 0 ≤ u → ∀ᶠ y in L ×ˢ 𝓝 (u, l), (d y.1).Gate y.2)
    (wh : ∀ u : ℝ, 0 ≤ u → TendsCAt (k+1 : ℕ) L
      (fun i z => wt i * (d i).H z) (fun _ => 0) (u, l))
    (hw : ∀ i, wt i ≠ 0) (hs : Tendsto (fun i => (wt i)⁻¹) L (𝓝 0)) :
    Soft k L d wt l := by
  have ham (u : ℝ) (hu : 0 ≤ u) :
      TendsCAt (k+1 : ℕ) L (fun i => (d i).H) (fun _ => 0) (u, l) :=
    ((tendsCAt_const hs).mul (wh _ hu)).congr
      (.of_forall fun _ => inv_mul_cancel_left₀ (hw _) _) (.of_forall fun _ => zero_mul _)
  have zero (z : Phase) : vecL (fderiv ℝ (fun _ => 0) z) = 0 := by simp
  refine ⟨hk, ?_, ?_, ?_⟩
  · intro u hu
    filter_upwards [spread (hg _ hu),
      (ham _ hu).eventually_contDiffAt (order2 hk) (by decide)] with y hy hd
    exact dom_in _ hy hd
  · intro u hu
    exact (((ham _ hu).fderiv2 (m := k) (by simp)).clm vecL).congr
      (.of_forall fun _ => rfl) (.of_forall fun _ => zero _)
  · intro u hu
    refine (((wh _ hu).fderiv2 (m := k) (by simp)).clm vecL).congr
      (.of_forall fun y => ?_) (.of_forall fun _ => zero _)
    change vecL (fderiv ℝ (wt y.1 • fun z => (d y.1).H (y.2.1, z)) y.2.2) = _
    rw [fderiv_const_smul_field]
    exact vecL.map_smul ..

namespace SetUp

variable {D : Stage a} {P : ℝ} [ReadingAPI] [ComoveAPI]

lemma forward (h : D.SetUp P) (b τ : ℝ)
    (hv : D.odeZ.Lives (D.knob (D.T + τ)) l 0) :
    HasLabel D.g D.r D.s (D.T + τ) (ofComoving D.r D.s (D.T + τ) l) ∧
    Real.exp (-τ * b) • Real.exp (-D.T * b) •
      (D.odeZ.flow (D.knob (D.T + τ)) l 0 - l) =
        labelError D.g D.r D.s (D.T + τ) b l := by
  rw [← Al.undo h.align (D.T + τ) l] at hv
  have f := h.to_label hv
  refine ⟨f.hasLabel, ?_⟩
  rw [labelError, f.label_eq, Al.undo h.align, smul_smul, ← Real.exp_add, neg_add_rev, add_mul]

lemma backward (h : D.SetUp P) (b τ : ℝ)
    (hv : D.odeZ.Lives 0 l (D.knob (D.T + τ))) :
    Reaches D.g D.r D.s (D.T + τ) l ∧
    Real.exp (-τ * b) • Real.exp (-D.T * b) •
      (D.odeZ.flow 0 l (D.knob (D.T + τ)) - l) =
        backError D.g D.r D.s (D.T + τ) b l := by
  obtain ⟨hr, he⟩ := h.reached hv
  refine ⟨hr, ?_⟩
  rw [backError, he, Al.undo h.align, smul_smul, ← Real.exp_add, neg_add_rev, add_mul]

end SetUp
end Stage

section

variable {Pi : ι → ℝ} {gi : ι → Met} {ri : ι → Rates} {si : ι → ℝ → Slot a}
    {T bi : ι → ℝ} {b c : ℝ}

theorem Late.tail [ReadingAPI] [ComoveAPI] (h : Late k L Pi gi ri si c l)
    (hk : 1 ≤ k) (hl : 0 < l.2 0)
    (hb : 0 < b) (hc : b < c) (hi : Tendsto bi L (𝓝 b)) (ht : Tendsto T L atBot) :
    Tail k L gi ri si T bi l := by
  have cp := hb.trans hc
  obtain ⟨N, hn, hs⟩ : ∃ N : ℝ, 0 < N ∧ k + 3 < N * c := by
    obtain ⟨N, hN⟩ := exists_gt (((k : ℝ)+3)/c)
    exact ⟨N, lt_trans (by positivity) hN, (div_lt_iff₀ cp).mp hN⟩
  let D (i : ι) : Stage a := ⟨gi i, ri i, si i, N, T i⟩
  have ready : ∀ᶠ i in L, (D i).SetUp (Pi i) :=
    h.ready.mono fun _ hi => ⟨hn, hi.toAligned⟩
  have soft : Stage.Soft k L D (fun i => Real.exp (-T i * bi i)) l := by
    apply Stage.weighted hk (fun _ _ => h.gate hl ht hn)
      (fun _ => h.weighted hc hi ht hn hs) (fun _ => Real.exp_ne_zero _)
    simp only [neg_mul, Real.exp_neg, inv_inv]
    exact Real.tendsto_exp_atBot.comp (ht.atBot_mul_pos hb hi)
  have j := tendsCAt_id (n := k) (l := L) (x := ((0 : ℝ), l))
  have t : TendsCAt k L (fun i y => (D i).knob (T i + y.1))
      (fun y => Real.exp (y.1 / N)) (0, l) := by
    simp only [Stage.knob, D, add_sub_cancel_left]
    exact (j.fst.div (tendsCAt_const (c₀ := N) tendsto_const_nhds) hn.ne').andThen
      Real.contDiff_exp.contDiffAt.tendsCAt
  have z := tendsCAt_const (n := k) (l := L) (x := ((0 : ℝ), l)) (c₀ := (0 : ℝ)) tendsto_const_nhds
  have f := t.prodMk (j.snd.prodMk z)
  have g := z.prodMk (j.snd.prodMk t)
  have hu := (Real.exp_pos (0 / N)).le
  have ef := ((tendsto_fst.eventually ready).and
    ((tendsto_fst.prodMk f.tendsto).eventually (soft.flow hu le_rfl).2)).mono
      fun y hy => hy.1.forward (bi y.1) y.2.1 hy.2
  have eg := ((tendsto_fst.eventually ready).and
    ((tendsto_fst.prodMk g.tendsto).eventually (soft.flow le_rfl hu).2)).mono
      fun y hy => hy.1.backward (bi y.1) y.2.1 hy.2
  have weight := (j.fst.neg.mul (tendsCAt_const hi)).andThen
    Real.contDiff_exp.contDiffAt.tendsCAt
  refine ⟨eg.mono (fun _ => And.left), ef.mono (fun _ => And.left), ?_, ?_⟩
  · exact (weight.smul (f.andThen (soft.error hu le_rfl))).congr
      (ef.mono fun _ => And.right) (.of_forall fun _ => smul_zero _)
  · exact (weight.smul (g.andThen (soft.error le_rfl hu))).congr
      (eg.mono fun _ => And.right) (.of_forall fun _ => smul_zero _)

end

lemma gain_pos {r : Rates} (h : r.Valid a) : 0 < r.gain a :=
  mul_pos (mul_pos (by norm_num) (common_pos a)) h.κ_pos

section
variable {Pi : ι → E → ℝ} {gi : ι → E → Met} {ri : ι → E → Rates} {si : ι → E → ℝ → Slot a}
    {P : E → ℝ} {g : E → Met} {r : E → Rates} {s : E → ℝ → Slot a}

theorem Window.tail [ReadingAPI] [ComoveAPI] [InstantAPI]
    (h : ZoomPlot k L Pi gi ri si P g r s x) (hk : 1 ≤ k)
    {T : ι → ℝ} (hT : Tendsto T L atBot) (hl : 0 < l.2 0) :
    Tail k L (fun i => gi i x) (fun i => ri i x) (fun i => si i x) T
      (fun i => (ri i x).gain a) l := by
  have v := (Window.base h).valid
  have lt : (r x).gain a < bill a (r x) :=
    mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (by norm_num) (common_pos a)) v.κ_pos
  obtain ⟨c, h₁, h₂⟩ := exists_between lt
  refine (Window.late h hl h₂).tail hk hl (gain_pos v) h₁ ?_ hT
  have t := h.tends_r.tendsto.comp (tendsto_id.prodMk tendsto_const_nhds)
  exact t.fst_nhds.const_mul _

end

/-! ## Label laws -/

variable {P : ℝ} {g : Met} {r : Rates} {s : ℝ → Slot a} {t : ℝ}

lemma shift_label (hl : Label g r s t e l) {u : ℝ} (hu : Lives g t e u) :
    Label g r s u (ray g t e u) l := by
  refine ⟨hl.pos, ?_, hl.tendsto.congr' ?_⟩
  · intro w hw
    apply hu.changeStart
    rcases le_total w t with h|h
    · exact hl.lives _ h
    · exact hu.sub (mem_uIcc_of_le h hw)
  · filter_upwards [eventually_le_atBot t] with w hw
    rw [hu.comp (hl.lives _ hw)]

lemma rescale_comove (b : ℝ) :
    comoving r s t (rescale b e) = rescale b (comoving r s t e) := by
  apply Prod.ext
  · rfl
  · dsimp only [comoving, Slot.back, rescale, Rates.dilPhase]
    rw [Matrix.mulVec_smul, mul_smul_comm]

lemma rescale_label (hl : Label g r s t e l) {b : ℝ} (hb : 0 < b) :
    Label g r s t (rescale b e) (rescale b l) := by
  refine ⟨mul_pos hb hl.pos, fun u hu => (lives_rescale hb).mpr (hl.lives u hu), ?_⟩
  apply (((rescaleL b).continuous.tendsto l).comp hl.tendsto).congr
  intro u
  rw [ray_rescale hb, rescale_comove]
  rfl

lemma echo_comove (h : Ready P g r s) (n : ℤ) :
    comoving r s (t+n • P) e = r.dilPhase (-(n • P)) (comoving r s t e) := by
  rw [comoving, neg_add_rev, h.periodic.zsmul n t, dil_trans]
  rfl

lemma echo_label (h : Ready P g r s) (hl : Label g r s t e l) (n : ℤ) :
    Label g r s (t+n • P) e (r.dilPhase (-(n • P)) l) := by
  have hg : shift (n • P) g = g := funext (period h n)
  refine ⟨mul_pos (inv_pos.mpr (Real.exp_pos _)) hl.pos, ?_, ?_⟩
  · intro w hw
    rw [← sub_add_cancel w (n • P), ← lives_shift, hg]
    exact hl.lives _ (sub_le_iff_le_add.mpr hw)
  · have c := (cd_dilPhase (n := 1)).continuous.tendsto (r, -(n • P), l)
    have ht := hl.tendsto.comp (tendsto_atBot_add_const_right _ (-(n • P)) tendsto_id)
    apply (c.comp (tendsto_const_nhds.prodMk_nhds
      (tendsto_const_nhds.prodMk_nhds ht))).congr
    intro w
    symm
    calc
      _ = comoving r s (w-n • P+n • P) (ray g (t+n • P) e (w-n • P+n • P)) := by
        rw [sub_add_cancel]
      _ = _ := by rw [echo_comove h, ← ray_shift, hg]; rfl

def times {n : ℕ} (v : V n) : V n →L[ℝ] V n := ContinuousLinearMap.mul ℝ _ v

lemma times_jac {n : ℕ} (v x : V n) :
    jacmat (times v) x = Matrix.diagonal v := by
  refine Matrix.ext_of_mulVec_single fun i => ?_
  rw [jacmat_mulVec, (times v).fderiv]
  symm
  exact funext (Matrix.mulVec_diagonal v _)

lemma dil_DX (S : Slot a) (d : Rates) (x : V 3) :
    (S.dilate d).DX x = S.DX (d.speed * x) * Matrix.diagonal d.speed := by
  have e : (S.dilate d).X = S.X ∘ times d.speed := funext (S.dilate_X d)
  rw [Slot.DX, e, jacmat_comp (S.diff_X _) (times d.speed).differentiableAt, times_jac]
  rfl

lemma dil_comove (hs : (s t).OK) {d : Rates} (hd : d.normsOK) :
    comoving r (fun u => (s u).dilate d) t e =
      ((comoving r s t e).1 / d.speed, d.speed * (comoving r s t e).2) := by
  let x := ((s t).dilate d).inv e.1
  have hx : (s t).X (d.speed * x) = e.1 := by
    rw [← Slot.dilate_X]
    exact (hs.dilate hd).X_inv _
  have val : (s t).inv e.1 = d.speed * x := by
    calc
      _ = (s t).inv ((s t).X (d.speed * x)) := by rw [hx]
      _ = _ := hs.inv_X _
  dsimp only [comoving, Slot.back, Rates.dilPhase]
  rw [val, dil_DX, Matrix.transpose_mul, Matrix.diagonal_transpose, ← Matrix.mulVec_mulVec]
  congr 1
  · funext i
    dsimp only [Pi.div_apply, Pi.mul_apply]
    apply (eq_div_iff (hd i).ne').mpr
    rw [mul_assoc, mul_comm _ (d.speed i)]
  · rw [show ∀ p, Matrix.diagonal d.speed *ᵥ p = d.speed * p from
      fun _ => funext (Matrix.mulVec_diagonal _ _), mul_left_comm]

lemma dil_label (h : Ready P g r s) (hl : Label g r s t e l) {d : Rates} (hd : d.normsOK) :
    Label g r (fun u => (s u).dilate d) t e (l.1 / d.speed, d.speed * l.2) := by
  refine ⟨mul_pos (hd 0) hl.pos, hl.lives, ?_⟩
  rw [div_eq_mul_inv]
  refine ((hl.tendsto.fst_nhds.mul tendsto_const_nhds).prodMk_nhds
    (tendsto_const_nhds.mul hl.tendsto.snd_nhds)).congr fun u => ?_
  rw [dil_comove (h.good u).ok hd, div_eq_mul_inv]

lemma cut {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E × F → G}
    {y : F} {n : ℕ∞ω} (h : ContDiffAt ℝ n f (x, y)) :
    ContDiffAt ℝ n (fun z => f (x, z)) y :=
  (contDiffAt_const.prodMk contDiffAt_id).followZ h

variable [ReadingAPI] [ComoveAPI] [InstantAPI]

omit [ReadingAPI] [ComoveAPI] [InstantAPI] in
lemma Extensions.Filter.Tendsto.evalZ {p : E →L[ℝ] F} {f : ι → E →L[ℝ] F} {v : ι → E}
    (hf : Tendsto f L (𝓝 p)) (hv : Tendsto v L (𝓝 x)) :
    Tendsto (fun i => f i (v i)) L (𝓝 (p x)) :=
  ((continuous_fst.clm_apply continuous_snd).tendsto _).comp (hf.prodMk_nhds hv)

theorem facts (h : Ready P g r s) (hl : Label g r s t e l) :
    LabelFacts P g r s t e l := by
  have F := Window.labeled (still h (atBot : Filter ℝ)) le_rfl hl fun u hu => by
    have R := (hl.lives u hu).finish.1
    apply plotAt_dummy _ R (tendsto_snd.eventually R.eventually)
    norm_num
    exact R.cd.tendsCAt
  have reach : ∀ᶠ y in 𝓝 (t, l), Reaches g r s y.1 y.2 :=
    (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually F.reaches
  have ca : ContDiffAt ℝ 1 (fun y => label g r s y.1 y.2) (t, e) := by
    simpa using cut F.tends_label.contDiffAt
  have cb : ContDiffAt ℝ 1 (fun y => ofLabel g r s y.1 y.2) (t, l) := by
    simpa using cut F.tends_ofLabel.contDiffAt
  have tend (v : Phase) :
      Tendsto (fun u => fderiv ℝ (fun e' => comoving r s u (ray g t e' u)) e v)
        atBot (𝓝 (fderiv ℝ (label g r s t) e v)) := by
    have j := tendsCAt_id (n := (1 : ℕ)) (l := (atBot : Filter ℝ)) (x := e)
    have t := ((tendsCAt_const (c₀ := t) tendsto_const_nhds).prodMk j).andThen
      (F.tends_comoving tendsto_id)
    exact ((t.tendsto_fderiv (by simp)).comp
      (tendsto_id.prodMk tendsto_const_nhds)).evalZ tendsto_const_nhds
  have law (v : Phase) : taut l (fderiv ℝ (label g r s t) e v) = taut e v := by
    have ht := ((tautB.continuous.tendsto _).comp hl.tendsto).evalZ (tend v)
    rw [taut_eq]
    refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_le_atBot t] with u hu
    have L := hl.lives u hu
    have der := (Al.diff_comoving h.toAligned u _).hasFDerivAt.comp e (phaseD_deriv L.cd1)
    change taut e v = taut (comoving r s u (ray g t e u))
      (fderiv ℝ ((comoving r s u) ∘ fun x => ray g t x u) e v)
    rw [der.fderiv, ContinuousLinearMap.comp_apply, Al.taut_comoving h.toAligned, L.taut_ray]
  refine ⟨unique h hl, shift_label hl, echo_label h hl, rescale_label hl, ?_, reach,
    dil_label h hl, ca, cb, law, ?_, tend, ?_⟩
  · exact (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually F.hasLabel
  · intro v
    have eq : label g r s t ∘ ofLabel g r s t =ᶠ[𝓝 l] id :=
      ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually reach).mono
        fun _ hx => hx.spec.label_eq
    have val := unique h hl
    have da : DifferentiableAt ℝ (label g r s t) (ofLabel g r s t l) :=
      val.symm ▸ (cut ca).differentiableAt one_ne_zero
    have db : DifferentiableAt ℝ (ofLabel g r s t) l :=
      (cut cb).differentiableAt one_ne_zero
    have dv := (fderiv_comp l da db).symm.trans eq.fderiv_eq
    rw [val] at dv
    rw [← law, ← ContinuousLinearMap.comp_apply, dv, fderiv_id, ContinuousLinearMap.id_apply]
  · have L := hl.lives t le_rfl
    have d := L.deriv
    rw [ray_self] at d
    apply d.congr_of_eventuallyEq
    filter_upwards [L.eventually_end] with u hu
    exact unique h (shift_label hl hu)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Frame.Zoom.provideMotion

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Zoom
