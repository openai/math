module

public import OAI.NumberTheory.Langlands.Calibration.Hinge
public import OAI.NumberTheory.Langlands.Calibration.Signed
public import OAI.NumberTheory.Langlands.Calibration.PanelLitAPI.PanelAPI
public import OAI.NumberTheory.Langlands.Calibration.API
public import OAI.NumberTheory.Langlands.DG.PlayRestrict
import OAI.NumberTheory.Langlands.Probe.Angles
import OAI.NumberTheory.Langlands.Price.IntegralBasic
import OAI.NumberTheory.Langlands.Price.Mass
import Mathlib.Analysis.Complex.Convex

/-!
# Lit integer meshes

Start close to a real gap at every axis. Two floors admit signed
synthesis from the hinge vertices, and so do charge directions
over all the upper half-planes.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Calibration

open LatticeModifications

open Price DG Langlands.Probe Law

private def parts {I : Type} (T : Submodule ℝ (I → ℝ)) : Submodule ℂ (I → ℂ) where
  carrier := {f | (fun X => (f X).re) ∈ T ∧ (fun X => (f X).im) ∈ T}
  zero_mem' := ⟨T.zero_mem,T.zero_mem⟩
  add_mem' a b := ⟨T.add_mem a.1 b.1, T.add_mem a.2 b.2⟩
  smul_mem' c _ a := by
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im]
    exact ⟨T.sub_mem (T.smul_mem c.re a.1) (T.smul_mem c.im a.2),
      T.add_mem (T.smul_mem c.re a.2) (T.smul_mem c.im a.1)⟩

variable {ι : Type} [Fintype ι] {d : ι → ℕ}
    {D : DGCat.{0}} [Stable D] {P : Price D.triCat}

private abbrev C (d : ι → ℕ) (D : DGCat.{0}) [Stable D] := (cat ℤ d D).triCat

variable {V : (ι → ℂ) → Price (cat ℤ d D).triCat} {r : TollRate}
    (f : Forecast d (tests ℤ d D) P V r)

private abbrev val (X : C d D) (v : (shape ℤ d).Obj) : D.triCat :=
  (show Diag _ D from X).ob v

include f in
private lemma span (m : Hinged P d) {w} (hw : w ∈ upper)
    (T : Submodule ℝ (C d D → ℝ))
    (h : ∀ v, Hinge P d v → (fun X => P.Z (val X v)) ∈ parts T) :
    (V w).Z ∈ parts T := by
  classical
  let j (a : ∀ i, Fin (d i+1)) (i) : ℤ := (a i : ℕ)
  have eq : (V w).Z = ∑ a, tint d w a • (fun X => P.Z (val X (corner d (j a)))) := by
    funext X
    rw [(f.charge X).formula (by simp) hw, palette_sum, Finset.sum_apply]
    rfl
  rw [eq]
  exact (parts T).sum_mem fun a _ => (parts T).smul_mem _ (m id _ h (j a)
    (box_zero.mpr (fun i => by dsimp [j]; constructor <;> omega)))

omit [Fintype ι] in
private lemma conn : IsPreconnected (upper (ι := ι)) := by
  apply Convex.isPreconnected
  intro x hx y hy a b ha hb e i
  simp only [Pi.add_apply, Pi.smul_apply, Complex.add_im, Complex.real_smul, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  rcases ha.eq_or_lt with h | h
  · rw [← h, zero_mul, zero_add]
    exact mul_pos (by linarith) (hy i)
  · exact add_pos_of_pos_of_nonneg (mul_pos h (hx i)) (mul_nonneg hb (hy i).le)

private structure Gap (d : ι → ℕ) (z : ι → ℂ) : Prop where
  ok : z ∈ upper
  l : left d z (realInt (0-1)) ≤ 1/8
  r : right d z (realInt (-1+1)) ≤ 1/8

open Filter Topology in
private lemma gap (d : ι → ℕ) : ∃ z, Gap d z := by
  let l := 𝓝[>] (0:ℝ)
  let r (_ : ι) : ℝ := 1/2
  let f (x : ℝ) (i : ι) : ℂ := r i + Complex.I * x
  have e : ∀ᶠ x in l, f x ∈ upper := by
    filter_upwards [self_mem_nhdsWithin] with x hx i
    simpa [f] using (show 0 < x from hx)
  have t (i : ι) : Tendsto (fun x => f x i) l (𝓝 (r i : ℂ)) := by
    have c : Continuous (fun x => f x i) := by unfold f; fun_prop
    rw [show (r i : ℂ) = f 0 i by simp [f]]
    exact c.continuousWithinAt
  have s := Iic_mem_nhds (show (0:ℝ) < 1/8 by norm_num)
  have a : ∀ᶠ x in l, Gap d (f x) := by
    filter_upwards [e, left_tendsto d (x := realInt (0-1)) t e
      (by intro; norm_num [r, realInt]) s,
      right_tendsto d (x := realInt (-1+1)) t (by intro; norm_num [r, realInt]) s]
      with x h a b using ⟨h,a,b⟩
  obtain ⟨_,g⟩ := a.exists
  exact ⟨_,g⟩


variable {A : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A] [Calc]
    {S : Play D A} (l : Lit S.action P)

private abbrev act (S : Play D A) (d : ι → ℕ) :=
  (S.post (shape ℤ d)).action

private abbrev read (P : Price D.triCat) (v : (shape ℤ d).Obj) (q : ℝ) (X : C d D) :=
  P.r q (val X v)

omit [Calc] [Abel A] [Measured A] [TensorMeasured A] in
public lemma slide_tight {E : DGCat.{0}} [Stable E] {T : Play E A} {F : Strict E D}
    (h : T.Tight S F.h) : T.action.Slide S.action F.exact.af :=
  ⟨h.modData.promote.movement⟩

omit [Fintype ι] in
include l in
private lemma read_probe (v : (shape ℤ d).Obj) (q : ℝ) : Probe (act S d) (read P v q) := by
  have k := slide_tight (S.tight_vert _ v)
  have h := (l q).pull (vert D v).exact k
  exact h

variable {v : (shape ℤ d).Obj} {p : ℝ} {z : ι → ℂ}
    (int : P.IsIntegral) (g : Gap d z) (hp : p ∈ Set.Icc (-3/4 : ℝ) (-1/4))

section
omit [Calc]
include f g

private lemma cost (h : Hinge P d v) (q : ℝ) :
    ∃ K, Bound (V z) (read P v q) K := by
  obtain ⟨K,_,b⟩ := h.cheap (I := (C d D).Obj) id (V z).mass (fun j => by
    obtain ⟨_,a,b⟩ := f.eval_mass g.ok j
    exact ⟨_,a.le,b⟩)
  exact ⟨K, fun X => (abs_of_nonneg (P.r_nonneg ..)).trans_le ((P.r_le_mass ..).trans (b X))⟩

include int hp

private lemma support (h : Hinge P d v) {q : ℝ} (a : -1 ≤ q) (b : q ≤ 0) :
    Supported (V z) (read P v q) p (p+1) where
  low {X} l := by
    have e : P.Low (p + 1/8) (val X v) := h.low X _ (fun j hj => by
      simpa only [zero_add] using!
        P.low_mono ((f.issue g.ok).low 0 hj l) (add_le_add_left (add_le_add_right g.l _) _))
    have k := int.low_iff (k := -1) (X := val X v)
      (show ((-1 : ℤ) : ℝ) ≤ p + 1/8 by push_cast; linarith [hp.1])
      (by push_cast; linarith [hp.2])
    exact P.r_low (P.low_mono (k.mp e) (by exact_mod_cast a))
  high {X} l := by
    have e := h.ge X _ (fun _ hj => (f.issue g.ok).ge (-1) hj ((V z).high_ge l))
    have k := int 0 (val X v) (e (by rw [Int.cast_zero]; exact sub_pos.mpr (lt_of_le_of_lt g.r
      (by linarith only [hp.1]))))
    exact P.r_ge (fun _ t => k (by push_cast; linarith))

end

omit [Fintype ι] in
include l in
private lemma read_euler (q : ℝ) (X : C d D) :
    chi (read P v q) X = turnIm q (P.Z (val X v)) := by
  have h := (l q).chi_pull (vert D v).exact
  exact (congrFun h X).trans ((l q).chi_floor (val X v))

include f l int g hp in
private lemma inventory (m : Hinged P d) {w} (hw : w ∈ upper) :
    (V w).Z ∈ parts (band (act S d) (V z) p ⊓ dir (act S d) (V z)) := by
  apply span f m hw
  intro v h
  have t (q) (a : -1 ≤ q) (b : q ≤ 0) :
      chi (read P v q) ∈ (band (act S d) (V z) p ⊓ dir (act S d) (V z) :
        Submodule ℝ (C d D → ℝ)) :=
    ⟨Submodule.subset_span ⟨_,read_probe l v q,support f int g hp h a b,rfl⟩,
      Submodule.subset_span ⟨_,read_probe l v q,
        ⟨Or.inr ((support f int g hp h a b).wide hp.1 (by linarith only [hp.2])),
          cost f g h q⟩,rfl⟩⟩
  have e : chi (read P v (0-1/2)) = fun X => (P.Z (val X v)).re := by
    funext X; rw [read_euler l, turnIm_sub_half, turnRe_zero_left]
  have i : chi (read P v 0) = fun X => (P.Z (val X v)).im := by
    funext X; rw [read_euler l, turnIm_zero_left]
  exact ⟨e ▸ t _ (by norm_num) (by norm_num), i ▸ t _ (by norm_num) le_rfl⟩

include f l int in
public lemma forecast_lit [EnvelopeAPI] [Lifting.DeformationAPI] [AllLengths A]
    [LocalAPI A] (join : JoinPrinciple A)
    (r : Regular (S.post (shape ℤ d)).action) (m : Hinged P d) {w} (hw : w ∈ upper) :
    Lit (S.post (shape ℤ d)).action (V w) := by
  obtain ⟨z,g⟩ := gap d
  have zero : Probe (act S d) 0 := by
    simpa only [zero_smul] using (read_probe l (corner d 0) 0).smul (le_refl 0)
  have readings (p) (hp : p ∈ Set.Icc (-3/4 : ℝ) (-1/4)) :=
    signed_floor join r.shift.some zero
      (((parts _).smul_mem (ray (-p)) (inventory f l int g hp m g.ok)).2.1 :
        (fun X => turnIm p ((V z).Z X)) ∈ band (act S d) (V z) p)
  have base := LocalAPI.two r (by norm_num) (by norm_num)
    (readings _ (Set.left_mem_Icc.mpr (by norm_num)))
    (readings _ (Set.right_mem_Icc.mpr (by norm_num)))
  refine (base.continueOn r (conn.image V f.continuousOn)
    ⟨_,g.ok,rfl⟩ ⟨_,hw,rfl⟩ (by rintro _ ⟨_,_,rfl⟩; exact f.complete _) ?_).1
  rintro _ ⟨_,j,rfl⟩
  have h := inventory f l int g (Set.left_mem_Icc.mpr (by norm_num)) m j
  exact .inr ⟨h.1.2, h.2.2⟩

end OAI.NumberTheory.Langlands.Calibration
