module

public import OAI.NumberTheory.Langlands.BlochKato.Section.RRAPI
import Mathlib.Tactic.Ring

/-!
# Tracking section polynomials

A family interval with a `Stamp` has finite width lengths and a known
asymptotic expansion through order zero. This simple calculus will give
both finite deficits and precise second differences: although individual
width lengths may grow quadratically, a gap computed to have zero leading
and linear coefficients has a finite limit, necessarily nonnegative.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse

open Section Filter Topology
open scoped ENNReal

variable {D : DivSys} {F : Fam D}

/-- A translated diagonal. -/
def path (v : Width) (t : ℝ) : Width := fun i => t + v i

@[simp] lemma path_sub (v t u) : path v t - u = path (v - u) t := by
  funext i; exact add_sub_assoc ..

lemma path_zero (t) : path 0 t = fun _ => t := funext fun _ => add_zero _

/-- Asymptotic data on a gap: rank, charge and Euler intercept. -/
structure Stamp (x y : F) (r : ℝ) (u : Width) (c : ℝ) : Prop where
  finite (w) : F.ell w x y ≠ ⊤
  limit (v) : Tendsto (fun t => (F.ell (path v t) x y).toReal
    - (r * quad (path v t) + polar u (path v t))) atTop (𝓝 c)

namespace Stamp

variable {x y z a b a' b' : F} {u u' : Width} {r r' c c' : ℝ}

lemma transfer {D' : DivSys} {F' : Fam D'} {x' y' : F'} (h : Stamp x y r u c)
    (e : ∀ w, F.ell w x y = F'.ell w x' y') : Stamp x' y' r u c where
  finite w := e w ▸ h.finite w
  limit v := by simpa only [← e] using h.limit v

lemma cast (h : Stamp x y r u c) (hr : r = r') (hu : u = u') (hc : c = c') :
    Stamp x y r' u' c' := hr ▸ hu ▸ hc ▸ h

lemma zero (h : x ≤ y) : Stamp x y 0 0 0 where
  finite w := by rw [(F.ell w).zero h]; simp
  limit v := by simp [(F.ell _).zero h, polar]

lemma add (h : Stamp a b r u c) (k : Stamp a' b' r' u' c')
    (e : ∀ w, F.ell w x y = F.ell w a b + F.ell w a' b') :
    Stamp x y (r + r') (u + u') (c + c') where
  finite w := by rw [e]; exact ENNReal.add_ne_top.mpr ⟨h.finite w, k.finite w⟩
  limit v := ((h.limit v).add (k.limit v)).congr fun t => by
    rw [e, ENNReal.toReal_add (h.finite _) (k.finite _)]
    simp only [polar, Pi.add_apply]; ring

lemma sub (h : Stamp a b r u c) (k : Stamp a' b' r' u' c')
    (e : ∀ w, F.ell w a b = F.ell w x y + F.ell w a' b') :
    Stamp x y (r - r') (u - u') (c - c') := by
  have hf (w) : F.ell w x y ≠ ⊤ := (ENNReal.add_ne_top.mp (e w ▸ h.finite w)).1
  refine ⟨hf, fun v => ((h.limit v).sub (k.limit v)).congr fun t => ?_⟩
  rw [e, ENNReal.toReal_add (hf _) (k.finite _)]
  simp only [polar, Pi.sub_apply]; ring

lemma trans (h : Stamp x y r u c) (k : Stamp y z r' u' c') (hy : y ≤ x) (hz : z ≤ y) :
    Stamp x z (r + r') (u + u') (c + c') :=
  h.add k fun w => ((F.ell w).add hy hz).symm

lemma drop (h : Stamp x z r u c) (k : Stamp y z r' u' c') (hy : y ≤ x) (hz : z ≤ y) :
    Stamp x y (r - r') (u - u') (c - c') :=
  h.sub k fun w => ((F.ell w).add hy hz).symm

/-- Join over a common subobject; the first term is the increment. -/
lemma join (h : Stamp x y r u c) (k : Stamp y z r' u' c') (le : z ≤ y) :
    Stamp (x ⊔ y) z (r + r') (u + u') (c + c') :=
  (h.transfer (fun w => ((F.ell w).sup x y).symm)).trans k le_sup_right le

lemma of_inf (h : Stamp x (x ⊓ y) r u c) : Stamp x y r u c :=
  h.transfer fun w => (F.ell w).inf x y

/-- Remove a term added on the right. -/
lemma of_sup (h : Stamp (x ⊔ y) y r u c) : Stamp x y r u c :=
  h.transfer fun w => (F.ell w).sup x y

lemma cut (h : Stamp x y r u c) (p : D.pr) :
    Stamp (F.cut p x) (F.cut p y) r (u - r • D.deg p)
      (c - polar u (D.deg p) + r * quad (D.deg p)) where
  finite w := by rw [F.ell_cut]; exact h.finite _
  limit v := by
    refine (((h.limit (v - D.deg p)).sub_const _).add_const _).congr fun t => ?_
    rw [← path_sub, F.ell_cut]
    simp only [polar, quad, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

lemma plain_limit (h : Stamp x y 0 0 c) (v) :
    Tendsto (fun t => (F.ell (path v t) x y).toReal) atTop (𝓝 c) := by
  simpa [polar] using h.limit v

lemma nonneg (h : Stamp x y 0 0 c) : 0 ≤ c :=
  ge_of_tendsto' (h.plain_limit 0) fun _ => ENNReal.toReal_nonneg

lemma tendsto (h : Stamp x y 0 0 c) (v) :
    Tendsto (fun t => F.ell (path v t) x y) atTop (𝓝 (ENNReal.ofReal c)) :=
  (ENNReal.tendsto_ofReal (h.plain_limit v)).congr (fun _ => ENNReal.ofReal_toReal (h.finite _))

lemma compare (h : Stamp x y r u c) (k : Stamp a b r u c')
    (le : ∀ w, F.ell w x y ≤ F.ell w a b) :
    c ≤ c' :=
  le_of_tendsto_of_tendsto' (h.limit 0) (k.limit 0)
    fun _ => sub_le_sub (ENNReal.toReal_mono (k.finite _) (le _)) le_rfl

/-- A regular shift on a rank-zero interval gives a precise colength. -/
lemma one_cut (h : Stamp x y 0 u c) (p : D.pr)
    (le : F.cut p x ≤ x) (meet : F.cut p x ⊓ y = F.cut p y) :
    Stamp x (F.cut p x ⊔ y) 0 0 (polar u (D.deg p)) := by
  have k := h.cut p
  rw [← meet] at k
  refine (h.sub k.of_inf (fun w => (F.ell w).split' le y)).cast (sub_self _) ?_ ?_
  · simp
  · ring

/-- First difference. -/
lemma strip (h : Stamp x z r u c) (hz : z ≤ x) {p : D.pr} (hp : 0 ≤ p)
    (fix : F.cut p z = z) :
    Stamp x (F.cut p x) 0 (r • D.deg p)
      (polar u (D.deg p) - r * quad (D.deg p)) := by
  have k := h.cut p
  rw [fix] at k
  refine (h.drop k (F.cut_le hp _) (fix ▸ ?_)).cast (sub_self _) ?_ ?_
  · exact (F.cut p).monotone hz
  · abel
  · ring

/-- Second difference. -/
lemma rectangle (h : Stamp x z r u c) (hz : z ≤ x)
    {p q : D.pr} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (fix : F.cut p z = z)
    (meet : F.cut q x ⊓ F.cut p x = F.cut (q+p) x) :
    Stamp x (F.cut p x ⊔ F.cut q x) 0 0 (r * polar (D.deg p) (D.deg q)) := by
  rw [sup_comm]
  refine ((h.strip hz hp fix).one_cut q (F.cut_le hq _) (meet.trans (F.cut_add ..))).cast
    rfl rfl ?_
  simp [polar]; ring

end Stamp

/-! ### Section stamps -/

open Fam Fam.Model

lemma path_atTop (v : Width) : Tendsto (path v) atTop atTop :=
  tendsto_atTop.2 fun w =>
    (eventually_all.mpr fun i => eventually_ge_atTop (w i - v i)).mono fun _ h i =>
      sub_le_iff_le_add.mp (h i)

lemma path_growing (v : Width) : Tendsto (path v) atTop (growing 2) := by
  refine tendsto_inf.2 ⟨path_atTop v, ?_⟩
  refine tendsto_principal.mpr ((eventually_all.mpr fun i =>
    eventually_ge_atTop (v i - 2 * v (!i))).mono fun t h i => ?_)
  simp only [path]
  linarith only [h i]

variable [F.Sound]

section Whole
variable [AxisAPI] {M : F.Model}

lemma stamp_all (hm : M.FiniteChi) :
    Stamp M.val ⊥ 1 M.charges M.chi.toReal where
  finite w := (M.small.finite w _).ne
  limit v := by
    rw [← EReal.tendsto_coe, EReal.coe_toReal (F.ax.chi_ne_top M) hm]
    simp only [one_mul, ← F.ax.resid_all]
    exact (F.ax.chi_limit M).comp (path_atTop v)

lemma Stamp.le_chi {x y : F} {c : ℝ} (h : Stamp x y 1 M.charges c)
    (le : ∀ w, F.ell w x y ≤ F.ell w M.val ⊥) :
    (c : EReal) ≤ M.chi := by
  refine le_of_tendsto_of_tendsto' (EReal.tendsto_coe.mpr (h.limit 0))
    ((F.ax.chi_limit M).comp (path_atTop 0)) (fun t => ?_)
  rw [one_mul, Function.comp_apply, F.ax.resid_all, EReal.coe_le_coe_iff]
  exact sub_le_sub (ENNReal.toReal_mono (M.small.finite _ _).ne (le _)) le_rfl

lemma finite_join {N : F.Model} (hm : M.FiniteChi) (hn : N.FiniteChi) :
    (M ⊔ N).FiniteChi ∧ (M ⊓ N).FiniteChi := by
  have h : M.chi + N.chi ≠ ⊥ := EReal.add_ne_bot_iff.mpr ⟨hm,hn⟩
  exact EReal.add_ne_bot_iff.mp (bot_lt_iff_ne_bot.mpr h |>.trans_le (F.ax.chi_super ..)).ne'

lemma stamp_all_diff {N : F.Model} (hm : M.FiniteChi) (hn : N.FiniteChi)
    (le : M ≤ N) :
    Stamp N.val M.val 0 (N.charges - M.charges) (N.chi.toReal - M.chi.toReal) := by
  simpa only [sub_self] using (stamp_all hn).drop (stamp_all hm) le bot_le

lemma stamp_join {N : F.Model} (hm : M.FiniteChi) (hn : N.FiniteChi) :
    Stamp (M ⊔ N).val (M.val ⊔ N.val) 0 0
      ((M ⊔ N).chi.toReal + (M ⊓ N).chi.toReal - (M.chi.toReal + N.chi.toReal)) := by
  obtain ⟨hs,hi⟩ := finite_join hm hn
  have h := stamp_all_diff hi hm inf_le_left
  rw [val_inf] at h
  have le : M.val ≤ (M ⊔ N).val := (Model.le_def ..).mp le_sup_left
  refine ((stamp_all_diff hn hs le_sup_right).sub h.of_inf (fun w =>
    (F.ell w).split' le _)).cast (sub_self _) ?_ (by abel)
  rw [sub_eq_zero, sub_eq_sub_iff_add_eq_add]
  exact (F.ax.charges_modular M N).symm

end Whole

variable [RRAPI] {x y : F.Generic}

/-- Real χ as χ. -/
lemma chi_finite {M : F.Model} (hm : M.FiniteChi) (hc : F.Cell x y) :
    ((M.chiOn x y).toReal : EReal) = M.chiOn x y :=
  EReal.coe_toReal (F.rr.chiOn_ne_top _ hc) (F.rr.chiOn_finite hm hc)

lemma resid_coe (hc : F.Cell x y) (M : F.Model) (w) :
    M.resid x y w = ↑((M.hilb x y w).toReal - M.poly x y w) := by
  rw [resid, EReal.coe_sub, EReal.coe_ennreal_toReal (F.rr.hilb_finite M hc w).ne]

lemma stamp_section {M : F.Model} (hm : M.FiniteChi) (hc : F.Cell x y) :
    Stamp (M.sect x y) (F.rep x) (rk y - rk x) (M.chargesOn x y)
      (M.chiOn x y).toReal where
  finite w := (F.rr.hilb_finite M hc w).ne
  limit v := by
    rw [← EReal.tendsto_coe, chi_finite hm hc]
    exact ((F.rr.resid_limit M hc 2).comp (path_growing v)).congr
      (fun _ => resid_coe hc M _)

lemma stamp_change {M N : F.Model} (hm : M.FiniteChi) (hn : N.FiniteChi)
    (le : M ≤ N) (hc : F.Cell x y) :
    Stamp (N.sect x y) (M.sect x y) 0 (N.chargesOn x y - M.chargesOn x y)
      ((N.chiOn x y).toReal - (M.chiOn x y).toReal) := by
  simpa only [sub_self] using (stamp_section hn hc).drop (stamp_section hm hc)
    (sect_mono le le_rfl le_rfl) (M.sect_lower hc.le)

lemma stamp_link {M : F.Model} (hm : M.FiniteChi)
    {z} (hc : F.Cell x y) (hd : F.Cell y z) :
    Stamp (M.sect y z) (M.sect x z ⊔ F.rep y) 0 0
      ((M.chiOn x y).toReal + (M.chiOn y z).toReal - (M.chiOn x z).toReal) := by
  have h := (stamp_section hm (hc.trans hd)).drop (stamp_section hm hc)
    (sect_mono le_rfl le_rfl hd.le) (M.sect_lower hc.le)
  rw [← M.sect_inf_of_le _ hd.le] at h
  refine ((stamp_section hm hd).sub h.of_inf (fun w =>
    (F.ell w).split' (sect_mono le_rfl hc.le le_rfl) _)).cast (by abel) ?_ (by abel)
  funext i
  simp only [Pi.sub_apply, Pi.zero_apply, chargesOn]
  abel

end OAI.NumberTheory.Langlands.BlochKato.Transverse
