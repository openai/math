module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ReaderAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ReaderExec
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ExecUniform
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CbPath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecElementary
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecFD
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Reading: the cutoff, paths and computation

Proofs of `ReaderAPI` and `ReaderExecAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ReaderProof

set_option autoImplicit false
noncomputable section

section
open scoped Ultra.Grow

open Ultra Param Finset
open scoped FastInstances

/-! ## Path interpolation

Newton interpolation of a row of samples, with the path argument
scaled so that an entire standard arc still lies in the reader ball.
-/

/-- A rescaled binomial. -/
def cone (u : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  (j.factorial : ℝ)⁻¹ * ∏ i ∈ range j, (x - i*u)

lemma cone_nat (u : ℝ) (j k : ℕ) :
    cone u j (k*u) = k.choose j * u^j := by
  rw [cone, Nat.cast_choose_eq_descPochhammer_div, descPochhammer_eval_eq_prod_range]
  simp only [← sub_mul, prod_mul_distrib, prod_const, card_range]
  rw [div_eq_inv_mul, mul_assoc]

lemma cone_abs {x u : ℝ} (hx : |x| ≤ 1) (hu : |u| ≤ 1) (j : ℕ) :
    |cone u j x| ≤ 1 := by
  have pos : 0 < (j.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [cone, abs_mul, abs_inv, abs_of_pos pos, inv_mul_le_iff₀ pos, mul_one, abs_prod,
    Nat.factorial_eq_prod_range_add_one, Nat.cast_prod]
  refine prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => (abs_sub _ _).trans ?_)
  rw [abs_mul, Nat.abs_cast, Nat.cast_add, Nat.cast_one, add_comm (i : ℝ)]
  exact add_le_add hx (mul_le_of_le_one_right (Nat.cast_nonneg _) hu)

lemma cone_poly (u : Hy ℝ) {j : Hy ℕ} (hj : Std YY j) :
    APoly (cone u j) :=
  APoly.mul (.const _) (APoly.prod (s := range j) (f := fun i t => t - i*u)
    (by simpa only [card_range]) (fun _ _ => .sub .id (.const _)))

def fill (n : ℕ) (m : ℝ → Fld) (t s u x : ℝ) : Fld :=
  ∑ j ∈ range (n+1), cone u j x • ((u^j)⁻¹ • fd j m t s)

lemma fill_nat (n : ℕ) (m : ℝ → Fld) (t s : ℝ) {u : ℝ} (hu : u ≠ 0)
    (k : ℕ) (hk : k ≤ n) :
    m (t + k*s) = fill n m t s u (k*u) := by
  rw [← nsmul_eq_mul, shift_eq_sum_fwdDiff_iter s m k t]
  have extend : range (k+1) ⊆ range (n+1) := range_mono (Nat.succ_le_succ hk)
  rw [sum_subset extend]
  · refine sum_congr rfl fun j _ => ?_
    rw [cone_nat, smul_smul, mul_inv_cancel_right₀ (pow_ne_zero j hu), Nat.cast_smul_eq_nsmul]
    rfl
  · intro j _ hj
    have hj : k < j := Nat.not_le.mp (fun h => hj (mem_range.mpr (Nat.lt_succ_of_le h)))
    rw [Nat.choose_eq_zero_of_lt hj, zero_smul]

lemma interpolate [Scale] {m : Hy (ℝ → Fld)} (hm : ReadPath m)
    {t d s : Hy ℝ} {n : Hy ℕ} (ok : Scale.Ok) (ht : Lim t) (hn : Std YY n)
    (hd : Std YY d) (hd₀ : Ev (0 < d)) (hs : s ≲[sub] hh^d) :
    ∃ z : Hy (ℝ → Fld), ReadArc z ∧
      Ev (∀ k : ℕ, k ≤ n → m (t + k*s) = z (k * hh^d)) := by
  let u : Hy ℝ := hh^d
  have arc : Arc u := by
    simpa only [Nat.cast_one, one_mul] using arc_nat_mul ok (.const 1) hd hd₀
  have sj {j : Hy ℕ} (hj : Ev (j ∈ range (n+1))) : Std YY j :=
    hn.of_le (hj.mono (fun g => Nat.lt_succ_iff.mp (mem_range.mp g)))
  refine ⟨fill n m t s u, ⟨?_, ?_⟩, (ok.rpow_pos d).mono (fun hp => fill_nat n m t s hp.ne')⟩
  · unfold fill
    refine APoly.sum (f := fun j x => cone u j x • ((u^j)⁻¹ • fd j m t s))
      (fun j hj => (cone_poly u (sj hj)).smul (.const _))
  · intro x hx
    unfold fill
    refine ReadCost.sum ((hn.map (fun n => ((range (n+1)).card : ℝ))).level_bound.mono
      level_le_sub) fun j hj => ?_
    have c : Arc (cone u j x) := ((show Ev _ from hx).and arc).mono
      (fun g => cone_abs g.1 g.2 j)
    refine ReadCost.smul_unit ((hm t ht j (sj hj) d hd hd₀ s hs).smul_to ok ?_) (c.bound sub)
    apply Budget.Bound.of_ev_eq
    filter_upwards [ok.pos] with _ hp
    rw [zero_sub, Real.rpow_neg hp.le, mul_comm (j : ℝ), Real.rpow_mul hp.le,
      Real.rpow_natCast]

/-! ## The cutoff -/

open scoped ContDiff

section

variable [Scale] [Fact Scale.Ok]

omit [Fact Scale.Ok] in
lemma taper {y : Hy ℝ} : Typed 0 0 Real.smoothTransition y := by
  intro k hk
  apply Jet.zero_iff.mpr
  simpa only [Real.rpow_zero] using (Feas.jet_transition hk y).mono_budget level_le_sub

def disk (w : Bool) (y : V 3) : ℝ :=
  Real.smoothTransition ((padOuter w ^ 2 - rad y ^ 2) /
    (padOuter w ^ 2 - padInner w ^ 2))

omit [Scale] [Fact Scale.Ok] in
lemma disk_cd (w) : ContDiff ℝ ∞ (disk w) := by
  unfold disk
  refine Real.smoothTransition.contDiff.comp ?_
  simp only [rad_sq, dotProduct]
  fun_prop

lemma factor {w : Hy Bool} {h t₀ t₁ : Hy ℝ} {x : Hy (V 4)}
    (hx : Ev (x ∈ readWin w h t₀ t₁)) :
    Typed 0 0 (readFactor w h t₀ t₁) x := by
  have xr : Lim ‖sp x‖ := by
    apply (Budget.level YY).of_at ((Budget.level YY).const 1)
    filter_upwards [hx] with _ hx
    rw [abs_norm, one_mul, abs_one]
    exact ((norm_le_rad _).trans hx.1).trans ((padInner_range w).2.2.trans (by norm_num))
  have id : Typed 0 0 (fun z => z - x) x := .id_sub
  have sw : Std YY w :=
    .of_mem_finite (.const Set.univ) (.of_forall Set.finite_univ) (.of_forall trivial)
  have d : Typed 0 0 (fun z => disk w (sp z)) x :=
    .comp_centered ((Warm.of_lim xr).typed (sw.map disk)
      (.of_forall fun _ _ => (disk_cd w).contDiffAt))
      (.pi fun i => id.apply i.succ)
  let a : Hy ℝ := t₀ - padLen w h - 1
  let b : Hy ℝ := t₁ + padLen w h + 1
  have l : Typed 0 0 (fun z => Real.smoothTransition (z 0 - a)) x := by
    refine Typed.comp_centered taper ?_
    simpa only [sub_sub_sub_cancel_right, Pi.sub_apply] using id.apply 0
  have r : Typed 0 0 (fun z => Real.smoothTransition (b - z 0)) x := by
    refine Typed.comp_centered taper ?_
    simpa only [sub_sub_sub_cancel_left, Pi.sub_apply, neg_sub] using (id.apply 0).neg
  simpa only [add_zero] using! (d.mul l).mul r

end

lemma std_kReader : Std YY kReader :=
  (std_giant (k := 1450) (by decide)).mono (by decide)

lemma cutReadCost [Scale] {w : Hy Bool} {h t₀ t₁ a : Hy ℝ} {m : Hy Fld}
    (ok : Scale.Ok) (_hp : Ev (0 < h)) (hs : h ≐[sub] hh)
    (hm : ∀ x : Hy (V 4), Ev (x ∈ readWin w h t₀ t₁) → Jet kReader 0 a m x) :
    ReadCost (a-1) (cutRead w h t₀ t₁ m) := by
  let := ok.fact
  intro x
  by_cases hx : Ev (x ∈ readWin w h t₀ t₁)
  · have hi : h⁻¹ ≲[sub] hh^(-1 : ℝ) := by
      simp only [Real.rpow_neg_one]
      ugrow [hs]
    have q : Typed 0 (-1) (fun z => readFactor w h t₀ t₁ z / h) x := by
      simpa only [div_eq_inv_mul, smul_eq_mul, add_zero] using (factor hx).const_smul_cost hi
    exact ((q.jet std_kReader).smul (hm x hx) std_kReader).congr_cost
      (.of_forall (neg_add_eq_sub ..))
  · exact Jet.zero.congr ((ev_not.mpr hx).mono (fun g => cutRead_germ_outside g m))

public theorem provide : ReaderAPI where
  cutRead_cost := cutReadCost
  interpolate := interpolate
  cutRead_path := by
    intro _ _ _ w h t₀ t₁ c p a m hc hp hs h₀ h₁ sp pos sa hm path jet
      t ht n hn d hd hd₀ s hs'
    let r : Hy FDTest := ⟨t, n, d, s⟩
    have hr : FDTest.OK r := ⟨ht, hn, hd, hd₀, hs'⟩
    have jr (x : Hy (V 4)) (hx : Ev (x ∈ readWin w h t₀ t₁)) :
        Jet kReader 0 (1 + r.cost) (r.onPath m) x := by
      have z := zone_readWin hc.ok hp hs h₀ h₁ hx
      exact path.jet hm sp sa pos ⟨z.alive hc, inner_readWin hx⟩ z
        std_kReader (.const _) (.const _) (fun u hu => jet u hu x hx) hr
    have g := cutReadCost hc.ok hp hs jr
    simp only [add_sub_cancel_left] at g
    exact g.congr (.of_forall (r.map (cutRead w h t₀ t₁) m).symm)

/-! ## Executability -/

open Feas ArcPoly

section
open scoped FilterAll

variable [Session] {p : Precision} {W : Work}

lemma comp_apCoeff
    {E : Hy Type} [∀ [UIdx], NormedAddCommGroup E] [∀ [UIdx], NormedSpace ℝ E]
    [∀ [UIdx], Coords E] [∀ [UIdx], CoordSpace E]
    {f : Vars (ℝ → E)} (poly : ∀ [Point], Active W → APoly f)
    (eval : ∀ t : Hy ℝ, Arc t → Comp (plan p) W t → Comp (plan p) W (f t))
    (j : Hy ℕ) : Comp (plan p) W (apCoeff f j) := by
  have deg : ∃ d : Hy ℕ, Std YY d ∧ Here W (ArcPoly d f) :=
    APoly.degree_uniform (E := fun _ => E)
      (fun q : Query inferInstance => @Feas.Job.active _ W q)
      (fun q => @f _ q) (fun q => @poly q)
  obtain ⟨d, sd, hd⟩ := deg
  have sd' := sd.mono YY_le_TicketLvl
  by_cases hj : Ev (j ≤ d)
  · refine (Comp.sum_range_std (sd'.map (· + 1))
      (f := fun i => coeffWt d i j • f (node d i)) ?_).congr (here_all ((¿hd).coeff j).symm)
    intro i hi
    have si := sd'.of_le (hi.mono Nat.lt_succ_iff.mp)
    have c : Comp (plan p) W (node d i) := by
      refine Comp.rational_std (sd'.map₂ si node) (.of_forall ⟨i / (d+1 : ℚ), ?_⟩)
      push_cast
      rfl
    refine Comp.smul (Comp.rational_std (by ustd [sd', si, sd'.of_le hj]) ?_)
      (eval _ (hi.mono fun g => node_mem (mem_range.mpr g)) c)
    exact .of_forall ((coeffWt_rat ..).imp (fun _ => Eq.symm))
  · have hj := ev_not.mpr hj
    exact Comp.zero.congr (here_all ((¿hd).coeff_high j (not_le.mp ¡hj)).symm)

lemma rebase {o o' : Var ℝ} {m : Var Fld} (h : ReadComp p W o m)
    (e : Comp (plan p) W (o' - o)) : ReadComp p W o' m := by
  intro U hu x cx
  refine h hu x (.pi_fixed ?_)
  intro i
  refine Fin.cases ?_ (fun i => ?_) i
  · exact ((cx.app 0).add (e.mono hu)).congr (here_all by
      dsimp only
      rw [Pi.sub_apply, Pi.sub_apply, tx_zero, tx_zero, sub_add_sub_cancel])
  · exact (cx.app i.succ).congr (here_all by
      dsimp only
      rw [Pi.sub_apply, Pi.sub_apply, tx_succ, tx_succ])

lemma add {o : Var ℝ} {m n : Var Fld} (h : ReadComp p W o m) (g : ReadComp p W o n) :
    ReadComp p W o (m+n) :=
  fun _ e _ cx => (h e _ cx).add (g e _ cx)

lemma smul {o : Var ℝ} {m : Var Fld} (h : ReadComp p W o m)
    {t : Var ℝ} (ht : Comp (plan p) W t) : ReadComp p W o (t • m) :=
  fun _ e _ cx => (ht.mono e).smul (h e _ cx)

end

/-! ## Computing the cutoff

Near the reading window the sampler is available; a computable test
suffices for branching without gaps.
-/

section

variable {w : Bool} {h t₀ t₁ : ℝ} {x : V 4}

/-- A test with buffer. -/
def score (w : Bool) (h t₀ t₁ : ℝ) (x : V 4) :=
  1 + min (10000 * (padOuter w - rad (sp x))) (min
    (x 0 - (t₀ - padLen w h - 1)) ((t₁ + padLen w h + 1) - x 0))

lemma score_lo (lo : score w h t₀ t₁ x < 1) (m : Fld) :
    cutRead w h t₀ t₁ m x = 0 := by
  refine cutRead_outside (fun hx => lo.not_ge ?_) m
  exact le_add_of_nonneg_right (le_min (mul_nonneg (by norm_num) (sub_nonneg.mpr hx.1))
    (le_min (sub_nonneg.mpr hx.2.1) (sub_nonneg.mpr hx.2.2)))

lemma score_hi (hi : 0 < score w h t₀ t₁ x) :
    readHalo h t₀ t₁ x := by
  rw [score, ← sub_lt_iff_lt_add', lt_min_iff, lt_min_iff] at hi
  have a : padLen w h ≤ 3 * readPad h := by
    rw [padLen]
    split <;> linarith only [one_le_readPad h]
  exact ⟨by linarith only [hi.1, (padInner_range w).2.2],
    by linarith only [hi.2.1, a], by linarith only [hi.2.2, a]⟩

end

section
variable [Session] {p : Precision} {W : Work} (w : Bool)
  {h t₀ t₁ o : Var ℝ} {x : Var (V 4)}

lemma rad_comp (cx : Comp (plan p) W (x - tx o 0)) :
    Comp (plan p) W (rad (sp x)) := by
  have a (i : Fin 3) : Comp (plan p) W (sp x i) :=
    (cx.app i.succ).congr (here_all by
      dsimp only
      rw [Pi.sub_apply, tx_succ, Pi.zero_apply, sub_zero]
      rfl)
  unfold rad dotProduct
  exact (Comp.sum_univ (fun i => sp x i * sp x i) (fun i => (a i).mul (a i))).sqrt

lemma pad_comp (ch : Comp (plan p) W h) (sep : ∀ [Point], Active W → 1 ≲[(plan p).poly] h) :
    Comp (plan p) W (padLen w h) := by
  have logh : Comp (plan p) W (Real.log h⁻¹) :=
    (ch.log sep).neg.congr (here_all (Real.log_inv _).symm)
  have rp : Comp (plan p) W (readPad h) :=
    (logh.sqrt.div .ofNat (fun _ => by ugrow [])).add .one
  cases w
  · exact Comp.mul .ofNat rp
  · exact rp

lemma cut_aux (ch : Comp (plan p) W h) (sep : ∀ [Point], Active W → 1 ≲[(plan p).poly] h)
    (c₀ : Comp (plan p) W (t₀ - o)) (c₁ : Comp (plan p) W (t₁ - o))
    (cx : Comp (plan p) W (x - tx o 0)) :
    Comp (plan p) W (score w h t₀ t₁ x) ∧
    Comp (plan p) W (readFactor w h t₀ t₁ x / h) := by
  have cp := pad_comp w ch sep
  have cr := rad_comp cx
  have ct : Comp (plan p) W (x 0 - o) := cx.app 0
  have cl : Comp (plan p) W (x 0 - (t₀ - padLen w h - 1)) :=
    (((ct.sub c₀).add cp).add Comp.one).congr (here_all by dsimp only; abel)
  have cu : Comp (plan p) W ((t₁ + padLen w h + 1) - x 0) :=
    (((c₁.sub ct).add cp).add Comp.one).congr (here_all by dsimp only; abel)
  have o' : Comp (plan p) W (padOuter w) := by cases w <;> exact .decimal
  have i' : Comp (plan p) W (padInner w) := by cases w <;> exact .decimal
  refine ⟨Comp.one.add ((Comp.ofNat.mul (o'.sub cr)).min (cl.min cu)), ?_⟩
  unfold readFactor
  refine ((Comp.mul ?_ cl.smoothTransition).mul cu.smoothTransition).div ch sep
  refine Comp.smoothTransition (((o'.pow 2).sub (cr.pow 2)).div
    ((o'.pow 2).sub (i'.pow 2)) fun _ => ?_)
  have hp := pad_sq_pos w
  ugrow [hp]

lemma cutComp {m : Var Fld} (ch : Comp (plan p) W h)
    (wave : ∀ [Point], Active W → Ev (0 < h) ∧ h ≐[sub] hh)
    (c₀ : Comp (plan p) W (t₀ - o)) (c₁ : Comp (plan p) W (t₁ - o))
    (sample : ∀ ⦃U : Work⦄, U ⊒[model] W → ∀ x : Var (V 4), Comp (plan p) U (x - tx o 0) →
      Here U (readHalo h t₀ t₁ x) → Comp (plan p) U (m x)) :
    ReadComp p W o (cutRead w h t₀ t₁ m) := by
  intro U e x cx
  obtain ⟨cs, cf⟩ := cut_aux w (ch.mono e)
    (fun a => p.hh_same.2.trans ((wave (a.up e)).2.2.mono p.sub_le))
    (c₀.mono e) (c₁.mono e) cx
  apply cs.soft_branch
  · exact Comp.zero.congr (here_all (score_lo ¿(here_cut _) m).symm)
  · have u := Ref.cut (W := U) (M := model) (0 < score w h t₀ t₁ x)
    exact (cf.mono u).smul (sample (u.trans e) x (cx.mono u) (here_all score_hi ¿(here_cut _)))

end

public theorem provideExec : ReaderExecAPI where
  rebase := rebase
  add := add
  smul := smul
  zero := ⟨.zero, fun _ => .zero⟩
  cut w := cutComp w
  comp_apCoeff := comp_apCoeff
  comp_pds {_} {p} {W} {o} {m} h {x} cx {l} hl := by
    have s : Std YY l.length := std_kReader.of_le (hl.mono fun g => by omega)
    have sl : Std YY l := by
      refine Std.of_mem_finite (s.map (fun n => {l : List (Fin 4) | l.length = n}))
        (.of_forall ?_) (.of_forall rfl)
      intro
      change Finite (List.Vector (Fin 4) l.length)
      infer_instance
    refine Comp.pds m (sl.mono YY_le_TicketLvl) ?_ ?_
    · intro _ a y _
      have j := Jet.zero_iff.mp (h.unit a (x + y))
      simpa only [Real.rpow_zero] using (j.of_le hl).mono_budget p.sub_le
    · intro y cy _
      exact h.comp .rfl _ ((cx.add cy).congr (here_all (sub_add_eq_add_sub ..)))

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.CPU.ReaderProof.provide SmoothBranching.CPU.ReaderProof.provideExec

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ReaderProof
