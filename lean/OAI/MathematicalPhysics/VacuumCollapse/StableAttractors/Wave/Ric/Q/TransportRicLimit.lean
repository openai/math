module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportDefect
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EnergyQuad
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportFlow
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportCos
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportRicFormula
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Rough
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Rules
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Ric.Q.TransportRicQual
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportTail
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportShift

/-!
# Limit of the Riccati graphs

`Regime` packages assumptions for the converging-wave setting
(both forward and adjoint applications); cf. `High`, `Second.Render.Adj`.

* `control`: sufficient to apply the qualitative Riccati model.
* `sign`: graph symbol is a sign generator with desired limits, as needed
  in Egorov. Reason: it's built from representatives of the raw
  Hamiltonian and cocycle generator, which on any `Spot` converge on the
  cosphere (by one-jet convergence of coefficients) and are homogeneous.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Ric.Q

set_option autoImplicit false

open scoped Accelerate FastAdditive FastMat

@[expose] public section
noncomputable section

open HF Ray PDO Torus Set Filter Topology
open scoped Matrix.Norms.Elementwise

variable {ι : Type} [Fintype ι]

/-- Compact-coordinate control; only one jet needs to converge.
(This is the expression used in `Approx.jets`.) -/
def Near (l : ℋ (LinearEq ι)) (x : ℋ (X 4)) (L : LinearEq ι) (y : X 4) : Prop :=
  Ev (CAt 100 l x) ∧
  (∀ w : List (Fin 4), w.length ≤ 100 → ordinary.Dom (pds w l x) 1) ∧
  CvJet 1 l x L y

/-- Convergence regime on a window. Test convergence on compacts;
we assume times bounded or periodic background. -/
structure Regime (W : Window) (l : ℋ (LinearEq ι)) (J : Set ℝ) (L : LinearEq ι) : Prop where
  op : IsOpen J
  base : L.Backdrop 25 J
  mem (t : ℋ ℝ) (s : ℝ) (ht : Ev (t ∈ W.I)) (hs : Cv t s) : s ∈ J
  span : (∀ t : ℋ ℝ, Ev (t ∈ W.I) → ∃ s, Cv t s) ∨
    ∃ T : ℝ, 0 < T ∧ Ev (W.I = univ ∧ Function.Periodic l (X.cons T 0))
  per : Ev (∀ t ∈ W.I, Per (slice l t))
  good : Ev (∀ x : X 4, x 0 ∈ W.I → (l.prin x).Good)
  near (x : ℋ (X 4)) (y : X 4) (hx : Cv x y) (hm : Ev (x 0 ∈ W.I)) : Near l x L y

variable {W : Window} {l : ℋ (LinearEq ι)} {J : Set ℝ} {L : LinearEq ι}

theorem near_cv {x : ℋ (X 4)} {y : X 4} (h : CvJet 100 l x L y) : Near l x L y :=
  ⟨h.uc 100 le_rfl, fun w hw => Cv.dom (h.cv w (by exact_mod_cast hw)), h.lower (by decide)⟩

theorem near_fixed {x : ℋ (X 4)} {y : X 4} (h : CAt 100 L y) (hx : Cv x y) :
    Near L x L y :=
  near_cv (CvJet.fixed h hx)

/-- Principal graph scalar. -/
def a (L : LinearEq ι) (s : ℝ) (d : Spot 3) (e : Bool) : ℂ :=
  -Complex.I * (Wave.ham L.prin e s d.q)

namespace Regime
open scoped Dominance

open Gauge
variable (h : Regime W l J L)
include h

/-! ### Global coefficient control -/

private theorem fold_time {t : ℋ ℝ} (ht : Ev (t ∈ W.I)) :
    ∃ a : ℋ ℝ, ∃ s, Cv (t + a) s ∧ Ev (t + a ∈ W.I) ∧
      Ev (Function.Periodic l (X.cons a 0)) := by
  rcases h.span with h | ⟨T, hT, h⟩
  · obtain ⟨s, hs⟩ := h t ht
    exact ⟨0, s, by simpa using! hs, by simpa using! ht,
      Ev.all (by simp [Function.Periodic, X.cons_zero_zero])⟩
  have hm (r : ℝ) : ∃ k : ℤ, r + k • T ∈ Icc 0 T := by
    obtain ⟨k, h, _⟩ := existsUnique_add_zsmul_mem_Ico hT r 0
    exact ⟨k, by simpa using Ico_subset_Icc_self h⟩
  choose k hk using hm
  obtain ⟨s, _, hs⟩ := exists_cv_mem (x := t + k t • T) isCompact_Icc (Ev.all (hk t))
  refine ⟨k t • T, s, hs, ?_, ?_⟩
  · evt [h] with hj; simp [hj.1]
  evt [h] with hj
  convert! hj.2.zsmul (k t) using 1
  simp only [← Int.cast_smul_eq_zsmul ℝ, ← X.cons_smul, smul_zero]
  rfl

private theorem fold {x : ℋ (X 4)} (hx : Ev (x 0 ∈ W.I)) :
    ∃ d : ℋ (X 4), ∃ y : X 4, Cv (x + d) y ∧ Ev ((x + d) 0 ∈ W.I) ∧
      Ev (l =ᶠ[𝓝 x] (fun w => l (w + d))) := by
  obtain ⟨a, s, ha, hm, hp⟩ := h.fold_time hx
  obtain ⟨k, q, hc⟩ := Spot.shift_base (X.tail x)
  refine ⟨X.cons a (step k), X.cons s q, ?_, by simpa [X.cons_zero] using! hm, ?_⟩
  · simpa only [Function.comp_def, X.cons_add, X.cons_tail] using!
      X.continuous_cons.continuousAt.tendsto.comp (ha.prodMk_nhds hc)
  evt [hx, W.op, h.per, hp] with hx ho hr hp
  exact (local_shift ho hr hp hx k).symm

private theorem coeff {x : ℋ (X 4)} (hx : Ev (x 0 ∈ W.I)) :
    ordinary.Sym 100 l x (fun _ => 1) 1 := by
  obtain ⟨d, y, hy, hm, he⟩ := h.fold hx
  obtain ⟨hc, hb, _⟩ := h.near _ _ hy hm
  have hs : ordinary.Sym 100 l (x + d) (fun _ => 1) 1 :=
    ⟨UCAt.of_ev hc, fun w hw _ => by simpa using! hb w (by exact_mod_cast hw)⟩
  have hd : ordinary.Drift 100 (fun w => w + d) x (fun _ => 1) 1 :=
    (Drift.of_linear (.id ℝ _) (fun i => by dominance)).add (.const d)
  exact (hs.comp (f := fun w => w + d) hd.fits_one).congr he

private theorem backdrop {k : ℕ∞} (hk : k ≤ 100 := by decide) :
    Ev (l.Backdrop k W.I) := by
  have hc : Ev (COn k l {x | x 0 ∈ W.I}) := by
    apply Ev.forall_iff.mpr; intro x
    apply Ev.imp_iff.mpr; intro hx
    evt [(h.coeff hx).uc 100 le_rfl] with hc
    exact CAt.lower hc hk
  evt [hc, h.per, h.good] with a b c
  exact ⟨a, b, c⟩

private theorem lo {x : ℋ (X 4)} (hx : Ev (x 0 ∈ W.I)) (ξ : ℋ (X 3)) :
    ordinary.Dom (‖ξ‖ ^ 2) (1 * (l.prin x).quad ξ) := by
  obtain ⟨d, y, hy, hm, he⟩ := h.fold hx
  have hg := h.base.good y (h.mem _ _ hm (tendsto_pi_nhds.mp hy 0))
  obtain ⟨u, ho, hi, M, hM, hp⟩ :=
    exists_quad_bound_open (s := {L.prin y}) isCompact_singleton
      (by rintro _ rfl; exact hg.2)
  have hc : Cv (l.prin x) (L.prin y) :=
    Cv.congr_ev (h.near _ _ hy hm).2.2.fst.val
      (by evt [he] with he; exact congrArg Prod.fst he.self_of_nhds.symm)
  apply Dom.of_const (C := M)
  evt [hc.ev (ho.mem_nhds (hi rfl))] with hu
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), one_mul]
  exact (hp _ hu ξ).trans
    (mul_le_mul_of_nonneg_left (le_abs_self _) (zero_le_one.trans hM))

theorem control : Control W l :=
  ⟨Ev.all one_pos, W.op, h.backdrop, Ev.all le_rfl, by dominance,
   fun _ => h.coeff, fun _ => h.lo⟩

/-! ### Limiting symbols -/

variable [DecidableEq ι]

omit h in
private theorem cv_gen {x ζ : ℋ (X 4)} {y η : X 4}
    (hx : CvJet 1 l x L y) (hζ : Cv ζ η) (hn : (L.prin y).ell.mv η 0 ≠ 0) :
    Cv (gen l x ζ) (gen L y η) := by
  have he := hx.fst.smooth ((WP.cAt_ell _).lower (by decide))
  have hd i : Cv (ellDer l.prin i x) (ellDer L.prin i y) := he.cv [i] (by simp)
  have hζ' := tendsto_pi_nhds.mp hζ
  have elt {a : ℋ (Mat 4)} {A : Mat 4} (ha : Cv a A) (i j : Fin 4) :
      Cv (a i j) (A i j) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ha i) j
  have mv {a : ℋ (Mat 4)} {A : Mat 4} (ha : Cv a A) (i : Fin 4) :
      Cv (a.mv ζ i) (A.mv η i) :=
    tendsto_finsetSum _ fun j _ => (elt ha i j).mul (hζ' j)
  have bil {a : ℋ (Mat 4)} {A : Mat 4} (ha : Cv a A) :
      Cv (a.bil ζ ζ) (A.bil η η) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      ((elt ha i j).mul (hζ' i)).mul (hζ' j)
  have hv := mv he.val
  have hs : Cv (speedDer l.prin x ζ) (speedDer L.prin y η) :=
    (tendsto_finsetSum _ fun i _ =>
      ((hv i).mul (mv (hd i) 0)).sub
        (((elt he.val 0 i).mul (bil (hd i))).div_const _)).div (hv 0) hn
  exact ((cv_const.mul (hv 0)).inv₀ (mul_ne_zero two_ne_zero hn)).smul
    ((((tendsto_finsetSum _ fun i _ => mv (hd i) i).sub hs).smul cv_const).add
      (tendsto_finsetSum _ fun i _ => (hζ' i).smul (hx.snd.apply (some i)).val))

variable {t : ℋ ℝ} {s : ℝ} (ht : Ev (t ∈ W.I)) (hs : Cv t s) (e : Bool)
include ht hs

private theorem cv (d : Spot 3) :
    CvJet 1 ((flow l e).p t) d.view ((flow L e).p s) d.q ∧
    Cv ((flow l e).b t d.view) ((flow L e).b s d.q) := by
  have hz := CvJet.id (k := 1) d.conv
  have he : CvJet 1 (event t) d.view (event s) d.q :=
    ((CvJet.const hs).prodMk hz.fst).smooth X.contDiff_cons.contDiffAt
  have hx := (h.near _ _ he.val (by simpa [event, X.cons_zero] using! ht)).2.2
  have g := h.base.good (event s d.q) (by simpa [event] using h.mem _ _ ht hs)
  have hlo := g.2 _ d.ne
  have hp := ((hx.fst.comp he).prodMk hz.snd).smooth ((cAt_root hlo e).lower (by decide))
  refine ⟨hp, ?_⟩
  have hζ : Cv (cov (l.prin (event t d.view)) e d.view.2)
      (cov (L.prin (event s d.q)) e d.q.2) :=
    Cv.post (hp.val.neg.prodMk_nhds hz.snd.val) X.continuous_cons.continuousAt
  have hb := cv_gen hx hζ (g.speed_ne e d.ne)
  exact hb.post (f := (·.map Complex.ofReal)) (by fun_prop)

omit h ht hs in
private theorem show_rep {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} {m : ℝ} {a b c : ℋ (Symb 3 E)} {x : E} {d : Spot 3}
    (hr : bridge.Rep r m 1 a b)
    (hx : Cv (c d.view) x) (hc : Ev (Hom m c)) (he : Ev (a d.z = c d.z))
    (hk : 0 < r := by decide) :
    d.Shows m (b d.z) x := by
  refine Spot.Shows.of_sub ?_ (d.shows_rep hr hk)
  refine hx.congr_ev ?_
  evt [hc, he, d.off] with hc he ho
  rw [he]
  exact hc.view_eq _ ho d.pos d.shift

omit ht hs in
theorem reg : (flow L e).Reg 24 J := flow_reg h.op h.base e

omit hs in
private theorem cos :
    Ev (Cos (24+1) 1 ((flow l e).p t) ∧ Cos 24 0 ((flow l e).b t)) := by
  evt [W.op, h.backdrop (k := 25), ht] with ho hl ht
  have r := flow_reg (k := 24) ho hl e
  exact ⟨r.p.slice ht, r.b.slice ht⟩

omit h ht hs [Fintype ι] in
private theorem high (d : Spot 3) :
    Ev (p 1 l e t =ᶠ[𝓝 d.z] (flow l e).p t) := by
  evt [d.gt (2*1)] with hi
  exact p_high_near one_pos hi

theorem show_root (d : Spot 3) :
    d.Shows 1 ((smooth l).root e t d.z) ((flow L e).p s d.q) :=
  show_rep ((h.control.root e).eval t ht) (h.cv ht hs e d).1.val
    ((h.cos ht e).mono fun a => a.1.1)
    ((high e d).mono fun a => a.eq_of_nhds)

private theorem show_b (d : Spot 3) :
    d.Shows 0 ((smooth l).B e t d.z) ((flow L e).b s d.q) := by
  refine show_rep ((h.control.Bmat e).eval t ht) (h.cv ht hs e d).2
    ((h.cos ht e).mono fun a => a.2.1) ?_
  evt [ht, h.control.backdrop1, d.gt (2*1)] with ht hl hi
  have he : event t d.z 0 ∈ W.I := by simpa [event, X.cons_zero]
  exact congrArg (·.map Complex.ofReal)
    (B_high (hl.reg _ he).fst (hl.good _ he) one_pos hi)

theorem sign : Sign (flow L e) s ((smooth l).root e t) (A l e t) := by
  have hi := h.mem _ _ ht hs
  have hp := (h.reg e).p.slice hi
  have pd_lim (i : Letter 3) {m : ℝ} (w : 1 + bridge.sharp.cost i = m)
      (hc : Ev (Hom m (pd i ((flow l e).p t)))) (d : Spot 3) :
      d.Shows m (pd i ((smooth l).root e t) d.z) (pd i ((flow L e).p s) d.q) := by
    subst m
    exact show_rep (((h.control.root e).eval t ht).pd i)
      ((h.cv ht hs e d).1.cv [i] (by simp)) hc ((high e d).mono fun a => pd_congr i a)
  refine ⟨((h.control.root e).strong.eval t ht).lower (by decide),
    ((h.control.zero_order e).eval t ht).lower (by decide),
    hp.asym_iff.mpr (h.show_root ht hs e), fun i => ?_, fun i => ?_,
    ((h.reg e).b.slice hi).asym_iff.mpr fun d => ?_⟩
  · exact (hp.pd_x i).asym_iff.mpr (pd_lim _ (add_zero _) ((h.cos ht e).mono fun a => (a.1.pd_x i).1))
  · rw [← sub_self (1:ℝ)]
    exact (hp.pd_freq i).asym_iff.mpr (pd_lim _ rfl ((h.cos ht e).mono fun a => (a.1.pd_freq i).1))
  · refine (h.show_b ht hs e d).of_sub ?_
    simpa only [Pi.add_apply, Pi.sub_apply, ← sub_sub] using!
      d.shows_symbol ((h.control.tail e).eval t ht).sy (by norm_num : (-1:ℝ) < 0)

theorem show_A (d : Spot 3) :
    d.Shows 1 (A l e t d.z) (a L s d e • 1) :=
  ((h.show_root ht hs e d).clm (skewL (ι := ι))).of_sub
    (d.shows_symbol ((h.control.zero_order e).eval t ht).sy zero_lt_one)

/-- Principal for the displacement extractor, immediately from
the parametrix identity at principal level. -/
theorem show_Linv (d : Spot 3) :
    d.Shows (-1) ((smooth l).Linv e t d.z) ((a L s d e - a L s d (!e))⁻¹ • 1) := by
  have hi := ((h.control.Linv e).eval t ht).sy
  have hd := (((h.control.graph e).sub (h.control.graph (!e))).eval t ht).sy
  obtain ⟨x, hx⟩ := d.shows_exists (m := -1)
    (x := (smooth l).Linv e t d.z) (by simpa only [one_mul] using! hi.val d.z)
  have hc := d.shows_compM (τ := 1/2) hd hi
    ((h.show_A ht hs e d).sub (h.show_A ht hs (!e) d)) hx
  rw [← sub_smul, smul_mul_assoc, one_mul, add_neg_cancel] at hc
  have hr := d.shows_symbol ((h.control.param_rough e).eval t ht).sy
    (by norm_num : (-1:ℝ) < 0)
  have hu : d.Shows 0 (fun [Cur] => (1 : EndMat ι)) _ := hc.of_sub hr
  have he := tendsto_nhds_unique (Spot.Shows.at_zero.mp hu) cv_const
  convert hx using 1
  nontriviality EndMat ι
  exact (inv_smul_eq_iff₀ (left_ne_zero_of_smul (he ▸ one_ne_zero))).mpr he.symm

end Regime

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Ric.Q
