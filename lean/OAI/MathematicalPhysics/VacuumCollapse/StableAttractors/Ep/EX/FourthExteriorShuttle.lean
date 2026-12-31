module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EX.FourthExteriorBobbin

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Ultra.Energy
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Ultra.InstalledAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthXBandAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthClockAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntNorm
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRootPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLocality
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes

/-!
# Exterior continuation: nonlinear estimates and linear solve

We complete EXClose (up to gluing). We prove the two inputs for
the compactness/iteration closure in `Bobbin`:

* `Air` (`brew`): control the nonlinear terms in `Mix`. We have many
  derivatives available, so we can use a spatial Sobolev product estimate
  even for compositions. We transfer the Taylor symbol bounds (including
  saving quadratic size) by such a composition argument on a pair jet.
* `Wind` (`beat`): first reduce to band by Ultra (`skim`),
  then solve in band (`cancel`). This includes setting up the
  barriers for the ultra solver, and making residuals small global
  fields of the same support class (`Taper.trim`).

All fields are smooth; we may use `St` internally for that. Crucially,
the number of *spatial slice* derivatives controlled for a source to
the wave operator can be higher than the number of supremum estimates
with full derivatives.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EX

set_option autoImplicit false
open scoped Accelerate FastAdditive

noncomputable section
open scoped Dominance Epoch Price Tactic.Generic

open ER Cyl Set Fourth
open Slab (St SM)

/-! ## Mixed bounds

The main result of this section is `Mix.shift`, mixed estimates
preserving the quadratic Taylor saving.
-/

section
variable [Epoch]
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {k l m n : ℕ} {a b : ℝ}
  {f f' : ℋ (X 4 → E)} {g : ℋ (X 4 → F)}

theorem Rolled.smul [Cur] {σ : ScalF} {f : X 4 → F} (h : Rolled σ) (hp : Rolled f) :
    Rolled (fun x => σ x • f x) :=
  ⟨fun x hx => (h.1 x hx).smul (hp.1 x hx), h.2.smul hp.2⟩

theorem Rolled.add [Cur] {σ τ : X 4 → E} (h : Rolled σ) (h' : Rolled τ) :
    Rolled (σ + τ) :=
  ⟨fun _ hx => (h.1 _ hx).add (h'.1 _ hx), h.2.add h'.2⟩

theorem Rolled.pd [Cur] {σ : X 4 → E} (h : Rolled σ) (i : Fin 4) :
    Rolled (StableAttractors.pd i σ) :=
  ⟨fun _ hx => (h.1 _ hx).pd i le_top, h.2.pd i⟩

theorem Rolled.post [Cur] {σ : X 4 → E} (h : Rolled σ)
    {P : E → F} (hp : ∀ x, CAt ⊤ P (σ x)) : Rolled (P ∘ σ) :=
  ⟨fun x hx => (hp x).chain (h.1 x hx), h.2.map P⟩

theorem Mix.congr (h : Mix k m a f) (e : Ev (f = f')) : Mix k m a f' :=
  ⟨by evt [h.rolled, e] with hr e; exact e ▸ hr,
    h.low.congr e, fun t => (h.slice t).congr (e.mono (congrArg _))⟩

theorem Mix.grow (h : Mix k m a f) (le : a ≤ b) : Mix k m b f :=
  ⟨h.rolled, h.low.grow le, fun t => (h.slice t).mono le⟩

-- To map a mix to a mix, reduce the input to a bundled smooth spatial-torus field.

theorem Mix.lift (h : Mix k m a f) (P : ℋ ((X 4 → E) → X 4 → F))
    (p : ∀ u : ℋ (St E), Mix k m a u → Mix l n b (P u)) : Mix l n b (P f) := by
  obtain ⟨u, e⟩ := bundle h.rolled
  exact (p u (h.congr (e.mono Eq.symm))).congr (by evt [e]; rw [e])

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]

theorem Mix.hb {u : ℋ (St E)} (h : Mix k m a u) (t : ℋ ℝ) :
    Ultra.HB H m a (Slab.slice t u) := h.slice t

theorem Mix.lower (h : Mix k m a f) (le : l ≤ k) (le' : n ≤ m) :
    Mix l n a f := by
  refine h.lift id fun _ h => ?_
  exact ⟨h.rolled, h.low.lower le, fun t => (h.hb t).lower le'⟩

theorem slice_from {t : ℋ ℝ} {u : ℋ (Slab.Sp E)} (h : Ultra.HB H m a u)
    (e : Ev (u.val = f ∘ X.cons t)) : H.Bd a (sliceCost m t f) :=
  h.raw.congr (by evt [e]; unfold sliceCost Slab.H; rw [e])

theorem Mix.add (h : Mix k m a f) (h' : Mix k m a f') : Mix k m a (f + f') := by
  refine h.lift (· + f') fun u h => h'.lift (u.val + ·) fun _ h' => ?_
  refine ⟨(h.rolled.and h'.rolled).mono (fun p => p.1.add p.2),
    h.low.add h'.low, fun t => ?_⟩
  exact slice_from ((h.hb t).add (h'.hb t)) (Ev.all rfl)

theorem Mix.map (h : Mix k m a f) (A : E →L[ℝ] F) : Mix k m a (A ∘ f) := by
  refine h.lift (A ∘ ·) fun _ h => ?_
  exact ⟨h.rolled.mono (fun p => p.post (fun _ => A.contDiff.contDiffAt)),
    h.low.map A, fun t => (h.hb t).compL A⟩

theorem Mix.neg (h : Mix k m a f) : Mix k m a (-f) :=
  h.map (-ContinuousLinearMap.id ℝ E)

theorem Mix.sub (h : Mix k m a f) (h' : Mix k m a f') : Mix k m a (f - f') :=
  (h.add h'.neg).congr (Ev.all (sub_eq_add_neg ..).symm)

theorem Mix.prod (h : Mix k m a f) (h' : Mix k m a g) :
    Mix k m a (fun x => (f x, g x)) :=
  ((h.map (.inl ℝ E F)).add (h'.map (.inr ℝ E F))).congr (Ev.all (funext fun _ =>
    Prod.ext (add_zero _) (zero_add _)))

theorem Mix.bilin (h : Mix k m a f) (h' : Mix k m b g) (hm : 2 ≤ m)
    (L : E →L[ℝ] F →L[ℝ] G) : Mix k m (a+b) (fun x => L (f x) (g x)) := by
  refine h.lift (fun f x => L (f x) (g x)) fun u h =>
    h'.lift (fun g x => L (u x) (g x)) fun _ h' => ?_
  exact ⟨(h.rolled.and h'.rolled).mono (fun p =>
      ⟨fun x hx => (L.contDiff.contDiffAt.comp x (p.1.1 x hx)).clm_apply (p.2.1 x hx),
        p.1.2.map₂ p.2.2 (fun x y => L x y)⟩),
    h.low.bilin h'.low L .left,
    fun t => slice_from ((h.hb t).bil (h'.hb t) L hm) (Ev.all rfl)⟩

theorem Mix.of_low (p : Ev (Rolled f)) (h : (View.all H _).Low n a f)
    (hk : k ≤ n) (hm : m ≤ n) : Mix k m a f := by
  refine ⟨p, h.lower hk, fun t => ?_⟩
  obtain ⟨u, e⟩ := bundle p
  refine slice_from (Ultra.HB.of_slice (u := u) (t := t) ?_) ?_
  · intro w hw x
    simp only [SM.derivs_val]
    exact ((h.congr (e.mono Eq.symm)).jet w (hw.trans hm)).all_val _
  · evt [e]; rw [← e]; rfl

theorem Mix.const {c : ℋ E} (hc : H.Bd a c) : Mix k m a (fun _ => c) :=
  Mix.of_low (Ev.all ⟨fun _ _ => contDiffAt_const, .const ..⟩) (.const hc)
    (le_max_left k m) (le_max_right ..)

theorem Mix.zero : Mix k m a (0 : ℋ (X 4 → E)) := Mix.const .zero

theorem Mix.smul {r : ℋ (X 4 → ℝ)} (h : Mix k m a r) (h' : Mix k m b f)
    (hm : 2 ≤ m) : Mix k m (a+b) (fun x => r x • f x) :=
  h.bilin h' hm (.lsmul ℝ ℝ)

theorem Mix.sum {ι : Type} (s : Finset ι) {g : ℋ (ι → X 4 → E)}
    (h : ∀ i, Mix k m a (g i)) : Mix k m a (fun x => ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using! (Mix.zero (E := E))
  | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

theorem Mix.pi {ι : Type} [Fintype ι] {g : ℋ (X 4 → ι → E)}
    (h : ∀ i, Mix k m a (fun x => g x i)) : Mix k m a g := by
  classical
  have t (i : ι) : Mix k m a (fun x => (Pi.single i (g x i) : ι → E)) :=
    (h i).map (ContinuousLinearMap.single ℝ (fun _ => E) i)
  exact (Mix.sum Finset.univ t).congr (Ev.all (funext fun x => by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]))

theorem Mix.spatial (h : Mix k m a f)
    (hk : 1 ≤ k) (hn : n+1 ≤ m) (i : Fin 3) :
    Mix (k-1) n a (pd i.succ f) := by
  refine h.lift (pd i.succ) fun _ h => ?_
  exact ⟨h.rolled.mono (fun p => p.pd _),
    (h.low.lower (show k-1+1 ≤ k by omega)).pd _,
    fun t => slice_from ((h.hb t).slice_derivs (w := [i.succ]) (by simp) hn) (Ev.all rfl)⟩

omit [Epoch] in
theorem cost_succ (u : St E) (t : ℝ) (n : ℕ) :
    sliceCost (n+1) t u ≤ sliceCost 0 t u + ∑ i : Fin 3, sliceCost n t (pd i.succ u) := by
  let v := Slab.slice t u
  have hh := (v.memH (n+1)).norm_succ_le (fun _ _ => (v.smooth.of_le (by simp)).contDiffAt)
  rw [← hNorm_order_zero] at hh
  refine hh.trans (le_of_eq (congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ => ?_)))
  change Slab.H n (SM.deriv i (Slab.slice t u)) = _
  rw [SM.deriv_slice]
  rfl

theorem mix_succ (p : Ev (Rolled f)) (h : (View.all H _).Low k a f)
    (hd : ∀ i : Fin 3, Mix (k-1) m a (pd i.succ f)) :
    Mix k (m+1) a f := by
  refine ⟨p, h, fun t => Ultra.smaller'
    (((Mix.of_low p h le_rfl (Nat.zero_le k)).slice t).add
      (Scale.Bd.sum Finset.univ (fun i _ => (hd i).slice t))) (hNorm_nonneg ..) ?_⟩
  obtain ⟨u, e⟩ := bundle p
  evt [e]
  rw [← e]
  exact cost_succ u t _

variable {ι : Type} [Fintype ι] [Axes E ι]

/-- Cost of post-composition: a smooth symbol with an overall power cost; no per-derivative
loss. (For mixed composition, losses due to input sizes will be accounted separately.) -/
structure After (b : ℝ) (P : ℋ (E → F)) (x : ℋ E) : Prop where
  smooth : Ev (CAt ⊤ P x)
  sym : H.g.Sym ⊤ P x (fun _ => 1) (H.val ^ b)

variable {P : ℋ (E → F)}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem post_low (h : Mix k m a f)
    (ha : 0 ≤ a) (hk : k ≤ m)
    (s : ∀ x : ℋ (X 4), After b P (f x)) :
    (View.all H _).Low k (m*a+b) (P ∘ f) := by
  refine View.low_all.mpr fun x => ?_
  have t : H.g.Sym m P (f x) (fun _ => H.val ^ (-a)) (H.val ^ (m*a+b)) := by
    refine .of_iso_cost ((s x).sym.uc.lower le_top) fun w hw _ =>
      ((s x).sym.bound_one w le_top).trans ?_
    have hw' : w.length ≤ m := by exact_mod_cast hw
    dominance only [mul_le_mul_of_nonneg_right (show (w.length:ℝ) ≤ m by exact_mod_cast hw') ha]
  refine (t.lower (by exact_mod_cast hk)).comp ((View.low_all.mp h.low x).drift.fits ?_)
  intro i
  dominance only

/-- Composition on a pay-as-you-go basis. Sup estimates use the symbol calculus.
Higher spatial orders: induct, lowering the requested order `m` but keeping sup
estimates through `k`. To control the top order, estimate a first spatial derivative
of the composition. This is a sum of products; both factors have good estimates,
one by the IH (on the partial derivative of our symbol). -/
theorem Mix.post (h : Mix k m a f)
    (ha : 0 ≤ a) (hk : 2 ≤ k) (hm : k ≤ m)
    (s : ∀ x : ℋ (X 4), After b P (f x)) :
    Mix k m (m*a+b) (P ∘ f) := by
  induction m generalizing P with
  | zero => omega
  | succ m ih =>
    have low := post_low h ha hm s
    have p : Ev (∀ x, CAt ⊤ P (f x)) := Ev.forall_iff.mpr fun x => (s x).smooth
    have rol := (h.rolled.and p).mono fun e => e.1.post e.2
    rcases hm.eq_or_lt with eq|lt
    · exact of_low rol low le_rfl eq.ge
    have le : k ≤ m := by omega
    have hip (i : ι) : Mix k m (m*a+b) ((pd i P) ∘ f) := by
      refine ih (h.lower le_rfl (by omega)) le (fun x =>
        ⟨(s x).smooth.mono (fun t => t.pd i le_top), ?_⟩)
      exact ((s x).sym.pd i le_top).mono (by simp only [mul_one]; exact .refl)
    refine mix_succ rol low fun j => ?_
    have u := Mix.sum Finset.univ (fun i =>
      ((h.spatial (by omega) le_rfl j).map (Axes.coord i)).smul
        ((hip i).lower (by omega) le_rfl) (by omega))
    refine (u.grow (by price only)).congr ?_
    evt [p, h.rolled] with p hf
    funext x
    exact (pd_comp j.succ ((p x).diff le_top) ((hf.1 x trivial).diff le_top)).symm

variable {s : Side} {u : ℋ Sheet}

/-- Thus the pure metric and first derivatives of a paid field are covered. -/
theorem Paid.to_mix [Ladder] (h : Paid s .field a u) :
    Mix (nX s - 4) (nX s - 1) a (u : ℋ TenF) ∧
    ∀ i, Mix (nX s - 5) (nX s - 1) a (pd i u) := by
  have hn := nX_large s
  have high (t : ℋ ℝ) : Ultra.YB H (nX s) a (Ultra.data t u) := h.high t
  have rol := h.shaped.mono fun sh => show Rolled u from ⟨sheet_smooth _, sh.cycle⟩
  refine ⟨⟨rol, h.low, fun t => (high t).fst.lower (by omega)⟩, fun i =>
    ⟨rol.mono (fun p => p.pd _),
      (h.low.lower (by simp only [Rank.count]; omega)).pd i,
      fun t => ?_⟩⟩
  exact slice_from ((high t).slice_derivs (w := [i])
    (by rw [List.count_cons]; split <;> decide) (by rw [List.length_singleton]; omega)) (Ev.all rfl)

theorem Paid.of_low (p : Ev (Shaped s u))
    (h : (View.all H _).Low (nX s + 1) a u) : Paid s .field a u := by
  have rol := p.mono fun sh => show Rolled u from ⟨sheet_smooth _, sh.cycle⟩
  exact ⟨p, h.lower (by simp only [Rank.count]; omega), fun t =>
    Ultra.yb ((Mix.of_low rol h le_rfl (by omega)).slice t)
      ((Mix.of_low (rol.mono (fun h => h.pd 0)) (h.pd 0) le_rfl (by omega)).slice t)⟩

open ER.Inp

/-! ### Mixed cost of Taylor difference and remainder

We apply the postcomposition estimate on a pair of jets, viewing
the change of jet as the second variable rescaled. Thus all the
regularity entering the post-composition only needs to be at this
pair, and is supplied by the symbol Taylor estimates.
-/

abbrev PairJ := Inp ℝ × Inp ℝ

def echo [Cur] (b : ℝ) (p : PairJ) : Inp ℝ :=
  p.1 + (H.val ^ b) • p.2

/-- Taylor symbol costs on a pair of jets. At (base, change rescaled to unit size),
`echo b` plays back the changed jet. The derivative bounds for difference and remainder
on pairs have the expected savings `b` and `2*b`, up to a power cost for jet size. -/
theorem played {p : ℋ PairJ} {F₀ : Inp ℝ → F} {N : ℕ}
    (reg : VReg F₀) (cost : TaylorCost PairJ F₀ N)
    (h : H.Bd a p.1) (h' : H.Bd 0 p.2) (ht : Health p.1.g)
    (ha : 0 ≤ a) (hb : b < 0) :
    Health (echo b p).g ∧
    After (b+N*a) (fun z => F₀ (echo b z) - F₀ z.1) p ∧
    After (2*b+N*a) (fun z => remit F₀ z.1 (echo b z)) p := by
  have id : H.g.Drift ⊤ (fun z => z) p 1 1 := .id
  have start : JetSym H.g ⊤ Prod.fst p 1 (H.val ^ a) :=
    ⟨by dominance only [ha],
     (id.fst.mono (by dominance only [ha])).sym h.dom,
     (id.fst.clm JetEst.metricCLM).sym (ht.choose_spec.left.dom.of_ordinary), ht⟩
  have d : H.g.Sym ⊤ (fun z => (H.val ^ b) • z.2) p 1 (H.val ^ b) :=
    ((Gauge.Sym.const .refl).smul
      (id.snd.sym (h'.dom.trans (by dominance only)))).mono (by dominance only)
  have cv : Cv ((echo b p).g - p.1.g) 0 :=
    Scale.Bd.cv_of_neg (K := H) (b := b)
      (.of_dom <| (d.clm JetEst.metricCLM).val.congr (Ev.all
        (add_sub_cancel_left p.1.g _).symm)) hb
  have jump : JetSym H.g ⊤ (echo b) p 1 (H.val ^ a) :=
    ⟨start.size, start.sym.add (d.mono (by dominance only [ha, hb])),
     start.metric.add ((d.clm JetEst.metricCLM).mono (by dominance only [hb])),
     ht.advance cv⟩
  have diff : H.g.Sym ⊤ (fun z => echo b z - z.1) p 1 (H.val ^ b) := by
    simpa only [echo, add_sub_cancel_left] using d
  have pd : Ev (CAt ⊤ (fun z => F₀ (echo b z) - F₀ z.1) p ∧
      CAt ⊤ (fun z => remit F₀ z.1 (echo b z)) p) := by
    evt [start.good, jump.good] with hg hg'
    have ef : CAt ⊤ Prod.fst p := contDiffAt_fst
    have ec : CAt ⊤ (echo b) p := contDiffAt_fst.add (contDiffAt_snd.const_smul _)
    have df := ((reg.cAt hg').chain ec).sub ((reg.cAt hg).chain ef)
    have dd : CAt ⊤ (fderiv ℝ F₀) p.1 := (reg.cAt hg).fderiv_right (by simp)
    exact ⟨df, df.sub ((dd.chain ef).clm_apply (ec.sub ef))⟩
  exact ⟨jump.cv,
    ⟨pd.mono And.left, (cost.diff start jump cv diff).mono (by dominance only)⟩,
    ⟨pd.mono And.right, (cost.quad start jump cv diff).mono (by dominance only)⟩⟩

/-- Compose on a pair as in `played`. -/
theorem Mix.shift
    {j i : ℋ (X 4 → Inp ℝ)} {F₀ : Inp ℝ → F} {N : ℕ}
    (hj : Mix k m a j) (hi : Mix k m b (i - j))
    (ht : ∀ x : ℋ (X 4), Health (j x).g)
    (ha : 0 ≤ a) (hb : b < 0) (hk : 2 ≤ k) (hm : k ≤ m)
    (reg : VReg F₀) (cost : TaylorCost PairJ F₀ N) :
    (∀ x : ℋ (X 4), Health (i x).g) ∧
    Mix k m (m*a+(b+N*a)) (F₀ ∘ i - F₀ ∘ j) ∧
    Mix k m (m*a+(2*b+N*a)) (fun x => remit F₀ (j x) (i x)) := by
  let v : ℋ (X 4 → Inp ℝ) := (H.val ^ b)⁻¹ • (i - j)
  let z : ℋ (X 4 → PairJ) := fun x => (j x, v x)
  have mv : Mix k m 0 v :=
    (((Mix.const (show H.Bd (-b) ((H.val ^ b)⁻¹) by dominance only)).smul hi
      (hk.trans hm))).grow (by price only)
  have mz : Mix k m a z := hj.prod (mv.grow ha)
  have bits (x : ℋ (X 4)) := played (p := z x) reg cost
    (hj.low.bd.all_val x) (mv.low.bd.all_val x) (ht x) ha hb
  have e [Cur] (x : X 4) : echo b (z x) = i x :=
    (congrArg (j x + ·) (smul_inv_smul₀ (Real.rpow_pos_of_pos H.pos b).ne' _)).trans
      (add_sub_cancel _ _)
  refine ⟨fun x => by simpa only [e] using! (bits x).1,
    (mz.post ha hk hm (fun x => (bits x).2.1)).congr ?_,
    (mz.post ha hk hm (fun x => (bits x).2.2)).congr ?_⟩ <;>
    exact Ev.all (funext fun x => by simp only [Function.comp_apply, e]; rfl)

end

/-! ## Nonlinear estimate: nominal fields and their perturbation costs

We verify `Air` by checking that all the power costs coming out of the
mixed estimates fit in sufficiently small fractions of `quota s`.
-/

open ER.Inp
open EX.Kit
open Filter
open scoped Topology

section
variable [Epoch] {s : Side}

theorem nominal_well [Kit] (s : Side) :
    ∀ x : ℋ (X 4), Health (spool s x).g := (actual_stock s).well

theorem nominal_temp [Kit] (s : Side) : Ev (∀ x, Temporal (unpack (spool s x).g)) :=
  Ev.forall_iff.mpr fun x => (nominal_well s x).temporal

theorem nominal_op [Kit] (s : Side)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : Inp ℝ → F} (hf : VReg f) :
    Ev (Rolled (f ∘ spool s)) := by
  evt [nominal_roll s, nominal_temp s] with p t
  exact p.post fun x => hf.cAt (good_of_temporal (t x))

theorem spool_mix [Kit] (s : Side) :
    Mix (nX s - 4) (nX s - 1) (10 + 5*nX s) (spool s) :=
  .of_low (nominal_roll s)
    (((actual_stock s).input.trade (nX s)).low.grow (by price only)) (by omega) (by omega)

theorem Rolled.spool [Cur] {f : TenF} (h : Rolled f) : Rolled (spoolJet f) :=
  ⟨fun _ hx => Frozen.input_cAt (h.1 _ hx)
    (by rw [Frozen.data_zero]; exact contDiffAt_const),
    per_input (by rw [Frozen.data_zero]; exact .zero _) h.2⟩

theorem spool_low {f : ℋ TenF} {k : ℕ} {b : ℝ}
    (h : (View.all H _).Low (k+2) b f) :
    (View.all H _).Low k b (spoolJet f) :=
  h.input (by rw [Frozen.data_zero]; exact .zero)

theorem starts_spool [Cur] {C : ℝ} (m : MarkerPointX C) {v : TenF}
    (h : StartsX s 3 v) : StartsX s 3 (spoolJet v) := by
  intro x hx
  exact (Frozen.input_congr_at (quiet_start m h hx) rfl).trans (congrFun Frozen.input_zero x)

variable [Ladder]

theorem charge {N : ℕ} (h : (N:ℝ) ≤ fee) (s : Side) (b : ℝ) :
    ((nX s - 1:ℕ):ℝ)*(10+5*nX s) + (b+N*(10+5*nX s)) ≤ b + 0.1 * quota s := by
  rw [add_left_comm _ b]
  apply add_le_add le_rfl
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.sub_le _ _)) (by positivity))
    (mul_le_mul_of_nonneg_right h (by positivity)))
  cases s <;> simp only [nX, fee, quota] <;> price only

/-- Taylor estimate from the nominal jet. Spatial order `n - 1`. We'll use this
at two resolutions: spacetime through order `n - 5`, or even `n - 4` if we keep
only the undifferentiated correction. -/
theorem bill [Kit] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {b : ℝ} {k : ℕ} {i : ℋ (X 4 → Inp ℝ)} {P : Inp ℝ → F}
    (hi : Mix k (nX s - 1) b (i - spool s))
    (hk : 2 ≤ k) (hl : k ≤ nX s - 4) (hb : b < 0)
    (cost : Cheap PairJ P) :
    Ev (∀ x, Temporal (unpack (i x).g)) ∧
    Mix k (nX s - 1) (b + 0.1 * quota s) (P ∘ i - P ∘ spool s) ∧
    Mix k (nX s - 1) (2*b + 0.1 * quota s) (fun x => remit P (spool s x) (i x)) := by
  obtain ⟨N, hn, h⟩ := cost.cost
  have le : (N : ℝ) ≤ fee := by price only [h]
  obtain ⟨ht, d, r⟩ := ((spool_mix s).lower hl le_rfl).shift hi (nominal_well s)
    (by positivity) hb hk (by omega) cost.reg hn
  exact ⟨Ev.forall_iff.mpr (fun x => (ht x).temporal),
    d.grow (charge le _ _), r.grow (charge le _ _)⟩

def skin (v : Ten ℝ) : Inp ℝ := Inp.mk v 0 0 0

theorem skins {b : ℝ} {v : ℋ Sheet} (h : Paid s .field b v) :
    Mix (nX s - 4) (nX s - 1) b (fun x => skin (v x)) ∧
    Mix (nX s - 5) (nX s - 1) b (fun x => skive (spoolJet v x)) := by
  obtain ⟨m, p⟩ := h.to_mix
  constructor
  · apply Mix.pi
    intro i
    cases i with
    | g j => exact m.map (.proj j)
    | _ => exact Mix.zero
  · apply Mix.pi
    intro i
    cases i with
    | g j => exact (m.lower (by omega) le_rfl).map (.proj j)
    | p k j => exact (p k).map (.proj j)
    | q => exact Mix.zero
    | data d =>
      refine Mix.zero.congr (Ev.all ?_)
      intro
      funext x
      change 0 = (0 : Frozen).data x d
      rw [Frozen.data_zero]
      rfl

def principal : CF →L[ℝ] CF :=
  .prod (.fst ..) 0

theorem breeze [Kit] (wavePrice : Cheap PairJ eCoeff)
    {i : ℋ (X 4 → Inp ℝ)} (hi : Mix (nX s - 4) (nX s - 1) (-quota s) (i - spool s))
    {v : ℋ Sheet} (h : Paid s .field (-quota s) v) :
    Breeze s (wind s i v) := by
  have q := quota_large s
  let r : ℋ (X 4 → Inp ℝ) := fun x => i x + skin (v x)
  have m : Mix (nX s - 4) (nX s - 1) (-quota s) (r - spool s) :=
    (hi.add (skins h).1).congr (Ev.all (funext fun x => (add_sub_right_comm ..).symm))
  obtain ⟨t, d, _⟩ := bill m (by have := nX_large s; omega) le_rfl
    (by price only [q]) wavePrice
  refine ⟨((d.map principal).grow (by price only [q])).congr ?_,
    t.mono (fun t x => wp_good (t x)), Ev.all (fun _ => rfl)⟩
  exact Ev.all (funext fun x => Prod.ext rfl (sub_self _).symm)

/-- Verify `Intake`. Here we use Taylor savings in Bobbin's cancellation
formula `request_formula`. To control the term `χ • F(i)`, we use the tiny
cut-off residual of the nominal jet. -/
theorem target_in [Kit]
    (wavePrice : Cheap PairJ eCoeff) (accPrice : Cheap PairJ localF)
    {χ : ℋ (X 4 → ℝ)}
    (mx : Mix (nX s - 5) (nX s - 1) (0.1*quota s) χ)
    (st : Ev (StartsX s 3 χ))
    (tiny : Mix (nX s - 5) (nX s - 1) (-2*quota s) (fun x => χ x • localF (spool s x)))
    {i : ℋ (X 4 → Inp ℝ)}
    (hi : Mix (nX s - 4) (nX s - 1) (-10*quota s) (i - spool s))
    {v : ℋ Sheet} (h : Paid s .field (-quota s) v) :
    Intake s (wind s i v) (target s χ i v) := by
  have n := nX_large s
  have q := quota_large s
  refine ⟨breeze wavePrice (hi.grow (by price only [q])) h, ?_, ?_⟩
  · let r : ℋ (X 4 → Inp ℝ) := fun x => i x + skive (spoolJet v x)
    have le : nX s - 5 ≤ nX s - 4 := by omega
    have i' := hi.lower le le_rfl
    have d : Mix (nX s - 5) (nX s - 1) (-quota s) (r - spool s) :=
      ((i'.grow (by price only [q])).add (skins h).2).congr
        (Ev.all (funext fun x => (add_sub_right_comm ..).symm))
    obtain ⟨t, _, right⟩ := bill d (by omega) le (by price only [q]) accPrice
    obtain ⟨_, diff, left⟩ := bill i' (by omega) le (by price only [q]) accPrice
    refine (((left.grow (by price only [q])).sub (right.grow (by price only [q]))).sub
      ((tiny.grow (by price only [q])).add
        ((mx.smul diff (by omega)).grow (by price only [q])))).congr ?_
    evt [nominal_temp s, t] with temp t
    funext x
    simp only [Pi.add_apply, Pi.sub_apply, Function.comp_apply]
    rw [← smul_add, add_sub_cancel]
    exact (request_formula (spool s x) (i x) (spoolJet v x)
      (congrFun Frozen.data_zero x) (temp x) (t x) _).symm
  · obtain ⟨C, _, p⟩ := markers.point
    evt [p, st, h.shaped] with p st hv
    intro x hx
    rw [target, starts_spool p hv.starts x hx, st x hx, request, map_zero, add_zero,
      sub_zero, one_smul, sub_self, sub_zero]

/-! ### Globalization from the solution zone

Solves leave residuals which are small only up to the end of a
working zone. We multiply them by a taper at `widthX^4` so they are
unchanged on the slightly shorter true solution zone.
-/

abbrev reachZone [Cur] (s : Side) := zoneX s 2 (widthX^4)

structure Taper (s : Side) (χ : ℋ ScalF) : Prop where
  rolled : Ev (Rolled χ)
  low : (View.all H _).Low (nX s) (20*nX s) χ
  on : Ev (∀ x ∈ solveZoneX s, χ x = 1)
  off : Ev (∀ x, widthX^4 ≤ postX s x → χ x = 0)

theorem taper [Kit] (s : Side) : ∃ χ : ℋ ScalF, Taper s χ := by
  have rp : Ev (0 < widthX^4) := Ev.all (pow_pos width_pos _)
  have bd : H.Bd (υX*4) ((widthX^4)⁻¹) := by dominance only [width_mag]
  obtain ⟨χ, hb, h⟩ := post_gate s rp bd (by price only)
    (e := 20) (by price only) (show (0.5:ℝ) < 1 by norm_num)
  have le : Ev (widthX ≤ 0.5) := width_cv.eventually (ge_mem_nhds (by norm_num))
  simp only [one_mul] at h
  refine ⟨χ, h.mono (fun h => ⟨h.2.1, h.1.int_mul B⟩),
    (hb.trade _).low.grow (by price only), ?_, h.mono (fun h => h.2.2.2)⟩
  evt [h, le, rp]
  exact fun x hx => h.2.2.1 x (hx.2.2.trans (by price))

variable {χ : ℋ ScalF}

omit [Ladder] in
/-- Globally small residual after trimming. -/
theorem Taper.trim [Kit] {f : ℋ TenF} {b : ℝ}
    (h : Taper s χ)
    (p : Ev (Rolled f ∧ StartsX s 3 f))
    (low : (View.of H (reachZone s)).Low (nX s) b f) :
    Mix (nX s - 5) (nX s - 1) (20*nX s + b) (fun x => χ x • f x) := by
  have hp : Ev (Rolled (fun x => χ x • f x) ∧ StartsX s 3 (fun x => χ x • f x)) := by
    evt [p, h.rolled] with p t
    exact ⟨t.smul p.1, fun x hx => by simp only [p.2 x hx, smul_zero]⟩
  have tiny := (width_cv.pow 4).eventually (ge_mem_nhds (show _ < (0.01:ℝ) by norm_num))
  refine .of_low (hp.mono And.left) (globalize (T := T) (by norm_num) tiny ?_
    (low.smul_left (h.low.restrict View.of_sub_all))) (by omega) (by omega)
  evt [hp, h.off] with hp ho
  exact ⟨hp.1.2, fun x hx => hp.2 x (hx.trans (by norm_num)),
    fun x hx => by rw [ho x hx, zero_smul]⟩

theorem nominal_error [Kit] (s : Side) :
    Ev (Rolled (localF ∘ spool s)) ∧
      (View.of H (reachZone s)).Low (nX s) (- (lowX:ℝ)) (localF ∘ spool s) := by
  have le : Ev (widthX^4 ≤ widthX) := by
    dominance only [Ev.all width_pos, width_mag, υ_pos]
  have l : nX s ≤ lowX := by cases s <;> simp only [nX, lowX] <;> price only
  exact ⟨nominal_op s vreg_localF,
    (((residue s).restrict (safe (by norm_num) le)).lower l).congr
      (Ev.all (funext fun x => (localF_eq ..).symm))⟩

omit [Ladder] in
theorem inlet_gate [Kit] (s : Side) :
    ∃ ρ : ℋ ScalF, Ev (Rolled ρ ∧ StartsX s 3 ρ ∧ ∀ x, 4 ≤ startX s x → ρ x = 1) ∧
      (View.all H _).Low (nX s) 0 ρ := by
  obtain ⟨b, h⟩ := start_gate s (show (3:ℝ) < 4 by norm_num)
  refine ⟨_, ?_, ((b.trade (nX s)).low).grow (by price only)⟩
  evt [h]
  exact ⟨⟨h.2.1, h.1.int_mul B⟩, h.2.2⟩

theorem brew [Kit]
    (wavePrice : Cheap PairJ eCoeff) (accPrice : Cheap PairJ localF) : Air := by
  intro s
  obtain ⟨χ, t⟩ := taper s
  obtain ⟨ρ, r, lr⟩ := inlet_gate s
  refine ⟨fun x => χ x * ρ x, ?_, ?_⟩
  · evt [r, t.on] with r h
    exact fun x hx le => by rw [h x hx, r.2.2 x le, mul_one]
  intro i p low v hv
  refine target_in wavePrice accPrice ?_ ?_ ?_ (.of_low p low (by omega) (by omega))
    (Paid.of_ration (radius_bd s) hv)
  · have l := lr.smul_left t.low
    exact (.of_low ((t.rolled.and r).mono fun p => p.1.smul p.2.1)
      (l.grow (by cases s <;> simp only [quota, nX] <;> price only)) (by omega) (by omega))
  · evt [r]
    exact fun x hx => by simp only [r.2.1 x hx, mul_zero]
  · obtain ⟨p, l⟩ := nominal_error s
    refine ((t.trim ?_ (l.smul_left (lr.restrict View.of_sub_all))).grow
      (by cases s <;> simp only [nX, lowX, quota] <;> price only)).congr
      (Ev.all (funext fun _ => smul_smul ..))
    evt [p, r]
    exact ⟨r.1.smul p, fun x hx => by simp only [r.2.1 x hx, zero_smul]⟩

end

/-! ## Linear solve: use ultra reduction followed by band cancellation -/

/-! ### Scales, inlet and outlet

`zoom` converts Ultra costs to our scale. We collect lemmas for translating
the Ultra setup (`Mounted`). In particular,
* the inlet has a barrier because our start marker increases along the cone,
  even for the actual approximate metric, in the collar;
* the outlet allows us to use ray estimates through the vacuum zone (`fits`),
  and ensures we get the equation in our solution zone.

After these preparations we assemble everything for Ultra reduction.
-/

open Fourth.Ultra

open scoped Real

theorem fold_rise {r : Ultra.Setup IdS} (x : X 4) :
    rise r.base r.inlet (foldX x) = rise r.base r.inlet x := by
  obtain ⟨k, e⟩ := foldX_repr x
  have a : r.base (foldX x) = r.base x := e ▸ r.base.per x k
  have b (i : Fin 4) : pd i r.inlet (foldX x) = pd i r.inlet x :=
    e ▸ (SM.deriv i r.inlet).per x k
  simp only [rise, a, b]

section
variable [Epoch] {s : Side}

abbrev zoom := Epoch.big 19320000

theorem rescale_low {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℋ (X 4 → F)} {b : ℝ} {n : ℕ} :
    (View.all xScale _).Low n b f ↔ (View.all H _).Low n (zoom*b) f :=
  ⟨fun h => .intro h.uc fun w hw => View.bd_all.mpr fun x =>
    powers_xScale.bd.mp ((h.jet w hw).all_val x),
   fun h => .intro h.uc fun w hw => View.bd_all.mpr fun x =>
    powers_xScale.bd.mpr ((h.jet w hw).all_val x)⟩

theorem rescale_band {c : ℝ} {f : ℋ TenF} (h : (View.all xScale _).Band 0 c c f) :
    (View.all H _).Band 0 (zoom*c) (zoom*c) f := by
  refine .intro h.uc fun w => View.bd_all.mpr fun x =>
    (powers_xScale.bd.mp ((h.jet w).all_val x)).mono ?_
  rw [mul_add, mul_left_comm _ (_:ℝ) (max _ _),
    mul_max_of_nonneg _ _ powers_xScale.pos.le, mul_zero]

abbrev costX (s : Side) := reduceCost IdS (nX s) xLane
abbrev toler (s : Side) := tolerance IdS (nX s) xLane 1

theorem nominal_run [Kit] (s : Side) :
    Ev (Rolled (standardX s)) :=
  nominal_op s vreg_eCoeff

/-- Setup characterization at one index. -/
structure Mounted [Cur] (s : Side) (r : Ultra.Setup IdS) : Prop where
  base : r.base.val = standardX s
  inlet : r.inlet.val = fun x => startX s x - 3
  outlet : r.outlet.val = fun x => postX s x - 2*widthX^5
  per : T ∈ Icc 1 xScale.val ∧ Ultra.Periodic T r.base ∧
    Ultra.Periodic T r.inlet ∧ Ultra.Periodic T r.outlet

theorem quiet_mark {g : ℋ ScalF} (le : 20 ≤ zoom * Ultra.slope)
    (p : Ev (COn ⊤ g univ ∧ PerX Δ g))
    (h : (View.all H _).Band 0 20 0 g) (c : ℋ ℝ) (hc : H.Bd 0 c) :
    ∃ v : ℋ (St ℝ), Quiet xScale Ultra.slope v ∧
      Ev (Ultra.Periodic T v ∧ v.val = fun x => g x - c) := by
  have roll : Ev (Rolled (fun x => g x - c)) := p.mono fun h =>
    ⟨fun _ hx => (h.1 _ hx).sub contDiffAt_const, (h.2.map (· - c)).int_mul B⟩
  obtain ⟨v, e⟩ := bundle roll
  refine ⟨v, ?_, by evt [roll, e]; rw [Ultra.Periodic, e]; exact ⟨roll.2.time, rfl⟩⟩
  intro w y
  apply powers_xScale.bd.mpr
  have band := (h.sub (.const hc)).congr (e.mono Eq.symm)
  refine ((band.jet w).all_val y).mono ?_
  rw [Nat.sub_zero, max_eq_left (by norm_num), zero_add, ← mul_assoc, mul_comm _ 20]
  exact mul_le_mul le (by simp) (Nat.cast_nonneg _) (le_trans (by norm_num) le)

theorem shaped_iff [Cur] (v : Sheet) {r : Ultra.Setup IdS} (moun : Mounted s r) :
    Shaped s v ↔ Ultra.Periodic T v ∧ Starts r v := by
  simp only [Starts, moun.inlet, sub_neg]
  exact ⟨fun h => ⟨h.cycle.time, h.starts⟩, fun h => ⟨⟨v.per, h.1⟩, h.2⟩⟩

theorem paid_source {b : ℝ} {v : ℋ Sheet} :
    Paid s .source (zoom*b) v ↔ Ev (Shaped s v) ∧ SourceBd xScale (nX s) b v :=
  ⟨fun h => ⟨h.shaped, fun t => powers_xScale.bd.mpr (h.high t), rescale_low.mpr h.low⟩,
    fun ⟨p, y, l⟩ => ⟨p, rescale_low.mp l, fun t => powers_xScale.bd.mp (y t)⟩⟩

theorem time_ok : Ev (∃ n : ℕ, T = n*Δ ∧ 1 ≤ T ∧ T ≤ H.val) := by
  have h : Ev (‖T‖ ≤ H.val) := T_mag.1 _ a_pos
  evt [duration, h] with d h
  have p : 0 ≤ B := (zero_le_one.trans (le_max_left ..))
  exact ⟨B.toNat, by unfold T mark; rw [← Int.cast_natCast, Int.toNat_of_nonneg p],
    by price only [d], (le_abs_self _).trans h⟩

variable [Ladder]

theorem tight : Ev (margin xScale.val ≤ widthX^5) := by
  evt []
  rw [margin, powers_xScale.pow, widthX, ← Real.rpow_mul_natCast H.pos.le]
  exact Real.rpow_le_rpow_of_exponent_le H.one_lt.le (by price only)

theorem barrier [Kit]
    {r : ℋ (Ultra.Setup IdS)} (moun : Ev (Mounted s r)) :
    Ev (Barrier xScale.val r.base r.inlet) := by
  obtain ⟨C, pos, h⟩ := markers.point
  have pos' : 0 < C := zero_lt_one.trans_le pos
  have t : Ev (∀ x, Temporal (unpack (gX s x))) := nominal_temp s
  have small := (width_cv.pow 5).eventually
    (ge_mem_nhds (show _ < C⁻¹ by simpa using inv_pos.mpr pos'))
  evt [small, tight, h, snug weather s, t, moun] with small tight mk snug t moun
  rw [actual_eq] at snug
  intro y hy
  rw [← fold_rise]
  simp only [moun.inlet] at hy
  rw [← (mk.start s).fold y] at hy
  have a := (abs_le.mp (hy.trans (tight.trans (small.trans (inv_le_one_of_one_le₀ pos)))))
  have lo : 0.5 ≤ startX s (foldX y) := by price only [a]
  have hi : startX s (foldX y) ≤ 60 := by price only [a]
  have hx := mk.fits s _ (foldX_norm y) (le_trans (by norm_num) lo)
    ((mk.apart s _ hi).trans (by norm_num))
  have e : (r.base (foldX y)).p = Wave.wpOf (unpack (gX s (foldX y))) := by rw [moun.base]; rfl
  obtain ⟨v, f, w, he⟩ := rise_eq (t _) e r.inlet
  rw [he, moun.inlet, fderiv_sub_const]
  have tube : foldX y ∈ tube 1 := hx.trans (by norm_num)
  exact (tight.trans small).trans
    ((mk.speed s _ _ v tube (snug _ tube lo) (t _) f w).start ⟨le_trans (by norm_num) lo, hi⟩)

theorem fits [Kit] {r : ℋ (Ultra.Setup IdS)} (moun : Ev (Mounted s r)) :
    Ev (Fits xScale.val r) ∧
    Ev (∀ t x, ‖x‖ ≤ π → X.cons t x ∈ Zone xScale.val r → X.cons t x ∈ vacZoneX s) := by
  obtain ⟨C, _, h⟩ := markers.point
  have w5 : Ev (3*widthX^5 ≤ widthX) := by dominance only [width_mag, Ev.all width_pos, υ_pos]
  rw [← Ev.and_iff]
  have small := width_cv.eventually (ge_mem_nhds (show _ < (0.01:ℝ) by norm_num))
  evt [small, w5, h, tight, moun] with small w5 mk tight z
  have tt (t x) (hx : ‖x‖ ≤ π) (hz : X.cons t x ∈ Zone xScale.val r) :
      X.cons t x ∈ vacZoneX s := by
    obtain ⟨post, start⟩ := hz
    simp only [z.inlet, z.outlet] at start post
    have lo : 1.5 ≤ startX s (X.cons t x) := by price only [start, tight, w5, small]
    have hi : postX s (X.cons t x) ≤ widthX := by price only [post, tight, w5]
    have u := mk.fits s _ (by rwa [X.tail_cons]) (le_trans (by norm_num) lo) (hi.trans small)
    exact ⟨u.trans (by norm_num), lo, hi⟩
  refine ⟨fun t x hz hx => ?_, tt⟩
  have d : rad (X.cons t x) ≤ 1 := (tt t x hx hz).1
  rw [rad, X.tail_cons] at d
  exact (norm_le_len x).trans (d.trans (by price only [Real.two_le_pi, tight, w5, small]))

end

/-! ### Reduction to band -/

theorem both_sides {P : [Epoch] → Side → Prop}
    (h : ∀ s, Usually (P s)) : Usually (∀ s, P s) :=
  ((h .inner).and (h .outer)).mono fun p s => by cases s; exact p.1; exact p.2

-- Ultra costs and tolerances are early.

theorem priced (f : ℕ → Lane → ℝ) : Usually (∀ s, zoom * f (nX s) xLane < bandInX) := by
  refine both_sides fun s => ?_
  have n : Early 20000000 (nX s) := by cases s <;> exact Early.num (by decide)
  have l : Early 20000000 xLane := early_xLane.mono (by decide)
  have b : Early 20000000 zoom := Early.big (by decide)
  exact ((b.map (· * ·)).ap ((n.map f).ap l)).lt_big

theorem n_deep : Usually (∀ s, threshold + 4 < nX s) :=
  both_sides fun s => by cases s <;> exact (Early.const _ _).lt_num

-- The main inputs for linear solve and their budgets.

epoch_bundle Rig where
  deep := n_deep
  cheapCost := priced (reduceCost IdS)
  cheapTol := priced (fun n l => tolerance IdS n l 1)
  slopeCost := (Early.const 19320000 (20 / Ultra.slope)).lt_big
  speed := hyper_X
  quiet := quiet_X
  rays := rays_X
  lane := xLane_rate
  stdBase := std_eq
  band := solveBandX

section
variable [Epoch] [Ladder] [Kit] [Rig] {s : Side} {G : ℋ (X 4 → CF)}

/-- Set up Ultra reduction for our problem. -/
theorem rig (s : Side) :
    ∃ r : ℋ (Ultra.Setup IdS),
      Ev (Mounted s r) ∧ Reduce ℝ xScale r (nX s) (costX s) 1 (toler s) := by
  have slope_le := (div_le_iff₀ slope_pos).mp Rig.slopeCost.le
  obtain ⟨C, _, pt⟩ := markers.point
  obtain ⟨i, qi, hi⟩ := quiet_mark slope_le (pt.mono fun p => ⟨p.start_reg s, p.start s⟩)
    ((markers.start s).widen (by norm_num)) 3 (H.const_bd _)
  obtain ⟨o, qo, ho⟩ := quiet_mark slope_le (pt.mono fun p => ⟨p.post_reg s, p.post s⟩)
    (((markers.post s).lower (Nat.zero_le _)).widen (by price only)) (2 * widthX^5)
    (by dominance only [width_mag, υ_pos])
  let r : ℋ (Ultra.Setup IdS) := ⟨std s.region .red, o, i⟩
  have moun : Ev (Mounted s r) := by
    evt [Rig.stdBase, hi, ho, nominal_run s, time_ok] with eq hi ho p t
    obtain ⟨_, _, t₁, t₂⟩ := t
    have e : r.base.val = standardX s := (eq s.region .red).trans (by rw [actual_eq]; rfl)
    have le : H.val ≤ xScale.val := by
      rw [powers_xScale.eq]
      exact Real.self_le_rpow_of_one_le H.one_lt.le (by price only)
    exact ⟨e, hi.2, ho.2, ⟨t₁, t₂.trans le⟩,
      by rw [Ultra.Periodic, e]; exact p.2.time, hi.1, ho.1⟩
  obtain ⟨mf, zone⟩ := fits moun
  have mild : Mild xScale Ultra.slope r := ⟨Rig.speed s .red, Rig.quiet s .red, qo, qi, mf⟩
  exact ⟨r, moun, reduce_band mild (barrier moun)
    (Rig.rays s .red r (Ev.all rfl) zone mild) (Rig.deep s).le (Rig.lane s) zero_lt_one⟩

theorem admissible_for
    {r : ℋ (Ultra.Setup IdS)} (moun : Ev (Mounted s r))
    (hg : Breeze s G) :
    ∃ a : ℋ (Medium IdS), Ev (a.val = G) ∧ Ev (Ultra.Periodic T a) ∧
      Admissible xScale (nX s) (nX s - 4) (toler s) r.base univ a := by
  have roll : Ev (Rolled G) := by
    evt [hg.mix.rolled, nominal_run s] with u v
    simpa only [sub_add_cancel] using u.add v
  obtain ⟨a, e⟩ := bundle roll
  have m' : Mix (nX s - 4) (nX s - 1) (zoom * -toler s) (a - r.base : Medium IdS).val := by
    have le : -quota s / 2 ≤ zoom * -toler s := by
      rw [mul_neg]
      apply le_trans _ (neg_le_neg (Rig.cheapTol s).le)
      cases s <;> simp only [quota, bandInX] <;> price only
    refine (hg.mix.grow le).congr ?_
    evt [e, moun]
    rw [←e, ←moun.base]
    rfl
  refine ⟨a, e, ?_, ?_, Or.inl (Nat.sub_le ..), ?_, fun w y hw _ =>
    ((rescale_low.mpr m'.low).jet w hw).all_val y,
      fun t _ => powers_xScale.bd.mpr (m'.slice t)⟩
  · evt [e, roll]
    rw [Ultra.Periodic, e]; exact roll.2.time
  · evt [e, hg.wave] with e w
    unfold IsWave; rw [e]; exact w
  · evt [e, moun, hg.lower] with e moun lh
    rw [e, moun.base]
    exact lh

/-- Reduce to a band source plus small residual. -/
theorem skim (hg : Breeze s G)
    {f : ℋ Sheet} (p : Paid s .source 0 f) :
    ∃ u g v : ℋ Sheet, Paid s .field bandInX u ∧ Ev (Shaped s g) ∧
      (View.all H _).Band 0 bandInX bandInX g ∧ Paid s .source (-1) v ∧
      Ev (∀ x ∈ solveZoneX s, run G u x = f x + g x + v x) := by
  obtain ⟨r, moun, re⟩ := rig s
  have c : zoom * costX s ≤ bandInX := (Rig.cheapCost s).le
  obtain ⟨a, e, per, ad⟩ := admissible_for moun hg
  have convert (b : ℋ Sheet) :
      Ev (Shaped s b) ↔ Ev (Ultra.Periodic T b ∧ Starts r b) :=
    ⟨fun h => (moun.and h).mono fun p => (shaped_iff _ p.1).mp p.2,
      fun h => (moun.and h).mono fun p => (shaped_iff _ p.1).mpr p.2⟩
  obtain ⟨u, g, v, ush, gsh, vsh, act, _, field, band, source⟩ :=
    re T (moun.mono fun h => h.per) a per ad f ((convert f).mp p.shaped)
      (paid_source.mp (by rw [mul_zero]; exact p)).2
  refine ⟨u, g, v, Paid.mono ⟨(convert _).mpr ush, rescale_low.mp field.2,
    fun t => powers_xScale.bd.mp (field.1 t)⟩ c, (convert _).mpr gsh,
    ((rescale_band band).widen c).grow c,
    (paid_source.mpr ⟨(convert _).mpr vsh, source⟩).mono (by unfold zoom; price only), ?_⟩
  evt [e, act, moun, tight] with e act moun tight
  intro x hx
  rw [←e]
  simp only [run_def]
  rw [act_field _ ((sheet_smooth u x trivial).lower le_top)]
  apply act
  simp only [moun.outlet]
  price only [tight, hx.2.2]

end

/-! ### Undoing the band source -/

section
variable [Epoch] {s : Side}

theorem shape_run [Cur] {C : ℝ} (m : MarkerPointX C)
    {G : X 4 → CF} (hg : Rolled G) {g u : Sheet} (h : Shaped s g) (w : Shaped s u) :
    Rolled (run G u + (g : TenF)) ∧ StartsX s 3 (run G u + (g : TenF)) := by
  have hu := Rolled.spool ⟨sheet_smooth u, w.cycle⟩
  have r : Rolled (run G u) :=
    ⟨fun x hx => (contDiffAt_const.sub (actR.contDiff.contDiffAt.comp x (hg.1 x hx))).clm_apply
      (hu.1 x hx), hg.2.map₂ hu.2 (fun x y => act x y)⟩
  exact ⟨r.add ⟨sheet_smooth g, h.cycle⟩, fun x hx => by
    simp only [Pi.add_apply, run_def, starts_spool m w.starts x hx, map_zero, h.starts x hx, add_zero]⟩

-- Error for using unperturbed instead of perturbed operator.

def leak [Cur] (s : Side) (G : X 4 → CF) (u : Sheet) :=
  fun x => actR (G x - standardX s x) (spoolJet u x)

variable [Ladder] [Kit] [Rig] {G : ℋ (X 4 → CF)}

omit [Ladder] in
/-- Solve in band, with original operator. -/
theorem undo (g : ℋ Sheet) (h : Ev (Shaped s g)) (band : (View.all H _).Band 0 bandInX bandInX g) :
    ∃ u : ℋ Sheet, Ev (Shaped s u) ∧
    (View.all H _).Low (nX s + 20) bandOutX u ∧
    (View.of H (reachZone s)).Low (nX s) (-bandInX)
      (run (standardX s) u + (g : TenF)) := by
  obtain ⟨u, sm, l, p, st, r⟩ := Rig.band s T time_ok (-(g : TenF)) band.neg
    (Ev.all (fun _ hx => (sheet_smooth g _ hx).neg))
    (h.mono (fun h => h.cycle.neg))
    (h.mono (fun h x hx => by simp only [Pi.neg_apply, h.starts x hx, neg_zero]))
  obtain ⟨w, eq⟩ := bundle (sm.and p)
  refine ⟨w, ?_, l.congr (eq.mono Eq.symm), (r.lower (by omega)).congr ?_⟩
  · evt [eq, p, st]
    rw [eq]
    exact ⟨p, st⟩
  · evt [eq, nominal_temp s] with eq t
    rw [run_def, eq, sub_neg_eq_add]
    congr 1
    funext x
    exact linF_eq_rhs (δ := spoolJet u x) (t x) (congrFun Frozen.data_zero x)

/-- Cancel one band source, allowing another small residual. -/
theorem cancel (hg : Breeze s G) {g : ℋ Sheet} (p : Ev (Shaped s g))
    (band : (View.all H _).Band 0 bandInX bandInX g) :
    ∃ u f : ℋ Sheet, Paid s .field bandOutX u ∧ Paid s .source (-1) f ∧
      Ev (∀ x ∈ solveZoneX s, run G u x = -g x + f x) := by
  obtain ⟨χ, t⟩ := taper s
  obtain ⟨u, w, l, h⟩ := undo g p band
  obtain ⟨C, _, mk⟩ := markers.point
  let r : ℋ TenF := run (standardX s) u + (g : TenF)
  let f : ℋ TenF := fun x => χ x • r x - leak s G u x
  have sh : Ev (Rolled r ∧ StartsX s 3 r) := by
    evt [mk, nominal_run s, p, w] with mk a p w
    exact shape_run mk a p w
  have mf : Mix (nX s - 5) (nX s - 1) (-1) f := by
    refine Mix.sub ((t.trim sh h).grow ?_)
      (((hg.mix.lower (by omega) le_rfl).bilin
        (Mix.of_low (w.mono (fun w => Rolled.spool ⟨sheet_smooth u, w.cycle⟩))
          (spool_low (l.lower (show nX s+2 ≤ _ by omega))) (by omega) (by omega))
        (by have := nX_large s; omega) actR).grow ?_)
    · cases s <;> simp only [nX, bandInX] <;> price only
    · cases s <;> simp only [quota, bandOutX] <;> price only
  have sf : Ev (StartsX s 3 f) := by
    evt [w, mk, sh]
    intro x hx
    simp only [f, leak, sh.2 x hx, starts_spool mk w.starts x hx, map_zero, smul_zero, sub_self]
  obtain ⟨v, e, paid⟩ := mf.fund sf
  refine ⟨u, v, Paid.of_low w (l.lower (by omega)), paid, ?_⟩
  evt [e, t.on] with e on_
  intro x hx
  rw [e]
  simp only [f, on_ x hx, one_smul, r, Pi.add_apply, run_def, leak, map_sub, act,
    sub_apply]
  abel

/-! ### Closure -/

/-- Thus we can meet unit input, with a small input-equivalent residual. So we can
do this eventually for **all** unit inputs at each index, as needed for iteration. -/
theorem beat (hg : Breeze s G) :
    Ev (beats s G (H.val ^ (0.1 * quota s))) := by
  unfold beats
  refine Ev.forall_imp.mpr fun q ration => ?_
  obtain ⟨u, g, v, up, sh, b, vp, act⟩ := skim hg (Paid.of_ration (H.const_bd _) ration)
  obtain ⟨w, f, wp, fp, act'⟩ := cancel hg sh b
  have us := (up.mono (show bandInX ≤ bandOutX by unfold bandInX bandOutX; price only)).pair
    wp (show _ < 0.1 * quota s by cases s <;> simp only [quota, bandOutX] <;> price only)
  have vs := vp.pair fp (show _ < -0.5 by norm_num)
  have half : Ev (H.val ^ (-0.5 : ℝ) ≤ 1/2) := by dominance only
  evt [us, vs, half, act, act']
  refine ⟨_, _, us, vs.mono half, fun x hx => ?_⟩
  rw [map_add, Pi.add_apply, act x hx, act' x hx]
  change _ = q x + (v x + f x)
  abel

end

/-- Correction problem solved. -/
public theorem shuttle : Usually Shuttle := by
  generic e =>
    have : Ladder := demand% ladder
    have : Kit := demand% Kit.usually
    have : Rig := demand% Rig.usually
    have air := brew
      (demand% cheap PairJ vreg_eCoeff) (demand% cheap PairJ vreg_localF)
    have windy : Wind := fun s _ => beat
    exact spin air windy

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EX
