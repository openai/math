module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.APIDist
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.APICoreKernel

/-!
# Reduction of support to forward coincidence

A quartic kernel satisfying the Ward identities and vanishing on the good
comparison locus is supported on forward coincidence (matching tangential
momenta, in either order).

We use finite order and principal symbols of the Ward box operators to
remove each excluded equation. The argument works through intersections of
the exceptional sets: we remove one equation at a time, on the open set away
from remaining equations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree

set_option autoImplicit false

noncomputable section

open scoped RealArith

open Filter Set
open scoped ContDiff Topology FastInstances

/-! ### Removing a finite number of hypersurfaces -/

variable {T : (Quad → ℂ) → ℂ} {U : Set Quad}

/-- For support testing within U we may further restrict to G. -/
structure Harmless (T : (Quad → ℂ) → ℂ) (U G : Set Quad) : Prop where
  isOpen : IsOpen G
  keep : ∀ {V}, V ⊆ U → IsOpen V → SameOn (V ∩ G) T 0 → SameOn V T 0

theorem Harmless.inter {F G : Set Quad} (h : Harmless T U F) (k : Harmless T U G) :
    Harmless T U (F ∩ G) where
  isOpen := h.isOpen.inter k.isOpen
  keep hVU hV e := h.keep hVU hV (k.keep (inter_subset_left.trans hVU) (hV.inter h.isOpen)
    (inter_assoc .. ▸ e))

theorem harmless_forall {ι : Type} [Finite ι] {p : ι → Quad → Prop}
    (h : ∀ i, Harmless T U {x | p i x}) : Harmless T U {x | ∀ i, p i x} := by
  have aux (s : Set ι) (hs : s.Finite) : Harmless T U (⋂ i ∈ s, {x | p i x}) := by
    induction s, hs using Set.Finite.induction_on with
    | empty =>
      rw [biInter_empty]
      exact ⟨isOpen_univ, fun _ _ e => by simpa using e⟩
    | @insert i s _ _ ih => rw [biInter_insert]; exact (h i).inter ih
  simpa [ofPred_forall] using aux univ (finite_univ)

/-! ### Leading second derivative of a power -/

def D1 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (w : Quad) (f : Quad → F)
    (x : Quad) : F :=
  fderiv ℝ f x w

variable {f : Quad → ℂ} {g : Quad → ℝ}

theorem smooth_D (hg : ContDiff ℝ ∞ g) (w : Quad) : ContDiff ℝ ∞ (D1 w g) :=
  (hg.fderiv_right (by simp)).clm_apply contDiff_const

def weighted (g : Quad → ℝ) (f : Quad → ℂ) (x : Quad) : ℂ := g x • f x

theorem Test.wt (hf : Test U f) (hg : ContDiff ℝ ∞ g) : Test U (weighted g f) :=
  hf.smul_left (fun _ _ => hg.contDiffAt)

theorem D_Pow (hg : ContDiff ℝ ∞ g) (hf : Test U f) (k : ℕ) (w : Quad) :
    D1 w (weighted (g^(k+1)) f) =
      weighted (g^k)
        (weighted (fun x => (k+1)*D1 w g x) f + weighted g (D1 w f)) := by
  funext x
  have dg := hg.differentiable (by simp) x
  unfold D1 weighted
  rw [fderiv_fun_smul (dg.pow _) (hf.differentiable x), fderiv_pow _ dg]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, nsmul_eq_mul, Nat.add_sub_cancel, Pi.pow_apply,
    pow_succ, Nat.cast_add, Nat.cast_one, smul_eq_mul, Pi.add_apply]
  module

/-- Leading differentiation rule across a hypersurface g=0. Modulo g^(k+1)
only two derivatives landing on the power itself contribute. -/
def Leads (g : Quad → ℝ) (L : (Quad → ℂ) → Quad → ℂ) (p : Quad → ℝ) : Prop :=
  ContDiff ℝ ∞ p ∧ ∀ (k : ℕ) {U : Set Quad} {f : Quad → ℂ}, Test U f →
    ∃ h, Test U h ∧
      ∀ x, L (weighted (g^(k+2)) f) x =
        (g x)^(k+1) • h x +
        ((g x)^k * (k+1)*(k+2)*p x) • f x

theorem leads_second (hg : ContDiff ℝ ∞ g) (w : Quad) :
    Leads g (fun f => D1 w (D1 w f)) (fun x => D1 w g x ^ 2) := by
  have d := smooth_D hg w
  refine ⟨d.pow _, fun k U f hf => ?_⟩
  have df : Test U (D1 w f) := hf.fderiv_apply w
  let l (n : ℕ) (x : Quad) := (n+1)*D1 w g x
  have hl (n) : ContDiff ℝ ∞ (l n) := contDiff_const.mul d
  let h := weighted (l (k+1)) f + weighted g (D1 w f)
  have hh : Test U h := (hf.wt (hl _)).add (df.wt hg)
  refine ⟨weighted (l k) (D1 w f) + D1 w h,
    (df.wt (hl _)).add (hh.fderiv_apply w), fun x => ?_⟩
  change D1 w (D1 w (weighted (g^(k+1+1)) f)) x = _
  rw [D_Pow hg hf (k+1), D_Pow hg hh k]
  simp only [h, weighted, l, Pi.add_apply, Pi.pow_apply, pow_succ, Nat.cast_add, Nat.cast_one]
  module

variable {L M : (Quad → ℂ) → Quad → ℂ} {p q : Quad → ℝ}

theorem Leads.add (h : Leads g L p) (k : Leads g M q) :
    Leads g (fun f x => L f x + M f x) (fun x => p x + q x) := by
  refine ⟨h.1.add k.1, fun n U f hf => ?_⟩
  obtain ⟨a, ha, ea⟩ := h.2 n hf
  obtain ⟨b, hb, eb⟩ := k.2 n hf
  refine ⟨_, ha.add hb, fun x => ?_⟩
  beta_reduce
  rw [ea, eb, Pi.add_apply, smul_add, mul_add _ (p x), add_smul (_ * _)]
  abel

theorem Leads.smul (h : Leads g L p) (c : ℝ) :
    Leads g (fun f x => c • L f x) (fun x => c * p x) := by
  refine ⟨contDiff_const.mul h.1, fun n U f hf => ?_⟩
  obtain ⟨a, ha, ea⟩ := h.2 n hf
  refine ⟨_, ha.smul c, fun x => ?_⟩
  beta_reduce
  rw [ea, Pi.smul_apply]
  module

theorem leads_sum {ι : Type} {L : ι → (Quad → ℂ) → Quad → ℂ} {p : ι → Quad → ℝ}
    (h : ∀ i, Leads g (L i) (p i)) (s : Finset ι) :
    Leads g (fun f x => ∑ i ∈ s, L i f x) (fun x => ∑ i ∈ s, p i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using contDiff_const, fun _ _ _ _ => ⟨_, Test.zero, by simp⟩⟩
  | insert i s hi ih => simp_rw [Finset.sum_insert hi]; exact (h i).add ih

theorem divide (hp : ContDiff ℝ ∞ p) (nz : ∀ x ∈ U, p x ≠ 0) (hf : Test U f) :
    ∃ a, Test U a ∧ weighted p a = f := by
  refine ⟨weighted (fun x => (p x)⁻¹) f, hf.smul_left
    (fun x hx => hp.contDiffAt.inv (nz x hx)), funext fun x => ?_⟩
  by_cases hx : x ∈ U
  · exact smul_inv_smul₀ (nz x hx) _
  · simp [weighted, hf.out hx]

theorem Leads.nonchar [DistAPI] (h : Leads g L p)
    (hg : ContDiff ℝ ∞ g) (ht : RapObs T) (hU : IsOpen U)
    (pde : ∀ {f}, Test U f → T (L f) = 0)
    (nz : ∀ x ∈ U, p x ≠ 0)
    (e : SameOn (U ∩ {x | g x ≠ 0}) T 0) : SameOn U T 0 := by
  -- Descend the power of g known to annihilate.
  let P (k : ℕ) := ∀ {f}, Test U f → T (weighted (g^k) f) = 0
  obtain ⟨n, C, _, bd⟩ := ht.bound
  have start : P (n+1) := by
    intro f hf
    let z (x) : ℂ := ↑(g x)
    have hz : ContDiff ℝ ∞ z := Complex.ofRealCLM.contDiff.comp hg
    have hh : SameOn (U ∩ {x | z x ≠ 0}) T 0 := by simpa [z]
    convert rapObs_pow_zero ht bd hU hh hz.contDiffOn hf using 2
    funext x
    simp [weighted, z, Complex.real_smul]
  have step (k) (ih : P (k+1)) : P k := by
    intro f hf
    obtain ⟨a, ha, ea⟩ := divide (p := fun x => (k+1)*(k+2)*p x)
      (contDiff_const.mul h.1) (fun x hx => mul_ne_zero (by positivity) (nz x hx)) hf
    obtain ⟨b, hb, eb⟩ := h.2 k ha
    have split : L (weighted (g^(k+2)) a) =
        weighted (g^(k+1)) b + weighted (g^k) f := by
      rw [← ea]
      funext x
      rw [eb]
      simp only [Pi.add_apply, weighted, Pi.pow_apply, smul_smul, mul_assoc]
    have powg (n : ℕ) : ContDiff ℝ ∞ (g^n) := hg.pow n
    have hl := pde (ha.wt (powg (k+2)))
    rw [split, ht.add (hb.wt (powg _)).rapid (hf.wt (powg _)).rapid,
      ih hb, zero_add] at hl
    exact hl
  have done' : P 0 := Nat.decreasingInduction (motive := fun k _ => P k)
    (fun k _ => step k) start (Nat.zero_le _)
  intro f hf
  change T f = 0
  simpa only [show weighted (g^0) f = f from funext fun x => by simp [weighted]] using done' hf

/-! ### Quadratic equations and symbol geometry

Writing each leg as two real columns r and u, our equations are formed
from the edges

`e(i, j) = r_i ∧ u_j`.

* `e(i, i)` (radial momentum).
* `e(i, i) ± e(j, j)` (testing radial coincidences).
* `e(i, j) ± e(j, i)` (imaginary part of a bracket, with possible mirror).

In each sum an individual column occurs in at most one summand.
-/

def edge (i j : Fin 4) (x : Quad) : ℝ :=
  wedge (reCol (leg i x)) (imCol (leg j x))

theorem edge_qua (i j : Fin 4) : Qua (edge i j) :=
  (bil_wedge.pre (lin_reCol.comp (lin_leg i)) (lin_imCol.comp (lin_leg j))).diag

theorem d_edge (i j : Fin 4) (w x : Quad) :
    D1 w (edge i j) x =
      wedge (reCol (leg i w)) (imCol (leg j x)) +
      wedge (reCol (leg i x)) (imCol (leg j w)) := by
  rw [D1, (edge_qua _ _).d]
  simp only [edge, (lin_leg i).map_add, (lin_leg j).map_add,
    reCol_add, imCol_add, bil_wedge.add_left, bil_wedge.add_right]
  abel

/-- Squared lengths of projected columns in a chosen direction.
These determine the momentum. -/
def lengths (v : V 2) (a : V 4) : ℝ :=
  wedge v (reCol a) ^ 2 + wedge v (imCol a) ^ 2

theorem lengths_nonneg (v a) : 0 ≤ lengths v a :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem of_lengths {a b : V 4} (h : ∀ v, lengths v a = lengths v b) : tang a = tang b := by
  have h₁ := h (arr2 1 0)
  have h₂ := h (arr2 0 1)
  have h₃ := h (arr2 1 1)
  simp only [lengths, wedge, arr2_0, arr2_1] at h₁ h₂ h₃
  apply ext3 <;>
    simp only [tang, polar, Pi.add_apply, arr3_0, arr3_1, arr3_2] <;>
    rarith [h₁, h₂, h₃]

theorem lengths_pos {a : V 4} (ha : a ≠ 0) : ∃ v, 0 < lengths v a := by
  by_contra! hn
  have hh : ∀ v, lengths v a = lengths v 0 := by
    intro v
    rw [le_antisymm (hn v) (lengths_nonneg ..)]
    simp [lengths, lin_reCol.map_zero, lin_imCol.map_zero, wedge]
  exact ha (by simpa using of_lengths hh)

def pm (s : Bool) : ℝ := if s then 1 else -1

def coupled (i j k l : Fin 4) (s : Bool) (x : Quad) : ℝ :=
  edge i j x + pm s * edge k l x

def Clear (x : Quad) : Prop :=
  (∀ i, edge i i x ≠ 0) ∧
  ∀ p : {p : Fin 4 × Fin 4 // p.1 ≠ p.2}, ∀ s,
    coupled p.1.1 p.1.1 p.1.2 p.1.2 s x ≠ 0 ∧ coupled p.1.1 p.1.2 p.1.2 p.1.1 s x ≠ 0

theorem bracket_im (a b : V 4) :
    (bracket a b).im =
      wedge (reCol a) (imCol b) - wedge (reCol b) (imCol a) := by
  simp only [bracket, Spin.asSpin, wedge, reCol, imCol, arr2_0, arr2_1,
    Complex.sub_im, Complex.mul_im]
  rarith

theorem bracket_ok (x : Quad) (i j : Fin 4) (hne : ∀ s, coupled i j j i s x ≠ 0)
    (s t : Bool) : bracket (mirror s (leg i x)) (mirror t (leg j x)) ≠ 0 := by
  intro he
  apply hne (s ^^ t)
  have h := congrArg Complex.im he
  rw [bracket_im, reCol_mirror, reCol_mirror, Complex.zero_im] at h
  cases s <;> cases t <;>
    simp only [mirror_false, imCol_mirror_true, (bil_wedge.right _).map_neg] at h <;>
    simp [coupled, pm, edge] <;> rarith [h]

theorem clear_good {x : Quad} (h : Clear x) : Good x where
  rad_ne := h.1
  transverse := by
    intro i j hij
    have hr (s) : edge i i x + pm s * edge j j x ≠ 0 := (h.2 ⟨(i, j), hij⟩ s).1
    refine ⟨fun he => ?_, bracket_ok x i j (fun s => (h.2 ⟨(i, j), hij⟩ s).2)⟩
    change |edge i i x| = |edge j j x| at he
    rcases abs_eq_abs.mp he with h | h
    · apply hr false; simp [pm, h]
    · apply hr true; simp [pm, h]

theorem coupled_smooth (i j k l : Fin 4) (s : Bool) : ContDiff ℝ ∞ (coupled i j k l s) :=
  (edge_qua i j).contDiff.add (contDiff_const.mul (edge_qua k l).contDiff)

theorem d_coupled (i j k l : Fin 4) (s : Bool) (w x : Quad) :
    D1 w (coupled i j k l s) x =
      D1 w (edge i j) x + pm s * D1 w (edge k l) x := by
  have h := (edge_qua i j).differentiable x
  have k' := (edge_qua k l).differentiable x
  unfold D1 coupled
  rw [fderiv_fun_add h (k'.const_mul _), fderiv_const_mul k']
  rfl

/-- Principal symbol evaluated at the differential of g. -/
def symbol (v : V 2) (g : Quad → ℝ) (x : Quad) : ℝ :=
  ∑ a, signLeg a.1 * D1 (insertCol a v) g x ^ 2

theorem leads_box (v : V 2) (hg : ContDiff ℝ ∞ g) : Leads g (boxOp v) (symbol v g) :=
  leads_sum (fun a => (leads_second hg (insertCol a v)).smul (signLeg a.1)) _

theorem harmless_symbol [SchAPI] [DistAPI] (h : WardSym T)
    (hg : ContDiff ℝ ∞ g)
    (sym : ∀ x ∈ U, balance x = 0 → ∃ v, symbol v g x ≠ 0) :
    Harmless T U {x | g x ≠ 0} where
  isOpen := isOpen_ne_fun hg.continuous continuous_const
  keep {V} hVU hV e := by
    refine (h.toCRapObs.distOn V).same_of_local distOn_zero (fun x hx => ?_)
    by_cases hb : balance x = 0
    · obtain ⟨v, hv⟩ := sym x (hVU hx) hb
      have hl := leads_box v hg
      have ho := isOpen_ne_fun hl.1.continuous (continuous_const (y := 0))
      refine ⟨_, ho.mem_nhds hv,
        hl.nonchar hg h.toRapObs (hV.inter ho)
          (fun hf => h.box _ hf.rapid) (fun _ hy => hy.2) ?_⟩
      exact e.mono (fun _ hy => ⟨hy.1.1, hy.2⟩)
    · have hq := qua_fluxQuad (balance x)
      have hn : fluxQuad (balance x) x ≠ 0 := dotProduct_self_eq_zero.not.mpr hb
      refine ⟨_, hq.continuous.continuousAt.eventually_ne hn, fun f hf => ?_⟩
      obtain ⟨a, ha, rfl⟩ := divide hq.contDiff (fun _ hy => hy.2) hf
      exact h.mul_balance _ ha.rapid

theorem d_edge_re (v : V 2) (i j m : Fin 4) (x : Quad) :
    D1 (insertCol (m, false) v) (edge i j) x =
      if i = m then wedge v (imCol (leg j x)) else 0 := by
  rw [d_edge, ← column_false, ← column_true (insertCol _ _),
    column_insertCol, column_insertCol]
  by_cases h : i = m <;> simp [h, (bil_wedge.left _).map_zero, (bil_wedge.right _).map_zero]

theorem d_edge_im (v : V 2) (i j m : Fin 4) (x : Quad) :
    D1 (insertCol (m, true) v) (edge i j) x =
      if j = m then -wedge v (reCol (leg i x)) else 0 := by
  rw [d_edge, ← column_false, ← column_true (insertCol _ _),
    column_insertCol, column_insertCol, wedge_comm (reCol _)]
  by_cases h : j = m <;> simp [h, (bil_wedge.left _).map_zero]

theorem symbol_edge (v : V 2) (i j : Fin 4) (x : Quad) :
    symbol v (edge i j) x =
      signLeg i * wedge v (imCol (leg j x)) ^ 2 +
      signLeg j * wedge v (reCol (leg i x)) ^ 2 := by
  rw [symbol, sum_col, Finset.sum_add_distrib]
  simp [d_edge_re, d_edge_im, ite_pow, mul_ite]

theorem symbol_coupled (v : V 2) {i j k l : Fin 4} (hi : i ≠ k) (hj : j ≠ l)
    (s : Bool) (x : Quad) :
    symbol v (coupled i j k l s) x = symbol v (edge i j) x + symbol v (edge k l) x := by
  have cross (a : Col) :
      D1 (insertCol a v) (edge i j) x = 0 ∨ D1 (insertCol a v) (edge k l) x = 0 := by
    rcases a with ⟨m, _|_⟩
    · rw [d_edge_re, d_edge_re]
      by_cases him : i = m
      · right; exact ite_eq_right (him ▸ hi.symm)
      · left; exact ite_eq_right him
    · rw [d_edge_im, d_edge_im]
      by_cases hjm : j = m
      · right; exact ite_eq_right (hjm ▸ hj.symm)
      · left; exact ite_eq_right hjm
  have hp : pm s ^ 2 = 1 := by cases s <;> simp [pm]
  unfold symbol
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [d_coupled]
  rcases cross a with e|e <;> simp [e, mul_pow, hp]

theorem signLeg_ne (i) : signLeg i ≠ 0 :=
  fun h => by simpa [h] using signLeg_sq i

/-- Opposite signs with equal momenta force forward matching. -/
theorem forward_match' {x : Quad} (hb : balance x = 0)
    {i j : Fin 4} (hi : signLeg i = 1) (hj : signLeg j = -1)
    (he : tang (leg i x) = tang (leg j x)) :
    x ∈ forward := by
  replace hi : i = 0 ∨ i = 1 := by
    fin_cases i <;> first | decide | norm_num [signLeg, arr4] at hi
  replace hj : j = 2 ∨ j = 3 := by
    fin_cases j <;> first | decide | norm_num [signLeg, arr4] at hj
  rw [balance, total, total, sub_eq_zero] at hb
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> simp at he <;> rw [he] at hb
  · exact .inl ⟨he, add_left_cancel hb⟩
  · exact .inr ⟨he, add_left_cancel (hb.trans (add_comm ..))⟩
  · exact .inr ⟨add_right_cancel (hb.trans (add_comm ..)), he⟩
  · exact .inl ⟨add_right_cancel hb, he⟩

theorem signs_val (i : Fin 4) : signLeg i = 1 ∨ signLeg i = -1 :=
  sq_eq_one_iff.mp (signLeg_sq i)

theorem lengths_two {x : Quad} (hb : balance x = 0) (hx : x ∉ forward)
    (nz : ∀ i, leg i x ≠ 0) (i j : Fin 4) :
    ∃ v, signLeg i * lengths v (leg i x) + signLeg j * lengths v (leg j x) ≠ 0 := by
  by_cases e : signLeg i = signLeg j
  · obtain ⟨v, hv⟩ := lengths_pos (nz i)
    refine ⟨v, ?_⟩
    rw [e, ← mul_add]
    exact mul_ne_zero (signLeg_ne _) (add_pos_of_pos_of_nonneg hv (lengths_nonneg ..)).ne'
  by_contra! hn
  have m (ho : signLeg i = -signLeg j) : tang (leg i x) = tang (leg j x) := by
    refine of_lengths (fun v => ?_)
    specialize hn v
    rw [ho, neg_mul, neg_add_eq_zero] at hn
    exact mul_left_cancel₀ (signLeg_ne _) hn
  rcases signs_val i with h|h <;> rcases signs_val j with k|k
  · exact e (h.trans k.symm)
  · exact hx (forward_match' hb h k (m (by simp [h, k])))
  · exact hx (forward_match' hb k h (m (by simp [h, k])).symm)
  · exact e (h.trans k.symm)

/-- A preliminary equation to ensure all legs nonzero. -/
def preliminary (i : Fin 4) (x : Quad) : ℝ :=
  column (i, false) x 0

variable [SchAPI] [DistAPI]

theorem harmless_preliminary (h : WardSym T) (i : Fin 4) :
    Harmless T U {x | preliminary i x ≠ 0} := by
  have lin : Lin (preliminary i) :=
    (show Lin (fun y : V 2 => y 0) from
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩).comp (lin_column _)
  refine harmless_symbol h lin.contDiff (fun x _ _ => ⟨arr2 1 0, ?_⟩)
  have eq (a : Col) :
      D1 (insertCol a (arr2 1 0)) (preliminary i) x =
        if (i, false) = a then 1 else 0 := by
    rw [D1, lin.d, preliminary, column_insertCol]
    split <;> rfl
  simp [symbol, eq, ite_pow, mul_ite, signLeg_ne]

theorem harmless_lines (h : WardSym T) (hx : U ⊆ forwardᶜ)
    (nz : ∀ x ∈ U, ∀ i, leg i x ≠ 0) :
    Harmless T U {x | Clear x} := by
  have radial (v : V 2) (i : Fin 4) (x : Quad) :
      symbol v (edge i i) x = signLeg i * lengths v (leg i x) := by
    rw [symbol_edge, ← mul_add, lengths, add_comm]
  unfold Clear
  simp only [ofPred_and]
  refine Harmless.inter (harmless_forall fun i => ?_)
    (harmless_forall fun ⟨(i, j), hij⟩ => harmless_forall fun s => ?_)

  · refine harmless_symbol h (edge_qua i i).contDiff (fun x hu _ => ?_)
    obtain ⟨v, hv⟩ := lengths_pos (nz x hu i)
    exact ⟨v, by rw [radial]; exact mul_ne_zero (signLeg_ne _) hv.ne'⟩
  · change i ≠ j at hij
    refine Harmless.inter
      (harmless_symbol h (coupled_smooth i i j j s) (fun x hu hb => ?_))
      (harmless_symbol h (coupled_smooth i j j i s) (fun x hu hb => ?_))
    · obtain ⟨v, hv⟩ := lengths_two hb (hx hu) (nz x hu) i j
      exact ⟨v, by rw [symbol_coupled v hij hij, radial, radial]; exact hv⟩
    · obtain ⟨v, hv⟩ := lengths_two hb (hx hu) (nz x hu) i j
      have crossed :
          symbol v (edge i j) x + symbol v (edge j i) x =
            signLeg j * lengths v (leg i x) + signLeg i * lengths v (leg j x) := by
        rw [symbol_edge, symbol_edge, lengths, lengths]; rarith
      refine ⟨v, ?_⟩
      rw [symbol_coupled v hij hij.symm, crossed]
      intro hh
      apply hv
      rcases signs_val i with ei|ei <;> rcases signs_val j with ej|ej <;>
        rw [ei, ej] at hh ⊢ <;> rarith [hh]

/-- If a kernel satisfying the Ward identities vanishes on the good locus,
its support is contained in the forward locus. -/
public theorem WardSym.support (h : WardSym T) (h0 : SameOn good T 0) :
    SameOn forwardᶜ T 0 := by
  have ho := isClosed_forward.isOpen_compl
  let V := {x | ∀ i, preliminary i x ≠ 0}
  have hp : Harmless T forwardᶜ V := harmless_forall (harmless_preliminary h)
  have nz (x) (hx : x ∈ forwardᶜ ∩ V) (i) : leg i x ≠ 0 := by
    intro he
    apply hx.2 i
    simp [preliminary, he, lin_reCol.map_zero]
  refine hp.keep (Subset.refl _) ho
    ((harmless_lines h inter_subset_left nz).keep (Subset.refl _) (ho.inter hp.isOpen) ?_)
  exact h0.mono (fun _ hx => clear_good hx.2)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree
