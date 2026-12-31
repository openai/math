module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict.Stress.Test.Pricing

/-!
# Stress estimate — the Ward accounting argument

Here is where there is a particular danger of errors larger than
the desired precision. We may neither outright neglect
subprincipal-order stress, nor use most of the *a priori* widths for
derivatives on our final errors.

We take all the Ward relations of the sectors modulo paid quantities.
In the enhanced sectors this controls the stress's tilt and trace
despite enhancement, while a certain longitudinal stress $ζ$ still
has the full cost as far as we know. Its ruling derivative is
accessible, though, via mixed divergence and a single action coefficient
from the unenhanced sector. This uses among other things the
transverse estimate on mixed stress with enhancement.

We then pass through averaging to obtain the stated estimates. The
nontrivial coefficient for the transaction estimate results from
summing over enhanced sectors, i.e. a moment.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict.Stress

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open Solo ZoomCalc
open scoped Classical Matrix

variable [Zoom] {σ : Type} [Fintype σ]

namespace Test

variable {t : Test σ} {I : Finset σ} {m n : ℕ} {f g : t.R}

theorem Sold.full (h : Sold Iᶜ m f) (k : Sold I n g) :
    Sold Finset.univ (m+n) (f*g) := by
  rw [show Finset.univ = Iᶜ ∪ I from (sup_compl_eq_top.symm.trans (sup_comm _ _))]
  exact h.mul k disjoint_compl_left

theorem Common.fixed {a : KC} (h : Price 0 a) :
    Common m (fun _ : t.X => a) :=
  (Both.fixed h).common

theorem Common.zero : Common m (0 : t.R) := fixed Price.zero

theorem Common.sum {ι : Type*} {s : Finset ι} {f : ι → t.R}
    (h : ∀ i ∈ s, Common m (f i)) : Common m (∑ i ∈ s, f i) :=
  Finset.sum_induction f _ (fun _ _ => Common.add) Common.zero h

theorem velocity_common (t : Test σ) (i a) : Common 1 (t.velocity i a) :=
  (t.velocity_ok i a).common

theorem base_common [ArcTheory] (t : Test σ) (a b) : Common 1 (t.base a b) :=
  (t.base_ok a b).common

def half (t : Test σ) : t.R := fun _ => EE.half

theorem half_cancel (f : t.R) : t.half * (2 * f) = f := by
  funext
  rw [Pi.mul_apply, Pi.mul_apply, half, half_eq, Pi.ofNat_apply, inv_mul_cancel_left₀]
  norm_num

theorem Paid.times_left (h : Paid m f) (k : Common n g) : Paid (m+n) (g*f) :=
  mul_comm f g ▸ h.times k

theorem Paid.halve (h : Paid m f) : Paid m (t.half * f) :=
  h.times_left (n := 0) (.fixed half_price)

theorem D_scale (a : KC) (j) (f : t.R) :
    D j ((fun _ => a) * f) = (fun _ => a) * D j f :=
  funext fun _ => difZ_scale ..

def lower (t : Test σ) (H : Tree.M t.R) : Tree.M t.R :=
  t.base * H * t.base

def zeta (t : Test σ) (i : σ) (k : Fin 4) : t.R :=
  t.carrier * (t.rotor * (t.beam i).Q 3 k)

theorem base_symm [FineTheory] (t : Test σ) : t.base.IsSymm :=
  Matrix.ext fun a b => funext fun x => x.model.symm.apply a b

/-! ## Pair stress -/

section
variable [ArcTheory] [IntegrationTheory] [GenericTheory] [Solo.Theory] [Tree.Theory]
  [BuilderTheory] [FineTheory] [RecipeTheory] [FolioTheory] [Cal.ZoomTheory]

private theorem beam_prior (s : t.strong) (i : σ) (k : (t.beam i).keep I) (z : I ≠ ∅) (a b) :
    Sold Iᶜ (10^5) (t.carrier * (t.beam i).F Iᶜ a b) := by
  rcases k with e|rfl|rfl
  · contradiction
  · rw [← rest_eq]; exact recovered_opposite s i a b
  · rw [rest_eq, compl_compl, ← total_low t i le_rfl]
    exact (recovered_once s (t.band.singleton i).ne_univ ..).mono (by decide)

theorem beam_gap (s : t.strong) (i : σ) (a b) :
    Sold Finset.univ (10^6)
      (t.carrier * ((t.beam i).Q a b - ((t.beam i).F Finset.univ * t.base) a b)) := by
  rw [Sector.Q_eq, Matrix.sum_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ ∅),
    Finset.compl_empty, add_sub_right_comm, mul_add]
  refine Sold.add ?_ ?_
  · rw [Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Sold.sum (fun k _ => ?_)
    rw [← mul_sub, mul_left_comm]
    have bg : (t.beam i).g ∅ k b = fun x => t.c.bg x.z k b := by
      simp only [Sector.g, ← Sector.box_jet, Coffer.jet_empty_g, Sector.root]
      rfl
    rw [bg]
    exact (((t.beam i).sold_F ..).times (t.sold_carrier_bg ..)).mono (by decide)
  rw [Finset.mul_sum]
  refine Sold.sum (fun J e => ?_)
  by_cases h : (t.beam i).keep J
  · rw [Matrix.mul_apply, Finset.mul_sum]
    refine Sold.sum (fun k _ => ?_)
    rw [← mul_assoc]
    exact ((beam_prior s i h (Finset.mem_erase.mp e).1 ..).full
      ((t.beam i).sold_g ..)).mono (by decide)
  rw [Sector.g_drop h, mul_zero, Matrix.zero_apply, mul_zero]
  exact Sold.zero

theorem paid_gap (s : t.strong) (i : σ) (a b) :
    Paid (10^6)
      (t.carrier * t.rotor * ((t.beam i).Q a b - ((t.beam i).F Finset.univ * t.base) a b)) := by
  rw [mul_assoc, mul_left_comm]
  exact (beam_gap s i a b).paid

variable [EE.Theory]

theorem beam_action (s : t.strong) (i : σ) :
    Paid (10^6) (t.carrier * t.rotor * (t.beam i).action) := by
  rw [Sector.euler_action _ i, mul_assoc, mul_left_comm]
  refine Paid.add (Sold.paid ?_) (Paid.sum (fun a _ =>
    (((t.beam i).sold_flux ..).paid_D s a).mono (by decide)))
  rw [Finset.mul_sum]
  refine Sold.sum (fun J e => ?_)
  by_cases h : (t.beam i).keep J
  · simp only [EE.pair, Finset.mul_sum, ← mul_assoc]
    exact Sold.sum (fun _ _ => Sold.sum (fun _ _ =>
      ((beam_prior s i h (Finset.ne_empty_of_mem (Finset.mem_filter.mp e).2) ..).full
        ((t.beam i).sold_g ..)).mono (by decide)))
  rw [Sector.g_drop h, EE.pair_zero, mul_zero]
  exact Sold.zero

theorem beam_Q_trace (s : t.strong) (i : σ) :
    Paid (10^6) (t.carrier * t.rotor * (t.beam i).Q.trace) := by
  rw [Sector.trace, mul_add]
  refine Paid.add (beam_action s i) ?_
  have four : Sold ∅ 0 (4 : t.R) := (Both.fixed (a := 4) (by zprice [])).tag.sold
  convert (((four.scale (t.beam i).sold_volume).times t.sold_carrier_Λ).paid.mono
      (n := 10^6) (by decide)) using 1
  ring

theorem beam_trace (s : t.strong) (i : σ) :
    Paid (10^6) (t.carrier * t.rotor * EE.pair t.base ((t.beam i).F Finset.univ)) := by
  rw [EE.pair_eq_trace, t.base_symm.eq, Matrix.trace_mul_comm,
    ← sub_sub_self (t.beam i).Q.trace ((t.beam i).F Finset.univ * t.base).trace, mul_sub]
  refine Paid.sub (beam_Q_trace s i) ?_
  rw [Matrix.trace, Matrix.trace, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Paid.sum (fun k _ => paid_gap s i k k)

theorem beam_Q_tilt (s : t.strong) (i : σ) (a b) :
    Paid (10^7)
      (t.carrier * t.rotor * ((t.beam i).Q b (y a) - (t.beam i).Q b 0 * t.velocity i a)) := by
  rw [← shear_trace, ← half_cancel (t.carrier * t.rotor * _)]
  apply Paid.halve
  rw [Sector.tilt]
  have m := t.shear_common i a b
  refine Paid.sub (Paid.sub ?_ (Paid.sum (fun _ _ =>
    (((t.beam i).sold_edge _ (fun j k => (m j k).sold) _).paid_D s _).mono (by decide))))
    ((t.sold_charge i a b).paid.mono (by decide))
  refine ((beam_action s i).times (n := 1) ?_).mono (by decide)
  have c := Common.sum (s := Finset.univ) (fun j _ => m j j)
  convert c using 1
  funext x
  rw [Finset.sum_apply, Matrix.trace]; rfl

private theorem beam_col (s : t.strong) (i : σ) (a b) :
    Paid (10^7)
      (t.carrier * t.rotor * ((((t.beam i).F Finset.univ) * t.base) b (y a) -
        (((t.beam i).F Finset.univ) * t.base) b 0 * t.velocity i a)) := by
  convert ((beam_Q_tilt s i a b).sub ((paid_gap s i b (y a)).mono (by decide))).add
    (((paid_gap s i b 0).times (t.velocity_common i a)).mono (by decide)) using 1
  ring

theorem beam_tilt (s : t.strong) (i : σ) (a b) :
    Paid (10^8)
      (t.carrier * t.rotor * (t.lower ((t.beam i).F Finset.univ) b (y a) -
        t.velocity i a * t.lower ((t.beam i).F Finset.univ) b 0)) := by
  rw [lower, mul_assoc t.base]
  conv =>
    arg 2; arg 2; arg 2; arg 2; rw [Matrix.mul_apply]
  rw [Matrix.mul_apply, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Paid.sum (fun j _ => ?_)
  convert ((beam_col s i a j).times (t.base_common b j)).mono (n := 10^8) (by decide) using 1
  ring

end

private theorem lower_zero [FineTheory] {H : Tree.M t.R} (h : H.IsSymm) (b) :
    t.lower H b 0 = -(H * t.base) 3 b := by
  have m : (t.lower H).IsSymm := by
    rw [lower, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, h.eq, t.base_symm.eq,
      mul_assoc]
  rw [m.apply, lower, mul_assoc, Matrix.mul_apply, Fin.sum_univ_four]
  rw [show t.base 0 0 = 0 from rfl, show t.base 0 1 = 0 from rfl,
    show t.base 0 2 = 0 from rfl, show t.base 0 3 = -1 from rfl]
  ring

section
variable [ArcTheory] [IntegrationTheory] [GenericTheory] [Solo.Theory] [Tree.Theory]
  [BuilderTheory] [FineTheory] [RecipeTheory] [FolioTheory] [Cal.ZoomTheory] [EE.Theory]

theorem beam_screen (s : t.strong) (i : σ) (a b) :
    Paid (10^8) (t.carrier * t.rotor * t.lower ((t.beam i).F Finset.univ) b (y a) +
      t.velocity i a * t.zeta i b) := by
  have p := beam_tilt s i a b
  rw [lower_zero ((t.beam i).symm _)] at p
  rw [zeta]
  convert p.add (((paid_gap s i 3 b).times (t.velocity_common i a)).mono (by decide)) using 1
  ring

end

/-! ## Transaction mixed divergence

Multiply the pair-sector mixed divergence identity by the enhancement.
To eliminate its one large RHS term, at the incoming singleton, add
a multiple of the tree-sector Euler identity. This will leave us one
tree action to read. We need the *detuned* frequency as multiplier.
-/

def step (t : Test σ) (i : σ) (a : Fin 2) : t.R :=
  t.imaginary * (t.hz i * t.velocity i a)

theorem sold_step (t : Test σ) (i a) : Sold ∅ 2 (t.step i a) :=
  (Common.fixed (m := 0) (a := KC.I) (by zprice [])).sold.times
    ((t.sold_hz i).times (t.velocity_common i a).sold)

theorem D_step (i : σ) (a b) (f : t.R) :
    D b (t.step i a * f) = t.step i a * D b f := by
  funext x
  have e (z) : t.step i a (t.pt x.i x.r z) = t.step i a x := by
    simp only [step, Pi.mul_apply, hz, l_pt x.hr]; rfl
  simp only [D, Pi.mul_apply, e]
  exact difZ_scale ..

section
variable [ArcTheory] [IntegrationTheory] [GenericTheory] [Solo.Theory] [Tree.Theory]
  [BuilderTheory] [FineTheory] [RecipeTheory] [FolioTheory] [Cal.ZoomTheory]

private theorem mixed_head (h : t.Tx) (i : σ) (a u l) :
    Paid (10^6) (t.carrier * (t.carrier * t.rotor) *
      ((t.beam i).F Finset.univ u l * (t.beam i).dg ∅ (y a) u l)) := by
  have f := ((t.beam i).sold_F Finset.univ u l).raw
  refine Paid.tiny ((t.carrier_wide.mul (t.carrier_wide.mul t.rotor_wide)).mul
    (f.wide.mul ((t.beam i).sold_dg ..).wide)) (fun x hx => ?_)
  have n := t.scene.n.price
  exact ((n.mul (n.mul (rotor_exact x).price)).mul
    ((f.price x).mul (head_dg _ h _ _ _ x hx))).mono
      (by price [t.tariff.h_lt_N,t.tariff.wh,t.tariff.w_pos])

private theorem mixed_extra (s : t.strong) (h : t.Tx) (i : σ) (a) {J}
    (j : J ≠ {i}) :
    Paid (10^6) (t.carrier * (t.carrier * t.rotor) *
      EE.pair ((t.beam i).F Jᶜ) ((t.beam i).dg J (y a))) := by
  by_cases k : (t.beam i).keep J
  · rcases k with rfl | e | rfl
    · simp only [Finset.compl_empty, EE.pair, Finset.mul_sum]
      exact Paid.sum (fun _ _ => Paid.sum (fun _ _ => mixed_head h i a _ _))
    · contradiction
    rw [← mul_assoc, mul_assoc, mul_left_comm]
    apply Sold.paid
    simp only [EE.pair, Finset.mul_sum]
    refine Sold.sum (fun u _ => Sold.sum (fun l _ => ?_))
    rw [← mul_assoc]
    have r : Sold (rest i)ᶜ 0 (t.carrier * t.carrier * (t.beam i).F (rest i)ᶜ u l) := by
      rw [rest_eq, compl_compl, ← total_low t i le_rfl]
      exact recovered s (t.band.singleton i).ne_univ u l
    exact (r.full ((t.beam i).sold_dg ..)).mono (by decide)
  rw [Sector.dg_drop k, EE.pair_zero, mul_zero]
  exact Paid.zero

private theorem tree_extra (s : t.strong) (h : t.Tx) (i : σ) (a) {J}
    (j : J ≠ {i}) (m : i ∈ J) :
    Paid (10^6) (t.step i a * (t.carrier * t.rotor *
      EE.pair (t.tree.F Jᶜ) (t.tree.g J))) := by
  have z : 1 < J.card := by
    have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.singleton_subset_iff.mpr m, Ne.symm j⟩)
    rwa [Finset.card_singleton] at this
  have e : Jᶜ.card < 23 := by rw [Finset.card_compl, h]; omega
  rw [← total_early h e, mul_assoc, mul_left_comm t.carrier, mul_left_comm]
  apply Sold.paid
  refine ((t.sold_step ..).scale (n := 1) ?_).mono (by decide)
  have r := recovered_once s (show Jᶜ ≠ Finset.univ by
    intro k; rw [k, Finset.card_univ, h] at e; omega)
  simp only [EE.pair, Finset.mul_sum, ← mul_assoc]
  exact Sold.sum (fun _ _ => Sold.sum (fun _ _ => (r ..).full (t.tree.sold_g ..)))

private theorem cancellation (s : t.strong) (h : t.Tx) (i : σ) (a u l) :
    Sold Finset.univ (10^6) (t.carrier * t.carrier *
      ((t.beam i).F (rest i) u l * (t.beam i).dg {i} (y a) u l) +
      t.step i a * t.carrier * (t.tree.F (rest i) u l * t.tree.g {i} u l)) := by
  have f := recovered_opposite s i u l
  have g := recovered_once s (t.band.proper_rest i).ne_univ u l
  rw [total_rest h, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at g
  have e : t.tree.g {i} = (t.beam i).g {i} := by
    simp only [Sector.g, Sector.jet_keep (t.tree_single i), Sector.jet_keep (t.beam_single i)]
  rw [e, rest_eq]
  rw [rest_eq] at f g
  have p := f.full (t.sold_singleton i a u l)
  have q := (t.sold_step i a).scale (g.full ((t.beam i).sold_g {i} u l))
  convert (p.mono (n := 10^6) (by decide)).add (q.mono (by decide)) using 1
  unfold step
  ring

private theorem combine (s : t.strong) (h : t.Tx) (i : σ) (a) :
    Paid (10^6)
      (t.carrier * (t.carrier * t.rotor) *
        (∑ J, EE.pair ((t.beam i).F Jᶜ) ((t.beam i).dg J (y a))) +
      t.step i a * (t.carrier * t.rotor *
        (∑ J with i ∈ J, EE.pair (t.tree.F Jᶜ) (t.tree.g J)))) := by
  rw [Finset.sum_filter]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Paid.sum (fun J _ => ?_)
  by_cases k : J = {i}
  · rw [k, ← rest_eq, ite_eq_left (Finset.mem_singleton_self _)]
    simp only [EE.pair, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Paid.sum (fun u _ => Paid.sum (fun l _ => ?_))
    convert (cancellation s h i a u l).paid using 1
    ring
  refine (mixed_extra s h i a k).add ?_
  split
  · exact tree_extra s h i a k ‹_›
  · rw [mul_zero, mul_zero]
    exact Paid.zero

variable [EE.Theory]

private theorem mixed_sum (s : t.strong) (h : t.Tx) (i : σ) (a) :
    Paid (10^6) (2 * (t.carrier * ∑ j, D j (t.rotor * (t.beam i).Q j (y a))) +
      t.step i a * (t.carrier * t.rotor * t.tree.action)) := by
  rw [mul_left_comm, Sector.divergence, ← mul_assoc, Sector.euler_action _ i, mul_add,
    ← add_assoc]
  refine (combine s h i a).add ?_
  rw [Finset.mul_sum]
  refine Paid.sum (fun j _ => ?_)
  rw [← D_step, mul_left_comm]
  exact (((t.sold_step i a).scale (t.tree.sold_flux i j)).paid_D s j).mono (by decide)

theorem mixed (s : t.strong) (h : t.Tx) (i : σ) (a) :
    Paid (10^6) (D 3 (t.zeta i (y a)) +
      t.half * (t.step i a * (t.carrier * t.rotor * t.tree.action))) := by
  have p := (mixed_sum s h i a).halve
  rw [mul_add, half_cancel, Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ 3),
    add_right_comm] at p
  rw [zeta, show t.carrier = fun _ => t.c.n from rfl, D_scale]
  apply (show ∀ {f g : t.R}, Paid (10^6) (f+g) → Paid (10^6) g → Paid (10^6) f from
    fun h k => by simpa using h.sub k) p
  exact Paid.sum (fun j m => (trans_Q h i j (y a) (Finset.mem_erase.mp m).1).mono (by decide))

end

/-! ## Add up the stresses -/

def readout (t : Test σ) (b a : Fin 4) : t.R :=
  t.rotor * t.lower (t.total Finset.univ) b a

def scalar (t : Test σ) : t.R :=
  t.rotor * EE.pair t.base (t.total Finset.univ)

def target (t : Test σ) (a b : Fin 2) : t.R :=
  t.half * t.imaginary * t.rotor * t.tree.action * t.inertia a b

theorem Wide.der_sum [ArcTheory] {ι : Type*} {s : Finset ι} {f : ι → t.R}
    (h : ∀ i ∈ s, Wide (f i)) (j) :
    D j (∑ i ∈ s, f i) = ∑ i ∈ s, D j (f i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact D_time (fun _ _ => 0) j
  | @insert i s ni ih =>
    have k := fun l (hl : l ∈ s) => h l (Finset.mem_insert_of_mem hl)
    rw [Finset.sum_insert ni, Finset.sum_insert ni, (h i (by simp)).der_add (.sum k), ih k]

section
variable [RecipeTheory] [FolioTheory] [Cal.ZoomTheory]

theorem readout_tx (h : t.Tx) (b a) :
    t.readout b a = t.rotor * t.lower (t.tree.F Finset.univ) b a +
      ∑ i, t.carrier * t.rotor * t.lower ((t.beam i).F Finset.univ) b a := by
  rw [readout, total_tx h, active_full]
  simp only [lower, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul, Matrix.sum_apply]
  simp only [← mul_assoc, mul_comm t.rotor t.carrier]

theorem scalar_tx (h : t.Tx) :
    t.scalar = t.rotor * EE.pair t.base (t.tree.F Finset.univ) +
      ∑ i, t.carrier * t.rotor * EE.pair t.base ((t.beam i).F Finset.univ) := by
  rw [scalar, total_tx h, active_full, EE.pair_add, EE.pair_smul, EE.pair_sum, mul_add,
    ← mul_assoc t.rotor, mul_comm t.rotor t.carrier, Finset.mul_sum]

end

section
variable [ArcTheory] [IntegrationTheory] [GenericTheory] [Solo.Theory] [Tree.Theory]
  [BuilderTheory] [FineTheory] [RecipeTheory] [FolioTheory]

theorem paid_lower (s : t.Sector) (b a) :
    Paid (10^6) (t.rotor * t.lower (s.F Finset.univ) b a) := by
  apply Sold.paid
  simp only [lower, Matrix.mul_apply, Finset.sum_mul]
  exact Sold.sum (fun _ _ => Sold.sum (fun _ _ =>
    (((t.base_common ..).sold.scale (s.sold_F ..)).times
      (t.base_common ..).sold).mono (by decide)))

variable [Cal.ZoomTheory]

theorem paid_readout (h : t.Tx) (b a) :
    Paid (10^6) (t.readout b a * t.carrier⁻¹) := by
  rw [readout_tx h, add_mul, Finset.sum_mul]
  refine ((paid_lower ..).times t.inv_common).add (Paid.sum (fun _ _ => ?_))
  rw [mul_assoc t.carrier t.rotor, mul_right_comm, carrier_inv, one_mul]
  exact paid_lower ..

theorem readout_wide (h : t.Tx) (b a) : Wide (t.readout b a) := by
  have w := t.carrier_wide.mul (paid_readout h b a).wide
  rwa [mul_left_comm, carrier_inv, mul_one] at w

variable [EE.Theory]

theorem paid_scalar (s : t.strong) (h : t.Tx) :
    Paid (10^6) t.scalar := by
  rw [scalar_tx h]
  refine Paid.add (Sold.paid ?_) (Paid.sum (fun i _ => beam_trace s i))
  exact Sold.sum (fun _ _ => Sold.sum (fun _ _ =>
    ((t.base_common ..).sold.scale (t.tree.sold_F ..)).mono (by decide)))

theorem paid_turn (s : t.strong) (h : t.Tx) (a b) :
    Paid (10^8 + 1) (D 3 (t.readout (y a) (y b)) - t.target a b) := by
  have p : Paid (10^8) (t.readout (y a) (y b) + ∑ i, t.velocity i b * t.zeta i (y a)) := by
    rw [readout_tx h, add_assoc, ← Finset.sum_add_distrib]
    exact ((paid_lower ..).mono (by decide)).add (Paid.sum (fun _ _ => beam_screen s ..))
  have w (i : σ) : Wide (t.velocity i b * t.zeta i (y a)) :=
    (t.velocity_common ..).wide.mul
      (t.carrier_wide.mul (t.rotor_wide.mul ((t.beam i).sold_Q ..).wide))
  have d := p.long s
  rw [(readout_wide h ..).der_add (.sum (fun _ _ => w _)), Wide.der_sum (fun _ _ => w _)] at d
  rw [← add_sub_add_right_eq_sub _ _
    (∑ i, D 3 (t.velocity i b * t.zeta i (y a)))]
  apply d.sub
  rw [target, inertia, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Paid.sum (fun i _ => ?_)
  rw [show D 3 (t.velocity i b * _) = _ from D_scale (t.b.v i b) 3 (t.zeta i (y a))]
  convert ((mixed s h i a).times (t.velocity_common i b)).mono
    (n := 10^8 + 1) (by decide) using 1
  unfold step velocity
  ring

end

/-! ## Averaging and conclusions -/

def mean (t : Test σ) : MF :=
  (t.L false).mean t.c - if t.Tx then (t.L true).mean t.c else 0

variable {z : K4}

omit [Fintype σ] in
theorem avg_entry {ι : Type} [Finite ι] (L : Lane σ) (f : K → Matrix ι ι KC) (i j) :
    L.avg f i j = L.avg (fun x => f x i j) :=
  map_integralZ _ _ (show Matrix ι ι KC →ₗ[K] KC from ⟨⟨fun A => A i j, fun _ _ => rfl⟩, fun _ _ => rfl⟩)

section
variable [FolioTheory]

theorem mean_eq (hz : z ∈ t.A) (a b) :
    diff (t.rotor * t.total Finset.univ a b) z = t.mean z a b := by
  have e (i) : (t.L i).mean t.c z a b =
      (t.L i).avg (fun r => (t.rotor * t.total Finset.univ a b) (t.pt i r z)) := by
    rw [Lane.mean, avg_entry]
    refine integralZ_congr (fun r hr => ?_)
    let x := t.pt i r z
    have p := x.to_total Finset.univ a b
    rw [show x.l = _ from l_pt (mask_mem hr) z, show x.z = z from z_pt hz ..] at p
    dsimp only
    rw [Matrix.smul_apply, p, smul_eq_mul, mul_assoc, inv_mul_cancel_left₀
      (pow_ne_zero _ t.scene.n.ne_zero)]
    rfl
  rw [diff_eq, mean]
  by_cases h : t.Tx <;> simp only [h, ↓reduceIte, Pi.sub_apply, Matrix.sub_apply, e]
  rfl

theorem stress_eq (hz : z ∈ t.A) (a b) :
    diff (t.readout a b) z = stress t.c t.mean z a b := by
  simp only [readout, stress, lower, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum,
    map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
  rw [mul_right_comm (t.c.m z _ _), ← mean_eq hz]
  refine diff_factor hz _ (fun x e => ?_)
  simp only [Pi.mul_apply, base, Matrix.of_apply, e]; ring

theorem trace_eq (hz : z ∈ t.A) :
    diff t.scalar z = trace t.c t.mean z := by
  simp only [scalar, trace, EE.pair, Finset.mul_sum, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
  rw [← mean_eq hz]
  refine diff_factor hz _ (fun x e => ?_)
  simp only [Pi.mul_apply, base, Matrix.of_apply, e]; ring

end

theorem diff_const (a : KC) (f : t.R) :
    diff ((fun _ => a) * f) z = a * diff f z :=
  congrFun (map_smul diff a f) z

theorem diff_carrier (f : t.R) :
    diff (t.carrier * f) z = t.c.n * diff f z := diff_const ..

section
variable [ArcTheory] [IntegrationTheory] [GenericTheory] [Solo.Theory] [Tree.Theory]
  [BuilderTheory] [FineTheory] [RecipeTheory] [FolioTheory]

private theorem calibrated_moment (h : t.Tx) (hz : z ∈ t.U) (a b) :
    Price (t.c.h / 4) (diff (t.target a b) z -
      kappa t.c t.b t.word z * (meanMoment t.c t.b t.word (t.L false) z a b -
        meanMoment t.c t.b t.word (t.L true) z a b)) := by
  let p : t.R := fun x => (t.tree.guide x).lagr Finset.univ
  let f := t.half * t.imaginary * t.rotor * p * t.inertia a b
  have e : diff f z = _ :=
    diff_eq_avg h (t.crop hz)
      (fun l => kappa t.c t.b t.word z * (pay t.word l z * moment t.c t.b l a b))
      (fun x u => by
        change EE.half * KC.I * t.rotor x * (t.tree.guide x).lagr Finset.univ * t.inertia a b x = _
        rw [half_eq, ← div_eq_inv_mul, x.calibration h (u.symm ▸ hz), inertia_eq, u, mul_assoc])
  simp only [Lane.avg, integralZ_factor, ← mul_sub] at e
  simp only [meanMoment, avg_entry, Matrix.smul_apply, smul_eq_mul]
  unfold Lane.avg
  rw [← e, ← Pi.sub_apply, ← map_sub, target]
  unfold f
  rw [← sub_mul, ← mul_sub]
  have q := t.tree.action_tag
  have l : Lift (t.tree.action - p) z :=
    (q.raw.wide.lift (t.crop hz)).sub (q.tape.lift hz)
  have w : Lift (t.half * t.imaginary * t.rotor) z :=
    ((Lift.const EE.half).mul (Lift.const KC.I)).mul (t.rotor_wide.lift (t.crop hz))
  refine (price_diff (p := t.E (10^6)) ((w.mul l).mul ((t.inertia_wide a b).lift (t.crop hz)))
    (t.crop hz) (fun x u => ?_)).mono (t.E_lower (by decide))
  have k : Price 0 KC.I := by zprice []
  exact ((((half_price.mul k).mul (rotor_exact x).price).mul (q.error x (u.symm ▸ hz))).mul
    (inertia_price h a b x)).mono (by price [t.tariff.p_lt_w, t.tariff.w_pos])

variable [Cal.ZoomTheory]

private theorem turn_eq (h : t.Tx) {s : K} (hs : axis s ∈ t.A) (a b) :
    diff (D 3 (t.readout (y a) (y b))) (axis s) = turn t.c t.mean s a b := by
  have w := readout_wide h (y a) (y b)
  rw [← w.swap_D hs]
  have d := hasDifZ_long (z := 0) (w.output.atZ hs)
  refine (d.congr (g := fun r => stress t.c t.mean (axis r) (y a) (y b)) ?_).difZ.symm
  refine ⟨t.c.p, fun r hr => stress_eq ?_ _ _⟩
  rw [← put_put 0 s r]
  exact t.stable hs (put_patch (by simpa [axis] using hr))

variable [EE.Theory]

theorem reading (s : t.strong) (h : t.Tx) {r} (hu : axis r ∈ t.U) :
    Reading t.c t.b t.word (t.L false) (t.L true) t.ε r := by
  have hz := t.crop hu
  have μ : (t.L false).mean t.c - (t.L true).mean t.c = t.mean := by rw [mean, ite_eq_left h]
  have fee : t.ε / 2 ≤ t.ε - t.C (10^8 + 1) := by price [t.tariff.p_pos, (t.pair h).large]
  have fee' := fee.trans (sub_le_sub_left (t.C_mono (show 10^6 ≤ 10^8 + 1 by decide)) _)
  constructor
  · intro a b
    rw [μ, ← stress_eq hz]
    have p := t.scene.n.price.mul (((paid_readout h a b).price (by decide) hu).mono fee')
    rwa [← diff_carrier, mul_left_comm, carrier_inv, mul_one] at p
  · rw [μ, ← trace_eq hz]
    exact ((paid_scalar s h).price (by decide) hu).mono fee'
  · intro a b
    have p := ((paid_turn s h a b).price (by decide) hu).mono fee
    rw [map_sub, Pi.sub_apply, turn_eq h hz] at p
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, μ,
      ← sub_add_sub_cancel _ (diff (t.target a b) (axis r))]
    exact p.add ((calibrated_moment h hu a b).mono
      (by price [t.ε_upper,t.tariff.wh,t.tariff.w_pos]))

end

private theorem paid_inv (h : ¬ t.Tx) (hu : z ∈ t.U)
    (p : Paid (10^8) (t.carrier * f)) :
    Price (t.c.N - 10^80 * t.c.p) (diff f z) := by
  have r := p.price (by decide) hu
  rw [diff_carrier, t.iso h] at r
  have a := t.inv_carrier.mul r
  rw [inv_mul_cancel_left₀ t.scene.n.ne_zero] at a
  exact a.mono (by price [t.tariff.g_lt_p,t.tariff.p_pos])

section
variable [ArcTheory] [IntegrationTheory] [GenericTheory] [Solo.Theory] [Tree.Theory]
  [BuilderTheory] [FineTheory] [RecipeTheory] [FolioTheory] [Cal.ZoomTheory] [EE.Theory]

theorem hold (s : t.strong) (h : ¬ t.Tx) (i : σ) (hu : z ∈ t.U) :
    Price (t.c.N - 10^80 * t.c.p) (trace t.c t.mean z) ∧
    Price (t.c.N - 10^80 * t.c.p) (tilt t.c (t.b.v i) t.mean z) := by
  constructor
  · rw [← trace_eq (t.crop hu)]
    apply paid_inv h hu
    rw [scalar, total_small h i, ← mul_assoc]
    exact (beam_trace s i).mono (by decide)
  · intro a b
    rw [tilt, Matrix.of_apply, ← stress_eq (t.crop hu), ← stress_eq (t.crop hu),
      ← diff_const, ← Pi.sub_apply, ← map_sub]
    apply paid_inv h hu
    rw [readout, readout, mul_left_comm (fun _ => t.b.v i b), ← mul_sub, ← mul_assoc,
      total_small h i]
    exact beam_tilt s i b (y a)

end

theorem Tag.sum {ι : Type*} {s : Finset ι} {f g : ι → t.R}
    (h : ∀ i ∈ s, Tag I m (f i) (g i)) : Tag I m (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Tag.zero
  | @insert i s ni ih =>
    rw [Finset.sum_insert ni, Finset.sum_insert ni]
    exact (h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))

theorem Tag.times {c : t.R} (h : Tag I m f g) (k : Common n c) :
    Tag I (m+n) (f*c) (g*c) := by
  simpa using h.mul k.tag (Finset.disjoint_empty_right I)

theorem Tag.times_left {c : t.R} (h : Tag I m f g) (k : Common n c) :
    Tag I (m+n) (c*f) (c*g) := by rw [mul_comm c f, mul_comm c g]; exact h.times k

section
variable [ArcTheory] [IntegrationTheory] [GenericTheory] [Solo.Theory] [Tree.Theory]
  [BuilderTheory] [FineTheory] [RecipeTheory] [FolioTheory] [Cal.ZoomTheory]

private def mirror (s : t.Sector) : Tree.M t.R :=
  t.lower (entries (fun x => (s.guide x).density Finset.univ))

omit [Cal.ZoomTheory] in
private theorem lower_tag (s : t.Sector) (a b) :
    Tag Finset.univ (10^5+1+1) (t.lower (s.F Finset.univ) a b) (mirror s a b) := by
  simp only [mirror, lower, Matrix.mul_apply, Finset.sum_mul]
  exact Tag.sum (fun _ _ => Tag.sum (fun _ _ =>
    ((s.density_tag ..).times_left (t.base_common ..)).times (t.base_common ..)))

private theorem mirror_price (h : ¬ t.Tx) (hu : z ∈ t.U) (i : σ) (a b) :
    Price (t.c.h / 4) (stress t.c t.mean z a b -
      diff (t.rotor * mirror (t.beam i) a b) z) := by
  have hz := t.crop hu
  rw [← stress_eq hz, readout, total_small h i, ← Pi.sub_apply, ← map_sub, ← mul_sub]
  have tag := lower_tag (t.beam i) a b
  have l := (t.rotor_wide.lift hz).mul ((tag.raw.wide.lift hz).sub (tag.tape.lift hu))
  exact (price_diff (p := t.E (10^5+1+1)) l hz (fun x e => by
    simpa only [zero_add] using! (rotor_exact x).price.mul (tag.error x (e.symm ▸ hu)))).mono
      (t.E_lower (by decide))

end

section
private theorem mirror_eval (s : t.Sector) (a b) (x : t.X) :
    t.rotor x * mirror s a b x =
      (t.c.m x.z * (t.rotor x • (s.guide x).density Finset.univ) * t.c.m x.z) a b := by
  rw [Matrix.mul_smul, Matrix.smul_mul]
  simp only [mirror, lower, Matrix.mul_apply, Finset.sum_apply, Pi.mul_apply]
  rfl

variable {t : Test (Fin 2)}
variable [ArcTheory] [IntegrationTheory] [GenericTheory] [Solo.Theory] [Tree.Theory]
  [BuilderTheory] [FineTheory] [RecipeTheory] [FolioTheory] [Cal.ZoomTheory]

theorem iso_read (hu : z ∈ t.U)
    {v} (hv : ∀ i, t.b.v i = v) (hw : t.b.refHz 0 ^ 2 = 1)
    (hp : ∀ x : t.X, x.z = z → ∀ i, x.l.input i x.z 1 = 0) :
    Price (t.c.h / 4) (stress t.c t.mean z -
      (-2 * meanPay 0 (t.L false) z) • Matrix.vecMulVec (t.c.mom v 1 z) (t.c.mom v 1 z)) := by
  have k : ¬ t.Tx := by unfold Tx; simp
  intro a b
  have e : diff (t.rotor * mirror (t.beam 0) a b) z =
      (-2 * meanPay 0 (t.L false) z) *
        Matrix.vecMulVec (t.c.mom v 1 z) (t.c.mom v 1 z) a b := by
    simp only [diff_eq, ite_eq_right k, sub_zero]
    rw [mul_comm (-2 * _), meanPay, Lane.avg, Lane.avg,
      ← integralZ_factor, ← integralZ_factor]
    refine integralZ_congr (fun r hr => ?_)
    have he := z_pt (t.crop hu) false r
    rw [Pi.mul_apply, mirror_eval, (t.pt false r z).calibration_iso (hp _ he) hv hw, he,
      l_pt (mask_mem hr), Matrix.smul_apply, smul_eq_mul, mul_comm]
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, ← e]
  exact mirror_price k hu 0 a b

end

end Test

end

section
open Solo ZoomCalc

theorem theory [ArcTheory] [IntegrationTheory] [GenericTheory] [Solo.Theory] [Tree.Theory]
    [BuilderTheory] [FineTheory] [RecipeTheory] [FolioTheory] [Cal.ZoomTheory] [EE.Theory] :
    StressTheory where
  transaction {_ σ _ c b w A L R ε} h {s} hs := by
    let t : Test σ := {
      c := c
      b := b
      word := w
      L := fun i => if i then R else L
      good := fun
        | false => h.left.rich.good
        | true => h.right.rich.good
      ε := ε
      A := A
      U := A ∩ Set.range axis
      sub := h.aperture.quiet.sub
      stable := h.aperture.stable
      anchor := axis s
      root := ⟨hs, s, rfl⟩
      crop := Set.inter_subset_left
      taper := fun _ hz => h.aperture.quiet.taper hz.1
      strong := True
      longitudinal := by
        rintro _ _ ⟨hz,u,rfl⟩ v hv
        exact ⟨h.aperture.stable hz (put_patch hv), v, (put_put ..).symm⟩
      quiet := fun _ => h.aperture.quiet
      flat := fun _ => fun
        | false => h.left.flat
        | true => h.right.flat
      pair := fun _ => h
      ruling := fun _ _ => Iff.rfl
      iso := fun e => (e h.size).elim
    }
    exact Test.reading (t := t) trivial h.size (r := s) t.root
  iso {_ c b v L} h {z} hz ht hp := by
    let t : Test (Fin 2) := {
      c := c
      b := b
      word := 0
      L := fun _ => L
      good := fun _ => h.good
      ε := -c.g
      A := c.D
      U := {z}
      sub := Set.Subset.rfl
      stable := h.good.scene.slab.stable.mono le_rfl h.good.scene.tariff.g_lt_p.le
      anchor := z
      root := rfl
      crop := Set.singleton_subset_iff.mpr hz
      taper := by simpa using ht
      strong := False
      longitudinal := False.elim
      quiet := False.elim
      flat := False.elim
      pair := by simp
      ruling := by simp
      iso := fun _ => rfl
    }
    have k := Test.iso_read (t := t) (z := z) t.root h.velocity h.hz
      (fun x e i => by rw [e]; exact hp x.r x.hr i)
    rw [Test.mean, ite_eq_right (by unfold Test.Tx; simp), sub_zero] at k
    exact k
  hold {_ c b v L} h {A} ha hf {s} hs := by
    let t : Test (Fin 2) := {
      c := c
      b := b
      word := 0
      L := fun _ => L
      good := fun _ => h.good
      ε := -c.g
      A := A
      U := A
      sub := ha.quiet.sub
      stable := ha.stable
      anchor := axis s
      root := hs
      crop := Set.Subset.rfl
      taper := ha.quiet.taper
      strong := True
      longitudinal := fun _ _ hz _ hu => ha.stable hz (put_patch hu)
      quiet := fun _ => ha.quiet
      flat := fun _ _ => hf
      pair := by simp
      ruling := by simp
      iso := fun _ => rfl
    }
    have e : ¬ t.Tx := by unfold Test.Tx; simp
    have k := Test.hold (t := t) trivial e 0 t.root
    rw [Test.mean, ite_eq_right e, sub_zero, show t.b.v 0 = v from h.velocity _] at k
    exact k

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Dict.Stress.theory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict.Stress
