module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.Principal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.FirstLPTemper
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.FirstLPBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.FirstLPAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Core -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Mat.FirstMatEntry

-- internal

/-!
# Basic mapping properties of matrix-symbol operators

Lifting scalar results (LP) to entrywise quantization, on fields of
4-by-4 matrices (symmetry not required). Recall: pairs of indices (`IX`)
label components of the input/output. Operator symbol is a function
of position and dimensionless frequency (`Loc`) with values in `Staff`
(square matrix indexed by `IX`).

* First, ordinary-world identities. `GridBd` (a polynomial bound with
  continuity) and enough regularity (`Ready`) give additivity/subtractivity
  in symbol and input; scalar laws and preservation of symmetry under
  `Commutes` are more direct.
* Then, estimates under symbolic control (`Regime.S`; asymptotic via
  a general gauge). Apply scalar results entrywise, recombining costs
  (`LimitCost`); for the composition bound this also entails justifying
  distributing across finite sums.

No energy estimates or polarization here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve

set_option autoImplicit false

public section
noncomputable section

open scoped Matrix.Norms.Elementwise

section

variable {k : ℕ} {m n C D s : ℝ} {a b : Loc → Staff} {f g : Met}

/-- Entrywise polynomial growth, for continuity and linearity. -/
@[expose] def GridBd (m C : ℝ) (a : Loc → Staff) : Prop :=
  ∀ i j, DSS.Temper m C (PDO.entry a i j)

-- begin internal

private abbrev elt (i : IX) (f : Met) : X 4 → ℝ := fun x => f x i.1 i.2

private theorem field_has (hf : Gear.Has k s f) (i : IX) : DSS.Has k s (elt i f) :=
  hf.2.clm (Mat.getCLM i)

private theorem elt_op (a : Loc → Staff) (f : Met) (i : IX) :
    elt i (op a f) = ∑ j, DSS.op (PDO.entry a i j) (elt j f) := by
  funext x
  rw [Finset.sum_apply]
  rfl

private theorem ext {f g : Met} (h : ∀ i, elt i f = elt i g) : f = g := by
  funext x p q
  exact congrFun (h (p, q)) x

private theorem temp_mono {a : Loc → ℂ} (ha : DSS.Temper m C a)
    (hm : m ≤ n) (hc : C ≤ D) :
    DSS.Temper n D a := by
  refine ⟨ha.cont, ?_⟩
  intro z hz
  have hp := Torus.br_pos z.2
  have h := ha.bound z hz
  have hC := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h) (Real.rpow_pos_of_pos hp _)
  exact h.trans (mul_le_mul hc (Real.rpow_le_rpow_of_exponent_le (Torus.one_le_br _) hm)
    (Real.rpow_nonneg hp.le _) (hC.trans hc))

-- end internal

theorem GridBd.mono (ha : GridBd m C a) (hm : m ≤ n) (hc : C ≤ D) : GridBd n D a := /-impl-/
  fun i j => temp_mono (ha i j) hm hc

theorem GridBd.op_add (ha : GridBd m C a) (hs : DSS.Ready 4 m s)
    (hf : Gear.Has k s f) (hg : Gear.Has k s g) :
    op a (f+g) = op a f + op a g := /-impl-/ by
  apply ext
  intro i
  change _ = elt i (op a f) + elt i (op a g)
  rw [elt_op, elt_op, elt_op, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ =>
    (ha i j).op_add hs (field_has hf j) (field_has hg j)

theorem GridBd.op_sub (ha : GridBd m C a) (hs : DSS.Ready 4 m s)
    (hf : Gear.Has k s f) (hg : Gear.Has k s g) :
    op a (f-g) = op a f - op a g := /-impl-/ by
  apply ext
  intro i
  change _ = elt i (op a f) - elt i (op a g)
  rw [elt_op, elt_op, elt_op, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ =>
    (ha i j).op_sub hs (field_has hf j) (field_has hg j)

theorem GridBd.add_op (ha : GridBd m C a) (hb : GridBd m D b)
    (hs : DSS.Ready 4 m s) (hf : Gear.Has k s f) :
    op (a+b) f = op a f + op b f := /-impl-/ by
  apply ext
  intro i
  change _ = elt i (op a f) + elt i (op b f)
  rw [elt_op, elt_op, elt_op, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ =>
    (ha i j).add_op (hb i j) hs (field_has hf j)

theorem GridBd.sub_op (ha : GridBd m C a) (hb : GridBd m D b)
    (hs : DSS.Ready 4 m s) (hf : Gear.Has k s f) :
    op (a-b) f = op a f - op b f := /-impl-/ by
  apply ext
  intro i
  change _ = elt i (op a f) - elt i (op b f)
  rw [elt_op, elt_op, elt_op, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ =>
    (ha i j).sub_op (hb i j) hs (field_has hf j)

theorem op_smul (a : Loc → Staff) (c : ℝ) (f : Met) :
    op a (c • f) = c • op a f := /-impl-/ by
  apply ext
  intro i
  change _ = c • elt i (op a f)
  rw [elt_op, elt_op, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => DSS.op_smul_right (PDO.entry a i j) c (elt j f)

theorem smul_op (a : Loc → Staff) (c : ℝ) (f : Met) :
    op (c • a) f = c • op a f := /-impl-/ by
  apply ext
  intro i
  change _ = c • elt i (op a f)
  rw [elt_op, elt_op, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => DSS.op_smul_left (PDO.entry a i j) c (elt j f)

theorem op_congr (h : ∀ z, z.1 ≠ 0 → a z = b z) : op a = op b := /-impl-/ by
  funext v
  apply ext
  intro i
  rw [elt_op, elt_op]
  refine Finset.sum_congr rfl fun j _ => DSS.op_sym_congr _ (fun z hz => ?_)
  unfold PDO.entry
  rw [h z hz]

theorem op_symm (h : ∀ z, z.1 ≠ 0 → Commutes (a z))
    (hf : f.Symm) : (op a f).Symm := /-impl-/ by
  have hs (j : IX) : elt j.swap f = elt j f :=
    funext fun x => hf x _ _
  have he (i : IX) : elt i (op a f) = elt i.swap (op a f) := by
    rw [elt_op, elt_op, ← (Equiv.prodComm _ _).sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    change DSS.op _ (elt j.swap f) = _
    rw [hs]
    exact DSS.op_sym_congr _ (fun z hz => (h z hz i j).symm)
  exact fun x i j => congrFun (he (i, j)) x

/-- Multiples of identity: agreement with scalar-symbol quantization on `Met`. -/
theorem op_scalar {p : Loc → ℂ} (hp : DSS.Temper m C p)
    (hs : DSS.Ready 4 m s) (hf : Gear.Has k s f) :
    op (fun z => p z • (1 : Staff)) f = DSS.op p f := /-impl-/ by
  apply ext
  intro i
  rw [elt_op, Finset.sum_eq_single i]
  · have : PDO.entry (fun z => p z • (1 : Staff)) i i = p := by
      funext z
      simp [PDO.entry]
    rw [this]
    exact hp.op_clm hs hf.2 (Mat.getCLM i)
  · intro j _ h
    have : PDO.entry (fun z => p z • (1 : Staff)) i j = 0 := by
      funext z
      simp [PDO.entry, Ne.symm h]
    rw [this, DSS.op_zero_left]
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem scalar_symm {p : Loc → ℂ} (hp : DSS.Temper m C p)
    (hs : DSS.Ready 4 m s) (hf : Has k s f) :
    Met.Symm (DSS.op p f) := /-impl-/ by
  rw [← op_scalar hp hs hf.2]
  refine op_symm (fun _ _ _ _ => ?_) hf.1
  simp [Matrix.one_apply, Prod.swap_eq_iff_eq_swap]

open Filter
open scoped Topology

/-- Continuity (pointwise convergence of symbols and inputs, with bounds). -/
theorem op_tendsto {α : Type} (l : Filter α) [l.IsCountablyGenerated]
    {b : α → Loc → Staff} {g : α → Met} (hk : 0 < k)
    (hs : DSS.Ready 4 m s)
    (ha : ∀ z, z.1 ≠ 0 → Tendsto (fun i => b i z) l (𝓝 (a z)))
    (hf : Tendsto g l (𝓝 f))
    (hb : ∀ᶠ i in l, GridBd m C (b i))
    (hg : ∀ᶠ i in l, Gear.Bd k s (g i) D) :
    Tendsto (fun i => op (b i) (g i)) l (𝓝 (op a f)) := /-impl-/ by
  have h (i j : IX) :
      Tendsto (fun n => DSS.op (PDO.entry (b n) i j) (elt j (g n))) l
        (𝓝 (DSS.op (PDO.entry a i j) (elt j f))) := by
    refine DSS.op_tendsto l hs ?_ ?_ (hb.mono fun _ h => h i j) ?_
    · intro x hx ξ
      exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (ha (x, ξ) hx) i) j
    · intro x _
      exact (Mat.getCLM j).continuous.continuousAt.tendsto.comp (tendsto_pi_nhds.mp hf x)
    · refine ⟨‖Mat.getCLM j‖ * D, hg.mono fun n h => ?_⟩
      have bd : DSS.Bd k s (g n) D := ⟨h.1.2, h.2⟩
      exact (bd.clm (Mat.getCLM j)).ub hk
  apply tendsto_pi_nhds.mpr
  intro x
  exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
    tendsto_finsetSum _ (fun p _ => tendsto_pi_nhds.mp (h (i, j) p) x)

end

variable {r : DSS.Regime} {k : ℋ ℕ} {m n s t p q : ℝ}
  {c d c' d' : ℋ ℝ} {a b : ℋ (Loc → Staff)} {f : ℋ Met}

-- begin internal

private theorem entry_S (ha : r.S m c a) (i j : IX) :
    r.S m c (PDO.entry a i j) :=
  (ha.apply i).apply j

-- end internal

theorem symbol_growth (ha : r.S m c a) :
    ∃ C : ℋ ℝ, r.g.Dom C c ∧ Ev (GridBd m C a) := /-impl-/ by
  choose C hC ht using fun z : IX × IX => (entry_S ha z.1 z.2).temper
  refine ⟨∑ z, |C z|, Gauge.Dom.sum _ (fun i _ => (hC i).abs_left), ?_⟩
  unfold GridBd
  simp only [Ev.forall_finite]
  intro i j
  evt [ht (i, j)] with h
  exact temp_mono h le_rfl ((le_abs_self (C (i, j))).trans
    (Finset.single_le_sum (f := fun z => |C z|) (fun _ _ => abs_nonneg _) (Finset.mem_univ (i, j))))

-- begin internal

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {v w : ℋ (X 4 → E)} {g : Gauge}

private structure LimitCost (g : Gauge) (k : ℋ ℕ) (t : ℝ)
    (v : ℋ (X 4 → E)) (c : ℋ ℝ) : Prop where
  has : Ev (DSS.Has k t v)
  dom : g.Dom (DSS.hnorm k t v) c

private theorem of_bd (h : Ev (DSS.Bd k t v d)) (hc : g.Dom d c) :
    LimitCost g k t v c := by
  refine ⟨h.mono (fun h => h.1), hc.mono_left ?_⟩
  evt [h]
  rw [Real.norm_of_nonneg (DSS.hnorm_nonneg ..)]
  exact h.2.trans (le_abs_self _)

private theorem LimitCost.clm (hv : LimitCost g k t v c) (L : E →L[ℝ] F) :
    LimitCost g k t (fun x => L (v x)) c :=
  of_bd (hv.has.mono fun h => h.bd.clm L) (hv.dom.const_mul _)

private theorem LimitCost.congr (hv : LimitCost g k t v c) (h : Ev (v = w)) :
    LimitCost g k t w c := by
  apply of_bd _ hv.dom
  evt [hv.has, h] with hv h
  rw [← h]
  exact hv.bd

private theorem LimitCost.sum {ι : Type} [Fintype ι] {f : ℋ (ι → X 4 → E)}
    (h : ∀ i : ι, LimitCost g k t (f i) c) :
    LimitCost g k t (∑ i, f i) c := by
  apply of_bd _ (Gauge.Dom.sum Finset.univ fun i _ => (h i).dom)
  have h : Ev (∀ i, DSS.Has k t (f i)) := Ev.forall_finite.mpr fun i => (h i).has
  exact h.mono fun h => DSS.bd_sum fun i _ => (h i).bd

end

private theorem combine {g : Gauge} (h : ∀ i : IX, LimitCost g k t (elt i f) c)
    (hz : Ev (f 0 = 0)) :
    Ev (Gear.Has k t f) ∧ g.Dom (Mn k t f) c := by
  have H := (LimitCost.sum fun i => (h i).clm (Mat.putCLM i)).congr (w := f) (by
    evt []
    funext x
    rw [Finset.sum_apply]
    exact Mat.sum_put_get (f x))
  exact ⟨hz.and H.has, H.dom⟩

private theorem project (hf : Ev (Gear.Has k t f)) (g : Gauge) (i : IX) :
    g.Dom (DSS.hnorm k t (elt i f)) (Mn k t f) := by
  have h : LimitCost g k t f (Mn k t f) := ⟨hf.mono (fun h => h.2), .refl⟩
  exact (h.clm (Mat.getCLM i)).dom

private theorem origin (a : Loc → Staff) (f : Met) : op a f 0 = 0 := by
  funext i j
  simp [op, DSS.op_zero]

private theorem phase (h : Ev (Reality k a)) (i j : IX) :
    Ev (DSS.realSym (PDO.entry a i j)) ∧ Ev (DSS.echoSym k (PDO.entry a i j)) :=
  Ev.and_iff.mp (h.mono fun h => h i j)

-- end internal

/-- Sobolev mapping estimate at order `m`. Allows also being in another symbol
class (order `p`) to justify pointwise action on the input. -/
theorem op_bound_of (ha : r.S m c a) (ra : Ev (Reality k a))
    (hp : r.S p c' a) (hs : DSS.Ready 4 p s)
    (hf : Ev (Gear.Has k s f)) (ht : Ev (Gear.Has k t f)) :
    Ev (Gear.Has k (t-m) (op a f)) ∧
    r.g.Dom (Mn k (t-m) (op a f)) (c * Mn k t f) := /-impl-/ by
  apply combine _ (.all (origin ..))
  intro i
  apply (LimitCost.sum (f := fun j => DSS.op (PDO.entry a i j) (elt j f)) ?_).congr
    (.all (elt_op _ _ i).symm)
  intro j
  obtain ⟨re, echo⟩ := phase ra i j
  obtain ⟨reg, dom⟩ := (entry_S ha i j).bound_of re echo (entry_S hp i j) hs
    (hf.mono fun h => field_has h j) (ht.mono fun h => field_has h j)
  exact ⟨reg, dom.trans ((project ht r.g j).mul_left c)⟩

theorem op_bound (ha : r.S m c a) (ra : Ev (Reality k a))
    (hs : DSS.Ready 4 m s)
    (hf : Ev (Gear.Has k s f)) (ht : Ev (Gear.Has k t f)) :
    Ev (Gear.Has k (t-m) (op a f)) ∧
    r.g.Dom (Mn k (t-m) (op a f)) (c * Mn k t f) := /-impl-/
  op_bound_of ha ra ha hs hf ht

-- begin internal

open PDO (entry)

private theorem comp_eq
    (ha : r.S p c' a) (hb : r.S q d' b)
    (rb : Ev (Reality k b))
    (hs : DSS.Ready 4 q s) (hs' : DSS.Ready 4 p (s-q))
    (hf : Ev (Gear.Has k s f))
    (i : IX) :
    Ev (elt i (op a (op b f)) =
      ∑ j, ∑ l, DSS.op (entry a i j) (DSS.op (entry b j l) (elt l f))) := by
  have reg : Ev (∀ j l, DSS.Has k (s-q) (DSS.op (entry b j l) (elt l f))) := by
    simp only [Ev.forall_finite]
    intro j l
    have hv := hf.mono fun h => field_has h l
    obtain ⟨re, echo⟩ := phase rb j l
    exact ((entry_S hb j l).bound re echo hs hv hv).1
  obtain ⟨_, -, bd⟩ := symbol_growth ha
  evt [reg, bd]
  rw [elt_op]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [elt_op]
  exact (bd i j).op_sum hs' (reg j)

private theorem mul_eq
    (ha : r.S p c' a) (hb : r.S q d' b)
    (hs : DSS.Ready 4 q s) (hs' : DSS.Ready 4 p (s-q))
    (hf : Ev (Gear.Has k s f))
    (i : IX) :
    Ev (elt i (op (a*b) f) =
      ∑ j, ∑ l, DSS.op (entry a i j * entry b j l) (elt l f)) := by
  have h : DSS.Ready 4 (p+q) s := by
    unfold DSS.Ready at hs hs' ⊢
    rw [add_max, max_le_iff] at hs hs' ⊢
    constructor
    · linarith only [hs'.1]
    · exact hs.2
  have hp : Ev (∀ l j, ∃ m C,
      DSS.Temper m C (entry a i j * entry b j l) ∧ DSS.Ready 4 m s) := by
    simp only [Ev.forall_finite]
    intro l j
    obtain ⟨_, -, t⟩ := ((entry_S ha i j).mul (entry_S hb j l)).temper
    exact t.mono fun t => ⟨_, _, t, h⟩
  evt [hp, hf]
  rw [elt_op, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  have eq : entry (a*b) i l = ∑ j, entry a i j * entry b j l := by
    funext z
    rw [Finset.sum_apply]
    rfl
  rw [eq, DSS.Temper.sum_op (hp l) (field_has hf l)]

-- end internal

/-- Leading-order composition: difference from pointwise product rule gains `ρ - δ`. -/
theorem comp_bound (ha : r.S m c a) (hb : r.S n d b)
    (ra : Ev (Reality k a)) (rb : Ev (Reality k b))
    (hp : r.S p c' a) (hq : r.S q d' b)
    (hs : DSS.Ready 4 q s) (hs' : DSS.Ready 4 p (s-q))
    (hf : Ev (Gear.Has k s f)) (ht : Ev (Gear.Has k t f)) :
    let u := t - (m+n-(r.ρ-r.δ))
    Ev (Gear.Has k u (op a (op b f) - op (a*b) f)) ∧
    r.g.Dom (Mn k u (op a (op b f) - op (a*b) f)) (c*d*Mn k t f) := /-impl-/ by
  intro u
  apply combine
  · intro i
    have cost (j l : IX) : LimitCost r.g k u
        (DSS.op (entry a i j) (DSS.op (entry b j l) (elt l f))
          - DSS.op (entry a i j * entry b j l) (elt l f)) (c*d*Mn k t f) := by
      obtain ⟨ar, ae⟩ := phase ra i j
      obtain ⟨br, be⟩ := phase rb j l
      obtain ⟨reg, dom⟩ := (entry_S ha i j).comp_bound (entry_S hb j l) ar br ae be
        (entry_S hp i j) (entry_S hq j l) hs hs'
        (hf.mono fun h => field_has h l) (ht.mono fun h => field_has h l)
      exact ⟨reg, dom.trans ((project ht r.g l).mul_left _)⟩
    apply (LimitCost.sum fun j => LimitCost.sum (cost j)).congr
    evt [comp_eq hp hq rb hs hs' hf i, mul_eq hp hq hs hs' hf i] with cmp mul
    simp only [Finset.sum_sub_distrib, ← cmp, ← mul]
    rfl
  · evt []
    rw [Pi.sub_apply, origin, origin, sub_zero]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve
