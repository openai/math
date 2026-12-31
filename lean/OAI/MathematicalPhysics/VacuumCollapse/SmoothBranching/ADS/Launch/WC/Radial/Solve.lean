module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC.Radial.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC.Radial.Cone
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps

/-!
# Conic march: solving with lower terms

Picard scheme on the fast weight scale. We don't ask that input errors
or lower terms be small; instead smallness comes from the ray integration
when using high decay order. Temporary cutoffs at the ends of the annulus
avoid singular products outside the open annulus; they are invisible
in the equation on the goal region in the limit.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC.Radial

set_option autoImplicit false
noncomputable section

section

open Constraint Filter Side Ultra
open Set hiding center
open scoped ContDiff Matrix.Norms.Elementwise Real Topology
open scoped FastInstances FastInstances.Normed

/-! ## Nonlinear lower term on rescaled jets -/

variable {k : ℕ} {A : Hy ℝ}

section
variable {F G : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {g : F → G} {f v : Hy (X → F)}

theorem chord_cd (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (chord g) :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    contDiffAt_chord (fun _ _ => hg.contDiffAt.of_le (by simp)) (by simp)

theorem chord_eq [CompleteSpace G] (hg : ContDiff ℝ ∞ g) (x y) :
    g x - g y = chord g (x,y) (x-y) :=
  (chord_apply_sub (fun _ _ => hg.contDiffAt.of_le (by simp))).symm

variable [FiniteDimensional ℝ F]

theorem j_lip [CompleteSpace G] (hg : ContDiff ℝ ∞ g)
    (hf : J k 1 f) (hv : J k 1 v) (h : J k A (fun z => f z - v z)) :
    J k A (fun z => g (f z) - g (v z)) := by
  have hp : J k 1 (fun z => (f z, v z)) := hf.prodMk hv
  exact (((hp.std (chord_cd hg)).clm_apply h (.const _)).mono
    (.of_ev_eq (.of_forall (one_mul _)))).congr (.of_forall (.of_forall fun _ => chord_eq hg ..))

/-- If only the top derivative is not unit-bounded, pay for it
linearly. -/
theorem j_large (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hf : J k A f) (ha : 1 ≲[Budget.base] A) (hlo : ∀ j : ℕ, j < k → J j 1 f) :
    J k A (fun z => g (f z)) := by
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hg.continuous
  have hb : ‖g (f 0)‖ ≲[Budget.base] A :=
    .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (hC _))) (.trans (.const C) ha)
  cases k with
  | zero =>
    exact .of_order_zero (hf.cd.mono fun h =>
      (hg.contDiffAt.of_le (by simp)).comp 0 h) hb
  | succ k =>
    have hd := (hlo k (by omega)).std (hg.fderiv_right (by simp))
    have hh := (hd.bilinear (ContinuousLinearMap.compL ..) hf.fderiv (.const k)).mono
      (.of_ev_eq (.of_forall (one_mul _)))
    refine hh.of_hasFDerivAt hb (hf.cd.mono fun h => ?_)
    exact (h.eventually (by simp)).mono fun y hy =>
      (hg.differentiable (by simp) _).hasFDerivAt.comp y
        (hy.differentiableAt (by simp)).hasFDerivAt

end

variable {s : Side} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Φ : Lower E}

structure Shape (Φ : Lower E) : Prop where
  cd : ContDiff ℝ ∞ Φ
  supp : HasCompactSupport Φ
  van : ∀ p, Φ (p, 0) = 0

namespace Shape
variable [FiniteDimensional ℝ E] {p q : Hy (X → ℝ × E)} {v u : Hy (X → Change.Jet)}

theorem dv (h : Shape Φ) (hp : J k 1 p) (hv : J k 1 v) (hu : J k 1 u)
    (hd : J k A (fun z => v z - u z)) :
    J k A (fun z => Φ (p z, v z) - Φ (p z, u z)) :=
  j_lip h.cd (hp.prodMk hv) (hp.prodMk hu) ((JetAt.zero.prodMk hd).congr
    (.of_forall (.of_forall fun _ => Prod.ext (sub_self _) rfl)))

/-- The term vanishes when v=0, so takes the decay weight priced
to v; only need separate unit bounds through order k-1. -/
theorem tame (h : Shape Φ) (hp : J k 1 p) (hv : J k A v)
    (hlo : ∀ j : ℕ, j < k → J j 1 v) :
    J k A (fun z => Φ (p z, v z)) := by
  by_cases ha : Ev (|A| ≤ |(1:ℝ)|)
  · refine (h.dv hp (hv.mono (.of_abs_le ha)) JetAt.zero
      (hv.congr (.of_forall (.of_forall fun _ => sub_zero _)))).congr
      (.of_forall (.of_forall fun _ => ?_))
    dsimp only; rw [h.van, sub_zero]
  · have hb : 1 ≲[Budget.base] A := .of_abs_le ((ev_not.mpr ha).mono fun h => (lt_of_not_ge h).le)
    exact j_large h.cd h.supp ((hp.mono hb).prodMk hv) hb fun j hj =>
      (hp.of_le (.of_forall hj.le)).prodMk (hlo j hj)

/-- Varying the coefficients: charge both the price of the variation
and the decay weight. -/
theorem dp (h : Shape Φ) (hp : J k 1 p) (hq : J k 1 q) (hv : J k 1 v)
    {D : Hy ℝ} (hd : J k A (fun z => p z - q z)) (hv' : J k D v) :
    J k (A * D) (fun z => Φ (p z, v z) - Φ (q z, v z)) := by
  let F (x : (ℝ × E) × Change.Jet) := chord Φ (x, (x.1, 0))
  have hc : ContDiff ℝ ∞ F :=
    (chord_cd h.cd).comp (contDiff_id.prodMk (contDiff_fst.prodMk contDiff_const))
  have he x y : Φ (x,y) = F (x,y) (0,y) := by
    simpa only [F, h.van, sub_zero, Prod.mk_sub_mk, sub_self] using chord_eq h.cd (x,y) (x,0)
  have hf := j_lip hc (hp.prodMk hv) (hq.prodMk hv)
    ((hd.prodMk JetAt.zero).congr (.of_forall (.of_forall fun _ => Prod.ext rfl (sub_self _))))
  refine (hf.clm_apply (JetAt.zero.prodMk hv') (.const _)).congr (.of_forall (.of_forall fun z => ?_))
  exact congrArg₂ (· - ·) (he ..) (he ..)

end Shape

/-! ## Cutoff Picard iterates -/

def par (s : Side) (a : X → E) (x : X) := (s.w x, a x)

def lower (s : Side) (Φ : Lower E) (a : X → E) (r : Source) : Source :=
  fun x => Φ (par s a x, B s r x)

def it (s : Side) (Φ : Lower E) (m : ℕ) (a : X → E) (f : Source) : ℕ → Source
  | 0 => 0
  | i+1 => mask s m (f - lower s Φ a (it s Φ m a f i))

/-- The approximate solution, with both cutoffs, at diagonal depth. -/
def approx (s : Side) (Φ : Lower E) (m : ℕ) (a : X → E) (f : Source) : Pair :=
  mask s m (T s (it s Φ m a f m))

section
variable {a a' : X → E} {f f' : Source}

theorem Shape.iter_cool (h : Shape Φ) (hg : Good s a f) (m i) : Cool s (it s Φ m a f i) := by
  induction i with
  | zero => exact .zero
  | succ i ih =>
    refine .of_mask _ fun x hx => (hg.cd_f x hx.mem).sub ?_
    exact h.cd.contDiffAt.comp x
      (((cd_w s hx.nz).prodMk (hg.cd x hx.mem)).prodMk (ih.cb hx))

theorem Shape.app_cool (h : Shape Φ) (hg : Good s a f) (m) :
    Cool s (approx s Φ m a f) :=
  .of_mask _ fun _ _ => (h.iter_cool hg m m).ct.contDiffAt

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem app_symm (s) (Φ : Lower E) (m a f) : IsSymm (approx s Φ m a f) := fun x =>
  ((T_symm s (it s Φ m a f m)).smul (ρ s m x)) x

theorem Shape.app_eq (h : Shape Φ) (hg : Good s a f) (hg' : Good s a' f')
    {r : ℝ} (ha : EqOn a a' (s.D ∩ {x | s.w x < r}))
    (hf : EqOn f f' (s.D ∩ {x | s.w x < r})) (m) :
    EqOn (approx s Φ m a f) (approx s Φ m a' f') {x | s.w x < r} := by
  have h₀ := h.iter_cool hg m
  have h₁ := h.iter_cool hg' m
  have he (i) : EqOn (it s Φ m a f i) (it s Φ m a' f' i) (zone s r) := by
    induction i with
    | zero => intro _ _; rfl
    | succ i ih =>
      intro x hx
      have hx' : x ∈ s.D ∩ {x | s.w x < r} := ⟨hx.1.mem, hx.2⟩
      simp only [it, mask, Pi.sub_apply, lower, par, ha hx', hf hx',
        (h₀ i).b_eq (h₁ i) ih hx]
  intro x hx
  by_cases hp : Pt s x
  · exact congrArg (ρ s m x • ·) ((h₀ m).t_eq (h₁ m) (he m) ⟨hp,hx⟩)
  · exact ((h.app_cool hg m).off hp).eq_of_nhds.trans
      ((h.app_cool hg' m).off hp).eq_of_nhds.symm

theorem Shape.app_zero (h : Shape Φ) (s m a) : approx s Φ m a 0 = 0 := by
  have hz i : it s Φ m a 0 i = 0 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      funext x
      simp [it, ih, mask, lower, B_zero, h.van]
  funext x
  simp [approx, hz, T_zero, mask]

end

/-! ## The three Picard estimates

* `fast_it`: each iterate is Fast at unit price. Induct on jet order;
  smaller orders stay bounded so that `tame` applies. Use linear gain
  on the iterate contribution; forcing in `propagate` is the term f
  with cutoff.
* `improves`: each step difference is Fast with geometrically
  decreasing price. No forcing after the initial value.
* `varies`: differences from changing the inputs are Fast with price
  of input changes. Forcing has two parts – change in f, and change
  in the lower term by coefficient variation (`dp`), both with cutoff.

`estimate` and `difference` transfer to approximate solutions.
-/

section
variable {a a' : Hy (X → E)} {f f' : Hy Source}

theorem Shape.cool_it (h : Shape Φ) (hg : Controlled s a f) (m i : Hy ℕ) :
    Ev (Cool s (it s Φ m a f i)) :=
  hg.good.mono fun g => h.iter_cool g m i

theorem par_j (hg : Controlled s a f) {x : Hy X} (hx : Spot s x) :
    J k 1 (roll s x (par s a)) :=
  (hx.jw.mono hx.small).prodMk (hx.rolled (hg.bound _ hx.mem k))

variable [FiniteDimensional ℝ E]

theorem Shape.fast_it (h : Shape Φ) (hg : Controlled s a f) (m i : Hy ℕ) :
    Fast s k 1 (it s Φ m a f i) := by
  induction k using Nat.strong_induction_on generalizing i with
  | h k ih =>
    have hf : Fast s k 1 f := hg.bound_f.fast (hg.good.mono Good.flat)
    refine propagate (fun _ => 1) (it s Φ m a f) (fun _ => mask s m f)
      (.of_forall (by intro _ _; norm_num)) Fast.zero (fun _ => hf.cut m) ?_ i
    intro n l C hp
    have hc := h.cool_it hg m l
    have hb := (system_gain hc hp).1
    have hd : Paid s k (k+n+3) (C / (n+2)) (lower s Φ a (it s Φ m a f l)) :=
      fun x hx => h.tame (par_j hg hx) (hb x hx)
        (fun j hj => (system_fast hc (ih j hj l)).1.free hx)
    refine (hd.cut m).neg.congr (.of_forall ?_)
    intro; rw [it, mask_sub]; abel

theorem Shape.lower_gain (h : Shape Φ) (hg : Controlled s a f)
    (hg' : Controlled s a' f') {m i j n : Hy ℕ}
    (hp : Paid s k (k+n+3) A (it s Φ m a f i - it s Φ m a' f' j)) :
    Paid s k (k+n+3) (A / (n+2))
      (lower s Φ a (it s Φ m a f i) - lower s Φ a (it s Φ m a' f' j)) := by
  have h₀ := h.cool_it hg m i
  have h₁ := h.cool_it hg' m j
  have hc := (h₀.and h₁).mono fun ⟨c,c'⟩ => c.sub c'
  have hb := (system_gain hc hp).1.congr ((h₀.and h₁).mono fun ⟨c,c'⟩ => (c.b_sub c').symm)
  exact fun x hx => h.dv (par_j hg hx)
    ((system_fast h₀ (h.fast_it hg m i)).1.free hx)
    ((system_fast h₁ (h.fast_it hg' m j)).1.free hx)
    (hb x hx)

theorem Shape.improves (h : Shape Φ) (hg : Controlled s a f) (m i : Hy ℕ) :
    Fast s k ((2:ℝ)⁻¹ ^ i) (it s Φ m a f (i+1) - it s Φ m a f i) := by
  refine propagate (fun i => (2:ℝ)⁻¹ ^ i)
    (fun i => it s Φ m a f (i+1) - it s Φ m a f i) (fun _ => 0) (.of_forall ?_) ?_
    (fun _ => .zero) ?_ i
  · intro _ j
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), pow_succ]
    exact le_of_eq (by ring)
  · simpa only [pow_zero] using
      (h.fast_it (k := k) hg m 1).sub (h.fast_it hg m 0)
  · intro n l C hp
    refine ((h.lower_gain hg hg hp).cut m).neg.congr (.of_forall ?_)
    intro
    rw [it, it]
    simp only [mask_sub]
    abel

theorem Shape.varies (h : Shape Φ) (hg : Controlled s a f) (hg' : Controlled s a' f')
    (ha : Bounds s .base A (a - a')) (hf : Bounds s .base A (f - f')) (m i : Hy ℕ) :
    Fast s k A (it s Φ m a f i - it s Φ m a' f' i) := by
  have hd : Fast s k A (f-f') := by
    refine hf.fast ?_
    filter_upwards [hg.good, hg'.good] with _ g g' x hx hz j
    refine le_antisymm ((jnorm_sub ((g.cd_f x hx).of_le fin_le)
      ((g'.cd_f x hx).of_le fin_le)).trans ?_) (jnorm_nonneg ..)
    rw [g.flat x hx hz, g'.flat x hx hz, add_zero]
  refine propagate (fun _ => A) (fun i => it s Φ m a f i - it s Φ m a' f' i)
    (fun i => mask s m (f-f' -
      (lower s Φ a (it s Φ m a' f' i) - lower s Φ a' (it s Φ m a' f' i))))
    (.of_forall (by intro _ _; linarith [abs_nonneg A])) (.sub .zero .zero) ?_ ?_ i
  · intro l
    have hb := (system_fast (h.cool_it hg' m l) (h.fast_it (k := k) hg' m l)).1
    refine (hd.sub ?_).cut _
    intro p x hx
    have jp : J k A (roll s x (par s a - par s a')) :=
      (JetAt.zero.prodMk (hx.rolled (ha x hx.mem k))).congr
        (.of_forall (.of_forall fun _ => Prod.ext (sub_self _) rfl))
    exact (h.dp (par_j hg hx) (par_j hg' hx) (hb.free hx) jp (hb p x hx)).mono
      (.of_ev_eq (.of_forall (by intro; rw [one_mul])))
  · intro n l C hp
    refine ((h.lower_gain hg hg' hp).cut m).neg.congr (.of_forall ?_)
    intro
    rw [it, it]
    simp only [mask_sub]
    abel

theorem Shape.estimate (h : Shape Φ) (hg : Controlled s a f) (m : Hy ℕ) (x : Hy X) :
    AllJetAt .base 1 (approx s Φ m a f) x := by
  intro k
  have ht := (system_fast (h.cool_it hg m m) (h.fast_it (k := k) hg m m)).2
  exact (ht.cut m).jet (hg.good.mono fun g => h.app_cool g m) x

theorem Shape.difference (h : Shape Φ) (hg : Controlled s a f) (hg' : Controlled s a' f')
    (ha : Bounds s .base A (a - a')) (hf : Bounds s .base A (f - f'))
    (m : Hy ℕ) (x : Hy X) :
    AllJetAt .base A (approx s Φ m a f - approx s Φ m a' f') x := by
  intro k
  have hc := (h.cool_it hg m m).and (h.cool_it hg' m m)
  have ht := (system_fast (hc.mono fun ⟨c,c'⟩ => c.sub c')
    (h.varies (k := k) hg hg' ha hf m m)).2
  refine Fast.jet ((ht.cut m).congr ?_) ?_ x
  · filter_upwards [hc] with _ hc
    rw [hc.1.t_sub hc.2, mask_sub]
    rfl
  · exact (hg.good.and hg'.good).mono fun ⟨g,g'⟩ =>
      (h.app_cool g m).sub (h.app_cool g' m)

end

/-! ## Diagonal limit -/

section

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {u : UIdx → X → F} {v : X → F} {x : X}

theorem jet_limit (h : TendsCAt ∞ uf u v x) (k : ℕ) :
    Tendsto (fun i => jnorm k (u i) x) uf (𝓝 (jnorm k v x)) := by
  have hpair : Tendsto (fun i => (i,x)) uf (uf ×ˢ 𝓝 x) := tendsto_id.prodMk tendsto_const_nhds
  exact ((h.tendsto_jnorm (k := k) fin_le).comp hpair).congr (fun _ => rfl)

theorem pd_limit (h : TendsCAt ∞ uf u v x) (i : I) :
    TendsCAt ∞ uf (fun m => pd i (u m)) (pd i v) x :=
  (h.fderiv_right (by simp)).clm_apply (tendsCAt_fixed (c := Pi.single i 1))

end

section
open SmoothBranching.Extensions

variable {u : UIdx → Pair} {v : Pair} {x : X}

theorem first_limit (s : Side) (h : TendsCAt ∞ uf u v x) :
    Tendsto (fun i => s.first (u i) x) uf (𝓝 (s.first v x)) := by
  have h1 := h.fst.tendsto_apply tendsto_const_nhds
  have h2 := h.snd.tendsto_apply tendsto_const_nhds
  have hd : Tendsto (fun i => (Change.jet (u i) x).2) uf (𝓝 (Change.jet v x).2) :=
    tendsto_pi_nhds.mpr fun j => (pd_limit h.fst j).tendsto_apply tendsto_const_nhds
  exact (h1.prodMk_nhds (h2.const_smul (s.w x))).prodMk_nhds (hd.const_smul (s.w x))

theorem elt {a : UIdx → Mat 3 3} {b : Mat 3 3}
    (h : Tendsto a uf (𝓝 b)) (i j) : Tendsto (fun m => a m i j) uf (𝓝 (b i j)) :=
  tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h i) j

theorem L_limit (h : TendsCAt ∞ uf u v x) :
    Tendsto (fun i => L (u i) x) uf (𝓝 (L v x)) :=
  (tendsto_finsetSum _ (fun i _ => tendsto_finsetSum _ fun j _ =>
    elt ((pd_limit (pd_limit h.fst j) i).tendsto_apply tendsto_const_nhds) i j)).prodMk_nhds
    (tendsto_pi_nhds.mpr fun i => tendsto_finsetSum _ fun j _ =>
      elt ((pd_limit h.snd j).tendsto_apply tendsto_const_nhds) i j)

theorem sym_limit (h : ∀ x, TendsCAt ∞ uf u v x) (hu : ∀ i, IsSymm (u i)) : IsSymm v := by
  intro x
  have hf := elt ((h x).fst.tendsto_apply tendsto_const_nhds)
  have hs := elt ((h x).snd.tendsto_apply tendsto_const_nhds)
  refine ⟨.ext fun i j => tendsto_nhds_unique (hf j i) ((hf i j).congr ?_),
          .ext fun i j => tendsto_nhds_unique (hs j i) ((hs i j).congr ?_)⟩
  · exact fun m => ((hu m x).1.apply i j).symm
  · exact fun m => ((hu m x).2.apply i j).symm

theorem jets_off (h : TendsCAt ∞ uf u v x) (hu : ∀ i, Cool s (u i))
    (hx : ¬Pt s x) (k : ℕ) : jnorm k v x = 0 := by
  refine tendsto_nhds_unique (jet_limit h k) (tendsto_const_nhds.congr fun i => ?_)
  exact ((jnorm_congr ((hu i).off hx)).trans ((jnorm_const ..).trans norm_zero)).symm

theorem L_congr {u v : Pair} (h : u =ᶠ[𝓝 x] v) : L u x = L v x := by
  have h1 : fst u =ᶠ[𝓝 x] fst v := h.mono fun _ hy => congrArg Prod.fst hy
  have h2 : snd u =ᶠ[𝓝 x] snd v := h.mono fun _ hy => congrArg Prod.snd hy
  have e1 i j := ((h1.pd j).pd i).eq_of_nhds
  have e2 i := (h2.pd i).eq_of_nhds
  apply Prod.ext <;> dsimp only [L]
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    exact fun j _ => congrArg (fun m : Mat 3 3 => m i j) (e1 i j)
  · funext i
    apply Finset.sum_congr rfl
    exact fun j _ => congrArg (fun m : Mat 3 3 => m i j) (e2 j)

end

def solve (s : Side) (Φ : Lower E) : Solver E :=
  fun a f x => uf.limUnder (fun i => approx s Φ (@UIdx.index i) a f x)

namespace Shape

variable [FiniteDimensional ℝ E]

section

variable {a : X → E} {f : Source} {x : X}

theorem limit (h : Shape Φ) (hg : Good s a f) (x : X) :
    TendsCAt ∞ uf (fun i => approx s Φ (@UIdx.index i) a f) (solve s Φ a f) x := by
  refine .infty fun k => ?_
  obtain ⟨C, hc, _, hb⟩ := jetAt_uniform .base (fun _ => True) (fun _ => k+1) (fun _ => 1)
    (fun _ => approx s Φ UIdx.index a f) (fun y => y)
    (fun y _ => h.estimate hg.controlled UIdx.index y (k+1))
  obtain ⟨D, hD⟩ := bound_one_iff.mp (Budget.bound_base.mp hc)
  refine TendsCAt.ascoli (p := ultra) (B := D) ?_
  filter_upwards [tendsto_fst.eventually hb, tendsto_fst.eventually hD] with z hz hd
  obtain ⟨hc,hb⟩ := hz z.2 trivial
  rw [abs_one, mul_one] at hb
  rw [Nat.cast_add, Nat.cast_one] at hc
  exact ⟨hc, hb.trans ((le_abs_self _).trans hd)⟩

theorem tindex : Tendsto (@UIdx.index) uf atTop := tendsto_atTop.mpr ev_index

theorem step_limit (h : Shape Φ) (hg : Good s a f) (x : X) :
    Tendsto (fun i =>
      let m := @UIdx.index i
      (it s Φ m a f (m+1) - it s Φ m a f m) x)
      uf (𝓝 0) := by
  obtain ⟨C, _, hb⟩ := Budget.bound_base.mp
    ((h.improves (k := 0) hg.controlled UIdx.index UIdx.index).jet
      (.of_forall ((h.iter_cool hg ..).sub (h.iter_cool hg ..))) x).val
  have ht : Tendsto (fun i => C * |(2:ℝ)⁻¹ ^ (@UIdx.index i)|) uf (𝓝 0) := by
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2:ℝ)⁻¹) (by norm_num) (by norm_num)
    simpa only [abs_zero, mul_zero, Function.comp_apply] using (ht.comp tindex).abs.const_mul C
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (.of_forall fun _ => norm_nonneg _)
    (hb.mono fun h => (le_abs_self _).trans h) ht)

theorem equation (h : Shape Φ) (hg : Good s a f) (hx : x ∈ s.goal) :
    s.w x ^ 2 • L (solve s Φ a f) x = f x - Φ (par s a x, s.first (solve s Φ a f) x) := by
  have ha := h.limit hg x
  have hl := (L_limit ha).const_smul (s.w x ^ 2)
  have hr := tendsto_const_nhds (x := f x) |>.sub (h.cd.continuous.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x := par s a x)).prodMk_nhds (first_limit s ha)))
  refine Eq.symm (sub_eq_zero.mp (tendsto_nhds_unique ((hr.sub hl).congr' ?_) (h.step_limit hg x)))
  have hp := pt_goal hx
  filter_upwards [
    tindex.eventually (mask_goal (E := Mat 3 3 × Mat 3 3) hx),
    tindex.eventually (mask_goal (E := Y) hx)] with i hm hk
  let m := @UIdx.index i
  let r := it s Φ m a f m
  have hv : approx s Φ m a f =ᶠ[𝓝 x] T s r := hm _
  have hc : Cool s r := h.iter_cool hg _ _
  have hi : it s Φ m a f (m+1) x = f x - Φ (par s a x, s.first (T s r) x) :=
    (hk (f - lower s Φ a r)).eq_of_nhds
  dsimp only [Function.comp_apply, Pi.sub_apply]
  rw [L_congr hv, first_congr s hv, hc.solve hp, hi]

theorem agrees {a' : X → E} {f' : Source} {r}
    (h : Shape Φ) (hg : Good s a f) (hg' : Good s a' f')
    (ha : EqOn a a' (s.D ∩ {x | s.w x < r})) (hf : EqOn f f' (s.D ∩ {x | s.w x < r})) :
    EqOn (solve s Φ a f) (solve s Φ a' f') {x | s.w x < r} := by
  intro x hx
  have h1 := (h.limit hg x).tendsto_apply tendsto_const_nhds
  have h2 := (h.limit hg' x).tendsto_apply tendsto_const_nhds
  exact tendsto_nhds_unique (h1.congr fun _ => h.app_eq hg hg' ha hf _ hx) h2

theorem solution (h : Shape Φ) (hg : Good s a f) : Solution s Φ a f (solve s Φ a f) := by
  refine ⟨contDiff_iff_contDiffAt.mpr fun x => (h.limit hg x).contDiffAt,
    sym_limit (h.limit hg) (fun _ => app_symm _ _ _ _ _), ?_, ?_, fun _ hx => h.equation hg hx, ?_⟩
  · intro x _ hx
    exact jets_off (h.limit hg x) (fun _ => h.app_cool hg _) (fun hp => hp.w_pos.ne' hx)
  · intro x hx
    by_contra hD
    apply hx
    exact tendsto_nhds_unique ((h.limit hg x).tendsto_apply tendsto_const_nhds)
      (tendsto_const_nhds.congr fun _ =>
        ((h.app_cool hg _).off fun hp => hD hp.mem).eq_of_nhds.symm)
  · intro r hf x hx
    exact (h.agrees hg hg.zero (fun _ _ => rfl) hf hx).trans (tendsto_nhds_unique
      ((h.limit hg.zero x).tendsto_apply tendsto_const_nhds)
      (tendsto_const_nhds.congr fun _ => congrFun (h.app_zero ..).symm x))

end

/-- Upgrade a base price implication to any budget. Given a would-be
too-large output z, use the midpoint price sqrt(|A| |z|). Every input
quantity controlled at price A with losses in b is base-controlled at
the midpoint. -/
theorem upgrade {z : Hy ℝ} {b : Budget}
    (h : ∀ D : Hy ℝ, (∀ y : Hy ℝ, y ≲[b] A → y ≲[Budget.base] D) → z ≲[Budget.base] D) :
    z ≲[b] A := by
  by_contra hbad
  have big (c : Hy ℝ) (hc : b.ok c) : Ev (c*c * |A| < |z|) :=
    (ev_not.mpr (mt (b.of_at (b.mul hc hc)) hbad)).mono fun h => lt_of_not_ge h
  have mid (y : Hy ℝ) (hy : y ≲[b] A) : y ≲[Budget.base] √(|A| * |z|) := by
    obtain ⟨c, hc, _, h⟩ := hy
    refine .of_abs_le ?_
    filter_upwards [h, big c hc] with _ h h'
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    refine h.trans (Real.le_sqrt_of_sq_le ?_)
    exact (show _ = |A| * (c*c * |A|) by ring).trans_le
      (mul_le_mul_of_nonneg_left h'.le (abs_nonneg _))
  obtain ⟨c, _, hc⟩ := Budget.bound_base.mp (h _ mid)
  obtain ⟨i, hc, h'⟩ := (hc.and (big c (b.const c))).exists
  have hz : 0 < |z| := lt_of_le_of_lt
    (mul_nonneg (mul_self_nonneg c) (abs_nonneg _)) h'
  dsimp only at hc h'
  have hh := pow_le_pow_left₀ hz.le hc 2
  rw [mul_pow, sq_abs (Real.sqrt _), Real.sq_sqrt (by positivity)] at hh
  linarith only [hh, mul_lt_mul_of_pos_right h' hz]

theorem law (h : Shape Φ) (s) : Law s Φ (solve s Φ) := by
  refine ⟨fun g => h.solution g, fun g g' ha hf => h.agrees g g' ha hf, ?_⟩
  intro a a' f f' b A hg hg' ha hf x k
  refine ⟨?_, upgrade (fun D hd => ?_)⟩
  · filter_upwards [hg.good, hg'.good] with _ g g'
    exact ((h.solution g).cd.contDiffAt.sub (h.solution g').cd.contDiffAt).of_le fin_le
  have da : Bounds s .base D (a-a') := fun _ hx j =>
    ⟨(ha _ hx j).cd, hd _ (ha _ hx j).bound⟩
  have df : Bounds s .base D (f-f') := fun _ hx j =>
    ⟨(hf _ hx j).cd, hd _ (hf _ hx j).bound⟩
  obtain ⟨C, hc, _, hb⟩ := jetAt_uniform .base (fun _ => True) (fun _ => k) (fun _ => D)
    (fun m => approx s Φ m a f - approx s Φ m a' f') (fun _ => x)
    (fun m _ => h.difference hg hg' da df m x k)
  refine Budget.base.of_at (Budget.base.bound_one.mp hc) ?_
  filter_upwards [hg.good, hg'.good, hb] with _ g g' hb
  rw [abs_of_nonneg (jnorm_nonneg ..)]
  exact le_of_tendsto (jet_limit ((h.limit g x).sub (h.limit g' x)) k)
    (.of_forall fun i => (hb _ trivial).2)

end Shape

public theorem api : API where
  exists_solver s _ _ _ _ Φ hΦ hc hv := ⟨solve s Φ, Shape.law ⟨hΦ,hc,hv⟩ s⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Launch.WC.Radial.api

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC.Radial
