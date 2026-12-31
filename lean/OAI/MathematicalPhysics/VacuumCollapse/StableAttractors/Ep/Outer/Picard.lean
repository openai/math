module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Outer.Core
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Outer.Control
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Outer.WingAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Inp.TaylorCost
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Auer
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds

/-!
# Outer Picard recurrence

Around a smooth, negligibly residual base. We prove the `Core`
properties for exact representatives.

* Nonlinear estimates on the recurrence in high mixed norms.
  Quadratic precision via divided differences of jet expressions.
* Uniqueness of small ancient chains. Compare two chains by the
  linear coercivity estimate, a few derivatives down.
* Arbitrarily long finite chains. Launch using smooth linear
  solvability and a shell of increments of some negligible radius.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Outer

set_option autoImplicit false
noncomputable section
open scoped Accelerate FastAdditive SpaceMemo SpaceCache

section

open ER ER.Inp Wave Set Filter Topology Purse

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

local notation "J" => Inp ℝ

/-! ## Divided differences

For a regular jet expression we can express the difference in its values
using a linear map on the input difference, with coefficients built from
regular expressions on each input separately.
-/

/-- Finite sums of rank-one tensors of regular expressions. -/
inductive Separated : (J → J → E) → Prop
  | rankOne {a} {b} : Inp.Regular a → VReg b → Separated (fun x y => a x • b y)
  | add {f g} : Separated f → Separated g → Separated (fun x y => f x y + g x y)

namespace Separated

variable {f : J → J → E} {a : J → ℝ}

lemma const (e : E) : Separated (fun _ _ => e) := by
  simpa only [one_smul] using rankOne (.const 1) (.const e)

lemma left (hf : Separated f) (ha : Inp.Regular a) : Separated (fun x y => a x • f x y) := by
  induction hf with
  | rankOne h g => simpa only [smul_smul] using rankOne (ha.mul h) g
  | add _ _ u v => simpa only [smul_add] using u.add v

lemma right (hf : Separated f) (ha : Inp.Regular a) : Separated (fun x y => a y • f x y) := by
  induction hf with
  | @rankOne b g h hg =>
    simp only [smul_comm (a _) (b _)]
    exact rankOne h fun L => (ha.mul (hg L)).congr fun y _ => (map_smul L _ _).symm
  | add _ _ u v => simpa only [smul_add] using u.add v

lemma clm (hf : Separated f) (L : E →L[ℝ] F) :
    Separated (fun x y => L (f x y)) := by
  induction hf with
  | rankOne h g => simpa only [map_smul] using rankOne h (g.clm L)
  | add _ _ f g => simpa only [map_add] using f.add g

end Separated

/-- Separated divided differences. -/
def HasSlope (f : J → E) :=
  ∃ A : J → J → J →L[ℝ] E, Separated A ∧
    ∀ {x y}, Good x → Good y → f x - f y = A x y (x - y)

namespace HasSlope

variable {f g : J → E}

lemma const (e : E) : HasSlope (fun _ => e) :=
  ⟨_, .const 0, fun _ _ => sub_self e⟩

lemma linear (L : J →L[ℝ] E) : HasSlope L :=
  ⟨_, .const L, fun _ _ => (map_sub L _ _).symm⟩

lemma congr (hf : HasSlope f) (eq : ∀ x, Good x → f x = g x) : HasSlope g := by
  obtain ⟨_, ha, he⟩ := hf
  exact ⟨_, ha, fun hx hy => by rw [← eq _ hx, ← eq _ hy, he hx hy]⟩

lemma clm (hf : HasSlope f) (L : E →L[ℝ] F) : HasSlope (fun x => L (f x)) := by
  obtain ⟨_, ha, he⟩ := hf
  refine ⟨_, ha.clm (ContinuousLinearMap.compL ℝ (J) E F L), fun hx hy => ?_⟩
  rw [← map_sub, he hx hy]
  rfl

lemma add (hf : HasSlope f) (hg : HasSlope g) : HasSlope (fun x => f x + g x) := by
  obtain ⟨_, ha, hf⟩ := hf
  obtain ⟨_, hb, hg⟩ := hg
  refine ⟨_, ha.add hb, fun hx hy => ?_⟩
  rw [add_sub_add_comm, hf hx hy, hg hx hy]
  rfl

lemma sum {ι : Type} (s : Finset ι) {f : ι → J → E} (h : ∀ i, HasSlope (f i)) :
    HasSlope (fun x => ∑ i ∈ s, f i x) :=
  (Finset.sum_induction f HasSlope (fun _ _ => add) (const 0) (fun i _ => h i) (s := s)).congr
    fun _ _ => Finset.sum_apply ..

lemma regular {f : J → ℝ} (hf : Inp.Regular f) : HasSlope f := by
  induction hf with
  | const => exact .const _
  | slot i => exact linear (ContinuousLinearMap.proj i)
  | add _ _ f g => exact f.add g
  | @mul f g hf hg h₁ h₂ =>
    obtain ⟨_, a, f'⟩ := h₁
    obtain ⟨_, b, g'⟩ := h₂
    refine ⟨_, (b.left hf).add (a.right hg), fun hx hy => ?_⟩
    rw [add_apply, smul_apply, smul_apply, ← f' hx hy, ← g' hx hy, smul_eq_mul, smul_eq_mul]
    ring
  | @inv f hf he h =>
    obtain ⟨_, a, f'⟩ := h
    have i := hf.inv he
    refine ⟨_, (a.left i.neg).right i, fun hx hy => ?_⟩
    rw [smul_apply, smul_apply, ← f' hx hy, smul_eq_mul, smul_eq_mul,
      inv_sub_inv' (Inp.Regular.ne_of_inv he hx) (Inp.Regular.ne_of_inv he hy)]
    ring
  | congr _ he h => exact h.congr he

lemma vector [FiniteDimensional ℝ E] (hf : VReg f) : HasSlope f :=
  (sum .univ fun i => (regular (hf (Auer.proj E i))).clm (Auer.incl E i)).congr
    fun _ _ => Auer.sum _

end HasSlope

lemma Separated.differentiable {f : J → J → E} (hf : Separated f) {x : J} (hx : Good x) :
    DifferentiableAt ℝ (fun y => f y x) x := by
  induction hf with
  | rankOne h _ => exact (h.diff hx).smul (differentiableAt_const _)
  | add _ _ a b => exact a.add b

lemma Separated.diagonal {f : J → E} {A : J → J → J →L[ℝ] E} (h : Separated A)
    (e : ∀ {x y}, Good x → Good y → f x - f y = A x y (x - y))
    {x : J} (hx : Good x) : fderiv ℝ f x = A x x := by
  have d := ((h.differentiable hx).hasFDerivAt.clm_apply
    ((hasFDerivAt_id x).sub_const x)).add_const (f x)
  have eq := (d.congr_of_eventuallyEq (f₁ := f) ((good_eventually hx).mono
    fun _ hy => sub_eq_iff_eq_add.mp (e hy hx))).fderiv
  simpa using eq

/-! ## Mixed bounds on the whole cylinder -/

variable [Epoch] [Desk]

variable {p : Purse} {a b : ℋ ℝ} {m n : ℕ}

lemma Budget.continuous {u : ℋ (Field E)} (h : Overall p n u) : Ev (ContinuousOn u readPatch) :=
  (h.nice.patch width20).mono fun h => h.continuousOn

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- Controlled jet, to evaluate regular expressions. -/
structure Site (n : ℕ) (j : ℋ (Field J)) : Prop where
  high : 4 ≤ n
  pay : Overall moderate n j
  cv (x : ℋ (X 4)) (hx : Ev (x ∈ work 20)) :
    ∃ a, Cv (j x).g a ∧ Temporal (unpack a)

variable {i j k : ℋ (Field J)}

namespace Site

lemma two (h : Site n j) : 2 ≤ n := le_trans (by decide) h.high

lemma temporal (h : Site n j) : Ev (∀ x ∈ work 20, Temporal (unpack (j x).g)) := by
  refine Ev.forall_imp.mpr fun x hx => ?_
  obtain ⟨_, hh, ht⟩ := h.cv x hx
  exact hh.ev (temporal_eventually ht)

lemma good (h : Site n j) : Ev (∀ x ∈ work 20, ∀ᶠ y in 𝓝 x, Good (j y)) := by
  evt [h.pay.nice.ev, h.temporal] with hr ht
  exact fun x hx => (hr x hx).continuousAt.eventually
    (good_eventually (good_of_temporal (ht x hx)))

lemma plus (h : Site n j) (ha : K.Negl a) (hd : Overall (soft a) n i) :
    Site n (j+i) := by
  have hd := hd.grow (soft_negligible ha)
  refine ⟨h.high, h.pay.add (hd.grow negligible_le), fun x hx => ?_⟩
  obtain ⟨_, hc, ht⟩ := h.cv x hx
  let L : J →L[ℝ] Ten ℝ := ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (.g i)
  have hz : Cv (i x).g 0 :=
    (Pays.negl.mp ((hd.clm L).eval_any h.two hx) (-1)).cv_of_neg (by norm_num)
  exact ⟨_, by simpa only [add_zero] using! hc.add hz, ht⟩

variable {f : J → E}

/-- Get level 2 via jet Taylor estimates on pointwise budgets. -/
lemma seed (h : Site n j) (hf : VReg f) :
    Overall moderate 2 (fun x => f (j x)) := by
  refine .overall fun t => ?_
  obtain ⟨c, hc⟩ := (h.pay.through t).low_exists h.high
  have hc := hc.grow (le_max_right 0 c)
  obtain ⟨_, hu⟩ := hf.taylor (X 4)
  have g := hu.low (width20.reg_span (t := t)) hc hc.bd
    (le_max_left ..) (le_max_left ..) (fun x hx => h.cv x hx.1)
  exact (Budget.of_low g).grow (bid_le_moderate (K.pow_mag _).bd.modt)

/-- Boost from level 2 using chain rule and products. -/
lemma apply_level (h : Site n j) (hf : VReg f) (h₂ : 2 ≤ m) (hm : m ≤ n) :
    Overall moderate m (fun x => f (j x)) := by
  induction m, h₂ using Nat.le_induction generalizing E with
  | base => exact h.seed hf
  | succ m h₂ ih =>
    have hz := h.pay.lower hm
    have hc : Nice 20 (m+1 : ℕ) (fun x => f (j x)) :=
      (hz.nice.ev.and h.good).mono fun h x hx =>
        ((hf.cAt (h.2 x hx).self_of_nhds).lower le_top).comp x (h.1 x hx)
    intro r hr
    refine .build (width20.leaf_reg hc.ev)
      ((h.seed hf r hr).surface.lower (by decide)) fun i _ => ?_
    have d := ih hf.fderiv (Nat.le_of_succ_le hm) r hr
    have z := d.act ((hz r hr).pder i (Nat.lt_succ_self m)) h₂
    refine (z.grow moderate_mul.le).germ ?_
    evt [hz.nice.ev, h.good] with hc hg
    intro y hy
    exact ((hg _ hy).and (hc _ hy).ev_nat).mono fun x g => by
      unfold pd
      rw [fderiv_fun_comp _ ((hf.cAt g.1).diff le_top) (g.2.diff (by simp))]
      rfl

lemma apply_reg (h : Site n j) (hf : VReg f) :
    Overall moderate n (fun x => f (j x)) :=
  h.apply_level hf h.two le_rfl

lemma sep (h : Site n i) (g : Site n j) {f : J → J → E} (hf : Separated f) :
    Overall moderate n (fun x => f (i x) (j x)) := by
  induction hf with
  | rankOne a b => exact ((h.apply_reg a.vReg).smul (g.apply_reg b) h.two).grow moderate_mul.le
  | add _ _ a b => exact a.add b

lemma diff (h : Site n i) (g : Site n j) (hd : Overall (soft a) n (i-j)) (hf : VReg f) :
    Overall (soft a) n (fun x => f (i x) - f (j x)) := by
  obtain ⟨_, hs, e⟩ := HasSlope.vector hf
  apply (((h.sep g hs).act hd h.two).grow moderate_soft.le).germ
  evt [h.good, g.good] with h g
  exact fun _ hx => ((h _ hx).and (g _ hx)).mono fun _ hg => (e hg.1 hg.2).symm

lemma sep_shift (h : Site n i) (g : Site n j) (z : Site n k)
    (hx : Overall (soft a) n (i-k)) (hy : Overall (soft a) n (j-k))
    {f : J → J → E} (hf : Separated f) :
    Overall (soft a) n (fun x => f (i x) (j x) - f (k x) (k x)) := by
  induction hf with
  | add _ _ a b =>
    exact (a.add b).congr (Ev.all (funext fun _ => (add_sub_add_comm ..).symm))
  | rankOne a b =>
    have d₁ := (h.apply_reg a.vReg).smul (g.diff z hy b) h.two
    have d₂ := (h.diff z hx a.vReg).smul (z.apply_reg b) h.two
    apply ((d₁.grow moderate_soft.le).add (d₂.grow soft_moderate.le)).congr
    refine Ev.all (funext fun x => ?_)
    rw [Pi.add_apply, smul_sub, sub_smul, sub_add_sub_cancel]

/-- Crossed Taylor remainder: if d represents i−j modulo size a*b,
use d for the first variation at k. -/
lemma quad (h : Site n i) (g : Site n j) (z : Site n k)
    (hx : Overall (soft a) n (i-k)) (hy : Overall (soft a) n (j-k))
    (hd : Overall (soft b) n (i-j))
    {d : ℋ (Field J)} (hq : Overall (soft (a*b)) n (i-j-d))
    (hf : VReg f) :
    Overall (soft (a*b)) n (fun x => f (i x) - f (j x) - fderiv ℝ f (k x) (d x)) := by
  obtain ⟨_, hs, e⟩ := HasSlope.vector hf
  have m := ((h.sep_shift g z hx hy hs).act hd h.two).grow soft_mul.le
  apply (m.add (((z.sep z hs).act hq h.two).grow moderate_soft.le)).germ
  evt [h.good, g.good, z.good] with h g z
  intro x hx
  filter_upwards [h x hx, g x hx, z x hx] with y h g z
  simp only [Pi.add_apply, Pi.sub_apply, sub_apply]
  rw [e h g, hs.diagonal e z, map_sub _ _ (d y), sub_add_sub_cancel]

end Site

/-! ## Transport of mixed bounds in the recurrence -/

lemma Budget.fir {L : ℋ (Field E → Field F)} {u : ℋ (Field E)}
    (h : Overall p n u) (hl : FIR K Δ readPatch L) (hn : 2 ≤ n) :
    Overall p n (L u) := by
  obtain ⟨b, hb, h⟩ := h.principal
  refine .overall fun t => ?_
  refine Budget.of_pointwise (hl.exact.mono fun g _ _ =>
    CAt.lower (g.cd u).contDiffAt le_top) fun w _ x _ => ?_
  have hs := hl.sym (x := x) (u := u) fun _ hy =>
    Pays.bid_iff.mp (h.eval_any hn ((hy.and width20.read).mono fun g => g.2 g.1.1))
  exact Pays.trans hb (by simpa [Pi.one_def] using hs.bound w le_top)

/-- Two increments of size a, differing by b, with linearizations.
Tracking the crossed Taylor error (nonlinear difference minus linear
difference) to size a*b. Both linearizations get individual control;
through FIR we want both continuous on the sensor patch. -/
structure Pairing (a b : ℋ ℝ) (n : ℕ) (u v l r : ℋ (Field E)) : Prop where
  left : Overall (soft a) n u
  right : Overall (soft a) n v
  linLeft : Overall (soft a) n l
  linRight : Overall (soft a) n r
  diff : Overall (soft b) n (u-v)
  error : Overall (soft (a*b)) n (u-v-(l-r))

namespace Pairing

variable {u v l r : ℋ (Field E)}

lemma self (h : Overall (soft a) n u) (g : Overall (soft a) n v)
    (d : Overall (soft b) n (u-v)) : Pairing a b n u v u v :=
  ⟨h, g, h, g, d, by simp only [sub_self]; exact .zero⟩

lemma zero_right (h : Overall (soft a) n u) : Pairing a a n u 0 u 0 :=
  .self h .zero (by simpa using h)

lemma clm (h : Pairing a b n u v l r) (L : E →L[ℝ] F) :
    Pairing a b n (L ∘ u) (L ∘ v) (L ∘ l) (L ∘ r) :=
  ⟨h.left.clm L, h.right.clm L, h.linLeft.clm L, h.linRight.clm L, h.diff.post L,
    (h.error.post L).congr (Ev.all (funext fun _ => by
      simp only [Pi.sub_apply, map_sub, Function.comp_apply]))⟩

lemma prod {u' v' l' r' : ℋ (Field F)} (h : Pairing a b n u v l r)
    (g : Pairing a b n u' v' l' r') :
    Pairing a b n (fun x => (u x, u' x)) (fun x => (v x, v' x))
      (fun x => (l x, l' x)) (fun x => (r x, r' x)) :=
  ⟨h.left.prod g.left, h.right.prod g.right, h.linLeft.prod g.linLeft, h.linRight.prod g.linRight,
    h.diff.prod g.diff, h.error.prod g.error⟩

lemma add {u' v' l' r' : ℋ (Field E)} (h : Pairing a b n u v l r)
    (g : Pairing a b n u' v' l' r') :
    Pairing a b n (u+u') (v+v') (l+l') (r+r') :=
  (h.prod g).clm (.coprod (.id ..) (.id ..))

lemma fir {L : ℋ (Field E → Field F)} (h : Pairing a b n u v l r)
    (hl : FIR K Δ readPatch L) (hn : 2 ≤ n) :
    Pairing a b n (L u) (L v) (L l) (L r) := by
  refine ⟨h.left.fir hl hn, h.right.fir hl hn, h.linLeft.fir hl hn, h.linRight.fir hl hn,
    (h.diff.fir hl hn).congr ?_, (h.error.fir hl hn).congr ?_⟩
  · evt [hl.exact, h.left.continuous, h.right.continuous] with he hu hv
    exact he.sub hu hv
  · evt [hl.exact, h.left.continuous, h.right.continuous,
      h.linLeft.continuous, h.linRight.continuous] with he hu hv hl hr
    rw [he.sub (hu.sub hv) (hl.sub hr), he.sub hu hv, he.sub hl hr]

lemma down (h : Pairing a b n u v u v) (hm : m < n) :
    Pairing a b m (low u) (low v) (low u) (low v) := by
  refine self (h.left.low_jet hm) (h.right.low_jet hm) ((h.diff.low_jet hm).germ ?_)
  evt [h.left.nice.ev, h.right.nice.ev] with hu hv
  intro x hx
  have le : 1 ≤ (n : ℕ∞) := by exact_mod_cast (show 1 ≤ n by omega)
  exact ((hu x hx).ev_nat.and (hv x hx).ev_nat).mono fun _ g =>
    low_sub (g.1.lower le) (g.2.lower le)

/-- Nonlinear transport of increments around the base site, using the
derivative there to transport the linearizations. -/
lemma push {l r : ℋ (Field J)} (h : Pairing a b n i j l r) (ha : K.Negl a)
    (hz : Site n k) {f : J → E} (hf : VReg f) :
    Pairing a b n
      (fun x => f (k x + i x) - f (k x))
      (fun x => f (k x + j x) - f (k x))
      (fun x => fderiv ℝ f (k x) (l x))
      (fun x => fderiv ℝ f (k x) (r x)) := by
  have hi := hz.plus ha h.left
  have hj := hz.plus ha h.right
  have m := hz.apply_reg hf.fderiv
  have di : Overall (soft a) n (k+i-k) := by simpa using h.left
  have dj : Overall (soft a) n (k+j-k) := by simpa using h.right
  have dd : Overall (soft b) n (k+i-(k+j)) := by simpa using h.diff
  have de : Overall (soft (a*b)) n (k+i-(k+j)-(l-r)) := by simpa using h.error
  refine ⟨hi.diff hz di hf, hj.diff hz dj hf,
    (m.act h.linLeft hz.two).grow moderate_soft.le,
    (m.act h.linRight hz.two).grow moderate_soft.le,
    (hi.diff hj dd hf).congr (Ev.all ?_),
    (hi.quad hj hz di dj dd de hf).congr (Ev.all ?_)⟩ <;>
    intro <;> funext x <;> simp

lemma crossed (h : Pairing a b n u v l r) :
    Overall (soft (a*b)) n ((u-l)-(v-r)) :=
  h.error.congr (Ev.all (sub_sub_sub_comm ..))

end Pairing

variable [Ladder] {G u v : ℋ TenF}

namespace Base

lemma site (h : Base G) (hn : 4 ≤ n) : Site n (inn G) :=
  ⟨hn, .overall fun _ => Budget.of_cap
    ((h.near width20).ready.band.cap.restrict span_work) _, (h.near width20).cv⟩

def metr : Ten ℝ →L[ℝ] J :=
  packIn.comp (.prod (.prod (.id ..) 0) 0)

lemma temp_add (h : Base G) (ha : K.Negl a) (hn : 4 ≤ n)
    (hu : Overall (soft a) n u) :
    Ev (∀ x ∈ work 20, Temp (G+u) x) :=
  ((h.site hn).plus ha (hu.clm metr)).temporal

lemma bumps (h : Base G) (ha : K.Negl a) (hn : 4 ≤ n)
    (d : Pairing a b n u v u v) :
    Overall (soft a) n (bump G u) ∧ Overall (soft b) n (bump G u - bump G v) :=
  have p := (d.clm metr).push ha (h.site hn) vreg_wp
  ⟨p.left, p.diff⟩

lemma fleck (h : Base G) (ha : K.Negl a) (hn : 4 ≤ n) (hu : Overall (soft a) n u) :
    Fleck n (bump G u) := by
  refine ⟨?_, (h.bumps ha hn (.zero_right hu)).1.grow (soft_negligible ha)⟩
  evt [(h.near width20).temp, h.temp_add ha hn hu] with ht ht'
  exact fun _ hx => EvenPart.sub (wp_good (ht' _ hx)).1 (wp_good (ht _ hx)).1

/-- The quadratic source has crossed estimate at level n−1 for
increments at level n. First advance at the preliminary jets (before
constraint feedback), then include that feedback. -/
lemma remainder_diff (h : Base G) (ha : K.Negl a) (hn : 5 ≤ n)
    (d : Pairing a b n u v u v) :
    Overall (soft (a*b)) (n-1) (remainderF G u - remainderF G v) := by
  have hm : n-1 < n := by omega
  have hz := h.site (show 4 ≤ n-1 by omega)
  have d₁ : Pairing a b (n-1) (probe u) (probe v) (probe u) (probe v) :=
    ((d.down hm).prod ((d.fir Desk.tuned.ia.toFIR (by omega)).down hm)).clm linkL
  have d₂ := (d₁.push ha hz vreg_localC).fir Desk.tuned.ic.toFIR hz.two
  have d₃ : Pairing a b (n-1) (changeJet G u) (changeJet G v)
      (linearJet G u) (linearJet G v) :=
    d₁.add (d₂.clm injectIC)
  exact (d₃.push ha hz vreg_localF).crossed

lemma remainder_step (h : Base G) (ha : K.Negl a) (hn : 5 ≤ n)
    (hu : Overall (soft a) n u) :
    Overall (soft (a*a)) (n-1) (remainderF G u) := by
  apply (h.remainder_diff ha hn (.zero_right hu)).congr
  evt [laws] with hl
  rw [remainder_zero, sub_zero]

end Base

/-! ## Compare ancient chains -/

/-- One step gains a factor of a on differences, at level n if both
chains are controlled through n+4. In the linear estimate use the
principal perturbation from u; the bump difference goes on the right
hand side acting on v'. -/
lemma Hold.contract (h : Hold G n) (ha : K.Negl a) {u' v' : ℋ TenF}
    (hu : Overall (soft a) (n+4) u) (hv : Overall (soft a) (n+4) v)
    (hu' : Overall (soft a) (n+4) u') (hv' : Overall (soft a) (n+4) v')
    (eu : Ev (∀ x ∈ work 20, RecAt G u u' x))
    (ev : Ev (∀ x ∈ work 20, RecAt G v v' x))
    (hd : Overall (soft b) n (u-v)) :
    Overall (soft (a*b)) n (u'-v') := by
  have hn := h.high
  have hp := h.fleck ha (by omega) hu
  have hg := h.near width20
  have d := Pairing.self (hu.lower (by omega)) (hv.lower (by omega)) hd
  have c := hu'.sub hv'

  have hz : (workV 20).Null (G-G) := by
    simp only [sub_self]
    exact .zero
  refine .overall fun t =>
    h.control (e := .red) hz hp moderate_soft c.nice (c.through t) (Budget.through ?_ _)
  have ht := (h.bumps ha (by omega) d).2.top_action hv'
    (show n-1 ≤ n by omega) (by omega) (by omega)
  rw [mul_comm, soft_mul] at ht
  refine (ht.sub (h.remainder_diff ha (by omega) d)).eqOn
    (hg.pert_reg (e := .red) hp c.nice (by omega)).ev ?_
  evt [eu, ev, hg.pert_sub_ev (e := .red) (bump G u)
    (hu'.nice.weak (show 2 ≤ n+4 by omega)) (hv'.nice.weak (show 2 ≤ n+4 by omega))] with eu ev he
  intro x hx
  rw [he hx, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply,
    pert_change (e := .red) G _ (bump G v) v', Pi.sub_apply]
  unfold RecAt at eu ev
  linear_combination (norm := abel) ev x hx - eu x hx

omit [Ladder] in
lemma ancient_cost {u : ℋ (ℕ → TenF)} (h : Ev (Ancient G n a u)) (i : ℋ ℕ) :
    Overall (soft a) n (u i) :=
  .overall fun _ => (Budget.of_bound
    (h.mono fun h => (h.1 i).1)
    (h.mono fun h w hw _ hx => (h.1 i).2 w hw _ hx.1)).grow bid_soft

lemma Hold.unique (h : Hold G n) (ha : K.Negl a) :
    Ev (UniqueChains G (n+4) a) := by
  refine Ev.forall_iff.mpr fun u => Ev.forall_iff.mpr fun v =>
    Ev.imp_iff.mpr fun hu => Ev.imp_iff.mpr fun hv => ?_
  have u0 := ancient_cost hu
  have v0 := ancient_cost hv
  -- Pick a minimal bill b over the entire chain. A step
  -- improves b by a factor of a, forcing b=0.
  obtain ⟨b, hb⟩ := Budget.family (n := n) (u := fun i => u i - v i) fun i =>
    ((u0 i).sub (v0 i)).lower (by omega)
  have hd := (hb _).mpr bid_self
  have hz : Ev (b = 0) :=
    vanish <| soft_gain ha <| (hb _).mp fun i =>
      h.contract ha (u0 _) (v0 _) (u0 i) (v0 i)
        (hu.mono fun g => g.2 _) (hv.mono fun g => g.2 _) ((hd _).grow bid_soft)

  refine Ev.forall_iff.mpr fun i => Ev.forall_imp.mpr fun x hx => ?_
  have ht := Pays.bid_iff.mp ((hd i).eval_any (le_trans (by decide) h.high) hx)
  evt [hz, ht 1 one_pos] with hz ht
  simpa [hz, sub_eq_zero] using ht

/-! ## Launch Picard iterates -/

omit [Ladder] in
lemma Base.picard_radius (h : Base G) (n : ℕ) :
    ∃ a : ℋ ℝ, K.Negl a ∧ Ev (0 ≤ a) ∧ Overall (soft (a*a)) n (law.F G) := by
  have z : Overall negligible n (law.F G) :=
    .overall fun _ => Budget.of_null (h.solved.restrict span_work) _
  obtain ⟨_, hb, hh⟩ := z.principal
  obtain ⟨_, ha, ha', le⟩ := root_radius hb
  exact ⟨_, ha, ha', hh.grow (le.trans bid_soft)⟩

/-- A shell of smooth iterates. -/
structure Shell [Cur] (m n : ℕ) (a : ℝ) (u : TenF) : Prop where
  smooth : COn ⊤ u (work 20)
  small : Bound m a (work 20) u
  cost (t : ℝ) : zNorm n t (row 20 t) u ≤ a

variable {c : ℋ ℝ}

omit [Ladder] in
lemma of_shell (h : Ev (Shell m n a u)) : Overall (soft a) n u := by
  have cu : Nice 20 ⊤ u := h.mono fun h => h.smooth
  exact fun _ _ => .of_cost (width20.leaf_reg (cu.level _).ev) <|
    (bid_self.grow bid_soft).less (h.mono fun h => ⟨zNorm_nonneg .., h.cost _⟩)

omit [Ladder] in
lemma into_shell (hm : m+2 ≤ n) (ha : K.Negl a) (ha' : Ev (0 ≤ a))
    (cu : Nice 20 ⊤ u)
    (hu : Overall (soft (a*a)) n u) : Ev (Shell m n a u) := by
  have hu := hu.grow (soft_gain ha)
  have hb := negligible_not_one
  have hz : Ev (∀ t, Bound m (|1| * |a|) (pre t) u ∧ |zNorm n t (row 20 t) u| ≤ |1| * |a|) :=
    Ev.forall_iff.mpr fun t =>
      ((hu.through t).bound hb hm).and ((hu t (Ev.all trivial)).cost.mul_le hb)
  evt [cu.ev, hz, ha'] with cu hz ha'
  rw [abs_one, one_mul, abs_of_nonneg ha'] at hz
  exact ⟨cu, fun w hw x hx => (hz (x 0)).1 w hw x ⟨hx, le_rfl⟩,
    fun t => (le_abs_self _).trans (hz t).2⟩

omit [Ladder] in
lemma Budget.cut (h : Overall (soft a) n u) (hn : 2 ≤ n) (c : ℋ ℝ) :
    Overall (soft a) n (keep c u) :=
  have hm : Overall moderate n (fade c) :=
    .overall fun _ => .of_cap ((fade_band c).cap.restrict (span_work.trans View.of_sub_all)) _
  (hm.smul h hn).grow moderate_soft.le

variable [Wings]

/-- Solve with the bump induced by u. Use past cutoff on the source for
launch, to get the recurrence after time c+1. Get v in the shell because
the solve pays even the radius squared (in soft budgeting). -/
lemma Hold.step (h : Hold G n) (hm : m+2 ≤ n)
    (ha : K.Negl a) (ha' : Ev (0 ≤ a)) (hr : Overall (soft (a*a)) (n-1) (law.F G))
    (hu : Ev (Shell m n a u)) :
    Ev (∃ v, Shell m n a v ∧ ∀ x ∈ work 20, c + 1 ≤ x 0 → RecAt G u v x) := by
  have hn := h.high
  have uc := of_shell hu
  have ht := h.temp_add ha (by omega) uc
  have hb := h.fleck ha (by omega) uc
  have cb : Nice 20 ⊤ (bump G u) := by
    unfold Nice
    evt [h.nice.ev (s := 20) (k := ⊤), hu, (h.near width20).temp, ht] with cg hu hg ht
    exact fun _ hx => bump_reg (cg _ hx) (hu.smooth _ hx) (hg _ hx) (ht _ hx)
  let f : ℋ TenF := keep c (-(law.F G + remainderF G u))
  have cf : Nice 20 ⊤ f := by
    unfold Nice
    evt [laws, h.spot width20 ⊤, hu, ht] with hl hs hu ht
    intro x hx
    have hF := (hs x hx).comp vreg_localF
    have hQ := (hs x hx).remainder (hu.smooth x hx) (ht x hx)
    exact (fade_cd c).contDiffAt.smul (hF.add hQ).neg
  have hf : Overall (soft (a*a)) (n-1) f :=
    (hr.add (h.remainder_step ha (by omega) uc)).neg.cut (by omega) c
  have hz : Ev (Silent c f) :=
    Ev.all fun _ hx => by dsimp only [f]; rw [keep, fade_zero hx.le, zero_smul]
  obtain ⟨v, cv, _, eq, hv⟩ := h.launch (e := .red) moderate_soft hb cb cf hz hf
  evt [into_shell hm ha ha' cv hv, eq] with sh eq
  refine ⟨_, sh, fun _ hx hlate => ?_⟩
  rw [RecAt, eq hx]
  dsimp only [f]
  rw [keep, fade_one hlate, one_smul, Pi.neg_apply, Pi.add_apply]
  abel

lemma Hold.chains (h : Hold G n) (hm : m+2 ≤ n) :
    ∃ a : ℋ ℝ, K.Negl a ∧ Ev (0 ≤ a) ∧ Ev (FiniteChains G m a) := by
  obtain ⟨a, ha, ha', hr⟩ := h.picard_radius (n-1)
  refine ⟨_, ha, ha', Ev.forall_iff.mpr fun k => ?_⟩
  let c : ℋ ℝ := -(k : ℝ) - 1
  have hz : Ev (Shell m n a 0) :=
    into_shell hm ha ha' .zero .zero
  have hs : Ev (∀ u, Shell m n a u → ∃ v, Shell m n a v ∧
      ∀ x ∈ work 20, c + 1 ≤ x 0 → RecAt G u v x) :=
    Ev.forall_imp.mpr fun _ => h.step hm ha ha' hr
  evt [hz, hs]
  rw [show c + 1 = -(k : ℝ) from sub_add_cancel ..] at hs
  obtain ⟨u, _, hu, he⟩ := thread (fun _ => Shell m n a)
    (fun _ u v => ∀ x ∈ work 20, -(k : ℝ) ≤ x 0 → RecAt G u v x) hz (fun _ => hs)
  refine ⟨fun i => u (k-i), ?_, ?_⟩
  · exact fun i => ⟨fun _ hx => ((hu _).smooth _ hx).lower le_top, (hu _).small⟩
  · intro i hi
    dsimp only
    rw [show k-i = k-(i+1)+1 by omega]
    exact he _

lemma Base.toCore (h : Base G) (h₀ : ∃ n₀, ∀ n ≥ n₀, Hold G n) : Core G := by
  obtain ⟨n₀, hh⟩ := h₀
  exact
    { h with
      chains := fun m => (hh _ (le_max_left n₀ (m+2))).chains (le_max_right ..)
      unique := ⟨_, fun _ ha => (hh n₀ le_rfl).unique ha⟩
      linear := fun hg => ⟨n₀, fun n hn => (hh (n+2) (by omega)).exactBound hg⟩ }

end

open scoped Tactic.Generic

/-- Ancient chains uniqueness, finite chains existence, and exact bounds. -/
public theorem core_chain : Usually (∀ G : ℋ ER.TenF, Base G → Core G) := by
  generic e =>
    have : Ladder := demand% ladder
    have : Desk := demand% Desk.usually
    have : Wings := demand% wings
    intro G h
    exact h.toCore ((demand% holds) G h)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Outer
