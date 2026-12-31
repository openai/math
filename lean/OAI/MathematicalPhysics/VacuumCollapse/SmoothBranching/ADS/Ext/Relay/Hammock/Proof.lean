module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Hammock.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseSupNorm
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferNorm
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# The hammock construction

Here begins the hammock construction (`Hammock.API` shows its
specification, an auxiliary tool for implementing the exterior
ruling charts of ADS bchirp).

In the zoom field we have a position map from ruling coordinates
to spacetime. There may be large multiplicity (e.g., a deck group).
But a tag cuts out a single sheet, on which we also have
position conditioning.

So we want to invert the position on this sheet. At points
strongly tagged, we prove analytic inversion, even varying the
spectators. We also want sharp widths **through** each inversion.
Using mean-value bounds, we'll charge the radius of analyticity
and a toll for conditioning (which can be much cheaper).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Hammock

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
open DSL Stave Ultra ZoomCalc
open scoped Matrix

section
variable [Zoom]

lemma slide {x y : K} (h : High 0 (x - y)) : y ≤ x + 1 / 100 := by
  have k : Low 0 (1 / (100 : K)) := by zprice []
  have f := h.abs_lt k
  rw [abs_of_pos (by norm_num : (0 : K) < 1 / 100), abs_lt] at f
  linarith only [f]

lemma price_box {x : K} (h : x ∈ Set.Icc 0 1) : Price 0 x :=
  Price.one.of_le h.1 h.2

section
variable {X Y B : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
  {x : X} {p : ℝ}

lemma hol_glue [Arcs B] {f : X → B} {b : B}
    (h : ∀ y ∈ disc p x, f y ≠ b → Hol f (disc p y)) :
    Hol f (disc p x) := by
  by_cases e : ∀ y ∈ disc p x, f y = b
  · exact (Hol.const b).congr (fun _ hy => (e _ hy).symm)
  · push Not at e
    obtain ⟨y, hy, he⟩ := e
    exact disc_eq hy ▸ h y hy he

lemma high_box [ArcTheory] {f : X → K}
    (hf : Hol f (disc p x)) (h : ∀ y, f y ∈ Set.Icc 0 1) {y} (hy : y ∈ disc p x) :
    High 0 (f y - f x) :=
  (hf.high_sub_disc (fun z _ => price_box (h z)) hy mem_disc_self (mem_disc.mp hy)).mono (by simp)

variable [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y] {y : Y} {f : X × Y → B}

omit [Module K Y] [Arcs Y] [Cart Y] in
lemma mount {y'} (hy : y' ∈ disc p y) (t : X) : (t, y') ∈ disc p (t, y) :=
  (show High p (t - t) by rw [sub_self]; exact .zero).pair (mem_disc.mp hy)

omit [Module K Y] [Cart Y] in
lemma hol_slice [Arcs B] (hf : Hol f (disc p (x, y))) : Hol (fun t => f (x, t)) (disc p y) :=
  hf.comp (.pair (.const x) .id) (fun _ hy => mount hy _)

variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

omit [Prices X] [Arcs X] [Cart X] [Prices Y] [Arcs Y] [Cart Y] in
lemma d_slice (g : X × Y → B) (s : X) (t u : Y) :
    difZ (fun z => g (s, z)) t u = difZ g (s, t) (0, u) :=
  difZ_congr_line (Filter.Eventually.of_forall (fun _ =>
    congrArg g (Prod.ext (by simp) rfl)))

end
end

namespace Window
variable [Zoom] {ρ : Type}

abbrev place (w : (ρ → K) → Window K) (z : (ρ → K) × Coord K) : K4 :=
  (w z.1).pos z.2

/-! ## Jacobian inversion -/

def unroll (x : K4) : Coord K := (fun i => x i.castSucc, x 3)

lemma sum_unit (u : K4) : ∑ i, u i • Wing.unit i = unroll u := by
  apply Prod.ext
  · funext i; simp [Prod.fst_sum, Wing.unit, unroll]
  · simp [Prod.snd_sum, Wing.unit, unroll]

lemma unroll_surj : Function.Surjective unroll := by
  rintro ⟨a, b⟩
  refine ⟨Fin.snoc (α := fun _ : Fin (3 + 1) => K) a b, Prod.ext ?_ ?_⟩
  · funext i; exact Fin.snoc_castSucc (α := fun _ : Fin (3 + 1) => K) b a i
  · exact Fin.snoc_last (α := fun _ : Fin (3 + 1) => K) b a

def lift (w : Window K) (a : Coord K) : K4 →ₗ[K] Coord K where
  toFun x := unroll ((w.jac a)⁻¹ *ᵥ x)
  map_add' x y := by rw [Matrix.mulVec_add]; rfl
  map_smul' s x := by rw [Matrix.mulVec_smul]; rfl

variable {w : (ρ → K) → Window K} {e h p : ℝ} {v : ρ → K} {a : Coord K}

lemma d_place (u : Coord K) :
    difZ (w v).pos a u = difZ (place w) (v, a) (0, u) :=
  d_slice (place w) v a u

namespace Clear
variable (c : Clear e w v a)
include c

lemma lift_price {x : K4} (hx : Price p x) : Price (p - 4 * e) ((w v).lift a x) := by
  have hu (i) : Price 0 (Wing.unit i) := by
    constructor
    · intro j; simp [Wing.unit]; split <;> zprice []
    · simp [Wing.unit]; split <;> zprice []
  have m : Price (-e) ((w v).jac a) := by
    intro i j
    change Price _ (difZ (w v).pos a _ i)
    rw [d_place]
    exact c.rate (.pair .zero (hu j)) i
  have hp : Price (p - 4 * e) (((w v).jac a)⁻¹ *ᵥ x) :=
    ((m.matrix_invZ c.jac).mulVec hx).mono (by norm_num; linarith)
  exact ⟨fun i => hp _, hp _⟩

lemma unit : IsUnit ((w v).jac a).det := isUnit_iff_ne_zero.mpr c.jac.ne_zero

variable [Finite ρ] [ArcTheory] (k : HolAt (place w) (v, a))
include k

omit c in
lemma d_unroll (x : K4) :
    difZ (place w) (v, a) (0, unroll x) = (w v).jac a *ᵥ x := by
  have g : (0, unroll x) = ∑ i, x i • ((0 : ρ → K), Wing.unit i) := by
    apply Prod.ext
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum, sum_unit]
  change k.difZLinear _ = _
  rw [g, map_sum]
  funext i
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [mul_comm]
  exact congrArg (· * x j) (congrFun (d_place _).symm _)

lemma d_lift (x : K4) : difZ (place w) (v, a) (0, (w v).lift a x) = x := by
  change difZ _ _ (0, unroll _) = _
  rw [d_unroll k, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ c.unit, Matrix.one_mulVec]

lemma lift_d (u : Coord K) :
    (w v).lift a (difZ (place w) (v, a) (0, u)) = u := by
  obtain ⟨x, rfl⟩ := unroll_surj u
  rw [d_unroll k]
  change unroll (_ *ᵥ _) = _
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ c.unit, Matrix.one_mulVec]

/-- In any regular right inverse germ, we can spend five
conditioning fees to price the derivative. -/
lemma back_rate (e0 : 0 ≤ e) {u : ρ → K} {b : Coord K} (hu : Price 0 u)
    (hp : Price 0 (difZ (place w) (v, a) (u, b))) :
    Price (-(5 * e)) b := by
  rw [show (u, b) = (u, 0) + (0, b) from Prod.ext (add_zero _).symm (zero_add _).symm,
    k.difZ_dir_add] at hp
  have g := (hp.mono (neg_nonpos.mpr e0)).sub (c.rate (hu.pair .zero))
  rw [add_sub_cancel_left] at g
  have f := c.lift_price g
  rw [c.lift_d k] at f
  exact f.mono (by linarith)

end Clear

/-! ## Swivel and pointer -/

section
variable (u : Window K)

/-- Exact tagged representative. -/
structure Hit (j : Branch) (x : K4) (a : Coord K) : Prop where
  pos : u.pos a = x
  tag : 1 / 10 < u.tag j a

def swivel (j : Branch) (x : K4) : Coord K :=
  Classical.epsilon (u.Hit j x)

open Classical in
def tip (j : Branch) (x : K4) : K :=
  if ∃ a, u.Hit j x a then u.tag j (u.swivel j x) else 0

lemma hit {j : Branch} {x : K4} (q : 0 < u.tip j x) :
    u.Hit j x (u.swivel j x) ∧ u.tip j x = u.tag j (u.swivel j x) := by
  by_cases d : ∃ a, u.Hit j x a
  · exact ⟨Classical.epsilon_spec d, ite_eq_left d⟩
  · rw [tip, ite_eq_right d] at q
    exact (lt_irrefl _ q).elim

lemma cov {u' : Window K} {ψ : K4 → K4} (hi : Function.Injective ψ)
    (tg : u'.tag = u.tag) (hp : ∀ a, u'.pos a = ψ (u.pos a)) (j : Branch) (x : K4) :
    u'.swivel j (ψ x) = u.swivel j x ∧ u'.tip j (ψ x) = u.tip j x := by
  have g : u'.Hit j (ψ x) = u.Hit j x := by
    ext a
    exact ⟨fun f => ⟨hi ((hp a).symm.trans f.pos), tg ▸ f.tag⟩,
      fun f => ⟨by rw [hp, f.pos], tg.symm ▸ f.tag⟩⟩
  unfold tip swivel; rw [g, tg]; exact ⟨rfl, rfl⟩

end

variable {j : Branch} {x : K4}

lemma Quality.read (q : Quality h w) (g : (w v).Hit j x a) :
    (w v).swivel j x = a ∧ (w v).tip j x = (w v).tag j a := by
  have e : ∃ b, (w v).Hit j x b := ⟨_, g⟩
  have k : (w v).Hit j x ((w v).swivel j x) := Classical.epsilon_spec e
  have f := q.unique _ _ k.tag g.tag (k.pos.trans g.pos.symm)
  exact ⟨f, by rw [tip, ite_eq_left e, f]⟩

lemma Quality.atZ (q : Quality h w) : HolAt (place w) (v, a) := ⟨_, q.pos.hol _⟩

/-- Inversion budget: pay width `h` and an overhead for conditioning `e`. -/
structure Budget (h e p : ℝ) (w : (ρ → K) → Window K) : Prop where
  quality : Quality h w
  fee : 0 ≤ e
  clear {v : _} {a : _} : (w v).Tagged a → Clear e w v a
  margin : h + 100 * e ≤ p

lemma Quality.budget (q : Quality h w) (hp : 10 ^ 4 * h ≤ p) : Budget h h p w :=
  ⟨q, q.nonneg, q.clear, by linarith only [hp, q.nonneg]⟩

/-! ## Local inversion -/

/-- Proof data for one inversion. -/
structure Anchor (h e p : ℝ) (w : (ρ → K) → Window K) (j : Branch)
    (v : ρ → K) (a : Coord K) : Prop extends Budget h e p w where
  strong : 2 / 10 ≤ (w v).tag j a

abbrev step (w : (ρ → K) → Window K) (v : ρ → K) (a : Coord K)
    (z : (ρ → K) × K4) (b : Coord K) : Coord K :=
  b - (w v).lift a ((w z.1).pos b - z.2)

lemma Budget.paid (g : Budget h e p w) : h ≤ p ∧ h ≤ p - 10 * e := by
  constructor <;> linarith only [g.fee, g.margin]

namespace Anchor
variable [Finite ρ] [ArcTheory]
  (g : Anchor h e p w j v a)
include g

lemma tag {z} (hz : z ∈ disc h (v, a)) : 1 / 10 < (w z.1).tag j z.2 := by
  have f := slide (high_box ((g.quality.tag j).hol (v, a)) (fun _ => g.quality.dye ..) hz)
  linarith only [g.strong, f]

lemma cond : Clear e w v a := g.clear ⟨_, g.tag mem_disc_self⟩

lemma mean {r} {z z'} (hz : z ∈ disc h (v, a)) (hz' : z' ∈ disc h (v, a))
    (hr : Price r (z - z')) : Price (-e + r) (place w z - place w z') :=
  (g.quality.pos.hol _).price_sub_of_difZ
    (fun _ hy _ => (g.clear ⟨_, g.tag hy⟩).rate) hz hz' hr

lemma residual {r} {b} (hb : b ∈ disc h a) (hr : Price r (b - a)) :
    Price (-e + h + 2 * (r - h)) ((w v).pos b - (w v).pos a - difZ (place w) (v, a) (0, b - a)) := by
  have f : Hol (place w) (disc h (v, a)) := g.quality.pos.hol _
  have t := (f.sub (.const _)).price_sub_difZ_disc
    (fun _ hy => g.mean hy mem_disc_self (mem_disc.mp hy).price) (mount hb v)
    (Price.pair (show Price r (v - v) by rw [sub_self]; exact .zero) hr)
  rw [g.quality.atZ.difZ_sub (.const _), difZ_const, sub_zero, sub_self, sub_zero,
    Prod.mk_sub_mk, sub_self] at t
  exact t

lemma basin {z} (hz : z ∈ disc p (v, (w v).pos a)) :
    ∃ r ≥ p - 10 * e, BasinZ (step w v a z) (disc r a) := by
  obtain ⟨d, hd, H⟩ := mem_disc.mp hz
  let r := p - 10 * e + (d - p) / 2
  have hr : p - 10 * e ≤ r := le_add_of_nonneg_right (by linarith only [hd])
  have d₁ := (mem_disc.mp hz).fst.mono g.paid.1
  have d₂ := disc_anti (x := a) (g.paid.2.trans hr)
  have hol : Hol (step w v a z) (disc r a) :=
    Hol.id.sub ((((g.quality.pos.hol (v, a)).comp (.pair (.const z.1) .id)
      fun _ hb => d₁.pair (mem_disc.mp (d₂ hb))).sub (.const _)).linear _)
  refine ⟨r, hr, BasinZ.of_hol (p := r + (d - p) / 2) hol ?_ (by linarith only [hd])⟩
  intro b hb
  have hm : Price (-e + d) ((w z.1).pos b - (w v).pos b) :=
    g.mean (z := (z.1, b)) (d₁.pair (mem_disc.mp (d₂ hb))) (mount (d₂ hb) v)
      (H.fst.pair (show Price d (b - b) by rw [sub_self]; exact .zero))
  have ht := g.residual (d₂ hb) (mem_disc.mp hb).price
  let u := difZ (place w) (v, a) (0, b - a)
  have k : Price (r + (d - p) / 2 + 4 * e) ((w z.1).pos b - z.2 - u) := by
    rw [show _ - _ - u = ((w z.1).pos b - (w v).pos b) +
      ((w v).pos b - (w v).pos a - u) - (z.2 - (w v).pos a) by abel]
    refine ((hm.mono ?_).add (ht.mono ?_)).sub (H.snd.mono ?_) <;>
      dsimp [r] <;> linarith only [g.fee, g.margin]
  have k' := (g.cond.lift_price k).neg
  unfold u at k'
  rw [add_sub_cancel_right, map_sub, g.cond.lift_d g.quality.atZ, neg_sub] at k'
  unfold step
  rwa [sub_right_comm]

lemma hit {z} (hz : z ∈ disc p (v, (w v).pos a)) {r} (hr : p - 10 * e ≤ r)
    (hb : BasinZ (step w v a z) (disc r a)) :
    (w z.1).Hit j z.2 (fixedZ (step w v a z) (disc r a)) := by
  constructor
  · have k := g.cond.d_lift g.quality.atZ
    have t := hb.fixed
    unfold step at t
    rw [sub_eq_self] at t
    apply sub_eq_zero.mp
    refine (k _).symm.trans ?_
    rw [t]
    exact map_zero g.quality.atZ.difZLinear
  · exact g.tag (z := (z.1, _)) (((mem_disc.mp hz).fst.mono g.paid.1).pair
      ((mem_disc.mp hb.mem).mono (g.paid.2.trans hr)))

end Anchor

abbrev spin (w : (ρ → K) → Window K) (j : Branch) (z : (ρ → K) × K4) :=
  (w z.1).swivel j z.2

abbrev lamp (w : (ρ → K) → Window K) (j : Branch) (z : (ρ → K) × K4) :=
  (w z.1).tip j z.2

variable {z : (ρ → K) × K4}

lemma Quality.lamp_box (q : Quality h w) (t : (ρ → K) × K4) : lamp w j t ∈ Set.Icc 0 1 := by
  unfold lamp tip
  split
  · exact q.dye ..
  · exact ⟨le_rfl, zero_le_one⟩

variable [Finite ρ] [ArcTheory]

lemma Anchor.hol (g : Anchor h e p w j v a) :
    Hol (spin w j) (disc p (v, (w v).pos a)) := by
  choose! r hr hb using fun z hz => g.basin (z := z) hz
  refine (hol_fixedZ hb ⟨_, .const a, fun _ _ => mem_disc_self⟩ ?_).congr ?_
  · refine Hol.id.snd.sub
      ((((g.quality.pos.hol (v, a)).comp (.pair (.fst (.fst .id)) (.snd .id)) ?_).sub
        (.snd (.fst .id))).linear _)
    exact fun _ ht => ((mem_disc.mp ht.1).fst.mono g.paid.1).pair
      ((mem_disc.mp ht.2).mono (g.paid.2.trans (hr _ ht.1)))
  · intro z hz
    exact (g.quality.read (g.hit hz (hr _ hz) (hb _ hz))).1.symm

namespace Budget
variable (g : Budget h e p w) (s : 2 / 10 ≤ lamp w j z)
include g s

omit [Finite ρ] [ArcTheory] in
lemma anchor : Anchor h e p w j z.1 (spin w j z) ∧ (z.1, (w z.1).pos (spin w j z)) = z := by
  obtain ⟨k, d⟩ := (w z.1).hit (lt_of_lt_of_le (by norm_num) s)
  exact ⟨⟨g, s.trans_eq d⟩, Prod.ext rfl k.pos⟩

lemma hol_spin : Hol (spin w j) (disc p z) :=
  (g.anchor s).2 ▸ (g.anchor s).1.hol

lemma persists {t} (ht : t ∈ disc p z) :
    spin w j t ∈ disc (p - 10 * e) (spin w j z) ∧
    lamp w j t = (w t.1).tag j (spin w j t) := by
  obtain ⟨G, eq⟩ := g.anchor s
  rw [← eq] at ht
  obtain ⟨_, hr, hb⟩ := G.basin ht
  obtain ⟨f, d⟩ := g.quality.read (G.hit ht hr hb)
  unfold spin
  rw [f]
  exact ⟨disc_anti hr hb.mem, d⟩

lemma hol_lamp : Hol (lamp w j) (disc p z) := by
  refine (((g.quality.tag j).hol (z.1, spin w j z)).comp
    (.pair (.fst .id) (g.hol_spin s)) ?_).congr (fun _ ht => (g.persists s ht).2.symm)
  exact fun _ ht => ((mem_disc.mp ht).fst.mono g.paid.1).pair
    ((mem_disc.mp (g.persists s ht).1).mono g.paid.2)

lemma glow {t} (ht : t ∈ disc p z) :
    lamp w j z ≤ lamp w j t + 1 / 100 :=
  slide (high_box (g.hol_lamp s) (fun _ => g.quality.lamp_box _) ht)

end Budget

end Window

/-! ## Decoding

We remember seats (the actual inverse coordinates, smoothly cut off)
and two gates, *lip* and *spark*, actually three if one counts the
seat cutoff. Each is through a slightly smaller region of the tag,
so for example through the lip region we have exact inversion on a
whole analytic disc. Sparks let us build partitions of unity.
-/

section
variable {ι : Type} [LinearOrder ι] [Fintype ι]

/-- Contribution of a gate in a partition of unity. -/
def credit {A : Type} [Field A] (f : ι → A) (i : ι) : A :=
  f i * ∏ j with j < i, (1 - f j)

variable [Zoom] {f : ι → K} {i : ι}

lemma credit_ne (hf : credit f i ≠ 0) : f i ≠ 0 :=
  left_ne_zero_of_mul hf

lemma credit_box (hf : ∀ j, f j ∈ Set.Icc 0 1) : credit f i ∈ Set.Icc 0 1 := by
  have h j : 0 ≤ 1 - f j := sub_nonneg.mpr (hf j).2
  have g : 0 ≤ ∏ j with j < i, (1 - f j) := Finset.prod_nonneg (fun j _ => h j)
  exact ⟨mul_nonneg (hf i).1 g, (mul_le_of_le_one_left g (hf i).2).trans (Finset.prod_le_one₀
    (fun j _ => h j) fun j _ => sub_le_self _ (hf j).1)⟩

lemma credit_sum (hf : f i = 1) : ∑ j, credit f j = 1 := by
  have q := Finset.prod_sub_ordered Finset.univ (fun _ => 1) f
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.mpr hf.symm)] at q
  symm
  simpa only [Finset.prod_const_one, mul_one, sub_eq_zero, credit] using q.symm

lemma hol_credit {X : Type} [Arcs X] {g : X → ι → K} {s : Set X}
    (h : ∀ j, Hol (fun x => g x j) s) (j : ι) : Hol (fun x => credit (g x) j) s :=
  (h j).mul (fun _ ha hb => Arc.prodZ (fun k _ => (Arc.const _).sub (h k ha hb)))

end

namespace Window
variable [Zoom] {ρ : Type}

def gate (n x : K) : K := (10 * x - n).smoothTransition

lemma gate_box (n x) : gate n x ∈ Set.Icc 0 1 :=
  ⟨K.smoothTransition.nonneg _, K.smoothTransition.le_one _⟩

lemma gate_ne {n x} (h : gate n x ≠ 0) : n / 10 ≤ x :=
  le_of_not_gt (fun g => h (K.smoothTransition.zero_of_nonpos (by linarith only [g])))

lemma gate_one {n x : K} (h : (n + 1) / 10 ≤ x) : gate n x = 1 :=
  K.smoothTransition.one_of_one_le (by linarith only [h])

section
variable (u : Window K)

def seat (j : Branch) (x : K4) := gate 3 (u.tip j x) • u.swivel j x

def lip (j : Branch) (x : K4) := gate 5 (u.tip j x)

def spark (j : Branch) (x : K4) := gate 7 (u.tip j x)

def autograph (j : Branch) (x : K4) := credit (fun k => u.spark k x) j

lemma spark_box (j x) : u.spark j x ∈ Set.Icc 0 1 := gate_box ..

lemma autograph_box (j x) : u.autograph j x ∈ Set.Icc 0 1 :=
  credit_box (fun k => u.spark_box k x)

def Seated (j : Branch) (x : K4) : Prop := 9 / 20 ≤ u.tip j x

def Open (j : Branch) (x : K4) : Prop := 13 / 20 ≤ u.tip j x

variable {j : Branch} {x : K4}

lemma seated_of_lip (h : u.lip j x ≠ 0) : u.Seated j x :=
  le_trans (by norm_num) (gate_ne h)

lemma open_of_spark (h : u.spark j x ≠ 0) : u.Open j x :=
  le_trans (by norm_num) (gate_ne h)

lemma open_of_autograph (h : u.autograph j x ≠ 0) : u.Open j x :=
  u.open_of_spark (credit_ne (f := fun k => u.spark k x) h)

variable {u}

lemma Open.lip (h : u.Open j x) : u.lip j x = 1 := gate_one (le_trans (by norm_num) h)

lemma Open.seated (h : u.Open j x) : u.Seated j x :=
  u.seated_of_lip (by rw [h.lip]; exact one_ne_zero)

lemma seat_thick (h : 4 / 10 ≤ u.tip j x) :
    u.seat j x = u.swivel j x ∧ u.Hit j x (u.seat j x) := by
  rw [seat, gate_one (le_trans (by norm_num) h), one_smul]
  exact ⟨rfl, (u.hit (lt_of_lt_of_le (by norm_num) h)).1⟩

lemma Seated.hit (h : u.Seated j x) : u.Hit j x (u.seat j x) :=
  (seat_thick (le_trans (by norm_num) h)).2

lemma Hit.tagged {a : Coord K} (g : u.Hit j x a) : u.Tagged a := ⟨_, g.tag⟩

lemma seat_support (h : u.seat j x ≠ 0) :
    ∃ a r, u.Tagged a ∧ u.pos a = x ∧ r ∈ Set.Icc (0 : K) 1 ∧ u.seat j x = r • a := by
  have f : gate 3 (u.tip j x) ≠ 0 := fun e => h (by rw [seat, e, zero_smul])
  have g := (u.hit (lt_of_lt_of_le (by norm_num) (gate_ne f))).1
  exact ⟨_, _, g.tagged, g.pos, gate_box .., rfl⟩

end

abbrev row (w : (ρ → K) → Window K) (j : Branch) (z : (ρ → K) × K4) :=
  (w z.1).seat j z.2

variable {w : (ρ → K) → Window K} {h e p : ℝ} {j : Branch} {v : ρ → K}

lemma Quality.spark (q : Quality h w) {a x}
    (hp : (w v).pos a = x) (ht : 9 / 10 ≤ (w v).tag j a) : (w v).spark j x = 1 :=
  gate_one (le_trans (by norm_num) (ht.trans_eq
    (q.read ⟨hp, lt_of_lt_of_le (by norm_num) ht⟩).2.symm))

variable [Finite ρ] [ArcTheory] {z : (ρ → K) × K4}

namespace Budget
variable (g : Budget h e p w)
include g

lemma ticket (s : (w z.1).Seated j z.2) {t} (ht : t ∈ disc p z) :
    (w t.1).seat j t.2 = (w t.1).swivel j t.2 ∧ (w t.1).Hit j t.2 ((w t.1).seat j t.2) := by
  apply seat_thick
  have f : (9 : K) / 20 ≤ lamp w j t + 1 / 100 :=
    le_trans s (g.glow (le_trans (by norm_num) s) ht)
  linarith only [f]

lemma swing (s : (w z.1).Seated j z.2) {t} (ht : t ∈ disc p z) :
    (t.1, row w j t) ∈ disc (p - 10 * e) (z.1, row w j z) := by
  rw [row, row, (g.ticket s ht).1, (g.ticket s mem_disc_self).1]
  exact ((mem_disc.mp ht).fst.mono (by linarith only [g.fee])).pair
    (mem_disc.mp (g.persists (le_trans (by norm_num) s) ht).1)

lemma spark_open (s : (w z.1).spark j z.2 ≠ 0) {t} (ht : t ∈ disc p z) :
    (w t.1).Open j t.2 := by
  have f := (gate_ne s).trans (g.glow (le_trans (by norm_num) (gate_ne s)) ht)
  unfold Open
  linarith only [f]

lemma open_lip (s : (w z.1).Open j z.2) {t} (ht : t ∈ disc p z) :
    (w t.1).lip j t.2 = 1 := by
  have f : (13 : K) / 20 ≤ lamp w j t + 1 / 100 :=
    le_trans s (g.glow (le_trans (by norm_num) s) ht)
  exact gate_one (by linarith only [f])

variable [ElemTheory]

lemma hol_gate {n : K} (hn : 3 ≤ n) :
    Hol (fun t => gate n (lamp w j t)) (disc p z) := by
  apply hol_glue (b := 0)
  intro y _ hy
  have s : 2 / 10 ≤ lamp w j y := (show (2 : K) / 10 ≤ n / 10 by linarith only [hn]).trans (gate_ne hy)
  have f := g.hol_lamp s
  refine (hol_smoothTransition (10 * lamp w j y - n)).comp
    (((Hol.const 10).mul f).sub (.const n)) ?_
  intro t ht
  have q := high_box f (fun _ => g.quality.lamp_box _) ht
  rw [mem_disc, sub_sub_sub_cancel_right, ← mul_sub]
  zprice [q]

lemma hol_seat (j) : Hol (row w j) (disc p z) := by
  apply hol_glue (b := 0)
  intro y _ hy
  have d : gate 3 (lamp w j y) ≠ 0 := fun e => hy (by rw [row, seat, e, zero_smul])
  exact (g.hol_gate le_rfl).smul (g.hol_spin (le_trans (by norm_num) (gate_ne d)))

lemma hol_lip (j) : Hol (fun t => (w t.1).lip j t.2) (disc p z) :=
  g.hol_gate (by norm_num)

lemma hol_spark (j) : Hol (fun t => (w t.1).spark j t.2) (disc p z) :=
  g.hol_gate (by norm_num)

lemma hol_autograph (j) : Hol (fun t => (w t.1).autograph j t.2) (disc p z) :=
  hol_credit (fun k => g.hol_spark k) j

/-- Weighted payload on the inverse branch. -/
lemma hol_weighted {f : (ρ → K) × K4 → K} (hf : Hol f (disc p z))
    (hs : ∀ {t}, f t ≠ 0 → (w t.1).Seated j t.2)
    {L : (ρ → K) × Coord K → K} (hL : ∀ t, Hol L (disc (p - 10 * e) t)) :
    Hol (fun t => f t * L (t.1, row w j t)) (disc p z) := by
  apply hol_glue (b := 0)
  intro y hy ne
  exact (hf.center hy).mul ((hL _).comp (.pair (.fst .id) (g.hol_seat j))
    (fun _ ht => g.swing (hs (left_ne_zero_of_mul ne)) ht))

lemma d_pos (s : (w z.1).Seated j z.2) (u) :
    difZ (place w) (z.1, row w j z) (u.1, difZ (row w j) z u) = u.2 := by
  have i : HasDifZ (fun t => t) z u u := .id
  have d := (i.fst.pair (((g.hol_seat j).at_disc mem_disc_self).hasDifZ _)).comp
    g.quality.atZ
  exact (d.congr (g := Prod.snd) (Filter.eventually_of_mem (disc_mem_nhdsZ p)
    (fun _ ht => (g.ticket s ht).2.pos))).difZ.symm.trans i.snd.difZ

lemma d_price {u} (s : (w z.1).Seated j z.2) {r} (r0 : 0 ≤ r)
    (hr : Clear r w z.1 (row w j z)) (hu : Price 0 u) :
    Price (-(5 * r)) (difZ (row w j) z u) :=
  hr.back_rate g.quality.atZ r0 hu.fst (by rw [g.d_pos s]; exact hu.snd)

end Budget
end Window

/-! ## Rendering the gates

The raw position map and tags need not be regular, so we don't
want to invert position maps literally. For each tag we
minimize a loss up to a flat tolerance in a cube guaranteed
to catch strongly tagged representatives at zoom. The loss
asks for matching position and a modest lower bound on the tag.

Say the zoom field has a strongly tagged representative.
Then the decoded candidate at zoom has zero loss, so agrees
with this exact representative.

In the fallback regime, we can damp the gates by a residual
check. Even if we're tempted to report a nonzero gate from
an inexact candidate, it would have enough accuracy and tag
strength for analytic inversion, returning us to the previous
case. Thus we render zero correctly as well.
-/

namespace Window
variable (u : Window ℝ) (j : Branch) (x : Fin 4 → ℝ)

def radius := (1 + ‖x - u.origin‖+u.tau⁻¹) ^ 2 + 1

def loss (a : Coord ℝ) :=
  ‖u.pos a - x‖ + max (2 / 10 - u.tag j a) 0

def find : Coord ℝ :=
  Classical.epsilon fun a =>
    ‖a‖ ≤ u.radius x ∧ ∀ b, ‖b‖ ≤ u.radius x →
      u.loss j x a ≤ u.loss j x b + Real.smoothTransition u.tau

def level :=
  let a := u.find j x
  u.tag j a * max (1 - u.loss j x a / u.tau) 0

def seatR := Real.smoothTransition (10 * u.level j x - 3) • u.find j x

def lipR := Real.smoothTransition (10 * u.level j x - 5)

def sparkR := Real.smoothTransition (10 * u.level j x - 7)

def autographR := credit (fun k => u.sparkR k x) j

lemma find_spec (h : 0 < u.tau) :
    ‖u.find j x‖ ≤ u.radius x ∧ ∀ b, ‖b‖ ≤ u.radius x →
      u.loss j x (u.find j x) ≤ u.loss j x b + Real.smoothTransition u.tau := by
  unfold find
  refine Classical.epsilon_spec (p := fun a => ‖a‖ ≤ u.radius x ∧ ∀ b, ‖b‖ ≤ u.radius x →
    u.loss j x a ≤ u.loss j x b + Real.smoothTransition u.tau) ?_
  let s := u.loss j x '' {a | ‖a‖ ≤ u.radius x}
  have ne : s.Nonempty := ⟨_, 0, by
    change ‖(0 : Coord ℝ)‖ ≤ _
    rw [norm_zero]; unfold radius; positivity, rfl⟩
  have bd : BddBelow s := by
    refine ⟨0, ?_⟩
    rintro _ ⟨_, _, rfl⟩
    unfold loss; positivity
  obtain ⟨_, ⟨a, ha, rfl⟩, ht⟩ := exists_lt_of_csInf_lt ne
    (lt_add_of_pos_right _ (Real.smoothTransition.pos_of_pos h))
  exact ⟨a, ha, fun b hb => ht.le.trans
    (add_le_add_left (csInf_le bd ⟨b, hb, rfl⟩) _)⟩

end Window

namespace Window
variable [Zoom]

lemma size_bound (x : K4) (i) : |x i| ≤ Cart.size x :=
  ((Reads.rep x).apply i).abs.le (Reads.rep x).size (.of_forall (norm_le_pi_norm (rep x) i))

lemma size_zero : Cart.size (0 : K4) = 0 := by
  have g : Reads (0 : K4) (fun [_] => (0 : Fin 4 → ℝ)) := .zero
  refine g.size.uniq (Reads.zero.congr (.of_forall ?_))
  exact norm_zero.symm

variable {ρ : Type}

def cost (u : Window K) (j : Branch) (x : K4) (a : Coord K) :=
  Cart.size (u.pos a - x) + max (2 / 10 - u.tag j a) 0

/-- Minimal against any strong hit is all we need. -/
def Exact (u : Window K) (j : Branch) (x : K4) (a : Coord K) : Prop :=
  ∀ b, u.pos b = x → 2 / 10 ≤ u.tag j b → u.cost j x a ≤ 0

def test (u : Window K) (j : Branch) (x : K4) (a : Coord K) :=
  u.tag j a * max (1 - u.cost j x a / u.tau) 0

lemma cost_bound (u : Window K) (j x a i) : |(u.pos a - x) i| ≤ u.cost j x a :=
  (size_bound _ _).trans (le_add_of_nonneg_right (le_max_right _ _))

lemma cost_nn (u : Window K) (j x a) : 0 ≤ u.cost j x a :=
  (abs_nonneg _).trans (cost_bound u j x a 0)

namespace Quality
variable {h : ℝ} {w : (ρ → K) → Window K} (q : Quality h w) {v : ρ → K}
  {a : Coord K} {j : Branch} {x : K4}
include q

lemma matches_tip (ha : (w v).Exact j x a) (g : 2 / 10 ≤ (w v).tip j x) :
    a = (w v).swivel j x ∧ (w v).test j x a = (w v).tip j x := by
  obtain ⟨ht, d⟩ := (w v).hit (lt_of_lt_of_le (by norm_num) g)
  have f := ha _ ht.pos (g.trans_eq d)
  have hp : (w v).pos a = x := by
    apply sub_eq_zero.mp
    funext i
    exact abs_nonpos_iff.mp ((cost_bound _ _ _ _ i).trans f)
  have k := le_antisymm f (cost_nn ..)
  rw [cost, hp, sub_self, size_zero, zero_add, max_le_iff, sub_nonpos] at f
  have r := q.read (j:=j) ⟨hp, lt_of_lt_of_le (by norm_num) f.1⟩
  exact ⟨r.1.symm, by rw [test, k, zero_div, sub_zero, max_eq_left zero_le_one, mul_one, r.2]⟩

lemma accurate [ArcTheory] [Finite ρ] (ht : 3 / 10 ≤ (w v).test j x a) :
    2 / 10 ≤ (w v).tip j x := by
  have low : 3 / 10 ≤ (w v).tag j a :=
    ht.trans (mul_le_of_le_one_right (q.dye v j a).1
      (max_le (sub_le_self _ (div_nonneg (cost_nn ..) (q.tau_pos _).le)) zero_le_one))
  have small : (w v).cost j x a ≤ (w v).tau := by
    by_contra! c
    rw [test, max_eq_right (sub_nonpos.mpr ((one_le_div (q.tau_pos _)).mpr c.le)),
      mul_zero] at ht
    norm_num at ht
  have h₁ : 3 / 10 ≤ lamp w j (v, (w v).pos a) :=
    low.trans_eq (q.read ⟨rfl, lt_of_lt_of_le (by norm_num) low⟩).2.symm
  have h₂ : x ∈ disc (10 ^ 4 * h) ((w v).pos a) :=
    (high_pi_iff.mpr (fun i => (q.tau_high v).of_abs_le
      (((cost_bound _ _ _ _ i).trans small).trans (le_abs_self _)))).sub_symm
  have hg := (q.budget le_rfl).glow (le_trans (by norm_num) h₁) (mount h₂ v)
  linarith only [h₁, hg]

lemma matches_gate [ArcTheory] [Finite ρ] (ha : (w v).Exact j x a) {n} (hn : 3 ≤ n) :
    gate n ((w v).test j x a) = gate n ((w v).tip j x) := by
  by_cases g : 2 / 10 ≤ (w v).tip j x
  · rw [(q.matches_tip ha g).2]
  · have d : ¬ 3 / 10 ≤ (w v).test j x a := (g <| q.accurate ·)
    unfold gate
    rw [K.smoothTransition.zero_of_nonpos (by linarith only [d, hn]),
        K.smoothTransition.zero_of_nonpos (by linarith only [g, hn])]

variable {u : Hy (Window ℝ)} (r : (w v).Renders u) {y : Hy (Fin 4 → ℝ)}
include r

omit q in
lemma reads_loss (j) (hx : Reads x y) {b : Hy (Coord ℝ)} (hb : Reads a b) :
    Reads ((w v).cost j x a) (u.loss j y b) :=
  (((r.pos.reads_univ hb).sub hx).size).add
    ((((Reads.ofNat 2).div (.ofNat 10) (by norm_num)).sub
       ((r.tag j).reads_univ hb)).max .zero)

lemma reads_find (j) (hx : Reads x y) : ∃ a, Reads a (u.find j y) ∧ (w v).Exact j x a := by
  have t := q.tau_pos v
  have rr := ((((Reads.one.add (hx.sub r.origin).size).add (r.tau.inv t.ne')).pow 2).add .one)
  obtain ⟨a, ha⟩ : ∃ a : Coord K, Reads a (u.find j y) := Moderate.exists_norm_value
    (rr.moderate.of_bound (.of_le (.of_forall (norm_nonneg _))
      ((r.tau.ev_pos t).mono fun hs => (u.find_spec _ _ hs).1)))
  refine ⟨a, ha, ?_⟩
  intro b hb g
  have i := q.growth ⟨j, lt_of_lt_of_le (by norm_num) g⟩
  rw [hb] at i
  have m := (Reads.rep b).size.ev_lt rr (i.trans_lt (lt_add_one _))
  have k := (reads_loss r j hx ha).le ((reads_loss r j hx (.rep b)).add r.tau.smoothTransition)
    (by
      filter_upwards [m, r.tau.ev_pos t] with _ hm ht
      exact (u.find_spec _ _ ht).2 _ hm.le)
  rwa [K.smoothTransition.zero_of_small ((q.tau_high v).mono (by linarith only [q.nonneg])),
    add_zero, cost.eq_def _ _ _ b, hb, sub_self, size_zero, zero_add,
    max_eq_right (sub_nonpos.mpr g)] at k

variable [Finite ρ] [ArcTheory]

lemma decoded (j) (hx : Reads x y) :
    Reads ((w v).seat j x) (u.seatR j y) ∧
    Reads ((w v).lip j x) (u.lipR j y) ∧
    Reads ((w v).spark j x) (u.sparkR j y) := by
  obtain ⟨a, r₀, ha⟩ := q.reads_find r j hx
  have f : Reads ((w v).test j x a) (u.level j y) :=
    ((r.tag j).reads_univ r₀).mul
      ((Reads.one.sub ((reads_loss r j hx r₀).div r.tau (q.tau_pos v).ne')).max .zero)
  have g {n : K} {m : ℝ} (hn : 3 ≤ n) (nr : Reads n m) :
      Reads (gate n ((w v).tip j x)) (Real.smoothTransition (10 * u.level j y - m)) := by
    rw [← q.matches_gate ha hn]
    exact (((Reads.ofNat _).mul f).sub nr).smoothTransition
  refine ⟨?_, g (by norm_num) (.ofNat _), g (by norm_num) (.ofNat _)⟩
  have e : (w v).seat j x = gate 3 ((w v).tip j x) • a := by
    unfold seat
    by_cases d : gate 3 ((w v).tip j x) = 0
    · rw [d, zero_smul, zero_smul]
    · rw [← (q.matches_tip ha (le_trans (by norm_num) (gate_ne d))).1]
  rw [e]
  exact (g le_rfl (.ofNat _)).smul r₀

end Quality
end Window

lemma reads_credit [Zoom] {ι : Type} [LinearOrder ι] [Fintype ι]
    {f : ι → K} {g : Hy (ι → ℝ)} (h : ∀ j, Reads (f j) (g j)) (i : ι) :
    Reads (credit f i) (credit g i) := by
  have t (s : Finset ι) : Reads (∏ j ∈ s, (1 - f j)) (∏ j ∈ s, (1 - g j)) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using (Reads.one (A := K))
    | insert j s hj ih =>
      simpa only [Finset.prod_insert hj] using (Reads.one.sub (h j)).mul ih
  exact (h i).mul (t _)

namespace Window
variable [Zoom] {ρ : Type} {h e p : ℝ} {w : (ρ → K) → Window K}

def Quality.raw (q : Quality h w) : Hy ((ρ → ℝ) → Window ℝ) :=
  fun [_] v => {
    pos := fun a => q.pos.lifts.model (v, a)
    tag := fun j a => (q.tag j).lifts.model (v, a)
    origin := q.origin.model v
    tau := q.tau.model v }

lemma Quality.raw_ok (q : Quality h w) {v} {s : Hy (ρ → ℝ)} (hs : Reads v s) :
    (w v).Renders (q.raw s) where
  pos := fun _ _ _ ha => q.pos.lifts.models.reads_univ (hs.pair ha)
  tag j := fun _ _ _ ha => (q.tag j).lifts.models.reads_univ (hs.pair ha)
  origin := q.origin.models.reads_univ hs
  tau := q.tau.models.reads_univ hs

variable [Finite ρ] [ArcTheory]

lemma Quality.reads_autograph (q : Quality h w) {v} {u : Hy (Window ℝ)} (r : (w v).Renders u)
    (j) {x} {y : Hy (Fin 4 → ℝ)} (hx : Reads x y) :
    Reads ((w v).autograph j x) (u.autographR j y) :=
  reads_credit (fun k => (q.decoded r k hx).2.2) j

variable [ElemTheory]

lemma Budget.seat (g : Budget h e p w) (j) : UniformZ p (row w j) where
  hol _ := g.hol_seat j
  lifts := ⟨fun z => (g.quality.raw z.1).seatR j z.2, fun _ _ _ hz =>
    (g.quality.decoded (g.quality.raw_ok hz.fst) j hz.snd).1⟩

lemma Budget.autograph (g : Budget h e p w) (j) :
    UniformZ p (fun z : (ρ → K) × K4 => (w z.1).autograph j z.2) where
  hol _ := g.hol_autograph j
  lifts := ⟨fun z => (g.quality.raw z.1).autographR j z.2, fun _ _ _ hz =>
    g.quality.reads_autograph (g.quality.raw_ok hz.fst) j hz.snd⟩

end Window

/-!
## Charts and sails from windows

We finish the hammock construction. See `API` for the criteria.
We now have smoothly cut-off inverses (`seat`) on the
tagged sheets of the position map. Around active seats we
have spark gates and their partition weights. Thus we build
ruling charts.

The `Warm` construction also makes a sail (tile phases). Here
the windows are in a pair (wings). We push the individual
phases to spacetime by the seats, cutting off through a
collar of each gate, to give the "wires". We use the sparks'
partition of unity to combine wire gradients for the sail
frequency and wire harmonics for tile characters of a mast.
While the phase agreements might be only modulo integers
and only in lit regions, this works since each contribution
at a lit point takes account of the same local phase.

This implements some geometry for the chirp constructions
of ADS bchirp.
-/

abbrev Peg := Bool ×ₗ Branch

namespace Warm

section
variable [Zoom] (c : Warm K)

def wire (j : Peg) (x : K4) :=
  let i := (ofLex j).1
  let k := (ofLex j).2
  (c.window i).lip k x * c.phase i ((c.window i).seat k x).1

def weight (j : Peg) (x : K4) :=
  credit (fun k : Peg => (c.window (ofLex k).1).spark (ofLex k).2 x) j

def frequency (x : K4) (i : Fin 4) :=
  ∑ j : Peg, c.weight j x * difZ (c.wire j) x (Pi.single i 1)

def character (k : K) (x : K4) :=
  ∑ j : Peg, c.weight j x • KC.wave (k * c.wire j x)

end

variable (c : Warm ℝ)

def wireR (j : Peg) (x) :=
  let i := (ofLex j).1
  let k := (ofLex j).2
  (c.window i).lipR k x * c.phase i ((c.window i).seatR k x).1

def weightR (j : Peg) (x) :=
  credit (fun k : Peg => (c.window (ofLex k).1).sparkR (ofLex k).2 x) j

def frequencyR (x) (i : Fin 4) :=
  ∑ j : Peg, c.weightR j x *
    Render.difZ (c.window (ofLex j).1).tau (c.wireR j) x (Pi.single i 1)

end Warm

def rawRig : Mechanism ℝ where
  back := Window.seatR
  share := Window.autographR
  freq := Warm.frequencyR

variable [Zoom] {ρ : Type}

def rig : Mechanism K where
  back := Window.seat
  share := Window.autograph
  freq := Warm.frequency

def rigging : Sim where
  toMechanism := rig
  tile := Warm.character

/-! ## Signals on one window -/

lemma spread {ι : Type} [Fintype ι] {A : Type} [AddCommGroup A] [Module K A]
    {w : ι → K} {f : ι → A} {a : A} (hw : ∑ j, w j = 1)
    (hf : ∀ j, w j ≠ 0 → f j = a) : ∑ j, w j • f j = a := calc
  _ = ∑ j, w j • a := Finset.sum_congr rfl (fun j _ => by
    by_cases d : w j = 0
    · rw [d, zero_smul, zero_smul]
    · rw [hf j d])
  _ = _ := by rw [← Finset.sum_smul, hw, one_smul]

namespace Window

lemma witness {u : Window K} {L} (f : Coats u L) {x} (g : rig.push u L x ≠ 0) :
    ∃ a, u.pos a = x ∧ u.Tagged a ∧ 0 < L a := by
  by_contra h
  refine g (Finset.sum_eq_zero (fun j _ => ?_))
  by_contra d
  obtain ⟨s, t⟩ := mul_ne_zero_iff.mp d
  have e := (u.open_of_autograph s).seated.hit
  exact h ⟨_, e.pos, e.tagged, (f.bound _).1.lt_of_ne (Ne.symm t)⟩

variable {h : ℝ} {w : (ρ → K) → Window K} {v : ρ → K}

namespace Quality
variable (q : Quality h w) {L} (f : Coats (w v) L) {a : Coord K}
include q f

lemma spark_full (g : 0 < L a) : ∃ j, (w v).spark j ((w v).pos a) = 1 := by
  obtain ⟨_, j, hp, ht⟩ := f.cover g
  exact ⟨j, q.spark hp.symm ht⟩

lemma share_sum (g : 0 < L a) :
    ∑ j, rig.share (w v) j ((w v).pos a) = 1 := by
  obtain ⟨j, d⟩ := q.spark_full f g
  exact credit_sum (i := j) d

lemma lit (g : 0 < L a) : rig.push (w v) L ((w v).pos a) = L a := by
  refine spread (q.share_sum f g) ?_
  intro j hj
  have d := ((w v).open_of_autograph hj).seated.hit
  exact (f.agree d.pos.symm g (.inr d.tagged)).symm

lemma push : PushLaw rig (w v) L where
  bound x := by
    by_cases g : rig.push (w v) L x = 0
    · rw [g]; exact ⟨le_rfl, zero_le_one⟩
    · obtain ⟨_, rfl, _, ha⟩ := witness f g
      rw [q.lit f ha]
      exact f.bound _
  lit := q.lit f
  tagged {b} hb := by
    by_cases g : rig.push (w v) L ((w v).pos b) = 0
    · rcases (f.bound b).1.eq_or_lt with d | d
      · exact g.trans d
      · exact q.lit f d
    obtain ⟨_, e, _, d⟩ := witness f g
    rw [← e, q.lit f d]
    exact f.agree e d (.inr hb)
  witness g := by
    obtain ⟨_, rfl, t, d⟩ := witness f g.ne'
    exact ⟨_, rfl, t, q.lit f d⟩

omit f

lemma legal (g : CoatChart (w v) L) : (rig.chart (w v) L).Legal where
  light := g.bound
  pad := (q.push g.toCoats).bound
  share := (w v).autograph_box
  sum_share s := by
    obtain ⟨_, rfl, _, d⟩ := witness g.toCoats s.ne'
    exact q.share_sum g.toCoats d
  pad_at := q.lit g.toCoats
  pos_back _ d := ((w v).open_of_autograph d.ne').seated.hit.pos
  light_back _ d := by
    have t := ((w v).open_of_autograph d.ne').seated.hit
    exact ((q.push g.toCoats).tagged t.tagged).symm.trans (congrArg _ t.pos)
  deck_snd d := (g.deck d.left d.right d.pos).snd
  deck_light d := (g.deck d.left d.right d.pos).light
  deck_pos d := (g.deck d.left d.right d.pos).pos
  deck_dif d := (g.deck d.left d.right d.pos).dif

variable [ArcTheory] [Finite ρ]

lemma render_push {u : Hy (Window ℝ)} {l : Hy (Paint ℝ)}
    (r : (w v).Renders u) (m : Models L l) :
    Models (rig.push (w v) L) (rawRig.push u l) :=
  fun _ _ _ hx => Reads.sum (fun j _ =>
    (q.reads_autograph r j hx).mul (m.reads_univ (q.decoded r j hx).1))

lemma ok : WindowOK rig rawRig (w v) where
  push := q.push
  share := (w v).autograph_box
  tagged d := ((w v).open_of_autograph d.ne').seated.hit.tagged
  support d := by
    obtain ⟨_, _, t, e, _⟩ := seat_support d
    exact ⟨_, t, e⟩
  support_eq := seat_support
  pos_back d := ((w v).open_of_autograph d.ne').seated.hit.pos
  chart := q.legal
  renders r m := {
    pos := r.pos
    back := fun j _ _ _ hx => (q.decoded r j hx).1
    share := fun j _ _ _ hx => q.reads_autograph r j hx
    light := m
    pad := q.render_push r m }
  cov hi tg hp j x := by
    have t (k) := (w v).cov hi tg hp k x
    simp [rig, seat, autograph, Window.spark, fun k => (t k).1, fun k => (t k).2]

end Quality

namespace Budget
variable [Finite ρ] [ArcTheory] [ElemTheory]
  {e p η : ℝ} (g : Budget h e p w)
  {L : (ρ → K) → Paint K} (hL : UniformZ (p - 100 * e) (Function.uncurry L))
include g hL

lemma push : UniformZ p (fun z : (ρ → K) × K4 => rig.push (w z.1) (L z.1) z.2) where
  lifts := ⟨fun z => rawRig.push (g.quality.raw z.1) (fun y => hL.lifts.model (z.1, y)) z.2,
    fun _ _ _ hz => (g.quality.render_push (g.quality.raw_ok hz.fst)
      (fun _ _ _ hy => hL.lifts.models.reads_univ (hz.fst.pair hy))).reads_univ hz.snd⟩
  hol _ := Hol.sum fun j _ => g.hol_weighted (g.hol_autograph j)
    (fun hj => (open_of_autograph _ hj).seated)
    (fun t => (hL.hol t).mono (disc_anti (by linarith only [g.fee])))

lemma chart (law : ∀ t, CoatChart (w t) (L t)) (nn : 0 ≤ η)
    (c : ∀ {t a}, 0 < L t a → Clear (η / 8) w t a) :
    Chart.Quality p η (fun t => rig.chart (w t) (L t)) where
  legal t := g.quality.legal (law t)
  pos := ⟨g.quality.pos.lifts, fun _ => (g.quality.pos.hol _).mono (disc_anti g.paid.1)⟩
  back := g.seat
  share := g.autograph
  light := ⟨hL.lifts, fun _ => (hL.hol _).mono (disc_anti (by linarith only [g.fee]))⟩
  pad := g.push hL
  dif_pos d _ hu := ((c d).rate hu).mono (by linarith only [nn])
  dif_back {t j x} d s _ hu := by
    have hp := (g.quality.legal (law t)).light_back d s
    have m := ((w t).open_of_autograph s.ne').seated
    exact (g.d_price (z := (t, x)) m (by positivity)
      (c (d.trans_eq hp.symm)) hu).mono (by linarith only [nn])

end Budget

lemma Quality.works [Finite ρ] [ArcTheory] [ElemTheory] (q : Quality h w) :
    WindowWorks rig rawRig h w where
  snap _ := q.ok
  back := (q.budget le_rfl).seat
  share := (q.budget le_rfl).autograph
  push f := (q.budget f.margin).push f.light
  chart f := (q.budget f.margin).chart f.light f.law f.nonneg f.clear
  sharp {e p _ _} f _ g m :=
    (show Budget h e p w from ⟨q, f, g, by linarith only [f, m]⟩).chart

end Window

/-! ## Two wings -/

lemma both_of_push {c : Warm K} {L}
    (q : ∀ i, PushLaw rig (c.window i) (L i)) :
    BothLaw rig c L := by
  let p := fun i => rig.push (c.window i) (L i)
  have b (i x) : 1 - p i x ∈ Set.Icc (0 : K) 1 :=
    ⟨sub_nonneg.mpr ((q i).bound x).2, sub_le_self _ ((q i).bound x).1⟩
  have a (i x) : p i x ≤ rig.both c L x := by
    change _ ≤ 1 - (1 - p _ _) * (1 - p _ _)
    rw [le_sub_comm]
    cases i
    · exact mul_le_of_le_one_right (b _ x).1 (b _ x).2
    · exact mul_le_of_le_one_left (b _ x).1 (b _ x).2
  have nn (i x) : 0 ≤ p i x := ((q i).bound x).1
  have lo (x) := (nn false x).trans (a _ x)
  have hi (x) : rig.both c L x ≤ 1 := sub_le_self _ (mul_nonneg (b _ x).1 (b _ x).1)
  have k (i y) : L i y ≤ rig.both c L ((c.window i).pos y) := by
    rcases le_or_gt (L i y) 0 with d | d
    · exact d.trans (lo _)
    · exact ((q i).lit d).symm.trans_le (a i _)
  refine ⟨fun x => ⟨lo x, hi x⟩, k, fun e => le_antisymm (hi _) (e ▸ k _ _), ?_⟩
  intro x hx
  have : ∃ i, rig.both c L x ≤ 2 * p i x := by
    have hp := mul_nonneg (nn false x) (nn true x)
    change ∃ i, 1 - (1 - p _ _) * (1 - p _ _) ≤ _
    rcases le_total (p false x) (p true x) with d | d
    · exact ⟨true, by linarith only [d, hp]⟩
    · exact ⟨false, by linarith only [d, hp]⟩
  obtain ⟨i, h⟩ := this
  obtain ⟨y, hp, hy, g⟩ := (q i).witness (show 0 < p i x by linarith only [hx, h])
  exact ⟨i, y, hp, hy, h.trans_eq (congrArg _ g)⟩

namespace Warm
section
variable (d : Warm K)

lemma weight_box (j x) : d.weight j x ∈ Set.Icc 0 1 :=
  credit_box (fun _ => Window.spark_box ..)

lemma active {j x} (s : d.weight j x ≠ 0) :
    (d.window (ofLex j).1).spark (ofLex j).2 x ≠ 0 := by
  have h := credit_ne (show credit _ j ≠ 0 from s)
  exact h

lemma band {j x} (s : d.weight j x ≠ 0) :
    (d.window (ofLex j).1).Open (ofLex j).2 x :=
  Window.open_of_spark _ (d.active s)

lemma sum_weight {i j x} (s : (d.window i).spark j x = 1) :
    ∑ k, d.weight k x = 1 :=
  credit_sum (i := toLex (i, j)) s

lemma evaluate {x} (u) (L : Peg → K4 →ₗ[K] K)
    (h : ∀ j t, difZ (d.wire j) x t = L j t) :
    dotProduct (d.frequency x) u = ∑ j, d.weight j x * difZ (d.wire j) x u := by
  simp only [dotProduct, frequency, h, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  calc
    _ = d.weight j x * L j (∑ i, u i • Pi.single i 1) := by
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [map_smul, smul_eq_mul, mul_comm (u i), mul_assoc]
    _ = _ := by
      have e : ∑ i, u i • (Pi.single i 1 : K4) = u := by
        funext; simp [Finset.sum_apply, Pi.single_apply]
      rw [e]

lemma covariance [ArcTheory] {A : Wing.M4} {b : K4} {d' : Warm K}
    (hd : A.det ≠ 0)
    (tg : ∀ i, (d'.window i).tag = (d.window i).tag)
    (hp : ∀ i a, (d'.window i).pos a = A *ᵥ (d.window i).pos a + b)
    (he : d'.phase = d.phase) {x} (h : ∀ j, HolAt (d.wire j) x) :
    (∀ u, dotProduct (d'.frequency (A *ᵥ x + b)) (A *ᵥ u) = dotProduct (d.frequency x) u) ∧
    ∀ k, d'.character k (A *ᵥ x + b) = d.character k x := by
  have unit := isUnit_iff_ne_zero.mpr hd
  have e y : A⁻¹ *ᵥ (A *ᵥ y) = y := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ unit, Matrix.one_mulVec]
  have hi : Function.Injective (fun y => A *ᵥ y + b) :=
    fun y _ eq => by rw [← e y, add_right_cancel eq, e]
  have g i := (d.window i).cov hi (tg i) (hp i)
  have s j y : d'.wire j (A *ᵥ y + b) = d.wire j y := by
    simp [wire, he, Window.lip, Window.seat,
      fun i k => (g i k y).1, fun i k => (g i k y).2]
  have w j : d'.weight j (A *ᵥ x + b) = d.weight j x := by
    simp [weight, Window.spark, fun i k => (g i k x).2]
  have t j u : difZ (d'.wire j) (A *ᵥ x + b) (A *ᵥ u) = difZ (d.wire j) x u :=
    difZ_congr_line (Filter.Eventually.of_forall fun _ => by
      rw [add_right_comm, ← Matrix.mulVec_smul, ← Matrix.mulVec_add, s])
  let L j := (h j).difZLinear
  constructor
  · intro u
    rw [d.evaluate u L (fun _ _ => rfl), d'.evaluate _ (fun j => (L j).comp
      (Matrix.mulVecLin A⁻¹))]
    · simp only [t, w]
    · intro j y
      change _ = difZ _ _ (A⁻¹ *ᵥ y)
      rw [← t, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ unit, Matrix.one_mulVec]
  · intro k; simp only [character, s, w]

end

abbrev panel (c : (ρ → K) → Warm K) (i : Bool) (v : ρ → K) := (c v).window i

abbrev fuse (c : (ρ → K) → Warm K) (j : Peg) (z : (ρ → K) × K4) := (c z.1).wire j z.2

namespace Quality
variable {h : ℝ} {r : Gear} {c : (ρ → K) → Warm K} {f : (ρ → K) → Bool → Paint K}
  (q : Quality h r c f)
include q

lemma room : 0 ≤ h ∧ 10 ^ 4 * h ≤ r.b ∧ 0 ≤ r.cap ∧ 10 ^ 6 * r.b < r.pitch :=
  ⟨(q.window false).nonneg, (q.flag false).margin, q.valid.cap_nonneg, q.valid.lt_pitch⟩

lemma boat (i) : Window.Budget h h (10 ^ 4 * h) (panel c i) :=
  (q.window i).budget le_rfl

lemma broad (i) : Window.Budget h h r.b (panel c i) :=
  (q.window i).budget q.room.2.1

def raw : Hy ((ρ → ℝ) → Warm ℝ) :=
  fun [_] s => ⟨fun i => (q.window i).raw s, fun i l => (q.phase i).lifts.model (s, l)⟩

variable {v : ρ → K}

lemma raw_ok {s : Hy (ρ → ℝ)} (hs : Reads v s) : (c v).Renders (q.raw s) where
  window i := (q.window i).raw_ok hs
  phase i := fun _ _ _ hl => (q.phase i).lifts.models.reads_univ (hs.pair hl)

variable [Finite ρ]
lemma phase_at (i l) : HolAt ((c v).phase i) l :=
  ⟨_, hol_slice ((q.phase i).hol (v, l))⟩

variable [ArcTheory] {d : Hy (Warm ℝ)}

lemma weight_read (m : (c v).Renders d) (j) :
    Models ((c v).weight j) (d.weightR j) :=
  fun _ _ _ hx => reads_credit (fun _ => ((q.window _).decoded (m.window _) _ hx).2.2) j

lemma wire_read (m : (c v).Renders d) (j) :
    Models ((c v).wire j) (d.wireR j) := by
  intro x _ y hx
  obtain ⟨a, l, _⟩ := (q.window _).decoded (m.window (ofLex j).1) (ofLex j).2 hx
  exact l.mul ((m.phase _).reads_univ a.fst)

variable [ElemTheory]

lemma hol_weight (j z) : Hol (fun t : (ρ → K) × K4 => (c t.1).weight j t.2)
    (disc (10 ^ 4 * h) z) :=
  hol_credit (fun _ => (q.boat _).hol_spark _) _

lemma hol_fuse (j z) : Hol (fuse c j) (disc (10 ^ 4 * h) z) := by
  refine (q.boat _).hol_weighted ((q.boat _).hol_lip _)
    (fun g => Window.seated_of_lip _ g)
    (L := fun t => (c t.1).phase (ofLex j).1 t.2.1) ?_
  intro t
  refine ((q.phase _).hol (t.1, t.2.1)).comp (.pair (.fst .id) (.fst (.snd .id))) ?_
  intro y hy
  have d := (mem_disc.mp hy).mono (by linarith only [q.room.1] : h ≤ _)
  exact d.fst.pair d.snd.fst

lemma wire_at (j x) : HolAt ((c v).wire j) x :=
  ⟨_, hol_slice (q.hol_fuse j (v, x))⟩

section
variable [TransferTheory] [FilterTheory]

lemma freq_read (m : (c v).Renders d) :
    Models (c v).frequency d.frequencyR := by
  intro x _ y hx i
  refine Reads.sum (fun j _ => ((q.weight_read m j).reads_univ hx).mul ?_)
  obtain ⟨p, hp⟩ := exists_exact ((q.window (ofLex j).1).tau_pos v).ne'
  have ph := ((q.window _).tau_high v).lt hp.low
  refine ((q.wire_read m j).mono (Set.subset_univ _)).render_difZ
    (hol_slice (q.hol_fuse j _)) (m.window _).tau hp
    (by linarith only [ph, q.room.1]) ph.le hx ?_
  intro k
  by_cases e : k = i
  · subst k; simp; exact .one
  · simp [e]; exact .zero

lemma freq : UniformZ r.b (fun z : (ρ → K) × K4 => (c z.1).frequency z.2) where
  lifts := ⟨fun z => (q.raw z.1).frequencyR z.2, fun _ _ _ hz =>
    (q.freq_read (q.raw_ok hz.fst)).reads_univ hz.snd⟩
  hol z := by
    refine Hol.mono ?_ (disc_anti q.room.2.1)
    refine hol_pi_iff.mpr fun i => Hol.sum fun j _ => (q.hol_weight j z).mul ?_
    exact ((q.hol_fuse j z).hol_difZ_const (.disc ..) (0, Pi.single i 1)).congr
      fun _ _ => (d_slice (fuse c j) _ _ _).symm

end

/-! ## Wire gradients -/

variable {z : (ρ → K) × K4} {j : Peg}

lemma dfuse (s : ((c z.1).window (ofLex j).1).Open (ofLex j).2 z.2) (u) :
    let R := Window.row (panel c (ofLex j).1) (ofLex j).2
    difZ (fuse c j) z u =
      difZ (fun t : (ρ → K) × Launch K => (c t.1).phase (ofLex j).1 t.2)
        (z.1, (R z).1) (u.1, (difZ R z u).1) := by
  let g := q.boat (ofLex j).1
  have i : HasDifZ (fun x => x) z u u := .id
  have t := ((g.hol_seat (ofLex j).2).at_disc (x := z) mem_disc_self).hasDifZ u
  have k := (i.fst.pair t.fst).comp (((q.phase (ofLex j).1).hol _).at_disc mem_disc_self)
  refine (k.congr (Filter.eventually_of_mem (disc_mem_nhdsZ (10 ^ 4 * h)) ?_)).difZ
  intro y hy
  unfold fuse wire
  dsimp only
  rw [g.open_lip s hy, one_mul]

omit [ElemTheory] in
lemma rate_shift {a i} (tg : ((c v).window i).Tagged a)
    {p u} (hu : Price p u) :
    Price (p + (-r.pitch - h))
      (difZ (fun t : (ρ → K) × Launch K => (c t.1).phase i t.2) (v, a.1) u) := by
  have k := (Price.mon p).smul (q.rate tg
    (((Price.mon (-p)).smul hu).mono (by rw [neg_add_cancel])))
  rwa [(((q.phase i).hol _).at_disc mem_disc_self).difZ_dir_smul, mon_neg,
    smul_inv_smul₀ (mon_pos p).ne'] at k

lemma fuse_rate (s : ((c z.1).window (ofLex j).1).Open (ofLex j).2 z.2) {u} (hu : Price 0 u) :
    Price (-r.pitch - r.b) (difZ (fuse c j) z u) := by
  rw [q.dfuse s]
  have tg := s.seated.hit.tagged
  have k := (q.boat _).d_price (z := z) s.seated q.room.1 ((q.window _).clear tg) hu
  exact (q.rate_shift tg ((hu.fst.mono (by linarith only [q.room])).pair k.fst)).mono
    (by linarith only [q.room])

lemma freq_price (x) : Price (-r.pitch - r.b) ((c v).frequency x) := by
  intro i
  refine Price.sum fun k _ => ?_
  by_cases d : (c v).weight k x = 0
  · rw [d, zero_mul]; exact .zero
  rw [show (c v).wire k = fun y => fuse c k (v, y) from rfl, d_slice]
  have hp : Price 0 (Pi.single i 1 : K4) := by
    intro n
    rw [Pi.single_apply]
    split
    · exact .one
    · exact .zero
  exact ((price_box ((c v).weight_box ..)).mul (q.fuse_rate ((c v).band d) (.pair .zero hp))).mono
    (by rw [zero_add])

lemma wire_grad {x}
    (s : ((c v).window (ofLex j).1).Open (ofLex j).2 x) (δ : K4) :
    let i := (ofLex j).1
    let w := (c v).window i
    let a := w.seat (ofLex j).2 x
    ∃ u, difZ w.pos a u = δ ∧
      difZ ((c v).wire j) x δ = difZ ((c v).phase i) a.1 u.1 := by
  refine ⟨_, (Window.d_place (w := panel c _) (v := v) _).trans
    ((q.boat _).d_pos (z := (v, x)) s.seated (0, δ)), ?_⟩
  exact (d_slice (fuse c j) _ _ _).trans ((q.dfuse (z := (v, x)) s _).trans
    (d_slice (fun t => (c t.1).phase _ t.2) _ _ _).symm)

lemma tile {k} (hk : r.Freq k) :
    UniformZ (r.pitch + 4 * r.b + r.cap) (fun z : (ρ → K) × K4 => (c z.1).character k z.2) where
  lifts := by
    let W := fun u : ℝ => Complex.exp (↑(2 * Real.pi * u) * Complex.I)
    refine ⟨fun z => ∑ j, (q.raw z.1).weightR j z.2 • W (rep k * (q.raw z.1).wireR j z.2),
      fun _ _ _ hz => Reads.sum (fun j _ => ?_)⟩
    have m := q.raw_ok hz.fst
    exact ((q.weight_read m j).reads_univ hz.snd).smul
      ((Reads.rep k).mul ((q.wire_read m j).reads_univ hz.snd)).wave
  hol z := by
    let p := r.pitch + 4 * r.b + r.cap
    have hp : 10 ^ 4 * h ≤ p := by dsimp [p]; linarith only [q.room]
    refine Hol.sum fun j _ => hol_glue (b := 0) fun y _ d => ?_
    have t : (c y.1).weight j y.2 ≠ 0 := fun e => d (by rw [e, zero_smul])
    have g := (q.hol_fuse j y).mono (disc_anti hp)
    refine ((q.hol_weight j y).mono (disc_anti hp)).smul
      ((hol_wave (k * fuse c j y)).comp ((Hol.const k).mul g) ?_)
    intro b hb
    have f := g.high_sub_of_difZ
      (fun _ hx _ => q.fuse_rate ((q.boat _).spark_open ((c _).active t) (disc_anti hp hx)))
      hb mem_disc_self (mem_disc.mp hb)
    rw [mem_disc, ← mul_sub]
    exact (hk.2.mul_high f).mono (by dsimp [p]; linarith only [q.room])

/-! ## Tile flags -/

omit [Finite ρ] [ArcTheory] [ElemTheory] in
lemma both_law {L} (g : ∀ i, Coats ((c v).window i) (L i)) :
    BothLaw rig (c v) L :=
  both_of_push (fun i => (q.window i).push (g i))

omit [Finite ρ] [ArcTheory] [ElemTheory] in
lemma flag_law (t) : BothLaw rig (c t) (f t) :=
  q.both_law (q.aligned _).flag

lemma both {p} {L : (ρ → K) → Bool → Paint K}
    (g : ∀ i, CoatWidth h p (fun t => L t i)) :
    UniformZ p (fun z : (ρ → K) × K4 => rig.both (c z.1) (L z.1) z.2) := by
  have k i := (q.window i).works.push (g i)
  exact ⟨(LiftsOn.const 1).sub (((LiftsOn.const 1).sub (k false).lifts).mul
    ((LiftsOn.const 1).sub (k true).lifts)), fun z =>
      (Hol.const 1).sub (((Hol.const 1).sub ((k false).hol z)).mul
        ((Hol.const 1).sub ((k true).hol z)))⟩

lemma flag_hol (x) : Hol (rig.both (c v) (f v)) (disc r.b x) :=
  hol_slice ((q.both q.flag).hol (v, x))

lemma sail [TransferTheory] [FilterTheory]
    (m : (c v).Renders d) {u : Hy (Bool → Paint ℝ)}
    (a : ∀ i, Models (f v i) (u i)) :
    (rig.sail (c v) (f v)).Renders (rawRig.sail d u) := by
  refine ⟨?_, q.freq_read m⟩
  intro x _ y hx
  have g i := ((q.window i).render_push (m.window _) (a i)).reads_univ hx
  exact Reads.one.sub ((Reads.one.sub (g false)).mul (Reads.one.sub (g true)))

/-! ## Local phase matching

The derivation uses coordinates through a lift of an illuminated
point. For two lifts we have integer agreement if at least one has
its flag on; if both are merely tagged, use an intermediate lift.
Thus we get integer agreement with any active wire. Vary the lift
and it stays in the same situation. Because the integers are
discrete, we have an exact phase offset throughout a germ.
-/

section
omit q
open Filter
variable {U : Type} [AddCommGroup U] [Module K U] [Prices U] [Arcs U] [Cart U]
  {G : U → K} {x : U}

omit [ElemTheory] in
lemma above (g : HolAt G x) {a} (d : a < G x) : ∀ᶠ y in nhdsZ x, a < G y := by
  obtain ⟨p, hp⟩ := exists_exact (sub_pos.mpr d).ne'
  filter_upwards [g.contAtZ.tendsto.eventually
    (eventually_mem_set.mpr (disc_mem_nhdsZ p))] with y hy
  have k := (mem_disc.mp hy).abs_lt hp.low
  rw [abs_of_pos (sub_pos.mpr d), abs_lt] at k
  linarith only [k]

omit [ElemTheory] in
lemma d_int (g : HolAt G x) (s : ∀ᶠ y in nhdsZ x, IntK (G y)) (u) : difZ G x u = 0 := by
  have t := of_eventually_nhdsZ s
  refine (difZ_congr (g := fun _ => G x) ?_ _).trans (difZ_const ..)
  filter_upwards [s, g.contAtZ.tendsto.eventually
    (eventually_mem_set.mpr (disc_mem_nhdsZ 0))] with y sy hy
  have k := (mem_disc.mp hy).abs_lt ExactPrice.one.low
  rw [abs_one, abs_lt] at k
  rcases lt_trichotomy (G y) (G x) with d | d | d
  · linarith only [k, sy.add_one_le t d]
  · exact d
  · linarith only [k, t.add_one_le sy d]

end

variable {i : Bool} {a : Coord K} {x : K4}

omit [Finite ρ] [ArcTheory] [ElemTheory] in
lemma show_lift (hx : 0 < rig.both (c v) (f v) x) :
    ∃ i a, ((c v).window i).pos a = x ∧ 0 < f v i a := by
  obtain ⟨i, a, e, _, g⟩ := (q.flag_law v).witness hx
  exact ⟨i, a, e, by linarith only [hx, g]⟩

omit [Finite ρ] [ArcTheory] [ElemTheory] in
lemma wire_diff (hx : 0 < rig.both (c v) (f v) x)
    (s : ((c v).window (ofLex j).1).Open (ofLex j).2 x)
    (e : ((c v).window i).pos a = x) (d : 0 < f v i a ∨ ((c v).window i).Tagged a) :
    IntK ((c v).wire j x - (c v).phase i a.1) := by
  obtain ⟨_, _, t, g⟩ := q.show_lift hx
  have u := s.seated.hit
  have n := ((q.aligned v).agree (t.trans e.symm) g d).sub
    ((q.aligned v).agree (t.trans u.pos.symm) g (.inr u.tagged))
  simpa [wire, s.lip] using n

open Filter in
omit [ElemTheory] in
lemma vary (d : 0 < f v i a ∨ ((c v).window i).Tagged a) :
    ∀ᶠ b in nhdsZ a, 0 < f v i b ∨ ((c v).window i).Tagged b := by
  rcases d with d | ⟨l, d⟩
  · exact (above (G := f v i) ⟨_, hol_slice ((q.flag i).light.hol _)⟩ d).mono fun _ => Or.inl
  · exact (above (G := ((c v).window i).tag l)
      ⟨_, hol_slice (((q.window i).tag l).hol _)⟩ d).mono fun _ hb => .inr ⟨_, hb⟩

open Filter in
lemma through (d : 0 < f v i a ∨ ((c v).window i).Tagged a)
    (e : ((c v).window i).pos a = x)
    (hx : 0 < rig.both (c v) (f v) x) (w : (c v).weight j x ≠ 0) (u) :
    difZ ((c v).wire j) x (difZ ((c v).window i).pos a u) = difZ ((c v).phase i) a.1 u.1 := by
  subst x
  have p : HolAt ((c v).window i).pos a := ⟨_, hol_slice ((q.window i).pos.hol _)⟩
  have l := q.wire_at (v := v) j (((c v).window i).pos a)
  have t := q.phase_at (v := v) i a.1
  have t' : HolAt (fun b => (c v).phase i b.1) a := t.comp (.fst .id)
  have h (x) : HolAt _ x := ⟨_, q.flag_hol (v := v) x⟩
  have iu : HasDifZ (fun b => b) a u u := .id
  rw [← l.difZ_comp p, ← (iu.fst.comp t).difZ]
  apply sub_eq_zero.mp
  rw [← (l.comp p).difZ_sub t']
  refine d_int ((l.comp p).sub t') ?_ _
  filter_upwards [q.vary d, above ((h _).comp p) hx, p.contAtZ.tendsto.eventually
      (eventually_mem_set.mpr (disc_mem_nhdsZ r.b))] with b db hb g
  exact q.wire_diff hb
    ((q.broad _).spark_open (z := (_, _)) ((c v).active w) (mount g v)) rfl db

omit [Finite ρ] [ArcTheory] [ElemTheory] in
lemma spark (hx : 0 < rig.both (c v) (f v) x) :
    ∃ i l, ((c v).window i).spark l x = 1 := by
  obtain ⟨i, a, rfl, g⟩ := q.show_lift hx
  exact ⟨i, (q.window i).spark_full ((q.aligned v).flag _) g⟩

lemma formula (hx : 0 < rig.both (c v) (f v) (((c v).window i).pos a))
    (d : 0 < f v i a ∨ ((c v).window i).Tagged a) :
    Formula rigging (c v) i a := by
  obtain ⟨_, _, s⟩ := q.spark hx
  have hw := (c v).sum_weight s
  constructor
  · intro u
    exact ((c v).evaluate _ (fun j => (q.wire_at j _).difZLinear) (fun _ _ => rfl)).trans
      (spread hw (fun _ g => q.through d rfl hx g u))
  · intro k hk
    change ∑ j, _ • KC.wave (k * (c v).wire j _) = _
    apply spread hw
    intro j g
    apply KC.wave_eq_wave_iff.mpr
    rw [← mul_sub]
    exact hk.mul (q.wire_diff hx ((c v).band g) rfl d)

lemma lit (d : 0 < f v i a) : Formula rigging (c v) i a :=
  q.formula (d.trans_le ((q.flag_law v).ge i a)) (.inl d)

/-- Thus also read the wires themselves on the lip collar. -/
lemma read_wire (hx : 0 < rig.both (c v) (f v) x)
    (s : ((c v).window (ofLex j).1).Open (ofLex j).2 x) :
    (∀ u, difZ ((c v).wire j) x u = dotProduct ((c v).frequency x) u) ∧
      ∀ k, IntK k → (c v).character k x = KC.wave (k * (c v).wire j x) := by
  have t := s.seated.hit
  have g := q.formula (t.pos.symm ▸ hx) (.inr t.tagged)
  constructor
  · intro u
    obtain ⟨a, rfl, e⟩ := q.wire_grad s u
    exact e.trans ((g.freq a).symm.trans (by rw [t.pos];rfl))
  · intro k hk
    have f' := g.tile hk
    rw [t.pos] at f'
    simp only [wire, s.lip, one_mul]
    exact f'

/-! ## Mast laws -/

omit q [ArcTheory] [ElemTheory] in
lemma bright_pos {t : K} (g : Bright t) : 0 < t := by
  obtain ⟨_, d, e⟩ := g
  simpa only [map_zero] using (K.real_strictMono d).trans_le e

lemma mast {M s} (g : Fits rig (c v) (f v) M s) : (rigging.mast (c v) M).Legal r s := by
  have b := q.both_law g.mark
  have flag {x} (d : Bright (rig.both (c v) M x)) : rig.both (c v) (f v) x = 1 := by
    obtain ⟨_, _, rfl, _, h⟩ := b.witness (bright_pos d)
    exact (q.flag_law v).full (g.flag (by linarith only [h, bright_pos d]))
  refine ⟨b.bound, fun d => ?_, ?_, ?_, ?_, ?_⟩
  · rw [g.sail]; exact flag d
  · intro x d
    have t := flag d
    obtain ⟨o, l, a⟩ := q.spark (t.symm ▸ zero_lt_one)
    let k := toLex (o, l)
    refine ⟨_, (hol_slice (q.hol_fuse k (v, x))).mono (disc_anti q.room.2.1), ?_⟩
    intro y hy
    have f' := slide (high_box (q.flag_hol (v := v) x) (q.flag_law v).bound hy)
    have m := q.read_wire (v := v) (j := k) (x := y) (by linarith only [f', t])
      ((q.broad o).spark_open (a.trans_ne one_ne_zero) (mount hy v))
    rw [g.sail]
    exact ⟨m.1, fun j hj => m.2 j hj.1⟩
  · intro i y _ hy
    have p := bright_pos hy
    have t := g.chart i
    obtain ⟨j, s⟩ : ∃ j, 0 < (s.wing i).chart.share j y := by
      by_contra! k
      exact not_lt.mpr (Finset.sum_nonpos (fun j _ => k j))
        (zero_lt_one.trans_eq (t.sum_share p).symm)
    have k := b.full (g.light (p.trans_eq (t.light_back p s).symm))
    rw [g.pos, t.pos_back p s] at k
    exact k
  · intro i a k _ ha hk
    have e := g.flag (zero_lt_one.trans_eq (g.light (bright_pos ha)).symm)
    have d := (q.lit (zero_lt_one.trans_eq e.symm)).tile hk.1
    rw [g.phase, g.pos, ← mul_assoc] at d
    exact d
  · simp [q.tiled]

variable [TransferTheory] [FilterTheory]

lemma works : WarmWorks rigging rawRig h r c f where
  snap t := {
    window := fun l => (q.window l).ok
    both := q.both_law
    flag := q.flag_law _
    freq := q.freq_price
    lit := q.lit
    tagged := fun g s => q.formula g (.inr s)
    renders := fun m a => q.sail m a
    affine := fun hd tg hp he _ =>
      (c t).covariance hd tg hp he (fun j => q.wire_at j _)
    mast := q.mast }
  both := q.both
  flag := q.both q.flag
  freq := q.freq
  tile := q.tile
  mast g s := ⟨fun t => q.mast (s t), q.both g, q.tile⟩

end Quality
end Warm

omit [Zoom] in
public theorem makeTheory [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory] : Theory where
  create := ⟨⟨rawRig, rigging⟩, ⟨fun q => q.works, fun q => q.works⟩⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Hammock.makeTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Hammock
