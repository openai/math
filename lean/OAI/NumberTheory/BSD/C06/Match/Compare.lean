module

public import OAI.NumberTheory.BSD.C06.Match.MatchAPI
public import OAI.NumberTheory.BSD.C06.Match.Glue
import OAI.NumberTheory.BSD.C09.Rect
import OAI.NumberTheory.BSD.C03.Strong.Ops
import OAI.NumberTheory.BSD.C06.Match.IntegralAct
import OAI.NumberTheory.BSD.C03.Slope.GridLower
import OAI.NumberTheory.BSD.C03.Grid.Bundle
import OAI.NumberTheory.BSD.C03.Slope.HN
import OAI.NumberTheory.BSD.Prob.Degree.Law
import OAI.NumberTheory.BSD.C03.Slope.TiltBasic
import OAI.NumberTheory.RankCircuits.Cash

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C06.Match

open HeckeWeil.AR Filter
open scoped Topology

variable {L : Type*} [RankLat L] {D : Degree L}

section Split

variable {p : Cell L}

theorem diamond_iff : D.Diamond p.yes p.no ↔ D.Splits p := by
  constructor
  · rintro ⟨l,r,e⟩
    rw [p.inf_eq_bot, p.sup_eq_top, D.d_bot, zero_add] at e
    exact Degree.splits_iff.mpr ⟨l,r,e⟩
  · intro h
    exact ⟨h.yes,h.no,by rw [p.inf_eq_bot, p.sup_eq_top, D.d_bot, zero_add, h.d_add]⟩

theorem splits_penalize (hp : D.Splits p) (q : Penalty L)
    (h : ∀ x ∈ q, p.Preserves x) :
    (D.penalize q).Splits p :=
  diamond_iff.mp ((diamond_iff.mpr hp).penalize_split q fun x hx => (h x hx).symm)

theorem strict_splitting (c : D.Closed) (hp : D.Splits p) (t : ℝ) :
    p.Preserves (D.strict t) ∧ D.OptOn p.yes t (D.strict t ⊓ p.yes) := by
  have e := c.strictOn_sup_of_disjoint hp.yes hp.no (disjoint_iff.mpr p.inf_eq_bot)
    (by rw [p.sup_eq_top,hp.d_add]) t
  rw [p.sup_eq_top, D.strictOn_top] at e
  rw [e]
  have h := c.opt_strictOn p.yes t
  have k := c.opt_strictOn p.no t
  rw [Cell.sup_inf_yes h.hi k.hi]
  exact ⟨Cell.preserves_sup h.hi k.hi, h⟩

end Split

section Density

private theorem bid (x : L) {y : L} (hy : D.reg y) {r : ℝ} (hr : 0 ≤ r) :
    (D.penalize (.one (r+r) x)).d y - (-r) * len y =
      D.d y + r * len x - r * dist x y := by
  rw [D.d_penalize hy, Penalty.one_cost, max_eq_left (add_nonneg hr hr), dist_eq_d1,
    d1_eq, gap_eq y x, gap_eq, inf_comm y]
  ring

theorem dense_reg (dense : Dense {x | D.reg x}) (P : L → Prop)
    (h : ∀ q : Penalty L, (∀ x ∈ q, P x) → ∀ t, ∃ x, P x ∧ (D.penalize q).Opt t x)
    (x) (hx : P x) :
    x ∈ closure {y | P y ∧ D.reg y} := by
  obtain ⟨b,hb⟩ := D.bdd
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨y,hy,yε⟩ := Metric.mem_closure_iff.mp (dense x) ε hε
  obtain ⟨r,hr,re⟩ := exists_gt (max 0 ((b - D.d y) / (ε - dist x y))) |>.imp (fun r => max_lt_iff.mp)
  obtain ⟨z,hz,o⟩ := h (.one (r+r) x) (by simpa) (-r)
  refine ⟨z,⟨hz,o.reg⟩,(mul_lt_mul_iff_right₀ hr).mp ?_⟩
  have t := (D.penalize (.one (r+r) x)).le_call hy (-r)
  rw [← o.eq, bid _ hy hr.le, bid (D := D) _ o.reg hr.le] at t
  cash only [t, hb z o.reg, (div_lt_iff₀ (sub_pos.mpr yε)).mp re]

end Density

/-! ## Costs compared on the compressed piece -/

private theorem gap_move {x b : L} (hx : x ≤ b) (u v : L) :
    gap x v - gap x u ≤ dist (u ⊓ b) (v ⊓ b) := by
  have clamp (y : L) : gap x y = gap x (y ⊓ b) := by
    rw [gap_eq, gap_eq, ← inf_assoc, inf_eq_left.mpr (inf_le_left.trans hx)]
  rw [clamp v, clamp u, dist_eq_d1]
  exact (sub_le_iff_le_add'.mpr (gap_triangle x (u ⊓ b) (v ⊓ b))).trans (gap_le_d1 ..)

namespace Zoom

variable (Z : Zoom) (m : ℕ → L)

def CostClose (p q : Penalty L) : Prop :=
  ∃ e, Z.Tiny e ∧ ∀ i, ∀ x ≤ m i, |p.cost x - q.cost x| ≤ e i

variable {Z m} {p q : Penalty L}

theorem CostClose.symm (h : Z.CostClose m p q) : Z.CostClose m q p :=
  let ⟨_,a,b⟩ := h
  ⟨_,a,fun _ _ hx => by rw [abs_sub_comm]; exact b _ _ hx⟩

theorem CostClose.offset (h : Z.CostClose m p q) (r : Penalty L) :
    Z.CostClose m (r + p) (r + q) :=
  let ⟨_,a,b⟩ := h
  ⟨_,a,fun _ _ hx => by simpa using b _ _ hx⟩

theorem tiny_penalty {ι : Type*} (r : Penalty ι) (f : ℕ → ι → ℝ)
    (h : ∀ j ∈ r, Z.Tiny fun i => f i j) :
    Z.Tiny fun i => r.sum (f i) := by
  simpa only [div_eq_mul_inv, Penalty.sum_mul, Penalty.sum_zero, Tiny] using
    r.tendsto_sum (f := fun i j => f i j / Z.scale i) (g := fun _ => 0) h

theorem costClose_push {ι : Type*} (r : Penalty ι) (f g : ι → L)
    (h : ∀ j ∈ r, Z.Near (fun i => f j ⊓ m i) (fun i => g j ⊓ m i)) :
    Z.CostClose m (r.push f) (r.push g) := by
  refine ⟨_,tiny_penalty r (fun i j => dist (f j ⊓ m i) (g j ⊓ m i)) h,fun i x hx => ?_⟩
  rw [Penalty.push_cost, Penalty.push_cost, abs_sub_le_iff, ← r.sum_sub, ← r.sum_sub]
  exact ⟨r.sum_mono fun _ _ => by rw [dist_comm]; exact gap_move hx _ _,
    r.sum_mono fun _ _ => gap_move hx _ _⟩

/-! ## Strict prefix comparison -/

/-- The strict prefixes compress exactly, in rank and optimality. -/
structure Scaled (Z : Zoom) (m : ℕ → L) (D : Degree L) : Prop where
  rank (t i) : len (D.strict t ⊓ m i) = Z.scale i * len (D.strict t)
  opt (t i) : D.OptOn (m i) t (D.strict t ⊓ m i)

private theorem gap_opt {b x y : L} {e s t : ℝ}
    (h : ∀ z ≤ b, |p.cost z - q.cost z| ≤ e)
    (hx : (D.penalize p).OptOn b t x) (hy : (D.penalize q).OptOn b s y) :
    (t - s) * gap x y ≤ 2 * e := by
  have rinf := D.reg_inf hx.reg hy.reg
  have rz := D.reg_sup hx.reg hy.reg
  have hz := sup_le hx.hi hy.hi
  have i := (D.penalize p).le_callOn rinf (inf_le_left.trans hx.hi) t
  have j := (D.penalize q).le_callOn rz hz s
  rw [← hx.eqOn, D.d_penalize hx.reg, D.d_penalize rinf] at i
  rw [← hy.eqOn, D.d_penalize hy.reg, D.d_penalize rz] at j
  rw [gap_eq]
  cash only [i,j,D.supermod hx.reg hy.reg, p.cost_submod x y,
    (abs_sub_le_iff.mp (h y hy.hi)).1, (abs_sub_le_iff.mp (h _ hz)).2,
    congrArg (s * ·) (len_val x y)]

variable (c : D.Closed) (h : Z.CostClose m p q)
variable (hp : Z.Scaled m (D.penalize p)) (hq : Z.Scaled m (D.penalize q))

include h hp hq

private theorem gap_shift {s t : ℝ} (hst : s < t) :
    Z.Tiny (fun i => gap ((D.penalize p).strict t ⊓ m i) ((D.penalize q).strict s ⊓ m i)) := by
  obtain ⟨e,he,k⟩ := h
  exact ((he.const_mul 2).const_mul (t-s)⁻¹).mono (fun _ => gap_nonneg ..)
    fun i => (le_inv_mul_iff₀ (sub_pos.mpr hst)).mpr (gap_opt (k i) (hp.opt ..) (hq.opt ..))

include c

private theorem gap_same (s : ℝ) :
    Z.Tiny (fun i => gap ((D.penalize p).strict s ⊓ m i) ((D.penalize q).strict s ⊓ m i)) := by
  refine Z.tiny_of_nonneg (fun _ => gap_nonneg ..) fun a ha => ?_
  let E := D.penalize p
  have ce := c.penalize p
  have ε : 0 < a / 2 := half_pos ha
  obtain ⟨t, (ht : s < t), ht'⟩ := ((eventually_mem_nhdsWithin (a := s)).and
    ((continuous_len.continuousAt.tendsto.comp (ce.tendsto_strict_right s)).eventually
      (lt_mem_nhds (sub_lt_self _ ε)))).exists
  filter_upwards [(gap_shift h hp hq ht).eventually_lt ε] with i hi
  apply (gap_triangle _ (E.strict t ⊓ m i) _).trans_lt
  rw [gap_of_ge (inf_le_inf (ce.antitone_strict ht.le) (le_refl (m i))), hp.rank, hp.rank]
  dsimp only [Function.comp_apply] at ht'
  dsimp only [E]
  cash only [hi, mul_lt_mul_of_pos_left ht' (Z.pos i)]

/-- The strict prefixes match provided costs differ negligibly
on the selected pieces and each strict prefix compresses exactly. -/
theorem near_strict (t : ℝ) :
    Z.Near (fun i => (D.penalize p).strict t ⊓ m i)
      (fun i => (D.penalize q).strict t ⊓ m i) :=
  ((gap_same c h hp hq t).add (gap_same c h.symm hq hp t)).congr
    fun _ => (dist_eq_d1 ..).trans (d1_eq ..)

end Zoom
end OAI.NumberTheory.BSD.C06.Match

namespace OAI.NumberTheory.BSD.C06.Match

open HeckeWeil.AR ShaFiniteness Stage Obj AC

/-! ## Strict prefixes in bundles -/

section Transport

variable {A B : AC}

theorem strict_link {F : A.Map B} [F.G.Vol] [F.PresDegree] [F.PresTilt]
    {X : A.Bundle} {Y : B.Bundle} (l : F.Link X Y) (q : Penalty X.Cut) (s : ℝ) :
    (Y.D.penalize (q.push l.fiber.cut)).strict s =
      l.fiber.cut ((X.D.penalize q).strict s) := by
  have h := (X.closed_D.penalize q).opt_strict s
  have g := l.good h.reg
  refine eq_of_len_eq (Degree.Opt.strict_le ?_) ?_
  · refine Degree.Opt.of_ge g (le_of_eq ?_)
    rw [l.penalize_call, ← h.eq, l.fiber.len_cut, Y.D.d_penalize g, X.D.d_penalize h.reg,
      l.cost, Bundle.d_D, Bundle.d_D, l.price_of_good h.reg]
  · rw [l.fiber.len_cut, ← (Y.closed_D.penalize _).tail_law, l.penalize_law,
      (X.closed_D.penalize _).tail_law]

theorem strict_iso {X Y : A.Bundle} (e : X ≅ᵦ Y) (q : Penalty X.Cut) (s : ℝ) :
    (Y.D.penalize (q.push e.fiber.hom.map)).strict s =
      e.fiber.hom.map ((X.D.penalize q).strict s) := by
  rw [← show ((Map.Link.id X).relink e).fiber.cut = e.fiber.hom.map by
    funext u; rw [Map.Link.relink_cut, Map.Link.id_cut]]
  exact strict_link ..

theorem law_eq {X : A.Bundle} {Y : B.Bundle} (q : Penalty X.Cut) (r : Penalty Y.Cut)
    (h : ∀ s, len ((X.D.penalize q).strict s) = len ((Y.D.penalize r).strict s)) :
    (X.D.penalize q).law = (Y.D.penalize r).law :=
  Law.ext_tail fun _ => by rw [(X.closed_D.penalize _).tail_law,
    (Y.closed_D.penalize _).tail_law, h]

variable [A.Tensor] [A.Tilted]

theorem hn (X Y : A.Bundle) (q : Penalty X.Cut) (r : Penalty Y.Cut) :
    (X.rect Y).HN (X.D.penalize q) (Y.D.penalize r)
      ((X ⊗ᵦ Y).D.penalize (q.push (fun u => u ⊗ₛ ⊤) + r.push (fun v => ⊤ ⊗ₛ v))) :=
  ((X.grid Y).penalize q r).hn (X.closed_D.penalize _) (Y.closed_D.penalize _)
    ((X ⊗ᵦ Y).closed_D.penalize _) (Tilted.convolution X Y q r)

theorem strict_unit {X : A.Bundle} (n : X.Neutral) (Y : A.Bundle) (q : Penalty Y.Cut) (s : ℝ) :
    ((X ⊗ᵦ Y).D.penalize (q.push (fun v => ⊤ ⊗ₛ v))).strict s =
      ⊤ ⊗ₛ (Y.D.penalize q).strict s := by
  have t := hn X Y 0 q
  rw [Degree.penalize_zero, Penalty.zero_push, zero_add] at t
  have w := t.strict_right n.slopesLE.strict n.slopesGE.weak s
  rw [sub_zero] at w
  exact w

end Transport

namespace Pair
variable {A : AC} [A.Tensor] (p : Pair A)

/-! ## Penalties on the double background -/

def merge (X Y : A.Bundle) {b : A.Bundle}
    (q : Penalty (b ⊗ᵦ X).Cut) (r : Penalty (b ⊗ᵦ Y).Cut) :
    Penalty (b ⊗ᵦ (X ⊗ᵦ Y)).Cut :=
  q.push (carry Y.fiber) + r.push (carryL X.fiber)

def Safe (X : A.Bundle) (q : Penalty (p.d ⊗ᵦ X).Cut) : Prop :=
  ∀ u ∈ q, p.Inv X u

variable {p}

section
variable {X Y : A.Bundle}

theorem safe_push {ι : Type*} (r : Penalty ι) (f : ι → (p.d ⊗ᵦ X).Cut)
    (h : ∀ i ∈ r, p.Inv X (f i)) : p.Safe X (r.push f) := by
  intro _ hu
  obtain ⟨i,hi,rfl⟩ := (Penalty.mem_push ..).mp hu
  exact h i hi

namespace Safe

variable {q : Penalty (p.d ⊗ᵦ X).Cut} (h : p.Safe X q)
include h

theorem merge {r : Penalty (p.d ⊗ᵦ Y).Cut} (k : p.Safe Y r) :
    p.Safe (X ⊗ᵦ Y) (merge X Y q r) := by
  intro u hu
  rcases (Penalty.mem_add ..).mp hu with l | r'
  · exact safe_push _ _ (fun _ hi => (h _ hi).carry Y) u l
  · exact safe_push _ _ (fun _ hi => ((k _ hi).self.carryL X).left) u r'

theorem split {e} (he : e ∈ p.pool) :
    ((p.d ⊗ᵦ X).D.penalize q).Splits (e.left X.fiber) :=
  splits_penalize ((p.integral e he).left X).splits q fun _ hu => h _ hu e he

theorem strict (s : ℝ) : p.Inv X (((p.d ⊗ᵦ X).D.penalize q).strict s) :=
  fun _ he => (strict_splitting ((p.d ⊗ᵦ X).closed_D.penalize _) (h.split he) s).1

theorem scaled (k : ∀ s, p.Balanced X (((p.d ⊗ᵦ X).D.penalize q).strict s)) :
    p.zoom.Scaled (p.mask X) ((p.d ⊗ᵦ X).D.penalize q) where
  rank t := (k t).2
  opt t i := by
    rw [mask_eq]
    exact (strict_splitting ((p.d ⊗ᵦ X).closed_D.penalize _) (h.split (p.mem_pool i)) t).2

end Safe
end

/-! ## One-sided tilt -/

variable [A.Tilted]

namespace Side

variable (t : p.Side) (X : A.Bundle) (q : Penalty (t.bg ⊗ᵦ X).Cut)

theorem strict (s : ℝ) :
    ((p.d ⊗ᵦ X).D.penalize (q.push (t.cyl X))).strict s =
      t.cyl X (((t.bg ⊗ᵦ X).D.penalize q).strict s) := by
  rw [funext (t.cyl_eq X), ← q.push_push (fun u => ⊤ ⊗ₛ u), strict_iso (t.iso X),
    strict_unit t.neutral]

theorem law :
    ((p.d ⊗ᵦ X).D.penalize (q.push (t.cyl X))).law =
      ((t.bg ⊗ᵦ X).D.penalize q).law :=
  law_eq _ _ fun s => by rw [strict, len_cyl]

theorem inv_strict (h : p.Safe X (q.push (t.cyl X))) (s : ℝ) :
    p.Inv X (t.cyl X (((t.bg ⊗ᵦ X).D.penalize q).strict s)) :=
  t.strict X q s ▸ h.strict s

theorem scaled (h : p.Safe X (q.push (t.cyl X))) (hp : p.Proportional) :
    p.zoom.Scaled (p.mask X) ((p.d ⊗ᵦ X).D.penalize (q.push (t.cyl X))) :=
  h.scaled fun s => by rw [strict]; exact hp.balanced_side X t (t.inv_strict X q h s)

omit [A.Tilted] in
theorem merge_cyl (Y : A.Bundle) (r : Penalty (t.bg ⊗ᵦ Y).Cut) :
    (merge X Y q r).push (t.cyl (X ⊗ᵦ Y)) =
      merge X Y (q.push (t.cyl X)) (r.push (t.cyl Y)) := by
  simp only [merge, Penalty.add_push, Penalty.push_push, cyl_carry, cyl_carryL]

/-- Density of invariant rational cuts. -/
theorem dense [A.Dense] {u} (h : p.Inv X (t.cyl X u)) :
    u ∈ closure {v | p.Inv X (t.cyl X v) ∧ (t.bg ⊗ᵦ X).Good v} :=
  dense_reg (D := (t.bg ⊗ᵦ X).D) (Dense.dense _) _ (fun q g s =>
    ⟨_,t.inv_strict X q (safe_push q _ g) s, ((t.bg ⊗ᵦ X).closed_D.penalize _).opt_strict s⟩) _ h

end Side

private theorem propagate {α : Type*} [TopologicalSpace α] {s : Set α} {a : α}
    (ha : a ∈ closure s) {f g : α → ℝ} (cf : Continuous f) (cg : Continuous g)
    (e : Set.EqOn f g s) : f a = g a := e.closure cf cg ha

theorem Scales.proportional [A.Dense] (hp : p.Scales) : p.Proportional where
  side t X u h n := by
    have e := propagate (t.dense X h)
      (continuous_len.comp ((p.continuous_compress X n).comp (t.continuous_cyl X)))
      ((continuous_const (y := p.zoom.scale n)).mul continuous_len)
      (fun _ h => t.compress_good hp X _ h.1 h.2 n)
    exact e
  rect X Y u v h k n := by
    have g := Set.mk_mem_prod (p.B.dense X h) (p.C.dense Y k)
    rw [← closure_prod_eq] at g
    have e := propagate g
      (continuous_len.comp (((p.b ⊗ᵦ X).rect (p.c ⊗ᵦ Y)).continuous_box.inf
        (continuous_const (y := p.rectMask X Y n))))
      ((continuous_const (y := p.zoom.scale n)).mul ((continuous_len.comp continuous_fst).mul
        (continuous_len.comp continuous_snd)))
      (fun _ r => hp.rect X Y _ _ r.1.1 r.2.1 r.1.2 r.2.2 n)
    exact e

/-! ## Two-sided tile -/

section Mixed
variable (p) (X Y : A.Bundle) (q : Penalty (p.b ⊗ᵦ X).Cut) (r : Penalty (p.c ⊗ᵦ Y).Cut)

def mixed :=
  (p.d ⊗ᵦ (X ⊗ᵦ Y)).D.penalize (merge X Y (q.push (p.B.cyl X)) (r.push (p.C.cyl Y)))

omit [A.Tilted] in
theorem mixed_strict (s : ℝ) :
    (p.mixed X Y q r).strict s = (p.swap X Y).fiber.symm.hom.map
      ((((p.b ⊗ᵦ X) ⊗ᵦ (p.c ⊗ᵦ Y)).D.penalize
        (q.push (fun u => u ⊗ₛ ⊤) + r.push (fun v => ⊤ ⊗ₛ v))).strict s) := by
  have t := strict_iso (p.swap X Y) (merge X Y (q.push (p.B.cyl X)) (r.push (p.C.cyl Y))) s
  simp only [merge, Penalty.add_push, Penalty.push_push, left_swap, right_swap] at t
  rw [t, Iso.symm_hom_map]; simp only [mixed, merge, Penalty.push_push]

theorem mixed_law :
    (p.mixed X Y q r).law =
      ((p.b ⊗ᵦ X).D.penalize q).law * ((p.c ⊗ᵦ Y).D.penalize r).law := by
  rw [← Tilted.convolution]
  unfold mixed
  apply law_eq
  intro s
  rw [← mixed, mixed_strict, Hom.len_map_of_injective (p.swap X Y).fiber.symm.injective]

theorem mixed_scaled (hp : p.Proportional)
    (h : p.Safe X (q.push (p.B.cyl X))) (k : p.Safe Y (r.push (p.C.cyl Y))) :
    p.zoom.Scaled (p.mask (X ⊗ᵦ Y)) (p.mixed X Y q r) := by
  apply (h.merge k).scaled
  intro s
  rw [← mixed, mixed_strict]
  let f := (p.swap X Y).fiber.symm
  refine ((hn _ _ q r).induction (fun u => p.Balanced (X ⊗ᵦ Y) (f.hom.map u))
    ?_ ?_ ?_ ?_ s).1
  · rw [Hom.map_bot]
    exact p.balanced_bot _
  · intro s t
    change p.Balanced _ (f.hom.map (_ ⊗ₛ _))
    rw [← p.mixed_swap X Y, Iso.symm_hom_map]
    exact (hp.balanced_mixed X Y (p.B.inv_strict X q h s) (p.C.inv_strict Y r k t)).1
  · intro u v hu hv huv
    rw [Hom.map_sup]
    exact hu.step hv (by rw [← f.embed.inf]; exact huv)
  · exact (p.balanced_closed _).preimage f.hom.continuous_map

end Mixed

/-! ## Comparing penalties on the two sides -/

variable {X Y : A.Bundle}

omit [A.Tilted] in
theorem law_compare {q r : Penalty (p.d ⊗ᵦ Y).Cut}
    (h : p.zoom.CostClose (p.mask Y) q r)
    (hq : p.zoom.Scaled (p.mask Y) ((p.d ⊗ᵦ Y).D.penalize q))
    (hr : p.zoom.Scaled (p.mask Y) ((p.d ⊗ᵦ Y).D.penalize r)) :
    ((p.d ⊗ᵦ Y).D.penalize q).law = ((p.d ⊗ᵦ Y).D.penalize r).law :=
  law_eq _ _ fun s =>
    (Zoom.near_strict (p.d ⊗ᵦ Y).closed_D h hq hr s).len_eq (hq.rank s) (hr.rank s)

structure Bridge (p : Pair A) (Y : A.Bundle)
    (q : Penalty (p.b ⊗ᵦ Y).Cut) (r : Penalty (p.c ⊗ᵦ Y).Cut) : Prop where
  left : p.Safe Y (q.push (p.B.cyl Y))
  right : p.Safe Y (r.push (p.C.cyl Y))
  near : p.zoom.CostClose (p.mask Y) (q.push (p.B.cyl Y)) (r.push (p.C.cyl Y))
  add (X : A.Bundle) (l : Penalty (p.d ⊗ᵦ X).Cut) :
    p.zoom.CostClose (p.mask (X ⊗ᵦ Y)) (merge X Y l (q.push (p.B.cyl Y)))
      (merge X Y l (r.push (p.C.cyl Y)))

omit [A.Tilted] in
theorem bridge (q : Penalty (p.b ⊗ᵦ Y).Cut) (h : ∀ u ∈ q, p.Matched Y u) :
    ∃ r, p.Bridge Y q r := by
  simp only [matched_iff] at h
  choose! f g using h
  exact ⟨q.push f,{
    left := safe_push _ _ fun _ hu => (g _ hu).left
    right := by rw [q.push_push]; exact safe_push _ _ fun _ hu => (g _ hu).right
    near := by rw [q.push_push]; exact Zoom.costClose_push q _ _ fun _ hu => (g _ hu).near
    add X _ := by
      apply Zoom.CostClose.offset
      simp only [Penalty.push_push]
      exact Zoom.costClose_push q _ _ fun _ hu => ((g _ hu).carryL X).near
  }⟩

namespace Bridge

variable {q : Penalty (p.b ⊗ᵦ Y).Cut} {r : Penalty (p.c ⊗ᵦ Y).Cut}
variable (h : p.Bridge Y q r) (hp : p.Proportional)
include h hp

theorem strict (s : ℝ) : p.Matched Y (((p.b ⊗ᵦ Y).D.penalize q).strict s) := by
  refine (p.matched_iff ..).mpr ⟨_,
    p.B.inv_strict Y q h.left s, p.C.inv_strict Y r h.right s, ?_⟩
  have t := Zoom.near_strict (p.d ⊗ᵦ Y).closed_D h.near
    (p.B.scaled Y q h.left hp) (p.C.scaled Y r h.right hp) s
  rw [p.B.strict Y q s, p.C.strict Y r s] at t
  exact t

theorem law :
    ((p.b ⊗ᵦ Y).D.penalize q).law = ((p.c ⊗ᵦ Y).D.penalize r).law := by
  erw [← p.B.law Y q, ← p.C.law Y r]
  exact law_compare h.near (p.B.scaled Y q h.left hp) (p.C.scaled Y r h.right hp)

theorem conv (l : Penalty (p.b ⊗ᵦ X).Cut) (k : p.Safe X (l.push (p.B.cyl X))) :
    ((p.b ⊗ᵦ (X ⊗ᵦ Y)).D.penalize (merge X Y l q)).law =
      ((p.b ⊗ᵦ X).D.penalize l).law * ((p.b ⊗ᵦ Y).D.penalize q).law := by
  rw [h.law hp, ← mixed_law]
  erw [← p.B.law _ (merge X Y l q), p.B.merge_cyl X l Y q]
  refine law_compare (h.add X _) ?_ (p.mixed_scaled X Y l r hp k h.right)
  rw [← p.B.merge_cyl X l Y q]
  exact p.B.scaled _ _ (by rw [p.B.merge_cyl X l Y q]; exact k.merge h.left) hp

end Bridge

/-! ## Verification of the criterion -/

theorem mx (hp : p.Proportional) (X : A.Bundle) (q : Penalty (p.b ⊗ᵦ X).Cut)
    (h : ∀ u ∈ q, p.Matched X u) (s : ℝ) :
    ∃ u, p.Matched X u ∧ ((p.b ⊗ᵦ X).D.penalize q).Opt s u := by
  obtain ⟨_,b⟩ := bridge q h
  exact ⟨_, b.strict hp s, ((p.b ⊗ᵦ X).closed_D.penalize q).opt_strict s⟩

theorem criterion [A.Dense] (hp : p.Proportional) : p.Criterion where
  scale := hp
  mx := mx hp
  dense X := dense_reg (Dense.dense _) _ (mx hp X)
  conv X Y l q h k := by
    obtain ⟨_,b⟩ := bridge q k
    obtain ⟨_,a⟩ := bridge l h
    exact b.conv hp l a.left

end Pair

public theorem api [Cat.RetainedTensors] [C03.ExtD.ReconstructionTheorem]
    [C03.ExtD.EnvelopeTheorem] [LiftGap] : Api where
  reflects _ _ h := (Pair.criterion h.proportional).reflects

end OAI.NumberTheory.BSD.C06.Match
