module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseCompactness
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedImplicit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.ToneCusp
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# A two-equation intermediate value argument at zoom

We will solve two remaining equations simultaneously, using a rectangular
coordinate box and quantitative transversality, *after normalization*.
Here are the calculus details of this step. It's important that

* parameters needn't vary finely (e.g., by analytic arcs) for
  existence or even liftability of the root;
* secular variation along the family can be analysed on ordinary
  scales using real-variable techniques;
* for analytic arc dependence on small scales, the same
  transversality will supply also the implicit function estimates.

We need just successive one-dimensional IVT (and MVT), no degree theory.

In a single coordinate a `Bracket` traps the root. A predicate on slopes
(`Slopes`) constrains also secants in that coordinate. In two coordinates
(`Regular`), we ask that the off-diagonal slope in the first equation be
negligible and that diagonal slopes be between positive constants in
absolute value. Secant matrices are then uniformly invertible (`matrix`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section
noncomputable section

section
namespace Wave.Mem.Tone.Twin
open ZoomCalc Ultra

variable [Zoom]

structure Interval where
  a : K
  b : K
  le : a ≤ b

abbrev Interval.seg (I : Interval) := Set.Icc I.a I.b

variable {I J : Interval}

theorem Interval.left (I) : I.a ∈ Interval.seg I := ⟨le_rfl,I.le⟩
theorem Interval.right (I) : I.b ∈ Interval.seg I := ⟨I.le,le_rfl⟩

theorem Interval.compact [IntegrationTheory] (I) : CompactZ (Interval.seg I) := by
  have k := MeasureZ.Finite.compact_set (R := ℝ) (μ := boxZ I.a I.b)
  rwa [boxZ_set_k, Set.uIcc_of_le I.le] at k

structure Bracket (I : Interval) (f : K → K) : Prop where
  lower : f I.a ≤ 0
  significant_lower : 1 ≲ₖ f I.a
  upper : 0 ≤ f I.b
  significant_upper : 1 ≲ₖ f I.b

/-- A condition on the derivative along an interval. -/
def Slopes (I : Interval) (f : K → K) (P : K → Prop) : Prop :=
  ∀ x ∈ I.seg, ∃ d, HasDifZ f x 1 d ∧ P d

abbrev substantial (d : K) : Prop := d ≐ₖ 1

variable {f : K → K} {P : K → Prop} {x y : K}

theorem slopes_of_lines
    (h : ∀ x ∈ I.seg, ∃ d, HasDifZ (fun t => f (x+t)) 0 1 d ∧ P d) :
    Slopes I f P := by
  intro x hx
  obtain ⟨d,h,p⟩ := h x hx
  exact ⟨d,h.congr_line (Filter.Eventually.of_forall fun t => by simp),p⟩

section
variable [IntegrationTheory]

theorem crosses (l : LiftsOn f I.seg) (a : f I.a ≤ 0) (b : 0 ≤ f I.b) :
    ∃ x ∈ I.seg, f x = 0 := by
  have e : Set.uIcc I.a I.b = I.seg := Set.uIcc_of_le I.le
  rw [← e] at l ⊢
  exact IntegrationTheory.intermediate_valueZ l (Set.mem_uIcc_of_le a b)

theorem Slopes.secant (h : Slopes I f P) (l : LiftsOn f I.seg)
    (hx : x ∈ I.seg) (hy : y ∈ I.seg) :
    ∃ d, f x - f y = d*(x-y) ∧ P d := by
  wlog le : y ≤ x generalizing x y
  · obtain ⟨d,e,p⟩ := this hy hx (le_of_not_ge le)
    exact ⟨d, by rw [← neg_sub (f y), e, ← mul_neg, neg_sub],p⟩
  rcases le.eq_or_lt with rfl|lt
  · obtain ⟨d,-,p⟩ := h y hy
    exact ⟨d,by simp,p⟩
  have sub := Set.Icc_subset_Icc hy.1 hx.2
  have inside := Set.Ioo_subset_Icc_self.trans sub
  have df z (hz : z ∈ Set.Ioo y x) :
      HasDifZ f z 1 (difZ f z 1) ∧ P (difZ f z 1) := by
    obtain ⟨d,hd,p⟩ := h z (inside hz)
    rw [hd.difZ]
    exact ⟨hd,p⟩
  obtain ⟨z,hz,e⟩ := IntegrationTheory.mean_valueZ lt (l.mono sub) (fun z hz => (df z hz).1)
  exact ⟨_,e,(df z hz).2⟩

theorem Slopes.inj (h : Slopes I f substantial) (l : LiftsOn f I.seg) :
    Set.InjOn f I.seg := by
  intro x hx y hy e
  obtain ⟨d,E,p⟩ := h.secant l hx hy
  exact sub_eq_zero.mp ((mul_eq_zero.mp (E.symm.trans (sub_eq_zero.mpr e))).resolve_left
    (p.2.nz one_ne_zero))

/-- Tiny perturbations of a root stay in the interval. -/
theorem Slopes.inside (h : Slopes I f substantial) (l : LiftsOn f I.seg)
    (b : Bracket I f) (hx : x ∈ I.seg) (e : f x = 0)
    (small : y - x ≺ₖ 1) : y ∈ I.seg := by
  have gap z (hz : z ∈ I.seg) (k : 1 ≲ₖ f z) : |y-x| ≤ |z-x| := by
    obtain ⟨d,E,p⟩ := h.secant l hz hx
    rw [e, sub_zero] at E
    rw [E] at k
    exact ((small.trans_bound k).trans_bound (p.1.mul_left .rfl)).lt.le
  constructor
  · have g := gap I.a I.left b.significant_lower
    rw [abs_of_nonpos (sub_nonpos.mpr hx.1), abs_le, neg_neg] at g
    exact (sub_le_sub_iff_right x).mp g.1
  · have g := gap I.b I.right b.significant_upper
    rw [abs_of_nonneg (sub_nonneg.mpr hx.2), abs_le] at g
    exact (sub_le_sub_iff_right x).mp g.2

end

/-! ### Rectangles -/

abbrev Point := K × K
abbrev Map := Point → Point

structure Rect where
  X : Interval
  Y : Interval

abbrev Rect.region (Q : Rect) : Set Point := Q.X.seg ×ˢ Q.Y.seg

variable {Q : Rect}

theorem Rect.compact [IntegrationTheory] [GenericTheory] (Q : Rect) :
    CompactZ Q.region :=
  Q.X.compact.prod Q.Y.compact

/-- Conditions on the two-equation system `F`. -/
structure Regular (Q : Rect) (F : Map) : Prop where
  lifts : LiftsOn F Q.region
  bracketX (y : K) : y ∈ Q.Y.seg → Bracket Q.X (fun x => (F (x,y)).1)
  bracketY (x : K) : x ∈ Q.X.seg → Bracket Q.Y (fun y => (F (x,y)).2)
  xx (y : K) : y ∈ Q.Y.seg → Slopes Q.X (fun x => (F (x,y)).1) substantial
  yy (x : K) : x ∈ Q.X.seg → Slopes Q.Y (fun y => (F (x,y)).2) substantial
  xy (x : K) : x ∈ Q.X.seg → Slopes Q.Y (fun y => (F (x,y)).1) (· ≺ₖ 1)
  yx (y : K) : y ∈ Q.Y.seg → Slopes Q.X (fun x => (F (x,y)).2) (· ≲ₖ 1)

namespace Regular
variable {F : Map} {p q : Point}

theorem liftsX (h : Regular Q F) (hy : y ∈ Q.Y.seg) :
    LiftsOn (fun x => F (x,y)) Q.X.seg :=
  h.lifts.comp (LiftsOn.id.pair (.const y)) (fun _ hx => ⟨hx,hy⟩)

theorem liftsY (h : Regular Q F) (hx : x ∈ Q.X.seg) :
    LiftsOn (fun y => F (x,y)) Q.Y.seg :=
  h.lifts.comp ((LiftsOn.const x).pair .id) (fun _ hy => ⟨hx,hy⟩)

/-! ### Existence -/

variable [IntegrationTheory]

theorem existence (h : Regular Q F) : ∃ p ∈ Q.region, F p = 0 := by
  let w y := Classical.epsilon (fun x => x ∈ Q.X.seg ∧ (F (x,y)).1 = 0)
  have hw y (hy : y ∈ Q.Y.seg) : w y ∈ Q.X.seg ∧ (F (w y,y)).1 = 0 :=
    Classical.epsilon_spec (crosses (h.liftsX hy).fst
      (h.bracketX y hy).lower (h.bracketX y hy).upper)
  have law : LiftsOn w Q.Y.seg := by
    apply LiftsOn.of_compact_closed (P := fun p => (F (p.2,p.1)).1 = 0) Q.X.compact
    · exact .neK ((h.lifts.comp (LiftsOn.id.snd.pair LiftsOn.id.fst)
        (fun _ hp => ⟨hp.2,hp.1⟩)).fst) (.const 0)
    · exact fun y hy => ⟨w y,hw y hy⟩
    · apply LiftsOn.id.snd.congr
      rintro ⟨y,x⟩ ⟨⟨hy,hx⟩,e⟩
      exact (h.xx y hy).inj (h.liftsX hy).fst hx (hw y hy).1 (e.trans (hw y hy).2.symm)
  obtain ⟨y,hy,e⟩ := crosses
    ((h.lifts.comp (law.pair .id) (fun y hy => ⟨(hw y hy).1,hy⟩)).snd)
    (h.bracketY _ (hw _ Q.Y.left).1).lower (h.bracketY _ (hw _ Q.Y.right).1).upper
  exact ⟨(w y,y), ⟨(hw y hy).1,hy⟩, Prod.ext (hw y hy).2 e⟩

theorem inside (h : Regular Q F) (hp : p ∈ Q.region) (e : F p = 0)
    (sm₁ : q.1 - p.1 ≺ₖ 1) (sm₂ : q.2 - p.2 ≺ₖ 1) : q ∈ Q.region :=
  ⟨(h.xx _ hp.2).inside (h.liftsX hp.2).fst (h.bracketX _ hp.2) hp.1
    (congrArg Prod.fst e) sm₁,
   (h.yy _ hp.1).inside (h.liftsY hp.1).snd (h.bracketY _ hp.1) hp.2
    (congrArg Prod.snd e) sm₂⟩

theorem matrix (h : Regular Q F) (hp : p ∈ Q.region) (hq : q ∈ Q.region) :
    ∃ a b c d : K, substantial a ∧ b ≺ₖ 1 ∧ c ≲ₖ 1 ∧ substantial d ∧
      F p - F q = (a*(p-q).1+b*(p-q).2, c*(p-q).1+d*(p-q).2) := by
  obtain ⟨a,e₁,h₁⟩ := (h.xx _ hp.2).secant (h.liftsX hp.2).fst hp.1 hq.1
  obtain ⟨b,e₂,h₂⟩ := (h.xy _ hq.1).secant (h.liftsY hq.1).fst hp.2 hq.2
  obtain ⟨c,e₃,h₃⟩ := (h.yx _ hp.2).secant (h.liftsX hp.2).snd hp.1 hq.1
  obtain ⟨d,e₄,h₄⟩ := (h.yy _ hq.1).secant (h.liftsY hq.1).snd hp.2 hq.2
  refine ⟨a,b,c,d,h₁,h₂,h₃,h₄,?_⟩
  simp only [Prod.fst_sub, Prod.snd_sub, ← e₁, ← e₂, ← e₃, ← e₄, sub_add_sub_cancel]
  rfl

end Regular

/-- Bounds for the two coordinates. -/
abbrev Bounds (b : Budget) (m : K) (p : Point) : Prop :=
  p.1 ≲ₖ[b] m ∧ p.2 ≲ₖ[b] m

variable {F : Map} {p q : Point} {B : Budget} {m : K} {r : ℝ}

theorem bounds_zero_iff : Bounds B 0 p ↔ p = 0 := by
  simp only [Bounds,kbound_zero_iff]
  rw [Prod.ext_iff]
  rfl

theorem price_iff : Price r p ↔ Bounds thin (mon r) p := by
  rw [price_prod_iff, price_iff_kbound, price_iff_kbound]

private theorem cancel (h : substantial x) (k : x*y ≲ₖ[B] m) : y ≲ₖ[B] m := by
  have t := h.inv.1
  rw [inv_one] at t
  have e := t.up.mul_left k
  rwa [← mul_assoc, inv_mul_cancel₀ (h.2.nz one_ne_zero), one_mul] at e

private theorem matrix_bounds {a b c d : K}
    (ha : substantial a) (hb : b ≺ₖ 1) (hc : c ≲ₖ 1) (hd : substantial d) :
    Bounds B m (a*x+b*y, c*x+d*y) ↔ Bounds B m (x,y) := by
  have ad := ha.mul hd
  have bc := hb.mul_bound hc one_ne_zero
  rw [one_mul] at ad bc
  have det : substantial (a*d - b*c) := by
    rw [sub_eq_add_neg]
    exact (bc.neg.trans_bound ad.2).add_same.trans ad
  constructor
  · rintro ⟨u,v⟩
    have u : a*x+b*y ≲ₖ[B] m := u
    have v : c*x+d*y ≲ₖ[B] m := v
    have eqx : (a*d-b*c)*x = d*(a*x+b*y)-b*(c*x+d*y) := by ring
    have eqy : (a*d-b*c)*y = a*(c*x+d*y)-c*(a*x+b*y) := by ring
    show x ≲ₖ[B] m ∧ y ≲ₖ[B] m
    exact ⟨cancel det (by rw [eqx]; exact (hd.1.up.mul_left u).sub (hb.bound.up.mul_left v)),
      cancel det (by rw [eqy]; exact (ha.1.up.mul_left v).sub (hc.up.mul_left u))⟩
  · exact fun k => ⟨(ha.1.up.mul_left k.1).add (hb.bound.up.mul_left k.2),
      (hc.up.mul_left k.1).add (hd.1.up.mul_left k.2)⟩

/-- Choice depends just on the system; we prove stability under changes below. -/
def Rect.solve (Q : Rect) (F : Map) : Point :=
  Classical.epsilon (fun p => p ∈ Q.region ∧ F p = 0)

namespace Regular
variable [IntegrationTheory]

theorem bounds_iff (h : Regular Q F) (hp : p ∈ Q.region) (hq : q ∈ Q.region) :
    Bounds B m (F p - F q) ↔ Bounds B m (p-q) := by
  obtain ⟨_,_,_,_,ha,hb,hc,hd,e⟩ := h.matrix hp hq
  rw [e]
  exact matrix_bounds ha hb hc hd

theorem solved (h : Regular Q F) :
    Q.solve F ∈ Q.region ∧ F (Q.solve F) = 0 :=
  Classical.epsilon_spec h.existence

theorem residual (h : Regular Q F) (hp : p ∈ Q.region) :
    Bounds B m (F p) ↔ Bounds B m (p - Q.solve F) := by
  simpa only [h.solved.2, sub_zero] using
    (h.bounds_iff (B := B) (m := m) hp h.solved.1)

theorem unique (h : Regular Q F) (hp : p ∈ Q.region) :
    F p = 0 ↔ p = Q.solve F := by
  simpa only [bounds_zero_iff, sub_eq_zero] using
    (h.residual (B := Budget.base) (m := 0) hp)

theorem price_sub_iff (h : Regular Q F) (hp : p ∈ Q.region) (hq : q ∈ Q.region) :
    Price r (F p - F q) ↔ Price r (p-q) := by
  rw [price_iff, price_iff, h.bounds_iff hp hq]

theorem price_residual (h : Regular Q F) (hp : p ∈ Q.region) :
    Price r (F p) ↔ Price r (p - Q.solve F) := by
  rw [price_iff, price_iff, h.residual hp]

omit [IntegrationTheory] in
private theorem high_small (h : High 0 x) : x ≺ₖ 1 := by
  simpa only [mon_zero] using (high_iff_kstrict.mp h).down

theorem disc_subset (h : Regular Q F) (hr : 0 ≤ r) :
    disc r (Q.solve F) ⊆ Q.region := by
  intro p hp
  obtain ⟨x,y⟩ := high_prod_iff.mp ((mem_disc.mp hp).mono hr)
  exact h.inside h.solved.1 h.solved.2 (high_small x) (high_small y)

/-- Comparing solutions from different parameter settings on arbitrary scales,
using residual differences at fixed interior point. -/
theorem compare {G : Map} (h : Regular Q F) (k : Regular Q G)
    (hsub : ∀ p ∈ Q.region, Bounds B m (G p - F p)) :
    Bounds B m (Q.solve F - Q.solve G) := by
  apply (k.residual h.solved.1).mp
  have d := hsub _ h.solved.1
  rwa [h.solved.2, sub_zero] at d

end Regular

/-! ### Parameter dependence -/

variable [IntegrationTheory]

/-- Analytic solution when the system varies on a disc with control of
the variation scale at fixed unknowns, and is analytic along moving
inputs at that same scale. -/
theorem arc_solve [ArcTheory] {F : K → Map}
    (reg : ∀ t ∈ delta, Regular Q (F t)) (hr : 0 ≤ r)
    (lip : ∀ t ∈ delta, ∀ p ∈ Q.region, Price r (F t p - F 0 p))
    (a : ∀ g : K → Point, Arc g → Set.MapsTo g delta Q.region →
      (∀ t ∈ delta, High r (g t - g 0)) → Arc (fun t => F t (g t))) :
    Arc (fun t => Q.solve (F t)) := by
  have reg0 := reg 0 zero_mem_delta
  have sub := reg0.disc_subset hr
  refine arc_implicit r r F (Arc.const (Q.solve (F 0))) mem_disc_self
    (fun t ht => (reg t ht).solved.2) ?_ ?_ ?_
  · intro g ag dg
    exact a g ag (fun t ht => sub (dg t ht)) (fun t ht =>
      (mem_disc.mp (dg t ht)).sub_trans (mem_disc.mp (dg 0 zero_mem_delta)).sub_symm)
  · intro t ht p hp
    have v := (reg0.price_residual (sub hp)).mpr (mem_disc.mp hp).price
    have k := (lip t ht p (sub hp)).add v
    rwa [sub_add_cancel] at k
  · exact fun t ht p hp _ _ q => (((reg t ht).price_residual (sub hp)).mp q).sub_symm

/-- Liftability via any closed characterization of the root, not
necessarily liftability of the (normalized) system itself. -/
theorem liftsOn_solve [GenericTheory] {A R : Type} [Reps A R] {s : Set A} {F : A → Map}
    (reg : ∀ x ∈ s, Regular Q (F x))
    (h : DetectOn (s ×ˢ Q.region) (fun z => F z.1 z.2 ≠ 0)) :
    LiftsOn (fun x => Q.solve (F x)) s := by
  apply LiftsOn.of_compact_closed (P := fun z => F z.1 z.2 = 0) Q.compact h
    (fun x hx => (reg x hx).existence)
  exact LiftsOn.id.snd.congr (fun z hz => ((reg _ hz.1.1).unique hz.1.2).mp hz.2)

end Wave.Mem.Tone.Twin
end

/-! ## Removing a polar degeneracy

This second group of tools will be used in normalizing the two equations.
There is a coordinate (sine of the inclination) at whose zero the equations
themselves degenerate, and we want to solve instead for the equations
**with these zeros divided out**, including right at this point.
Here we do analytic division including control of the result in families.
-/

section
namespace Wave.Mem.Tone
open ZoomCalc Ultra

variable [Zoom]

/-- Analytic division of `f` near zero; the identity holds everywhere. -/
structure Factor (r : ℝ) (n : ℕ) (f g : K → K) : Prop where
  arc : Arc (fun t => g (mon r * t))
  eqn : ∀ s, g s * s^n = f s

/-- Divide out the variable. Applied in case of a zero at the origin. -/
def extract (r : ℝ) (f : K → K) (s : K) : K :=
  shiftZ (fun t => f (mon r * t)) (s / mon r) / mon r

variable [ArcTheory] {r : ℝ} {n : ℕ} {f g : K → K}

namespace Factor

theorem once (a : Arc (fun t => f (mon r * t))) (z : f 0 = 0) :
    Factor r 1 f (extract r f) where
  arc := by
    simp only [extract,mul_div_cancel_left₀ _ (mon_pos r).ne']
    simp only [div_eq_mul_inv]
    exact a.shift.mul (.const _)
  eqn s := by
    rw [extract, pow_one, mul_comm, ← mul_div_assoc, ← div_mul_eq_mul_div]
    have e := smul_shiftZ (fun t => f (mon r * t)) (s / mon r)
    simp only [mul_div_cancel₀ _ (mon_pos r).ne', mul_zero, z, sub_zero, smul_eq_mul] at e
    exact e

theorem even (a : Arc (fun t => f (mon r * t))) (z : f 0 = 0)
    (symm : ∀ t ∈ delta, f (-(mon r * t)) = f (mon r * t)) :
    Factor r 2 f (extract r (extract r f)) := by
  let F t := f (mon r * t)
  have e : -difZ F 0 1 = difZ F 0 1 := by
    have l : HolAt F 0 := a.hol.atZ (WideZ.delta.near zero_mem_delta)
    rw [← l.difZ_dir_neg]
    apply difZ_congr_line
    filter_upwards [mem_nhdsZ.mpr (WideZ.delta.near zero_mem_delta)] with t ht
    simpa [F] using symm t ht
  have z' : extract r f 0 = 0 := by
    rw [extract, zero_div, shiftZ, slopeZ_zero, neg_eq_self.mp e, zero_div]
  have one := once a z
  have two := once one.arc z'
  exact ⟨two.arc,fun s => by
    rw [show 2=1+1 from rfl, pow_add, ← mul_assoc, two.eqn, one.eqn]⟩

end Factor

/-- Bound a function across the exceptional point from a surrounding smaller circle. -/
theorem price_inside {p q} (a : Arc (fun t => f (mon r * t))) (lt : r < q)
    (b : ∀ s, ExactPrice q s → Price p (f s)) {s} (hs : Price q s) : Price p (f s) := by
  obtain ⟨t,e,H⟩ := arc_exists_test (fun _ : Unit => a) (sub_pos.mpr lt)
  have m := (ExactPrice.mon r).mul e
  rw [add_sub_cancel] at m
  have ok := H () _ (b _ m) _ (hs.div (ExactPrice.mon r).low)
  rwa [mul_div_cancel₀ _ (mon_pos _).ne'] at ok

namespace Factor

/-! ### Arcs with parameters -/

theorem hol (h : Factor r n f g) : Hol g (disc r 0) := by
  intro x a d
  have a' := (Arc.const (mon r)⁻¹).mul a
  refine (h.arc.comp a' ?_).congr (fun t _ => ?_)
  · intro t ht
    have xt := mem_disc.mp (d ht)
    rw [sub_zero] at xt
    apply mem_delta.mpr
    simpa only [neg_add_cancel] using (ExactPrice.mon r).inv.price.mul_high xt
  · exact congrArg g (mul_inv_cancel_left₀ (mon_pos _).ne' (x t))

omit [ArcTheory] in
theorem off (h : Factor r n f g) {s} (hs : s ≠ 0) :
    f s * s⁻¹^n = g s := by
  rw [← h.eqn,mul_assoc,← mul_pow,mul_inv_cancel₀ hs,one_pow,mul_one]

/-- Arc in the parameter for every argument, including zero.
Uses closure of arcs by pointwise limits. -/
private theorem fixed {F G : K → K → K} (h : ∀ t ∈ delta, Factor r n (F t) (G t))
    (a : ∀ s ∈ disc r 0, Arc (fun t => F t s)) (s) (hs : s ∈ disc r 0) :
    Arc (fun t => G t s) := by
  have off u (hu : u ∈ disc r 0) (ne : u ≠ 0) : Arc (fun t => G t u) :=
    ((a u hu).mul (.const _)).congr (fun t ht => (h t ht).off ne)
  by_cases z : s = 0
  · subst s
    refine arc_of_limZ (l := puncturedZ (0 : K)) (g := fun u t => G t u) ?_ ?_
    · filter_upwards [puncturedZ_le (disc_mem_nhdsZ r), eventually_ne_puncturedZ] using off
    · exact fun t ht => LimZ.punctured.cont ((h t ht).hol.at_disc hs).contAtZ
  · exact off s hs z

/-- Arc along a path that may encounter zeros. Separate variations of the
undivided quantity suffice (plus its diagonal arc if away from zero). -/
theorem diagonal {F G : K → K → K} {s : K → K}
    (h : ∀ t ∈ delta, Factor r n (F t) (G t))
    (a : ∀ u ∈ disc r 0, Arc (fun t => F t u))
    (d : Arc (fun t => F t (s t)))
    (b : Arc s) (lip : ∀ t ∈ delta, Price r (s t - s 0)) : Arc (fun t => G t (s t)) := by
  have high t (ht : t ∈ delta) := b.high_sub_zero lip ht
  by_cases small : High r (s 0)
  · have mem t (ht : t ∈ delta) : s t ∈ disc r 0 := by
      rw [mem_disc, sub_zero, ← sub_add_cancel (s t) (s 0)]
      exact (high t ht).add small
    exact arc_diag (fun t u => G t (s u))
      (fun t ht => (h t ht).hol.arc b (fun u hu => mem u hu))
      (fun u hu => fixed h a _ (mem u hu))
  · have low : Low r (s 0) := small
    exact (d.mul ((b.inv_of_price_sub lip low).pow n)).congr
      (fun t ht => (h t ht).off (by
        rw [← add_sub_cancel (s 0) (s t)]
        exact (low.add (high t ht)).ne_zero))

/-- Liftability across the exception: glue the usual formula away from
the zero with an approximation valid on a tiny disc, up to arbitrary price.
Assume a crude uniform bound for the quotient. -/
theorem liftsOn {A R : Type} [Reps A R] {U : Set A} {F G : A → K → K} {s : A → K}
    (h : ∀ t ∈ U, Factor r n (F t) (G t)) {c}
    (bound : ∀ t ∈ U, ∀ u ∈ disc r 0, Price c (G t u))
    (a : ∀ u ∈ disc r 0, LiftsOn (fun t => F t u) U)
    (d : LiftsOn (fun t => F t (s t)) U) (b : LiftsOn s U) :
    LiftsOn (fun t => G t (s t)) U := by
  apply LiftsOn.glue_approx Bool
  intro p
  obtain ⟨q,rq,cq⟩ : ∃ q, r < q ∧ p ≤ c+q-r := by
    obtain ⟨q,k⟩ := exists_gt (max r (p+r-c))
    obtain ⟨rq,x⟩ := max_lt_iff.mp k
    exact ⟨q,rq,by linarith⟩
  have mem (u : K) (hu : Price q u) : u ∈ disc r 0 := by
    rw [mem_disc, sub_zero]; exact hu.high rq
  let Q : Bool → A → Prop
    | false => fun t => s t ≠ 0
    | true => fun t => High q (s t)
  refine ⟨Q,?_,?_,?_⟩
  · intro i
    cases i
    · exact .neK b (.const _)
    · exact .highK b q
  · intro t _
    by_cases z : s t = 0
    · exact ⟨true, show High q (s t) by rw [z]; exact .zero⟩
    · exact ⟨false,z⟩
  · intro i
    have sub : {t ∈ U | Q i t} ⊆ U := fun _ ht => ht.1
    cases i
    · refine ⟨_,(d.mono sub).mul (((b.mono sub).inv fun _ ht => ht.2).pow n),?_⟩
      intro t ht ne
      rw [(h t ht).off ne, sub_self]
      exact .zero
    · have m := mem _ (Price.mon q)
      refine ⟨_, ((a _ m).mono sub).mul (.const ((mon q)⁻¹^n)),?_⟩
      intro t ht small
      change High q (s t) at small
      rw [(h t ht).off (mon_pos q).ne']
      exact (ArcTheory.price_sub_disc (h t ht).hol (bound t ht) m (mem _ small.price)
        ((Price.mon q).sub small.price)).mono cq

end Factor
end Wave.Mem.Tone
end

/-! ## Keeping track of analytic shrinkage -/

section
namespace Wave.Mem.Tone
open ZoomCalc Ultra

variable [Zoom]

/-- Curve is analytic after a specified disc shrinkage. -/
def Delay (r : ℝ) {A : Type} [Arcs A] (f : K → A) : Prop :=
  Arc (fun t => f (mon r * t))

namespace Delay
variable {r s : ℝ} {t : K}

theorem high (ht : t ∈ delta) (r : ℝ) : High r (mon r * t) := by
  simpa only [add_zero] using (Price.mon r).mul_high (mem_delta.mp ht)

theorem mem (hr : 0 ≤ r) (ht : t ∈ delta) : mon r*t ∈ delta := (high ht r).mono hr

variable {A : Type} [Arcs A] {f g : K → A}

theorem arc (h : Delay r f) : Arc (fun t => f (mon r * t)) := h

theorem congr (h : Delay r f) (e : ∀ t, High r t → f t = g t) :
    Delay r g := h.arc.congr (fun _ ht => e _ (high ht r))

theorem zero_iff : Delay 0 f ↔ Arc f := by simp only [Delay,mon_zero,one_mul]

theorem accumulate (r s : ℝ) (h : Delay s (fun t => f (mon r * t))) :
    Delay (r+s) f := by
  simpa only [Delay,mon_add,mul_assoc] using h

theorem pair {B : Type} [Arcs B] {g : K → B}
    (h : Delay r f) (k : Delay r g) : Delay r (fun t => (f t,g t)) := h.arc.pair k.arc

theorem of_hol (h : Hol f (disc r 0)) : Delay r f :=
  h.arc ((Arc.const _).mul .id) (fun t ht => by rw [mem_disc,sub_zero]; exact high ht r)

variable [ArcTheory] [AddCommGroup A] [Module K A] [Prices A] [Cart A]

theorem comp (h : Delay r f) {z : K → K} (a : Arc z)
    (d : ∀ t ∈ delta, High r (z t)) : Arc (fun t => f (z t)) := by
  refine (h.arc.comp ((Arc.const (mon r)⁻¹).mul a) (fun t ht => mem_delta.mpr ?_)).congr
    (fun t _ => congrArg f (mul_inv_cancel_left₀ (mon_pos r).ne' (z t)))
  simpa only [neg_add_cancel] using (ExactPrice.mon r).inv.price.mul_high (d t ht)

theorem hol (h : Delay r f) : Hol f (disc r 0) :=
  fun _ a d => h.comp a (fun _ ht => by simpa only [sub_zero] using mem_disc.mp (d ht))

theorem mono (h : Delay r f) (le : r ≤ s) : Delay s f :=
  h.comp ((Arc.const _).mul .id) (fun _ ht => (high ht s).mono le)

theorem of_arc (a : Arc f) (hr : 0 ≤ r) : Delay r f := (zero_iff.mpr a).mono hr

theorem chart {z : K → K} (h : Delay r (fun t => f (z 0+t))) (a : Arc z)
    (d : ∀ t ∈ delta, High r (z t - z 0)) : Arc (fun t => f (z t)) :=
  (h.comp (a.sub (.const _)) d).congr (fun _ _ => congrArg f (add_sub_cancel ..))

theorem price {p} (h : Delay r f) (hr : 0 ≤ r) (b : ∀ t ∈ delta, Price p (f t))
    (hs : 0 ≤ s) (ht : t ∈ delta) : Price (p+s) (f (mon (r+s)*t) - f 0) := by
  have u {z : K} (hz : z ∈ disc r 0) : z ∈ delta := by
    rw [mem_disc,sub_zero] at hz
    exact hz.mono hr
  have d := high ht (r+s)
  rw [show p+s = p+(r+s)-r by ring]
  refine ArcTheory.price_sub_disc h.hol (fun z hz => b z (u hz)) ?_ mem_disc_self ?_
  · rw [mem_disc,sub_zero]; exact d.mono (le_add_of_nonneg_right hs)
  · rw [sub_zero]; exact d.price

end Delay

namespace Twin

/-- Regularity in unknowns, including analytic control, with unknowns bounded. -/
structure Analytic (Q : Rect) (F : Map) : Prop extends Regular Q F where
  bounded : ∀ p ∈ Q.region, Price 0 p
  x : ∀ p ∈ Q.region, Delay 1 (fun t => F (p.1+t,p.2))
  y : ∀ p ∈ Q.region, Delay 1 (fun t => F (p.1,p.2+t))

variable {Q : Rect} {p q : Point}

theorem Analytic.price [IntegrationTheory] {F : Map} (h : Analytic Q F)
    (hp : p ∈ Q.region) : Price 0 (F p) :=
  (h.price_residual hp).mpr ((h.bounded _ hp).sub (h.bounded _ h.solved.1))

theorem Analytic.arc [ArcTheory] {F : Map} (h : Analytic Q F) {g : K → Point}
    (a : Arc g) (d : Set.MapsTo g delta Q.region)
    (lip : ∀ t ∈ delta, High 1 (g t - g 0)) : Arc (fun t => F (g t)) :=
  arc_diag (fun t u => F ((g t).1,(g u).2))
    (fun t ht => Delay.chart (f := fun y => F ((g t).1,y))
      (h.y ((g t).1,(g 0).2) ⟨(d ht).1,(d zero_mem_delta).2⟩) a.snd
        (fun u hu => (high_prod_iff.mp (lip u hu)).2))
    (fun u hu => Delay.chart (f := fun x => F (x,(g u).2))
      (h.x ((g 0).1,(g u).2) ⟨(d zero_mem_delta).1,(d hu).2⟩) a.fst
        (fun t ht => (high_prod_iff.mp (lip t ht)).1))

/-- Shrink by just one further unit from the system to the root. -/
theorem delay_solve [ArcTheory] [IntegrationTheory] {F : K → Map} {r : ℝ}
    (h : ∀ t ∈ delta, Analytic Q (F t))
    (hr : 0 ≤ r) (a : ∀ p ∈ Q.region, Delay r (fun t => F t p)) :
    Delay (r+1) (fun t => Q.solve (F t)) := by
  let z t := mon (r+1)*t
  have k t (ht : t ∈ delta) := h (z t) (Delay.mem (add_nonneg hr zero_le_one) ht)
  refine arc_solve (fun t ht => (k t ht).toRegular) zero_le_one ?_ ?_
  · intro t ht p hp
    simpa only [z, mul_zero, zero_add] using
      (a p hp).price hr (fun u hu => (h u hu).price hp) zero_le_one ht
  · intro g ag d l
    apply arc_diag (fun t u => F (z t) (g u))
    · exact fun t ht => (k t ht).arc ag d l
    · exact fun u hu => (a _ (d hu)).mono (le_add_of_nonneg_right zero_le_one)

/-! ## Secular sensitivity of other quantities -/

variable {b : Budget} {I : Interval} {x y m : K}

/-- Slope control along one displacement at zero. -/
def Rate (b : Budget) (g : K → K) : Prop :=
  ∃ d, HasDifZ g 0 1 d ∧ d ≲ₖ[b] 1

/-- Sensitivity on the box. -/
structure Sensitive (Q : Rect) (b : Budget) (g : Point → K) : Prop where
  lifts : LiftsOn g Q.region
  x : ∀ p ∈ Q.region, Rate b (fun t => g (p.1+t,p.2))
  y : ∀ p ∈ Q.region, Rate b (fun t => g (p.1,p.2+t))

/-- Sensitivity to motion of a parameter on a segment. -/
structure Varies (I : Interval) (b : Budget) (g : K → K) : Prop where
  lifts : LiftsOn g I.seg
  rate : ∀ x ∈ I.seg, Rate b (fun t => g (x+t))

/-- For the pair of equations, uses ordinary bounds. -/
structure Varies2 (I : Interval) (g : K → Point) : Prop where
  lifts : LiftsOn g I.seg
  rate : ∀ x ∈ I.seg,
    Rate Budget.base (fun t => (g (x+t)).1) ∧ Rate Budget.base (fun t => (g (x+t)).2)

variable [IntegrationTheory]

theorem Varies.lip {g : K → K} (h : Varies I b g) (hx : x ∈ I.seg) (hy : y ∈ I.seg) :
    g x - g y ≲ₖ[b] x-y := by
  obtain ⟨d,e,p⟩ := (slopes_of_lines h.rate).secant h.lifts hx hy
  rw [e]
  exact p.mul_left .rfl

theorem Sensitive.lip {g : Point → K} (h : Sensitive Q b g)
    (hp : p ∈ Q.region) (hq : q ∈ Q.region) (d : Bounds b m (p-q)) :
    g p - g q ≲ₖ[b] m := by
  have x : Varies Q.X b (fun t => g (t,p.2)) :=
    ⟨h.lifts.comp (LiftsOn.id.pair (.const _)) (fun _ ht => ⟨ht,hp.2⟩),
      fun t ht => h.x (t,p.2) ⟨ht,hp.2⟩⟩
  have y : Varies Q.Y b (fun t => g (q.1,t)) :=
    ⟨h.lifts.comp ((LiftsOn.const _).pair .id) (fun _ ht => ⟨hq.1,ht⟩),
      fun t ht => h.y (q.1,t) ⟨hq.1,ht⟩⟩
  have k := ((x.lip hp.1 hq.1).trans d.1).add ((y.lip hp.2 hq.2).trans d.2)
  rwa [sub_add_sub_cancel] at k

theorem Varies2.lip {g : K → Point} (h : Varies2 I g) (hx : x ∈ I.seg) (hy : y ∈ I.seg) :
    Bounds Budget.base (x-y) (g x - g y) := by
  have f : Varies I Budget.base (fun t => (g t).1) :=
    ⟨h.lifts.fst,fun u hu => (h.rate u hu).1⟩
  have s : Varies I Budget.base (fun t => (g t).2) :=
    ⟨h.lifts.snd,fun u hu => (h.rate u hu).2⟩
  exact ⟨f.lip hx hy,s.lip hx hy⟩

theorem lip_solve {F : K → Map} {g : K → Point → K}
    (hx : x ∈ I.seg) (hy : y ∈ I.seg) (rx : Regular Q (F x)) (ry : Regular Q (F y))
    (step : ∀ p ∈ Q.region, Varies2 I (fun t => F t p))
    (extra : Sensitive Q b (g x))
    (varextra : ∀ p ∈ Q.region, Varies I b (fun t => g t p)) :
    g x (Q.solve (F x)) - g y (Q.solve (F y)) ≲ₖ[b] x-y := by
  have d := rx.compare ry (fun p hp => (step p hp).lip hy hx)
  have s : y-x ≲ₖ x-y := .of_abs_le (abs_sub_comm ..).le
  have e := extra.lip rx.solved.1 ry.solved.1 ⟨(d.1.trans s).up,(d.2.trans s).up⟩
  have k := e.add ((varextra _ ry.solved.1).lip hx hy)
  rwa [sub_add_sub_cancel] at k

end Twin
end Wave.Mem.Tone
end

/-! ## Testing by leading expressions -/

section
namespace Wave.Mem.Tone

open ZoomCalc Ultra Twin

variable [Request] [Design] [Block]

omit [Block] in
theorem shrink_small : 50*flare < 1 := by unfold flare; price []

/-- Order-three ordinary-scale control. -/
abbrev Fair := Fog Budget.base 3 1 (A := K)

/-- An approximation of the kind used on a parameter-moving test. -/
structure Lead (f g : K → K) : Prop where
  fair : Fair g
  error : Speck (fun t => f t - g t)

variable {f g : K → K}

namespace Lead

theorem val (h : Lead f g) : f 0 - g 0 ≺ₖ 1 := h.error.val

variable [ArcTheory]

theorem after (h : Lead f g) : After f :=
  (h.error.arc.add (.of_arc h.fair.arc)).congr (fun _ _ => sub_add_cancel ..)

theorem delay (h : Lead f g) : Delay 1 f :=
  Delay.mono h.after shrink_small.le

theorem der (h : Lead f g) : difZ f 0 1 - difZ g 0 1 ≺ₖ 1 := by
  rw [← h.after.holAt.difZ_sub (After.of_arc h.fair.arc).holAt]
  exact h.error.der

theorem substantial_der (h : Lead f g) (k : substantial (difZ g 0 1)) :
    ∃ d, HasDifZ f 0 1 d ∧ substantial d := by
  have a := (h.der.trans_bound k.2).add_same.trans k
  rw [add_sub_cancel] at a
  exact ⟨_,h.after.holAt.hasDifZ 1,a⟩

theorem negligible_der (h : Lead f g) (k : difZ g 0 1 = 0) :
    ∃ d, HasDifZ f 0 1 d ∧ d ≺ₖ 1 :=
  ⟨_,h.after.holAt.hasDifZ 1, by simpa only [k, sub_zero] using h.der⟩

theorem rate [GenericTheory] (h : Lead f g) : Rate Budget.base f := by
  have a := h.fair.coef 1 (by decide)
  rw [coeffZ_one] at a
  have b := h.der.bound.add a
  rw [sub_add_cancel] at b
  exact ⟨_,h.after.holAt.hasDifZ 1,b⟩

end Lead

namespace Twin

theorem Bracket.near {I : Interval} (h : Bracket I g)
    (e : ∀ x ∈ I.seg, f x - g x ≺ₖ 1) : Bracket I f := by
  have d := (e I.a I.left).trans_bound h.significant_lower
  have t := (e I.b I.right).trans_bound h.significant_upper
  have d' := d.add_same
  have t' := t.add_same
  rw [add_sub_cancel] at d' t'
  refine ⟨?_, h.significant_lower.trans d'.2, ?_, h.significant_upper.trans t'.2⟩
  · have k := d.lt.le
    rw [abs_of_nonpos h.lower,abs_le] at k
    linarith only [k.2]
  · have k := t.lt.le
    rw [abs_of_nonneg h.upper,abs_le] at k
    linarith only [k.1]

/-- Paired test. -/
structure Test (f g : K → Point) : Prop where
  fst : Lead (fun t => (f t).1) (fun t => (g t).1)
  snd : Lead (fun t => (f t).2) (fun t => (g t).2)

theorem Test.delay [ArcTheory] {f g : K → Point} (h : Test f g) : Delay 1 f :=
  h.fst.delay.pair h.snd.delay

variable {Q : Rect} {F : Map} {b : K} {G : Point → K}

/-- Model system: mere centering in first component. -/
def model (b : K) (G : Point → K) : Map := fun p => (p.1-b,G p)

theorem Analytic.build [ArcTheory] [GenericTheory]
    (l : LiftsOn F Q.region)
    (bounded : ∀ p ∈ Q.region, Price 0 p)
    (testX : ∀ p ∈ Q.region,
      Test (fun t => F (p.1+t,p.2)) (fun t => model b G (p.1+t,p.2)))
    (testY : ∀ p ∈ Q.region,
      Test (fun t => F (p.1,p.2+t)) (fun t => model b G (p.1,p.2+t)))
    (center : Bracket Q.X (fun x => x-b))
    (edge : ∀ x ∈ Q.X.seg, Bracket Q.Y (fun y => G (x,y)))
    (rise : ∀ p ∈ Q.region, substantial (difZ (fun t => G (p.1,p.2+t)) 0 1)) :
    Analytic Q F where
  lifts := l
  bounded := bounded
  x p hp := (testX p hp).delay
  y p hp := (testY p hp).delay
  bracketX y hy := center.near (fun x hx => by
    simpa only [add_zero,model] using (testX (x,y) ⟨hx,hy⟩).fst.val)
  bracketY x hx := (edge x hx).near (fun y hy => by
    simpa only [add_zero,model] using (testY (x,y) ⟨hx,hy⟩).snd.val)
  xx y hy := slopes_of_lines (fun x hx =>
    (testX (x,y) ⟨hx,hy⟩).fst.substantial_der (by
      change substantial (difZ (fun t => x+t-b) 0 1)
      rw [(((HasDifZ.const x).add .id).sub (.const b)).difZ, zero_add, sub_zero]))
  yy x hx := slopes_of_lines (fun y hy =>
    (testY (x,y) ⟨hx,hy⟩).snd.substantial_der (rise (x,y) ⟨hx,hy⟩))
  xy x hx := slopes_of_lines (fun y hy =>
    (testY (x,y) ⟨hx,hy⟩).fst.negligible_der (HasDifZ.const (x-b)).difZ)
  yx y hy := slopes_of_lines (fun x hx => (testX (x,y) ⟨hx,hy⟩).snd.rate)

end Twin

end Wave.Mem.Tone
end

/-! ## Arithmetic conventions -/

section
namespace ZoomCalc

open Ultra

variable [Zoom] {b : Budget} {x y z : K}

/-- Convenience for using numerical bounds. -/
class PlainK (x : K) : Prop where
  eq : ∃ r : ℝ, x = K.real r

instance : PlainK 0 := ⟨0,(map_zero _).symm⟩
instance : PlainK 1 := ⟨1,(map_one _).symm⟩
instance (n : ℕ) [n.AtLeastTwo] : PlainK (ofNat(n)) :=
  ⟨ofNat(n),(map_ofNat _ n).symm⟩
instance (n : ℕ) (e : Bool) (d : ℕ) : PlainK (OfScientific.ofScientific n e d) := by
  rw [NNRatCast.toOfScientific_def]
  exact ⟨_,(map_nnratCast _ _).symm⟩

instance [PlainK x] : PlainK (-x) := by
  obtain ⟨r,rfl⟩ := PlainK.eq (x := x)
  exact ⟨-r,(map_neg _ _).symm⟩

instance [PlainK x] [PlainK y] : PlainK (x/y) := by
  obtain ⟨r,rfl⟩ := PlainK.eq (x := x)
  obtain ⟨s,rfl⟩ := PlainK.eq (x := y)
  exact ⟨r/s,(map_div₀ _ _ _).symm⟩

theorem kSmall (x : K) [PlainK x] : x ≲ₖ[b] 1 := by
  obtain ⟨_,rfl⟩ := PlainK.eq (x := x)
  exact .real _

theorem kUnit (x : K) [PlainK x] (ne : x ≠ 0 := by norm_num) : x ≐ₖ[b] 1 := by
  obtain ⟨_,rfl⟩ := PlainK.eq (x := x)
  exact .real (fun e => by rw [e,map_zero] at ne; exact ne rfl)

/-- Lower bound by plain positive constant. -/
theorem kFloor [PlainK x] (h : x ≤ y) (hx : 0 < x := by norm_num) : 1 ≲ₖ[b] y :=
  (kUnit x hx.ne').2.trans (.of_le hx.le h)

/-- Upper bound on absolute value. -/
theorem kCeil [PlainK y] (h : |x| ≤ y) : x ≲ₖ[b] 1 :=
  (KBound.of_abs_le (h.trans (le_abs_self _))).trans (kSmall y)

/-- Absolute upper bound from two-sided inequality. -/
theorem kBox [PlainK x] [PlainK y] (h : z ∈ Set.Icc x y) : z ≲ₖ[b] 1 := by
  rcases le_total z 0 with l|l
  · exact kCeil (y := -x) (by rw [abs_of_nonpos l]; exact neg_le_neg h.1)
  · exact kCeil (y := y) (by rw [abs_of_nonneg l]; exact h.2)

theorem kSqueeze [PlainK x] [PlainK y] (h : z ∈ Set.Icc x y) (hx : 0 < x := by norm_num) :
    z ≐ₖ[b] 1 :=
  ⟨kBox h,kFloor h.1 hx⟩

theorem KSame.mulu (h : x ≐ₖ[b] 1) (k : y ≐ₖ[b] 1) : x*y ≐ₖ[b] 1 := by
  simpa only [mul_one] using h.mul k

theorem KSame.invu (h : x ≐ₖ[b] 1) : x⁻¹ ≐ₖ[b] 1 := by
  simpa only [inv_one] using h.inv

theorem KSame.divu (h : x ≐ₖ[b] 1) (k : y ≐ₖ[b] 1) : x/y ≐ₖ[b] 1 := by
  rw [div_eq_mul_inv]; exact h.mulu k.invu

theorem KBound.invu (h : 1 ≲ₖ[b] x) : x⁻¹ ≲ₖ[b] 1 := by
  simpa only [inv_one] using h.inv_rev one_ne_zero

theorem KBound.divu (h : x ≲ₖ[b] z) (k : 1 ≲ₖ[b] y) : x/y ≲ₖ[b] z := by
  rw [div_eq_mul_inv]; exact h.mul_right k.invu

theorem KBound.powu (h : x ≲ₖ[b] 1) (n : ℕ) : x^n ≲ₖ[b] 1 := by
  simpa only [one_pow] using h.pow n

theorem KSame.powu (h : x ≐ₖ[b] 1) (n : ℕ) : x^n ≐ₖ[b] 1 :=
  ⟨h.1.powu n, by simpa only [one_pow] using h.2.pow n⟩

theorem KSame.priceu (h : x ≐ₖ 1) : ExactPrice 0 x := by
  rw [exactPrice_iff_ksame, mon_zero]; exact h.mono (Budget.base_le _)

theorem KBound.priceu (h : x ≲ₖ 1) : Price 0 x := by
  rw [price_iff_kbound, mon_zero]; exact h.up

theorem KSame.sqrtu (h : x ≐ₖ[b] 1) (hx : 0 ≤ x) : K.sqrt x ≐ₖ[b] 1 := by
  rcases le_total (K.sqrt x) 1 with l | l
  · refine ⟨.of_le (K.sqrt_nonneg x) l, h.2.trans (.of_le hx ?_)⟩
    calc x = K.sqrt x * K.sqrt x := by rw [← sq, K.sq_sqrt hx]
         _ ≤ _ := mul_le_of_le_one_right (K.sqrt_nonneg x) l
  · refine ⟨(KBound.of_le (K.sqrt_nonneg x) ?_).trans h.1, .of_le zero_le_one l⟩
    calc K.sqrt x ≤ K.sqrt x * K.sqrt x := le_mul_of_one_le_right (K.sqrt_nonneg x) l
         _ = x := by rw [← sq, K.sq_sqrt hx]

/-- Any plain tolerance. -/
theorem KStrict.less (h : x ≺ₖ[b] 1) (y : K) [PlainK y]
    (hy : 0 < y := by norm_num) : |x| < y := by
  simpa only [abs_of_pos hy] using (h.trans_bound (kUnit y hy.ne').2).lt

/-- Strict price gain gives an ordinary negligible value. -/
theorem Price.tinyu {r} (h : Price r x) (hr : 0 < r) : x ≺ₖ 1 := by
  simpa only [mon_zero] using (high_iff_kstrict.mp (h.high hr)).down

end ZoomCalc
end

namespace Wave.Mem.Fog

open Ultra ZoomCalc

variable [Zoom] [ArcTheory] [GenericTheory]
variable {n : ℕ} {b : Budget} {M : K} {f g : K → K}

omit [ArcTheory] in
theorem num (x : K) [PlainK x] : Fog b n 1 (fun _ => x) :=
  constK (kSmall x)

theorem powu [Wispy b] (h : Fog b n 1 f) (k : ℕ) : Fog b n 1 (fun t => f t ^ k) := by
  simpa only [one_pow] using h.pow k

theorem add_id {x : K} (hx : x ≲ₖ[b] 1) : Fog b n 1 (fun t => x+t) :=
  (constK hx).add id

variable [Wispy b]

theorem invu (h : Fog b n 1 f) (d : 1 ≲ₖ[b] f 0) :
    Fog b n 1 (fun t => (f t)⁻¹) := by
  simpa only [inv_one] using h.inv d

theorem divu (h : Fog b n M f) (k : Fog b n 1 g) (d : 1 ≲ₖ[b] g 0) :
    Fog b n M (fun t => f t / g t) := by
  simpa only [div_one] using h.div k d

theorem sqrtu [ElemTheory] (h : Fog b n 1 f) (d : 1 ≲ₖ[b] f 0) (p : 0 < f 0) :
    Fog b n 1 (fun t => K.sqrt (f t)) :=
  (h.sqrt d p).mono (KSame.sqrtu ⟨h.zero_val,d⟩ p.le).1

end Wave.Mem.Fog

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
