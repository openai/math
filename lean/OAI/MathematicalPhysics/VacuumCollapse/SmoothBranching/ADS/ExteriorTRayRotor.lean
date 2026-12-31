module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Ray.Cylinder
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedWeak
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationRender
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZRead.Builtin
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Inverting on the rotor

Tools to invert some increasing functions (needed both in radius and in
angle), control widths of the inverses, and render them over the reals.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
namespace Ext.T.Ray
open scoped ZoomCalc.ZRead RealArith
open ZoomCalc

open Set Ultra

variable [Zoom]

/-- Increases, with both slopes and reciprocal slopes bounded by `e`. -/
structure Stair (e : K) (f : K → K) : Prop where
  pos : 0 < e
  lifts : Lifts f
  slope (x) : ∃ d, e⁻¹ ≤ d ∧ d ≤ e ∧ HasDifZ f x 1 d

namespace Stair
variable [IntegrationTheory] {e : K} {f : K → K} (h : Stair e f)
include h

omit [IntegrationTheory] in
theorem limits (x : K) :
    0 < difZ f x 1 ∧ (difZ f x 1)⁻¹ ≤ e ∧ difZ f x 1 ≤ e ∧ HasDifZ f x 1 (difZ f x 1) := by
  obtain ⟨_, l, u, v⟩ := h.slope x
  rw [v.difZ]
  have p := one_div_le_one_div_of_le (inv_pos.mpr h.pos) l
  rw [one_div, one_div, inv_inv] at p
  exact ⟨(inv_pos.mpr h.pos).trans_le l, p, u, v⟩

theorem sec (a b : K) : ∃ x ∈ uIcc a b, f a - f b = difZ f x 1 * (a - b) := by
  have r {a b} (l : a < b) :=
    mean_valueZ l (h.lifts.mono (subset_univ _)) (fun x _ => (h.limits x).2.2.2)
  rcases lt_trichotomy a b with l|rfl|l
  · obtain ⟨x, m, e⟩ := r l
    exact ⟨x, mem_uIcc.mpr (.inl ⟨m.1.le, m.2.le⟩), by linear_combination -e⟩
  · exact ⟨_, left_mem_uIcc, by simp⟩
  · obtain ⟨x, m, e⟩ := r l
    exact ⟨x, mem_uIcc.mpr (.inr ⟨m.1.le, m.2.le⟩), e⟩

theorem inj : Function.Injective f := by
  intro a b e
  obtain ⟨x, -, k⟩ := h.sec a b
  rw [e, sub_self] at k
  exact sub_eq_zero.mp ((mul_eq_zero.mp k.symm).resolve_left (h.limits x).1.ne')

theorem sec' (a b : K) :
    ∃ d, 0 < d ∧ d ≤ e ∧ a - b = d * (f a - f b) := by
  obtain ⟨x, -, E⟩ := h.sec a b
  obtain ⟨p, H, -⟩ := h.limits x
  exact ⟨_, inv_pos.mpr p, H, by rw [E, inv_mul_cancel_left₀ p.ne']⟩

theorem bound {x : K} (hx : f x = 0) : |x| ≤ e * |f 0| := by
  obtain ⟨d, p, l, E⟩ := h.sec' x 0
  rw [hx, sub_zero, zero_sub] at E
  rw [E, abs_mul, abs_neg, abs_of_pos p]
  exact mul_le_mul_of_nonneg_right l (abs_nonneg _)

theorem root : ∃ x, f x = 0 := by
  let r := e * |f 0|
  have hi (a b : K) (E : a - b = r) : |f 0| ≤ f a - f b := by
    obtain ⟨d, p, l, F⟩ := h.sec' a b
    rw [← mul_le_mul_iff_right₀ p, ← F, E]
    exact mul_le_mul_of_nonneg_right l (abs_nonneg _)
  have lo := (le_abs_self _).trans (hi 0 (-r) (by rw [zero_sub, neg_neg]))
  have up := (neg_le_abs _).trans (hi r 0 (sub_zero _))
  have e : 0 ∈ uIcc (f (-r)) (f r) :=
    mem_uIcc.mpr (.inl ⟨by linarith, by linarith⟩)
  obtain ⟨x, -, E⟩ := intermediate_valueZ (h.lifts.mono (subset_univ _)) e
  exact ⟨x, E⟩

/-- Rate-free reader. -/
def seek (e : ℝ) (f : ℝ → ℝ) : ℝ :=
  Render.fixed (fun y => y - f y / e) 0

theorem reads_seek [GenericTheory] {x : K} (hx : f x = 0)
    {E : Hy ℝ} {F : Hy (ℝ → ℝ)} (he : Reads e E) (hf : Models f F) :
    Reads x (seek E F) := by
  let g (x : K) := x - f x / e
  have gx : g x = x := by unfold g; rw [hx, zero_div, sub_zero]
  have shrink : ShrinksZ g univ := by
    intro a _ b _ ne
    rw [Cart.size_k, Cart.size_k]
    obtain ⟨y, -, e'⟩ := h.sec a b
    obtain ⟨p, -, l, -⟩ := h.limits y
    have E : g a - g b = (1 - difZ f y 1 / e) * (a - b) := by
      unfold g; linear_combination -e' / e
    have L := div_pos p h.pos
    rw [E, abs_mul, abs_of_nonneg (sub_nonneg.mpr ((div_le_one h.pos).mpr l))]
    exact mul_lt_of_lt_one_left (abs_pos.mpr (sub_ne_zero.mpr ne)) (sub_lt_self _ L)
  let b := |x| + 1
  let S := {y | Cart.size (y-x) ≤ b}
  have pos : 0 < b := add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos
  have hs : GuardZ (g '' S) S := (GuardZ.ball x b).mono_left <| by
    rintro _ ⟨y, m, rfl⟩
    change Cart.size (g y - x) < _
    by_cases e : y = x
    · rw [e, gx, sub_self, Cart.size_zero]; exact pos
    have l := shrink y trivial x trivial e
    rw [gx] at l
    exact l.trans_le m
  have hm : ModelsOn g (fun y => y - F y / E) S := by
    unfold g
    zread [he, hf]; exact h.pos.ne'
  have hs0 : (0 : K) ∈ S := by
    change Cart.size _ ≤ _
    rw [Cart.size_k, zero_sub, abs_neg]
    exact le_add_of_nonneg_right zero_le_one
  rw [← shrink.eq trivial gx]
  exact (shrink.spec_render (subset_univ _) hs hm hs0 .zero).2.2

end Stair

/-- Loose implicit width estimate for the zero of an increasing
function. `px` controls size at base point; `hf` controls on a whole
disc there. MVT keeps the root in a smaller disc. The valuation of
the vertical derivative is then constant in that disc, and we apply the
implicit estimate theorem (with two radii according to that valuation). -/
theorem stairFair [ArcTheory] [IntegrationTheory] {A : Type} [AddCommGroup A]
    [Module K A] [Prices A] [Arcs A] [Cart A] {e : K} {w : ℝ}
    {f : A → K → K} {x : A → K} {a : A}
    (stairs : ∀ y, Stair e (f y))
    (root : ∀ y, f y (x y) = 0)
    (pe : Price (-w) e)
    (px : Price (-w) (x a))
    (hf : FairZ w (a, x a) (Function.uncurry f)) :
    FairZ (8*w) a x := by
  have w0 := hf.nonneg
  have m {y z p} (hy : y ∈ disc (8*w) a) (hz : z ∈ disc p (x a)) (l : p ≤ 8*w) :
      (y,z) ∈ disc p (a,x a) :=
    mem_disc.mpr ((mem_disc.mp (disc_anti l hy)).pair (mem_disc.mp hz))
  have moves {y} (hy : y ∈ disc (8*w) a) : x y ∈ disc (5*w) (x a) := by
    have m' := m hy mem_disc_self le_rfl
    have d := hf.high_sub (disc_anti (by rarith [w0]) m') (mem_disc.mp m')
    change High _ (f _ _ - f _ _) at d
    rw [root, sub_zero] at d
    obtain ⟨_, p, l, s⟩ := (stairs y).sec' (x y) (x a)
    rw [root, zero_sub] at s
    rw [mem_disc, s]
    exact ((pe.of_le p.le l).mul_high d.neg).mono (by rarith)
  refine ⟨by rarith [w0], ?_, ?_⟩
  swap
  · intro y hy
    rw [← sub_add_cancel (x y) (x a)]
    exact (((mem_disc.mp (moves hy)).price).mono (by rarith [w0])).add
      (px.mono (by rarith [w0]))
  -- Through that disc the derivative in the second slot has constant valuation v.
  have eD (y : A) (z : K) : difZ (Function.uncurry f) (y,z) (0,1) = difZ (f y) z 1 := by
    rw [← difZ_line, ← difZ_line (f := f y) (x := z)]
    congr 3
    simp [Function.uncurry]
  have D : FairZ (2*w) (a,x a) (fun p => difZ (f p.1) p.2 1) :=
    (hf.dif (v := (0,1)) (.pair .zero .one)).congr (fun _ _ => eD _ _)
  obtain ⟨p, l, -⟩ := (stairs a).limits (x a)
  obtain ⟨v, val⟩ := exists_exact p.ne'
  have le : v ≤ w := val.price.le (by
    have l' := (pe.of_le (inv_nonneg.mpr p.le) l).inv (inv_ne_zero p.ne')
    rwa [inv_inv, neg_neg] at l')
  have sec {y z} (hy : y ∈ disc (8*w) a) (hz : z ∈ disc (5*w) (x a)) :
      ∃ c, 0 < c ∧ ExactPrice v c ∧ f y z = c * (z-x y) := by
    obtain ⟨t, h, s⟩ := (stairs y).sec z (x y)
    rw [root, sub_zero] at s
    refine ⟨_, ((stairs y).limits t).1, D.exact val (y := (y,t)) ?_, s⟩
    have hx := moves hy
    refine disc_anti (show 2 * (2*w) + v ≤ 5*w by rarith [le]) (m hy ?_ (by rarith [w0]))
    apply disc_subset hx
    rw [mem_disc]
    have hz' := (mem_disc.mp hz).sub (mem_disc.mp hx)
    rw [sub_sub_sub_cancel_right] at hz'
    apply hz'.of_abs_le
    rcases mem_uIcc.mp h with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h.2), abs_of_nonpos (sub_nonpos.mpr (h.1.trans h.2))]
      exact neg_le_neg (sub_le_sub_right h.1 _)
    rw [abs_of_nonneg (sub_nonneg.mpr h.1), abs_of_nonneg (sub_nonneg.mpr (h.1.trans h.2))]
    exact sub_le_sub_right h.2 _
  intro y ar h
  apply arc_implicit (5*w) (v+5*w) (fun t => f (y t)) (.const (x a))
    (moves (h zero_mem_delta)) (fun _ _ => root _)
  · intro z arc hz
    exact hf.hol (ar.pair arc) fun _ ht =>
      disc_anti (by rarith [w0]) (m (h ht) (hz _ ht) (by rarith [w0]))
  · intro t ht z hz
    obtain ⟨c, -, ec, E⟩ := sec (h ht) hz
    have d := (mem_disc.mp hz).sub (mem_disc.mp (moves (h ht)))
    rw [sub_sub_sub_cancel_right] at d
    rw [E]
    exact ec.price.mul d.price
  · intro t ht z hz q _ P
    obtain ⟨c, p, ec, E⟩ := sec (h ht) hz
    have d := ec.low.inv.mul P
    rw [E, inv_mul_cancel_left₀ p.ne'] at d
    rw [← neg_sub]
    exact d.neg.mono (by rarith)

/-! ## Some unit-integral tools -/

theorem price_unit {x : K} (h : x ∈ unitZ.set) : Price 0 x :=
  have ⟨l,r⟩ := unitZ_set_k ▸ h
  Price.one.of_le l r

theorem read_unit [RenderIntegrationTheory] {f : K → K} {g : Hy (ℝ → ℝ)}
    (h : Models f g) : Reads (integralZ unitZ f) (Render.intervalIntegral 0 1 g) :=
  render_boxZ_k .zero .one (h.mono (subset_univ _))

section
variable [ArcTheory]
variable {A B C : Type}
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [Prices C] [Arcs C] {x : A} {f : A → B} {p q : ℝ}

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.FairZ.thenZ (hf : FairZ p x f) {g : B → C}
    (hg : FairZ q (f x) g) : FairZ (2*p+q) x (fun y => g (f y)) :=
  FairZ.comp (f := f) hg hf

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.FairZ.postZ (hf : FairZ p x f) {g : B → C}
    (hg : 0 ≤ p → Price (-p) (f x) → FairZ q (f x) g) :
    FairZ (2*p+q) x (fun y => g (f y)) :=
  hf.thenZ (hg hf.nonneg hf.price)

end

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.FairZ.zipZ {A B C : Type} [Sub A]
    [Prices A] [Arcs A] [Prices B] [Arcs B] [Prices C] [Arcs C]
    {x : A} {p q : ℝ} {f : A → B} {g : A → C}
    (hf : FairZ p x f) (hg : FairZ q x g) :
    FairZ (p+q) x (fun y => (f y, g y)) :=
  (hf.mono (by rarith [hg.nonneg])).pair (hg.mono (by rarith [hf.nonneg]))

section
variable [GenericTheory] [IntegrationTheory]

theorem unit_bounds {f : K → K} {a b : K} (l : Lifts f) (h : ∀ x, a ≤ f x ∧ f x ≤ b) :
    a ≤ integralZ unitZ f ∧ integralZ unitZ f ≤ b := by
  have i : IntegrableZ f unitZ := (l.mono (subset_univ _)).integrableZ
  have ha := integralZ_mono (LiftsOn.const a).integrableZ i (fun x _ => (h x).1)
  have hb := integralZ_mono i (LiftsOn.const b).integrableZ (fun x _ => (h x).2)
  rw [integralZ_const, unitZ_mass, one_smul] at ha hb
  exact ⟨ha,hb⟩

theorem unit_fair {A : Type} [Sub A] [Prices A] [Arcs A]
    {x : A} {f : A → K → K} {w : ℝ}
    (l : ∀ y, Lifts (f y))
    (h : ∀ a ∈ unitZ.set, FairZ w x (fun y => f y a)) :
    FairZ w x (fun y => integralZ unitZ (f y)) := by
  have l' y : LiftsOn (f y) unitZ.set := (l y).mono (subset_univ _)
  refine ⟨(h 0 (by simp [unitZ_set_k])).nonneg, hol_integralZ (fun a ha => (h a ha).hol)
    (fun y _ => (l' y).integrableZ), ?_⟩
  intro y hy
  have m : Price 0 (unitZ : MeasureZ K).mass := by rw [unitZ_mass]; exact .one
  exact (price_integralZ_finite m (l' y) (fun a ha => (h a ha).bound _ hy)).mono (by rarith)

/-! ## Rotor data

The raw tape for rendering needs models of center and density;
we also supply a small scale for rendering a derivative.
-/

structure Tape where
  center : ℝ → ℝ
  density : ℝ × ℝ → ℝ
  e : ℝ
  scale : ℝ

structure Machine (g : Rotor) (e : K) (w : ℝ) (r : Hy Tape) : Prop where
  ok : g.Ok e w
  ge : 1 ≤ e
  w0 : 0 ≤ w
  paid : Price (-w) e
  center : Models g.center r.center
  density : Models g.density r.density
  read_e : Reads e r.e
  read_scale : ∃ (t : K) (d : ℝ), Reads t r.scale ∧ ExactPrice d t ∧ 0 < d ∧ w ≤ d

namespace Tape
variable (r : Tape)

def X (j y : ℝ) :=
  r.center j + y * Render.intervalIntegral 0 1 (fun a => r.density (j, y*a))

def Xj (j y : ℝ) := Render.difZ r.scale (fun i => r.X i y) j 1

def Y (j x : ℝ) := Stair.seek r.e (fun y => r.X j y - x)

end Tape

-- Keep the setup for the rotor arguments uniform.

set_option linter.unusedSectionVars false
variable [ArcTheory] [RenderIntegrationTheory] [TransferTheory] [FilterTheory]

namespace Machine

variable {g : Rotor} {e : K} {w : ℝ} {r : Hy Tape}
variable (h : Machine g e w r)
include h

theorem pos : 0 < e := zero_lt_one.trans_le h.ge

theorem readX ⦃j y : K⦄ ⦃i z : Hy ℝ⦄ (a : Reads j i) (b : Reads y z) :
    Reads (g.X j y) (r.X i z) := by
  unfold Rotor.X Tape.X
  zread [a,b,h.center,h.density,@read_unit]

theorem liftsX : Lifts (Function.uncurry g.X) := by
  unfold Function.uncurry
  zread [h.readX]

theorem holX (p) : Hol (Function.uncurry g.X) (disc w p) := by
  unfold Function.uncurry Rotor.X
  apply Hol.add
  · exact (h.ok.center.hol _ trivial).comp Hol.id.fst
      (fun _ m => mem_disc.mpr (mem_disc.mp m).fst)
  apply Hol.id.snd.mul
  refine hol_integralZ (fun a ha =>
    (h.ok.density.hol (p.1,p.2*a) trivial).comp
      (Hol.id.fst.pair (Hol.id.snd.mul (.const a))) ?_) ?_
  · intro z hz
    apply mem_disc.mpr
    refine (mem_disc.mp hz).fst.pair ?_
    rw [← sub_mul]
    exact ((mem_disc.mp hz).snd.mul_price (price_unit ha)).mono (by rarith)
  · intro z _
    apply LiftsOn.integrableZ
    zread [h.density]

theorem readXj ⦃j y : K⦄ ⦃i z : Hy ℝ⦄ (a : Reads j i) (b : Reads y z) :
    Reads (g.Xj j y) (r.Xj i z) := by
  obtain ⟨_, _, hs, ex, p, l⟩ := h.read_scale
  unfold Tape.Xj Rotor.Xj
  have m : ModelsOn (fun i => g.X i y) (fun u => r.X u z) (disc w j) := by
    zread [h.readX,b]
  exact m.render_difZ ((h.holX (j,y)).comp (Hol.id.pair (.const y))
    (fun _ hm => mem_disc.mpr <| (mem_disc.mp hm).pair
      (show High w (y - y) by rw [sub_self]; exact .zero))) hs ex p l a .one

theorem X_y (j y) : HasDifZ (g.X j) y 1 (g.density (j,y)) := by
  let f x := g.density (j,x)
  have l : Lifts f := by unfold f; zread [h.density]
  have form : g.X j = fun y => g.center j + ∫ᶻ x in 0..y, f x := by
    funext y
    have eq := boxZ_scale (c := y) (a := (0 : K)) (b := 1) (l.mono (subset_univ _))
    have card : Nat.card (Cart.Index K) = 1 := by
      change Nat.card Unit = 1
      simp
    rw [card, pow_one, smul_zero, smul_eq_mul y 1, mul_one] at eq
    rw [← eq]; rfl
  rw [form]
  simpa only [zero_add] using (HasDifZ.const (g.center j)).add
    (hasDifZ_primitive (a := 0) (b := y) l (subset_univ _) ⟨0,subset_univ _⟩)

theorem X_le (j y) : |g.X j y| ≤ e + e * |y| := by
  unfold Rotor.X
  apply (abs_add_le ..).trans
  refine add_le_add (h.ok.center_le _) ?_
  rw [abs_mul, mul_comm e]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have l : Lifts (fun a => g.density (j,y*a)) := by zread [h.density]
  obtain ⟨p,m⟩ := unit_bounds l (fun _ => h.ok.density_le _)
  rwa [abs_of_pos ((inv_pos.mpr h.pos).trans_le p)]

theorem stairX (j x) : Stair e (fun y => g.X j y - x) := by
  refine ⟨h.pos, by zread [h.readX], fun y =>
    ⟨_, (h.ok.density_le (j,y)).1, (h.ok.density_le _).2, ?_⟩⟩
  simpa only [sub_zero] using (h.X_y j y).sub (.const x)

theorem XY (j x) : g.X j (g.Y j x) = x := by
  obtain ⟨z,r⟩ := (h.stairX j x).root
  exact Classical.epsilon_spec (p := fun y => g.X j y = x) ⟨z,sub_eq_zero.mp r⟩

theorem YX (j y) : g.Y j (g.X j y) = y :=
  (h.stairX j 0).inj (congrArg (· - 0) (h.XY ..))

theorem readY ⦃j x : K⦄ ⦃i z : Hy ℝ⦄ (a : Reads j i) (b : Reads x z) :
    Reads (g.Y j x) (r.Y i z) :=
  (h.stairX j x).reads_seek (sub_eq_zero.mpr (h.XY ..)) h.read_e
    (F := fun y => r.X i y - z) (by zread [h.readX,a,b])

theorem XPrice {y : K} (j : K) {p} (hp : 0 ≤ p) (hy : Price (-p) y) :
    Price (-(w+p)) (g.X j y) :=
  .of_abs_le ((h.paid.mono (by rarith [hp])).add
    ((h.paid.mul hy.abs).mono (by rarith)))
    ((h.X_le j y).trans (le_abs_self _))

theorem XFair {p} {z : K × K} (hp : 0 ≤ p) (hz : Price (-p) z) :
    FairZ (w+p) z (Function.uncurry g.X) :=
  ⟨add_nonneg h.w0 hp, (h.holX z).mono (disc_anti (by rarith [hp])),
    fun _ m => h.XPrice _ hp (((FairZ.id hp hz).bound _
      (disc_anti (by rarith [h.w0]) m)).snd)⟩

theorem XjFair {p} {z : K × K} (hp : 0 ≤ p) (hz : Price (-p) z) :
    FairZ (2*(w+p)) z (Function.uncurry g.Xj) :=
  ((h.XFair hp hz).dif (v := (1,0)) (.pair .one .zero)).congr (by
    intro ⟨j,y⟩ _
    change difZ (Function.uncurry g.X) (j,y) (1,0) = difZ (fun i => g.X i y) j 1
    rw [← difZ_line, ← difZ_line (f := fun i => g.X i y)]
    simp [Function.uncurry])

theorem YFair {p} {z : K × K} (hp : 0 ≤ p) (hz : Price (-p) z) :
    FairZ (100*(w+p)) z (Function.uncurry g.Y) := by
  have w0 := h.w0
  let y := g.Y z.1 z.2
  have r (a : K × K) : g.X a.1 (Function.uncurry g.Y a) - a.2 = 0 :=
    sub_eq_zero.mpr (h.XY ..)
  have py : Price (-(2*w+p)) y := by
    have a := h.XPrice z.1 hp (Price.zero (A := K))
    have b := ((h.stairX ..).bound (r z)).trans (le_abs_self _)
    exact .of_abs_le ((h.paid.mul (a.sub (hz.snd.mono (by rarith [w0]))).abs).mono (by rarith)) b
  have s := FairZ.id (by rarith [w0,hp]) ((hz.mono (by rarith [w0])).pair py)
  have sx := s.fst.fst.pair s.snd
  have sf := (sx.thenZ (h.XFair sx.nonneg sx.price)).minus s.fst.snd
  exact (stairFair (fun _ => h.stairX ..) r
    (h.paid.mono (by rarith [w0,hp])) (py.mono (by rarith [w0,hp])) sf).mono (by rarith [w0,hp])

end Machine
end

/-! ## Circle calculations -/

theorem circle_ne : circle ≠ 0 := mul_ne_zero two_ne_zero K.pi_ne_zero

theorem circle_price : Price 0 circle := ((Price.ofNat 2).mul .pi_const).mono (by rarith)

theorem circle_reads : Reads circle (2*Real.pi) := (Reads.ofNat 2).mul .pi_const

theorem spin_zero (v : D) : spin 0 v = v := by simp [spin]

theorem spin_add (a b : K) (v : D) : spin (a+b) v = spin a (spin b v) := by
  simp only [spin, K.cos_add, K.sin_add, Prod.mk.injEq]
  constructor <;> ring

theorem spin_circle {a : K} (h : IntK a) (v : D) : spin (circle*a) v = v := by
  have e : KC.phase (circle*a) = 1 := h.wave_eq_one
  have c : (circle*a).cos = 1 := by simpa using congrArg KC.re e
  have s : (circle*a).sin = 0 := by simpa using congrArg KC.im e
  simp [spin,c,s]

theorem spin_lifts : Lifts (Function.uncurry spin) := by
  unfold spin Function.uncurry
  zread []

variable [IntegrationTheory]

private theorem saw {f : K → K} (p : PeriodicZ f) (l : Lifts f) (a : K) :
    (∫ᶻ t, t * f (t+a) ∂unitZ) =
      (∫ᶻ t, t * f t ∂unitZ) + (∫ᶻ t in 0..a, f t) - a * integralZ unitZ f := by
  have g : Lifts (fun t => t * f t) := by zread [l]
  have H := boxZ_add_k (a := 0) (b := a) (c := 1+a) (g.mono (subset_univ _))
  have J := boxZ_add_k (a := 0) (b := 1) (c := 1+a) (g.mono (subset_univ _))
  have T := boxZ_translate (a := 0) (b := 1) (t := a) (g.mono (subset_univ _))
  have U := boxZ_translate (a := 0) (b := a) (t := 1) (g.mono (subset_univ _))
  have V := unitZ_translate a p l
  have pf x : f (x+1) = f x := p x 1 (cartInt_k.mpr IntK.one)
  rw [zero_add] at T U
  rw [add_comm a] at U
  have e : (unitZ : MeasureZ K) = boxZ 0 1 := rfl
  rw [e] at V ⊢
  simp only [pf, add_mul, one_mul, integralZ_add] at U
  simp only [add_mul, integralZ_add] at T
  rw [integralZ_const_mul, V] at T
  rw [← T, ← J, ← U] at H
  linear_combination H

omit [IntegrationTheory] in
theorem spin_periodic {A : Type} (v : D) (f : D → A) :
    PeriodicZ (fun a => f (spin (circle*a) v)) := by
  intro a b p
  dsimp only
  rw [mul_add,spin_add,spin_circle (cartInt_k.mp p)]

omit [IntegrationTheory] in
theorem spin_sum (a t : K) (v : D) : spin (circle*t) (spin a v) =
    spin (circle*(t+a/circle)) v := by
  rw [← spin_add, mul_add, mul_div_cancel₀ _ circle_ne]

theorem mean_spin {f : D → K} (l : Lifts f) (a : K) (v : D) :
    mean (spin a v) f = mean v f := by
  unfold mean
  simp only [spin_sum a _ v]
  exact unitZ_translate (a/circle) (spin_periodic v f) (by
    unfold spin
    zread [l])

theorem primitive_spin {f : D → K} (l : Lifts f) (a : K) (v : D) :
    HasDifZ (fun t => primitive (spin t v) f) a 1 (f (spin a v) - mean v f) := by
  let g t := f (spin (circle*t) v)
  have L : Lifts g := by unfold g spin; zread [l]
  have eq (t : K) : primitive (spin t v) f =
      circle * ((∫ᶻ u, u * g u ∂unitZ) +
      (∫ᶻ u in 0..t/circle, g u) - (t/circle)*mean v f) := by
    unfold primitive
    simp only [spin_sum t _ v]
    exact congrArg _ (saw (spin_periodic v f) L (t/circle))
  have di := hasDifZ_primitive (a := 0) (b := a/circle) L (subset_univ _) ⟨0,subset_univ _⟩
  have d := (((HasDifZ.const (∫ᶻ u, u * g u ∂unitZ)).add di).sub
    (HasDifZ.id.mul (.const (mean v f)))).const_smul circle
  have h := d.dir_smul circle⁻¹
  simp only [zero_add, mul_zero, add_zero, one_mul, smul_eq_mul,
    inv_mul_cancel_left₀ circle_ne] at h
  have gg : g (a/circle) = f (spin a v) := by unfold g; rw [mul_div_cancel₀ _ circle_ne]
  rw [gg] at h
  apply h.congr_line
  exact Filter.Eventually.of_forall (fun t => by simp [eq, smul_eq_mul, add_mul, div_eq_mul_inv])

section
variable [GenericTheory] [ArcTheory] [ElemTheory]

omit [IntegrationTheory] [GenericTheory] in
theorem spinFair {p} {z : K × D} (hp : 0 ≤ p) (hz : Price (-p) z) :
    FairZ (6*p) z (Function.uncurry spin) := by
  have x := FairZ.id hp hz
  have c := x.fst.cos
  have s := x.fst.sin
  exact (((c.mul x.snd.fst).plus (s.mul x.snd.snd)).pair
    (((s.mul x.snd.fst).neg).plus (c.mul x.snd.snd))).mono (by rarith)

omit [IntegrationTheory] [GenericTheory] in
theorem orbitFair {p} {z : K × D} (hp : 0 ≤ p) (hz : Price (-p) z)
    {a : K} (ha : a ∈ unitZ.set) :
    FairZ (8*p) z (fun z => (z.1,spin (circle*a) z.2)) := by
  have u : Price (-p) (circle*a) := (circle_price.mul (price_unit ha)).mono (by rarith [hp])
  have x := FairZ.id hp hz
  have s := ((FairZ.const hp u).pair x.snd).postZ spinFair
  exact (x.fst.mono (by rarith [hp])).pair (s.mono (by rarith))

end

/-! ## The delay and the angle -/

namespace Tape

def rot (t : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos t*v.1 + Real.sin t*v.2, -(Real.sin t*v.1) + Real.cos t*v.2)

def avg (v : ℝ × ℝ) (f : ℝ × ℝ → ℝ) : ℝ :=
  Render.intervalIntegral 0 1 (fun a => f (rot (2*Real.pi*a) v))

def prim (v : ℝ × ℝ) (f : ℝ × ℝ → ℝ) : ℝ :=
  2*Real.pi * Render.intervalIntegral 0 1 (fun a => a * f (rot (2*Real.pi*a) v))

variable (r : Tape)

def densityMean (j : ℝ) (v) := avg v (fun u => r.density (j,u.1))
def lag (j : ℝ) (v) := r.density (j,v.1) / r.densityMean j v
def delay (j : ℝ) (v) := prim v (r.lag j)
def angle (j : ℝ) (v) (t : ℝ) :=
  Stair.seek (r.e^2) (fun a => a + r.delay j (rot a v) - (t+r.delay j v))

end Tape

omit [IntegrationTheory] in
theorem spinRead {a : K} {v : D} {t : Hy ℝ} {z : Hy (ℝ × ℝ)} (ha : Reads a t)
    (hv : Reads v z) : Reads (spin a v) (Tape.rot t z) := by
  unfold spin Tape.rot
  zread [ha,hv]

omit [IntegrationTheory] in
theorem meanRead [RenderIntegrationTheory]
    {v : D} {z : Hy (ℝ × ℝ)} (hv : Reads v z)
    {f : D → K} {F : Hy (ℝ × ℝ → ℝ)} (hf : Models f F) :
    Reads (mean v f) (Tape.avg z F) := by
  unfold mean Tape.avg
  zread [hv,hf,@read_unit,@spinRead,circle_reads]

omit [IntegrationTheory] in
theorem primRead [RenderIntegrationTheory]
    {v : D} {z : Hy (ℝ × ℝ)} (hv : Reads v z)
    {f : D → K} {F : Hy (ℝ × ℝ → ℝ)} (hf : Models f F) :
    Reads (primitive v f) (Tape.prim z F) := by
  unfold primitive Tape.prim
  zread [hv,hf,@read_unit,@spinRead,circle_reads]

set_option linter.unusedSectionVars false
variable [GenericTheory] [ArcTheory] [ElemTheory]
variable [RenderIntegrationTheory] [TransferTheory] [FilterTheory]

namespace Machine

variable {g : Rotor} {e : K} {w : ℝ} {r : Hy Tape}
variable (h : Machine g e w r)
include h

theorem denFair {p} {z} (_ : 0 ≤ p) (_ : Price (-p) z) : FairZ w z g.density :=
  ⟨h.w0,h.ok.density.hol _ trivial,fun y _ => h.ok.density.paid y trivial⟩

theorem denAvgRead ⦃j : K⦄ ⦃v : D⦄ ⦃i : Hy ℝ⦄ ⦃z : Hy (ℝ × ℝ)⦄
    (a : Reads j i) (b : Reads v z) :
    Reads (g.densityMean j v) (r.densityMean i z) :=
  meanRead b (by zread [a,h.density])

theorem denAvgSpin (j t v) :
    g.densityMean j (spin t v) = g.densityMean j v := by
  unfold Rotor.densityMean
  exact mean_spin (by zread [h.density]) t v

theorem denAvgLim (j v) : e⁻¹ ≤ g.densityMean j v ∧ g.densityMean j v ≤ e :=
  unit_bounds (by zread [h.density,@spinRead]) (fun _ => h.ok.density_le _)

theorem denAvgPos (j v) : 0 < g.densityMean j v :=
  (inv_pos.mpr h.pos).trans_le (h.denAvgLim j v).1

theorem denAvgLow (j v) : Low w (g.densityMean j v) := by
  have s := one_div_le_one_div_of_le (inv_pos.mpr h.pos) (h.denAvgLim j v).1
  rw [one_div,one_div,inv_inv] at s
  have p := inv_pos.mpr (h.denAvgPos j v)
  have l := (h.paid.of_le p.le s).inv p.ne'
  rwa [inv_inv,neg_neg] at l

theorem denAvgFair {p} {z} (hp : 0 ≤ p) (hz : Price (-p) z) :
    FairZ (16*p+w) z (Function.uncurry g.densityMean) := by
  unfold Function.uncurry Rotor.densityMean mean
  apply unit_fair (fun _ => by zread [h.density,@spinRead])
  intro a ha
  have x := orbitFair hp hz ha
  exact ((x.fst.pair x.snd.fst).postZ h.denFair).mono (by rarith)

theorem lagRead ⦃j : K⦄ ⦃v : D⦄ ⦃i : Hy ℝ⦄ ⦃z : Hy (ℝ × ℝ)⦄
    (a : Reads j i) (b : Reads v z) :
    Reads (g.lag j v) (r.lag i z) := by
  unfold Rotor.lag Tape.lag
  zread [a,b,h.density,h.denAvgRead]
  exact (h.denAvgPos ..).ne'

theorem lagFair {p} {z} (hp : 0 ≤ p) (hz : Price (-p) z) :
    FairZ (40*(p+w)) z (Function.uncurry g.lag) := by
  have x := FairZ.id hp hz
  exact (((x.fst.pair x.snd.fst).postZ h.denFair).div
    (h.denAvgFair hp hz) (h.denAvgLow z.1 z.2)).mono (by rarith [hp,h.w0])

theorem delayRead ⦃j : K⦄ ⦃v : D⦄ ⦃i : Hy ℝ⦄ ⦃z : Hy (ℝ × ℝ)⦄
    (a : Reads j i) (b : Reads v z) :
    Reads (g.delay j v) (r.delay i z) :=
  primRead b (by zread [a,h.lagRead])

theorem delayFair {p} {z} (hp : 0 ≤ p) (hz : Price (-p) z) :
    FairZ (400*(p+w)) z (Function.uncurry g.delay) := by
  unfold Function.uncurry Rotor.delay primitive
  rw [← zero_add (400*_)]
  apply (FairZ.const₀ circle_price).mul
  apply unit_fair (fun _ => by zread [h.lagRead,@spinRead])
  intro a ha
  exact ((FairZ.const₀ (price_unit ha)).mul ((orbitFair hp hz ha).postZ h.lagFair)).mono
    (by rarith [hp,h.w0])

theorem mean_lag (j v) : mean v (g.lag j) = 1 := by
  unfold mean Rotor.lag
  simp only [h.denAvgSpin, div_eq_mul_inv]
  rw [integralZ_mul_const]
  exact mul_inv_cancel₀ (h.denAvgPos j v).ne'

theorem delay_spin (j a v) :
    HasDifZ (fun t => g.delay j (spin t v)) a 1 (g.lag j (spin a v)-1) := by
  have eq := primitive_spin (f := g.lag j) (by zread [h.lagRead]) a v
  rw [h.mean_lag] at eq
  exact eq

theorem lag_lim (j v) :
    (e^2)⁻¹ ≤ g.lag j v ∧ g.lag j v ≤ e^2 := by
  obtain ⟨a,b⟩ := h.denAvgLim j v
  obtain ⟨c,d⟩ := h.ok.density_le (j,v.1)
  have p := inv_pos.mpr h.pos
  constructor
  · calc
      _ = e⁻¹ / e := by rw [div_eq_mul_inv, pow_two, mul_inv]
      _ ≤ _ := div_le_div₀ (p.le.trans c) c (h.denAvgPos j v) b
  · calc
      _ ≤ e / e⁻¹ := div_le_div₀ h.pos.le d p a
      _ = e^2 := by rw [div_inv_eq_mul, pow_two]

theorem lag_pos (j v) : 0 < g.lag j v :=
  (inv_pos.mpr (pow_pos h.pos _)).trans_le (h.lag_lim j v).1

theorem lagLow (j v) : Low (w+w) (g.lag j v) := by
  have m := one_div_le_one_div_of_le (inv_pos.mpr (pow_pos h.pos _)) (h.lag_lim j v).1
  rw [one_div,one_div,inv_inv,pow_two] at m
  have p := inv_pos.mpr (h.lag_pos j v)
  have l := ((h.paid.mul h.paid).of_le p.le m).inv p.ne'
  rwa [inv_inv, ← neg_add, neg_neg] at l

theorem stairAngle (j v t) :
    Stair (e^2) (fun a => a + g.delay j (spin a v) - (t + g.delay j v)) := by
  refine ⟨pow_pos h.pos _, by zread [h.delayRead,@spinRead], fun a =>
    ⟨_, (h.lag_lim j (spin a v)).1,(h.lag_lim ..).2,?_⟩⟩
  simpa using (HasDifZ.id.add (h.delay_spin j a v)).sub (.const (t+g.delay j v))

theorem angle_prop (j v t) :
    g.angle j v t + g.delay j (spin (g.angle j v t) v) = t + g.delay j v := by
  obtain ⟨a,r⟩ := (h.stairAngle j v t).root
  exact Classical.epsilon_spec
    (p := fun a => a + g.delay j (spin a v) = t + g.delay j v) ⟨a, sub_eq_zero.mp r⟩

theorem angle_unique (j v t a)
    (e : a + g.delay j (spin a v) = t + g.delay j v) : g.angle j v t = a :=
  (h.stairAngle j v t).inj (by rw [h.angle_prop,e])

theorem angleRead ⦃j t : K⦄ ⦃v : D⦄ ⦃i u : Hy ℝ⦄ ⦃z : Hy (ℝ × ℝ)⦄
    (a : Reads j i) (b : Reads v z) (c : Reads t u) :
    Reads (g.angle j v t) (r.angle i z u) := by
  unfold Tape.angle
  exact (h.stairAngle j v t).reads_seek (sub_eq_zero.mpr (h.angle_prop ..)) (h.read_e.pow 2)
    (F := fun s => s + r.delay i (Tape.rot s z) - (u + r.delay i z))
    (by zread [a,b,c,h.delayRead,@spinRead])

theorem angleFair {p} {z : (K × D) × K} (hp : 0 ≤ p) (hz : Price (-p) z) :
    FairZ (100000*(p+w)) z (fun z => g.angle z.1.1 z.1.2 z.2) := by
  let x (z : (K × D) × K) := g.angle z.1.1 z.1.2 z.2
  have pw := h.w0
  have ps : Price (-(w+w)) (e^2) := by
    rw [pow_two,neg_add]; exact h.paid.mul h.paid
  have root (y : (K × D) × K) :
      x y + g.delay y.1.1 (spin (x y) y.1.2) - (y.2 + g.delay y.1.1 y.1.2) = 0 :=
    sub_eq_zero.mpr (h.angle_prop ..)
  have px : Price (-(2*w+p)) (x z) := by
    have b := (h.stairAngle ..).bound (root z)
    rw [spin_zero,zero_add,show g.delay z.1.1 z.1.2 - (z.2 + _) = -z.2 by ring, abs_neg] at b
    exact .of_abs_le ((ps.mul hz.snd.abs).mono (by rarith)) (b.trans (le_abs_self _))
  have a := FairZ.id (by rarith [hp,pw]) ((hz.mono (by rarith [pw])).pair px)
  have s := (a.snd.pair a.fst.fst.snd).postZ spinFair
  have left := a.snd.plus ((a.fst.fst.fst.zipZ s).postZ h.delayFair)
  have right := a.fst.snd.plus (a.fst.fst.postZ h.delayFair)
  exact (stairFair (fun _ => h.stairAngle ..) root
    (ps.mono (by rarith [hp,pw])) (px.mono (by rarith [hp,pw]))
    (left.minus right)).mono (by rarith [hp,pw])

theorem angle_circle (j v) {a} (p : IntK a) :
    g.angle j v (circle*a) = circle*a :=
  h.angle_unique _ _ _ _ (by rw [spin_circle p])

theorem angle_zero (j v) : g.angle j v 0 = 0 :=
  h.angle_unique _ _ _ _ (by rw [spin_zero])

theorem angle_add (j v a b) : g.angle j v (a+b) =
    g.angle j (spin (g.angle j v b) v) a + g.angle j v b := by
  apply h.angle_unique
  rw [spin_add]
  linear_combination h.angle_prop j (spin (g.angle j v b) v) a + h.angle_prop j v b

end Machine
end Ext.T.Ray

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
