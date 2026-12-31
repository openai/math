module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Duhamel.Chart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Bow.Pilot
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Continuing the eikonal corrector

We adapt the exact optical correction from the core of a disk
(`Duhamel`) to a globally defined correction for an inner-pen corridor.
A simple saturation of both meridian coordinates, not a switch.
We remain exact through a central rectangle containing the portion
of ring material needed for this gauge. Wherever we do start
contorting the coordinates (in this corridor), we evaluate the
correction strictly off-ring; hence in this region it comes with
a much stronger holomorphy certificate.

The arguments of the correction here have fixed viewer phase.
We use the fixed-frame time and azimuth, so that the *state*
also sees the very fast two-component fiber phase.
The second half gives our criterion with input a sharply
stratified sheet in ring coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Optics

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped KArith

section
open Ultra ZoomCalc

open scoped Matrix

variable [Request] [Design] [Block]

open Duhamel Luma Set
open Bow (Stable lifts_vec)
open Bow.Satin

/-- Soft cost proxy. -/
abbrev slow := 0.01 * hVal

lemma cheap : εVal ≤ slow := by zprice []
lemma fee : slow ≤ Freq := by zprice []

/-- We'll need a chart with positive ring scale. -/
structure Warmth (c : Chart) : Prop where
  pos : 0 < c.ℓ

def pad (c : Chart) := c.ℓ / 200

def bar (c : Chart) (b : K) := cap (pad c) (-b) b

def prism (c : Chart) (U : KV 4) : KV 4 :=
  ![U 0, U 1, bar c (1.16 * c.ℓ) (U 2), bar c (0.62 * c.ℓ) (U 3)]

def eye (v : KV 2) (U : KV 4) : Point := (v,U,0)

variable {c : Chart} {U : KV 4} {b x t : K} {p : ℝ}

/-- Our correcting function. -/
def gauge (c : Chart) (R : Point → K) (v : KV 2) (U : KV 4) : K :=
  R (eye v (prism c U))

namespace Warmth
variable (h : Warmth c)
include h

lemma margin : Margin εVal (pad c) :=
  ⟨div_pos h.pos (by norm_num), by unfold pad; zprice [c.ringSize]⟩

lemma pass (hx : |x| ≤ b) : bar c b x = x :=
  h.margin.pass (abs_le.mp hx).1 (abs_le.mp hx).2

lemma far (hb : t ≤ b) (ht : 0 ≤ t) (hx : t ≤ |x|) : t ≤ |bar c b x| := by
  have g : Monotone (bar c b) := fun _ _ f =>
    neg_le_neg (h.margin.brim_mono _ (neg_le_neg (h.margin.brim_mono _ f)))
  rcases le_abs.mp hx with u | u
  · exact (h.pass ((abs_of_nonneg ht).trans_le hb)).symm.trans_le ((g u).trans (le_abs_self _))
  · apply le_trans _ (neg_le_abs _)
    suffices bar c b x ≤ -t by karith [this]
    exact (g (show x ≤ -t by karith [u])).trans_eq
      (h.pass (by rw [abs_neg, abs_of_nonneg ht]; exact hb))

lemma bound (hb : 0 ≤ b) (x) : |bar c b x| ≤ b + c.ℓ / 200 :=
  have g := h.margin.range (neg_le_self hb) x
  abs_le.mpr ⟨(show -(b + c.ℓ / 200) = -b-pad c by unfold pad; karith).trans_le g.1, g.2⟩

lemma stable_bar [ArcTheory] [ElemTheory] (b x) : Stable εVal x (bar c b) :=
  h.margin.stable ..

lemma lift_bar (b) (i : Fin 4) : Lifts (fun U : KV 4 => bar c b (U i)) :=
  ⟨fun x => rawCap (rep (pad c)) (rep (-b)) (rep b) (x i),
   fun _ _ _ hx => h.margin.reads (.rep _) (.rep _) (.rep _) (hx.apply i)⟩

lemma lift_prism : Lifts (prism c) :=
  lifts_vec (LiftsOn.id.apply 0) (LiftsOn.id.apply 1) (h.lift_bar _ _) (h.lift_bar _ _)

lemma stable_prism [ArcTheory] [ElemTheory] (U) : Stable εVal U (prism c) :=
  .vec (Stable.id.apply 0) (Stable.id.apply 1)
    ((h.stable_bar ..).comp (Stable.id.apply 2))
    ((h.stable_bar ..).comp (Stable.id.apply 3))

lemma through (x : |U 2| ≤ 1.16 * c.ℓ) (y : |U 3| ≤ 0.62 * c.ℓ) :
    prism c U = U := by
  rw [prism, h.pass x, h.pass y]
  funext i
  fin_cases i <;> rfl

lemma x_guard (hx : 1.10 * c.ℓ ≤ |U 2|) :
    1.10 * c.ℓ ≤ |prism c U 2| :=
  h.far (by karith [h.pos]) (by karith [h.pos]) hx

lemma x_bound (U) : |c.x (prism c U)| ≤ 1.17 := by
  rw [Chart.x, abs_div, abs_of_pos h.pos, div_le_iff₀ h.pos]
  exact (h.bound (by karith [h.pos]) _).trans (by karith [h.pos])

lemma y_bound (U) : |c.y (prism c U)| ≤ 0.625 := by
  rw [Chart.y, abs_div, abs_of_pos h.pos, div_le_iff₀ h.pos]
  exact (h.bound (by karith [h.pos]) _).trans (by karith [h.pos])

end Warmth

lemma mer_sq (c : Chart) (U) :
    c.mer U ⬝ᵥ c.mer U = (c.x U)^2 + (c.y U)^2 := by
  nth_rw 1 [Chart.mer]
  rw [add_dotProduct, smul_dotProduct, smul_dotProduct, c.a_mer, c.b_mer]
  simp only [sq, smul_eq_mul]

lemma sq_small {x b : K} (h : |x| ≤ b) : x^2 ≤ b^2 :=
  (sq_abs x).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) h 2)

lemma strip_mem (x : |c.x U| ≤ 1.17) (y : |c.y U| ≤ 0.625) :
    c.mer U ∈ c.Strip := by
  constructor
  · unfold Core
    rw [mer_sq]
    have e : (c.x U)^2 + (c.y U)^2 ≤ 9 / 5 := by karith [sq_small x, sq_small y]
    have n : Shadows (9/5:K) (9/5) := by
      simpa [map_ofNat] using Shadows.real (9/5)
    obtain ⟨r,g⟩ := n.limited.of_le (add_nonneg (sq_nonneg _) (sq_nonneg _)) e
    exact ⟨r,g,(g.le n e).trans_lt (by karith)⟩
  · rw [c.b_mer]
    have n : Shadows (5/8:K) (5/8) := by
      simpa [map_ofNat] using Shadows.real (5/8)
    obtain ⟨r,g⟩ := Limited.of_bound (y.trans (show _ ≤ K.real 1 by rw [map_one]; karith))
    exact ⟨r,g,(g.abs.le n (y.trans (by karith))).trans_lt (by karith)⟩

namespace Warmth
variable (h : Warmth c)
include h

lemma mem (v U) : eye v (prism c U) ∈ c.D false :=
  c.D_free.mpr (strip_mem (h.x_bound _) (h.y_bound _))

lemma inner (v) (x : |U 2| ≤ 1.16 * c.ℓ) (y : |U 3| ≤ 0.62 * c.ℓ) :
    eye v U ∈ c.D false := h.through x y ▸ h.mem _ _

lemma off (d : 1.04 * c.ℓ ≤ Bow.mer U) : ¬ Ring (c.mer U) := by
  have f : 1.04 ≤ Bow.mer U / c.ℓ := (le_div_iff₀ h.pos).mpr d
  have e : 0.01 ≤ gap (c.mer U) := by
    rw [gap, mer_sq, Chart.x, Chart.y, div_pow, div_pow, ← add_div, ← Bow.mer_sq, ← div_pow]
    karith [pow_le_pow_left₀ (by karith) f 2]
  intro g
  exact (not_lt_of_ge (e.trans (le_abs_self _))) <|
    (g.gap_high.abs_lt (show Low 0 (0.01:K) by zprice [])).trans_eq
      (abs_of_pos (by karith))

lemma tiny (d : High εVal x) : |x| ≤ 0.001 * c.ℓ :=
  (d.abs_lt (show Low εVal (0.001 * c.ℓ) by zprice [c.ringSize])).le.trans_eq
    (abs_of_pos (by karith [h.pos]))

lemma near {U' : KV 4} (d : High εVal (U-U')) (i) :
    |U i| ≤ |U' i| + 0.001 * c.ℓ := by
  rw [← sub_add_cancel (U i) (U' i), add_comm |U' i|]
  exact (abs_add_le ..).trans (add_le_add (h.tiny (d.apply i)) le_rfl)

lemma mer_near {U' : KV 4} (d : High εVal (U-U')) :
    Bow.mer U ≤ Bow.mer U' + 0.01 * c.ℓ := by
  rw [← add_sub_cancel U' U]
  exact (Bow.mer_add ..).trans <| add_le_add le_rfl <|
    Bow.mer_le (h.tiny (d.apply 2)) (h.tiny (d.apply 3))
      (by karith [h.pos,sq_nonneg c.ℓ]) (by karith [h.pos,sq_nonneg c.ℓ])

lemma off_near {U' : KV 4} (e : 1.05 * c.ℓ ≤ Bow.mer U)
    (d : High εVal (U'-U)) : ¬ Ring (c.mer U') :=
  h.off (by karith [e,h.mer_near d.sub_symm])

end Warmth

lemma hol_soft [FourierTheory] [ArcTheory] [ElemTheory]
    (h : Warmth c) {R} (g : c.Rich false p R) {t}
    (m : t ∈ c.D false) (d : 1.05 * c.ℓ ≤ Bow.mer t.2.1) :
    Hol R (disc slow t) := by
  intro u a b
  have H := (g.good (Chart.straight _)).onDisc ((c.state_D ..).mpr m)
  have z := ((c.state_arc a).fst.pair (.const (c.state t).2))
  refine (H z ?_).congr ?_
  · intro s hs
    rw [mem_disc, Prod.sub_def, sub_self]
    change High _ ((c.state (u s) - c.state t).1, (0 : KV 2))
    rw [← c.state_sub]
    obtain ⟨q,hq,f⟩ := b hs
    exact ((c.state_base f).high (by zprice [hq])).pair .zero
  · intro s hs
    have f := (b hs).mono cheap
    have n := c.D_disc m f
    have e := g.soft _ ((c.state_region ..).mpr n) (h.off_near d f.snd.fst)
    exact (e _).trans (((g.still _ n).trans (e _)).symm)

namespace Warmth
variable (h : Warmth c) {R : Point → K}
include h

lemma lift_gauge (g : c.Rich false p R) (v) : Lifts (gauge c R v) :=
  g.lift.comp (f := fun U => eye v (prism c U))
    (.pair (.const _) (h.lift_prism.pair (.const _))) (fun _ _ => h.mem _ _)

lemma price_gauge (g : c.Rich false p R) (v U) : Price p (gauge c R v U) :=
  g.price _ (h.mem v U)

variable [FourierTheory] [ArcTheory] [ElemTheory]

omit [FourierTheory] in
lemma stable_in (v U) : Stable εVal U (fun W => eye v (prism c W)) :=
  .pair (.const _) ((h.stable_prism U).pair (.const _))

lemma hol_gauge (g : c.Rich false p R) (v U) : Hol (gauge c R v) (disc Freq U) :=
  have a := (h.stable_in v U).mono (cheap.trans fee)
  (g.onDisc (h.mem _ _)).comp a.hol a.maps

lemma hol_gauge_far (g : c.Rich false p R) (v) (hx : 1.10 * c.ℓ ≤ |U 2|) :
    Hol (gauge c R v) (disc slow U) :=
  have a := (h.stable_in v U).mono cheap
  have d : _ ≤ Bow.mer (prism c U) := (h.x_guard hx).trans (Bow.mer_box le_rfl).1
  (hol_soft h g (h.mem v U)
    ((show _ ≤ 1.10 * c.ℓ by karith [h.pos]).trans d)).comp a.hol a.maps

end Warmth

lemma pd_congr {A : Type} [AddCommGroup A] [SMul K A] [Prices A] [PriceGroup A]
    {f g : KV 4 → A} (e : EqOn f g (disc p U)) (i) :
    EqOn (Bow.pd i f) (Bow.pd i g) (disc p U) :=
  fun _ hw => Bow.pd_congr (by rw [← disc_eq hw]; exact disc_mem_nhdsZ _) e _

def part (i) (R : Point → K) (t) := Chart.grad R t i

lemma pd_eye (v) {f : KV 4 → K} {R : Point → K}
    (e : EqOn f (fun W => R (eye v W)) (disc p U)) (i) :
    EqOn (Bow.pd i f) (fun W => part i R (eye v W)) (disc p U) := by
  refine (pd_congr e i).trans ?_
  intro W _
  change Bow.pd i _ W = Chart.grad R _ i
  apply difZ_congr_line
  exact .of_forall fun t => by simp [eye, Chart.part]

/-- Central rectangle of exact eikonal, with a margin. -/
structure Lit (c : Chart) (U : KV 4) : Prop where
  x : |U 2| ≤ 1.10 * c.ℓ
  y : |U 3| ≤ 0.61 * c.ℓ

namespace Warmth
variable (h : Warmth c) (a : Lit c U)
include h a

lemma lit_prism : EqOn (prism c) id (disc εVal U) :=
  fun _ d => h.through (by karith [a.x,h.near d 2,h.pos])
    (by karith [a.y,h.near d 3,h.pos])

lemma lit_in (v) {W} (d : W ∈ disc εVal U) : eye v W ∈ c.D false := by
  have g := h.mem v W
  rw [h.lit_prism a d] at g
  exact g

lemma lit_eval (R v) :
    EqOn (gauge c R v) (fun W => R (eye v W)) (disc εVal U) :=
  fun _ d => congrArg (fun w => R (eye v w)) (h.lit_prism a d)

lemma lit_grad (R v) {W} (d : W ∈ disc εVal U) :
    Bow.grad (gauge c R v) W = Chart.grad R (eye v W) :=
  funext fun i => pd_eye v (h.lit_eval a R v) i d

variable {G R} (g : c.Optic G R)
include g

lemma lit_first (v i) : Price (0.7*hVal) (Bow.pd i (gauge c R v) U) := by
  have d : U ∈ disc εVal U := by simp
  rw [pd_eye v (h.lit_eval a R v) i d]
  exact (g.first i).price _ (h.lit_in a _ d)

lemma lit_second (v i j) : Price (0.7*hVal) (Bow.pd j (Bow.pd i (gauge c R v)) U) := by
  have d : U ∈ disc εVal U := by simp
  rw [pd_eye v (pd_eye v (h.lit_eval a R v) i) j d]
  exact (g.second i j).price _ (h.lit_in a _ d)

lemma lit_third [FourierTheory] [ArcTheory] [ElemTheory] (v i j k) :
    Price (-0.35*hVal) (Bow.pd k (Bow.pd j (Bow.pd i (gauge c R v))) U) := by
  have d : U ∈ disc εVal U := by simp
  rw [pd_eye v (pd_eye v (pd_eye v (h.lit_eval a R v) i) j) k d]
  exact (g.third i j k).price _ (h.lit_in a _ d)

end Warmth

/-! ## Accounting for layered estimates

A useful criterion for a warm metric, `Tone`, charges holomorphic
layers separately (avoiding payment of full width against a cheaper
layer). We ask that the error from Minkowski have good jets, and
moreover retain these jets under computing the Hamiltonian with any
soft covector field. With this formulation there is no need to
calculate *derivatives* of an inverse metric.
-/

local notation "D4" => KV 4
local notation "M4" => KMat 4 4
local notation "η" => keta 4

lemma mink_eq : Chart.mink = η :=
  congrArg Matrix.diagonal (by funext i; fin_cases i <;> rfl)

lemma mink_inv : η⁻¹ = η := Matrix.inv_eq_left_inv (keta_mul_self _)

lemma mink_price : Price 0 η := by
  rw [← mink_eq]; exact price_matrix_iff.mpr Chart.mink_price

lemma mink_det : (η).det = -1 := by
  unfold keta
  simp [Matrix.det_diagonal]

variable {M N : M4}

lemma like_price (m : M ∈ disc 0 η) : Price 0 M := by
  simpa using m.price.add mink_price

section
variable [ArcTheory]

lemma like_det (m : M ∈ disc 0 η) : ExactPrice 0 M.det := by
  have p Y (y : Y ∈ disc 0 η) : Price 0 Y.det := by simpa using (like_price y).detZ
  have q := Hol.id.detZ.mapsTo_disc p m
  rw [mem_disc, mink_det] at q
  exact ⟨p M m, by simpa using (ExactPrice.one.low.neg.add q)⟩

lemma like_unit (m : M ∈ disc 0 η) : IsUnit M.det :=
  isUnit_iff_ne_zero.mpr (like_det m).low.ne_zero

lemma like_inv (m : M ∈ disc 0 η) : Price 0 M⁻¹ := by
  simpa using (like_price m).matrix_invZ (like_det m).low

lemma inv_lip (m : M ∈ disc 0 η) (n : N ∈ disc 0 η) (d : Price p (M - N)) :
    Price p (M⁻¹ - N⁻¹) := by
  have h := ((like_inv m).mul d.sub_symm).mul (like_inv n)
  rwa [zero_add, add_zero, mul_sub, Matrix.nonsing_inv_mul _ (like_unit m),
    sub_mul, one_mul, mul_assoc, Matrix.mul_nonsing_inv _ (like_unit n), mul_one] at h

lemma like_inv_like (m : M ∈ disc 0 η) : M⁻¹ ∈ disc 0 η := by
  obtain ⟨_,a,b⟩ := mem_disc.mp m
  simpa [mink_inv, mem_disc] using (inv_lip m mem_disc_self b).high a

end

/-- Holomorphy at fee `w`, size at `r`. -/
structure Scale {A : Type} [Prices A] [Arcs A]
    (U : D4) (w r : ℝ) (f : D4 → A) : Prop where
  hol : Hol f (disc w U)
  price : ∀ x ∈ disc w U, Price r (f x)

/-- Jet thresholds. -/
structure Notes {A : Type} [AddCommGroup A] [Module K A] [Prices A]
    (U : D4) (p q r : ℝ) (f g : D4 → A) : Prop where
  zero : Price p (f U - g U)
  first (i) : Price q (Bow.pd i f U - Bow.pd i g U)
  second (i j) : Price r (Bow.pd i (Bow.pd j f) U - Bow.pd i (Bow.pd j g) U)

variable {w v q r l : ℝ}

section
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  {f g h : D4 → A}

omit [AddCommGroup A] [Module K A] [Cart A] in
lemma Scale.mono (a : Scale U w p f) (hw : w ≤ v) (hp : q ≤ p) :
    Scale U v q f :=
  ⟨a.hol.mono (disc_anti hw), fun _ hx => (a.price _ (disc_anti hw hx)).mono hp⟩

omit [AddCommGroup A] [Module K A] [Cart A] in
lemma Scale.atU (a : Scale U w p f) : Price p (f U) := a.price _ mem_disc_self

lemma Scale.add (a : Scale U w p f) (b : Scale U w p g) :
    Scale U w p (fun y => f y + g y) :=
  ⟨a.hol.add b.hol, fun _ d => (a.price _ d).add (b.price _ d)⟩

lemma Scale.zero : Scale U w p (fun _ => (0:A)) :=
  ⟨.const _, fun _ _ => .zero⟩

lemma Notes.refl : Notes U p q r f f := by constructor <;> intros <;> simp [Price.zero]

lemma Notes.trans (a : Notes U p q r f g) (b : Notes U p q r g h) :
    Notes U p q r f h :=
  ⟨a.zero.sub_trans b.zero, fun i => (a.first i).sub_trans (b.first i),
    fun i j => (a.second i j).sub_trans (b.second i j)⟩

omit [Arcs A] [Cart A] in
lemma Notes.mono {p' q' r'} (a : Notes U p q r f g)
    (x : p' ≤ p) (y : q' ≤ q) (z : r' ≤ r) : Notes U p' q' r' f g :=
  ⟨a.zero.mono x, fun i => (a.first i).mono y, fun i j => (a.second i j).mono z⟩

lemma pd_const (a : A) (i) : Bow.pd i (fun _ => a) = fun _ => 0 :=
  funext fun _ => (HasDifZ.const _).difZ

lemma Notes.one {a} (n : Notes U p q r f (fun _ => a)) (i) :
    Price q (Bow.pd i f U) := by simpa [pd_const] using n.first i

lemma Notes.two {a} (n : Notes U p q r f (fun _ => a)) (i j) :
    Price r (Bow.pd i (Bow.pd j f) U) := by simpa [pd_const] using n.second i j

variable [ArcTheory]

lemma hol_pd (a : Hol f (disc w U)) (i) :
    Hol (Bow.pd i f) (disc w U) :=
  a.hol_difZ_const (.disc _ _) _

lemma Scale.deriv (a : Scale U w p f) (i) :
    Scale U w (p-w) (Bow.pd i f) where
  hol := hol_pd a.hol i
  price _ d := by
    have e := a.hol.price_difZ_disc a.price d (Chart.single_price i)
    simpa [Bow.pd] using e

lemma Scale.deriv_diff (a : Scale U w l (fun y => f y - g y))
    (x : Hol f (disc w U)) (y : Hol g (disc w U)) (i) :
    Scale U w (l - w) (fun z => Bow.pd i f z - Bow.pd i g z) where
  hol := (hol_pd x i).sub (hol_pd y i)
  price z d := by
    have hx : HolAt f z := ⟨w, (disc_eq d).symm ▸ x⟩
    have hy : HolAt g z := ⟨w, (disc_eq d).symm ▸ y⟩
    have e := ((hx.hasDifZ _).sub (hy.hasDifZ (Pi.single i 1))).difZ
    unfold Bow.pd
    rw [← e]
    exact (a.deriv i).price _ d

/-- Enough size in a layer to pay the jet thresholds. -/
def Credit (w l p q r : ℝ) : Prop :=
  p ≤ l ∧ q ≤ l-w ∧ r ≤ l-w-w

lemma Scale.notes (a : Scale U w l (fun y => f y - g y))
    (x : Hol f (disc w U)) (y : Hol g (disc w U)) (c : Credit w l p q r) :
    Notes U p q r f g where
  zero := a.atU.mono c.1
  first i := (a.deriv_diff x y i).atU.mono c.2.1
  second i j := ((a.deriv_diff x y j).deriv_diff
    (hol_pd x j) (hol_pd y j) i).atU.mono c.2.2

lemma Scale.notes_zero (a : Scale U w l f) (c : Credit w l p q r) :
    Notes U p q r f (fun _ => 0) :=
  Scale.notes (by simpa) a.hol (.const _) c

end

lemma scale_vec {f : D4 → D4} (h : ∀ i, Scale U w p (fun y => f y i)) :
    Scale U w p f :=
  ⟨hol_pi_iff.mpr fun i => (h i).hol,
   fun _ d => price_pi_iff.mpr fun i => (h i).price _ d⟩

abbrev metricNote := 0.85*hVal
abbrev firstNote := 0.8*hVal
abbrev cleanNote := 0.8*hVal
abbrev ringNote := -0.10*hVal

def play (γ : D4 → M4) (s : D4 → D4) (U : D4) : K := Bow.ham γ U (s U)

def silence (_ : D4) := η

/-- Layered estimate for one snapshot. -/
structure Tone (U : D4) (w r : ℝ) (γ : D4 → M4) : Prop where
  scale : Scale U w metricNote (fun y => γ y - η)
  jets : Notes U metricNote firstNote r γ silence
  ham (s) : Scale U slow 0 s →
    Notes U metricNote firstNote r (play γ s) (play silence s)

namespace Tone
variable {γ γ' : D4 → M4} {s : D4 → D4}

lemma zero : Tone U w r silence where
  scale := by simpa [silence] using (Scale.zero (U := U) (A := M4) (p := metricNote) (w := w))
  jets := .refl
  ham _ _ := .refl

lemma mono (h : Tone U w r γ) (a : w ≤ v) (b : q ≤ r) :
    Tone U v q γ where
  scale := h.scale.mono a le_rfl
  jets := h.jets.mono le_rfl le_rfl b
  ham s e := (h.ham s e).mono le_rfl le_rfl b

end Tone

lemma hol_of_scale {γ : D4 → M4}
    (h : Scale U w metricNote (fun y => γ y - η)) :
    Hol γ (disc w U) := by simpa using h.hol.add (.const η)

lemma like_of_scale {γ : D4 → M4}
    (h : Scale U w metricNote (fun y => γ y - η)) {x} (d : x ∈ disc w U) :
    γ x ∈ disc 0 η := (h.price x d).high (by zprice [])

variable [ArcTheory] {γ γ' : D4 → M4} {s : D4 → D4}

lemma hol_play (h : Scale U w metricNote (fun y => γ y - η))
    (a : Hol s (disc w U)) : Hol (play γ s) (disc w U) := by
  have g := ((hol_of_scale h).matrix_invZ fun _ d => like_det (like_of_scale h d)).mulVecZ a
  unfold play Bow.ham dotProduct
  simp only [div_eq_mul_inv]
  exact .mul (.neg (Hol.sum fun i _ => (a.apply i).mul (g.apply i))) (.const _)

omit [ArcTheory] in
private lemma dot_price {x y : D4} (a : Price p x) (b : Price q y) :
    Price (p+q) (-(x ⬝ᵥ y) / 2) := by
  have d : Price (p+q) (x ⬝ᵥ y) := .sum fun i _ => (a.apply i).mul (b.apply i)
  simpa using d.neg.div (show Low 0 (2:K) by zprice [])

lemma Tone.add_layer (h : Tone U w r γ)
    (f : Scale U w l (fun y => γ' y - γ y)) (a : slow ≤ w)
    (c : Credit w l metricNote firstNote r) : Tone U w r γ' := by
  have g : Scale U w metricNote (fun y => γ' y - η) := by
    simpa using (f.mono le_rfl c.1).add h.scale
  refine ⟨g, (f.notes (hol_of_scale g) (hol_of_scale h.scale) c).trans h.jets, fun s e => ?_⟩
  have b := e.mono a le_rfl
  have x := hol_play g b.hol
  have y := hol_play h.scale b.hol
  refine (Scale.notes ⟨x.sub y, ?_⟩ x y c).trans (h.ham s e)
  intro z d
  have n := inv_lip (like_of_scale g d) (like_of_scale h.scale d) (f.price _ d)
  have m := b.price z d
  unfold play Bow.ham
  rw [← sub_div, ← neg_sub', ← dotProduct_sub, ← Matrix.sub_mulVec]
  simpa using dot_price m (n.mulVec m)

lemma Tone.step (h : Tone U v r γ)
    (f : Scale U w l (fun y => γ' y - γ y)) (a : slow ≤ w) (b : v ≤ w)
    (c : Credit w l metricNote firstNote r) : Tone U w r γ' :=
  (h.mono b le_rfl).add_layer f a c

/-! ## Corrected inner residual -/

abbrev gaugeNote := 0.66*hVal
abbrev thirdNote := -0.35*hVal

structure Facing (c : Chart) (m : Bow.Mount K) : Prop extends Warmth c where
  pitch : c.j = m.b
  span : c.ℓ = m.ℓ
  band : m.b ∈ Icc (-0.08) (-0.07)

omit [ArcTheory] in
lemma Warmth.small (_h : Warmth c) : c.ℓ ≤ 1 / 10^30 :=
  (le_abs_self _).trans (((c.ringSize.price.high εVal_pos).abs_lt
    (show Low 0 (1 / 10^30:K) by zprice [])).le.trans_eq (abs_of_pos (by norm_num)))

namespace Facing
variable {m : Bow.Mount K} (h : Facing c m)
include h

omit [ArcTheory] in
section

lemma tuned : Bow.Tuned εVal ⟨_, h.pos, h.small⟩ m :=
  ⟨⟨h.band, εVal_pos.le, h.pos, h.span.le,
    h.span.symm.trans_le (h.small.trans (by norm_num)), c.ringSize.low⟩⟩

lemma pole : m.pole U = c.plain U := by
  unfold Bow.Mount.pole Bow.Mount.speed Chart.plain Chart.radius Chart.m
  dsimp only
  rw [h.pitch, add_comm 1000, mul_div_assoc, mul_div_assoc]
  funext i; fin_cases i <;> rfl

lemma front (b : Bow.mer U ≤ 4) {W} (d : W ∈ disc slow U) : Bow.Front W :=
  Bow.mer_box ((h.mer_near (d.mono cheap)).trans (by karith [b, h.small]))

end

variable [ElemTheory]

lemma pole_scale (b : Bow.mer U ≤ 4) : Scale U slow 0 m.pole :=
  have e := h.tuned.soft_pole (εVal_pos.le.trans cheap) (h.front b mem_disc_self)
  ⟨e.hol, fun _ d => e.price_of_mem d⟩

lemma silent (b : Bow.mer U ≤ 4) (ds : Scale U slow (0.69*hVal) s) :
    Scale U slow (0.69*hVal) (play silence (fun y => m.pole y + s y)) := by
  have a := h.pole_scale b
  have g := a.add (ds.mono le_rfl (by zprice []))
  refine ⟨hol_play (Tone.zero (r := 0)).scale g.hol, ?_⟩
  intro y d
  unfold play Bow.ham silence
  rw [mink_inv]
  have x := dot_price (ds.price y d) (mink_price.mulVec (g.price _ d))
  have z := dot_price (a.price y d) (mink_price.mulVec (ds.price _ d))
  rw [zero_add, add_zero] at x
  rw [zero_add, zero_add] at z
  convert z.add x using 1
  rw [add_dotProduct, Matrix.mulVec_add, dotProduct_add, h.tuned.pole_null (h.front b d),
    zero_add, neg_add, add_div]

lemma quiet (b : Bow.mer U ≤ 4) (t : Tone U w cleanNote γ)
    (ds : Scale U slow (0.69*hVal) s) :
    Notes U gaugeNote gaugeNote gaugeNote (play γ (fun y => m.pole y + s y))
      (fun _ => 0) :=
  ((t.ham _ ((h.pole_scale b).add (ds.mono le_rfl (by zprice [])))).mono
    (by zprice []) (by zprice []) (by zprice [])).trans
      ((h.silent b ds).notes_zero ⟨by zprice [], by zprice [], by zprice []⟩)

end Facing

omit [ArcTheory] in
lemma Notes.eq_zero {A : Type} [AddCommGroup A] [Module K A] [Prices A] [PriceGroup A]
    {f : D4 → A} (d : EqOn f (fun _ => 0) (disc w U)) :
    Notes U p q r f (fun _ => 0) where
  zero := by rw [d mem_disc_self, sub_self]; exact .zero
  first i := by rw [pd_congr d i mem_disc_self, sub_self]; exact .zero
  second i j := by rw [pd_congr (pd_congr d j) i mem_disc_self, sub_self]; exact .zero

lemma pd_eval {f : D4 → D4} (a : Hol f (disc w U)) (k i) :
    EqOn (fun y => Bow.pd i f y k) (Bow.pd i (fun y => f y k)) (disc w U) :=
  fun y d =>
  have g : HolAt f y := ⟨w, (disc_eq d).symm ▸ a⟩
  ((g.hasDifZ _).apply k).difZ.symm

lemma Notes.of_vec {f : D4 → D4} (a : Hol f (disc w U))
    (g : ∀ k, Notes U p q r (fun y => f y k) (fun _ => 0)) :
    Notes U p q r f (fun _ => 0) where
  zero := price_pi_iff.mpr fun k => (g k).zero
  first i := by
    rw [pd_const, sub_zero]
    exact price_pi_iff.mpr fun k =>
      (congrArg (Price q) (pd_eval a k i mem_disc_self)).mpr ((g k).one i)
  second i j := by
    rw [pd_const, pd_const, sub_zero]
    refine price_pi_iff.mpr fun k => ?_
    have b := (pd_eval (hol_pd a j) k i).trans (pd_congr (pd_eval a k j) i)
    exact (congrArg (Price r) (b mem_disc_self)).mpr ((g k).two i j)

variable [FourierTheory] [ElemTheory]

/-- Apply to a fixed viewer phase. `G` gives the inverse metric
on the core-strip; `γ` is the actual metric everywhere. -/
structure Record (c : Chart) (m : Bow.Mount K) (G : Point → M4)
    (R : Point → K) (φ : KV 2) (γ : D4 → M4) (w : ℝ) : Prop extends Facing c m where
  optic : c.Optic G R
  core {U : D4} : eye φ U ∈ c.D false → (γ U)⁻¹ = G (eye φ U)
  clear {U : D4} : Bow.mer U ≤ 3.7 → 1.10 * c.ℓ ≤ Bow.mer U → Tone U w cleanNote γ

namespace Record
variable {m : Bow.Mount K} {G R φ}
variable (h : Record c m G R φ γ w)
include h
local notation "Gf" => gauge c R φ

omit [ArcTheory] [ElemTheory] [FourierTheory] in
lemma lit_residual (a : Lit c U) :
    EqOn (m.residual γ Gf) (fun _ => 0) (disc εVal U) := by
  intro y d
  have j := h.lit_in a φ d
  unfold Bow.Mount.residual Bow.ham
  rw [h.pole, h.core j, h.lit_grad a R φ d]
  change - (c.covector R (eye φ y) ⬝ᵥ (G (eye φ y) *ᵥ c.covector R (eye φ y))) / 2 = 0
  rw [h.optic.null _ j, neg_zero, zero_div]

lemma grad_hol (U) : Hol (Bow.grad Gf) (disc Freq U) :=
  hol_pi_iff.mpr fun i => hol_pd (h.hol_gauge h.optic.rich φ U) i

lemma safe (x : 1.10 * c.ℓ ≤ |U 2|) :
    Scale U slow (0.69*hVal) (Bow.grad Gf) :=
  have g : Scale U slow (0.7*hVal) Gf :=
    ⟨h.hol_gauge_far h.optic.rich φ x, fun y _ => h.price_gauge h.optic.rich φ y⟩
  scale_vec fun i => (g.deriv i).mono le_rfl (by unfold slow; karith)

lemma residual (b : Bow.mer U ≤ 3.7) (y : |U 3| ≤ 0.61 * c.ℓ) :
    Notes U gaugeNote gaugeNote gaugeNote (m.residual γ Gf) (fun _ => 0) := by
  rcases le_total (1.10 * c.ℓ) |U 2| with x | x
  · exact h.quiet (b.trans (by karith)) (h.clear b (x.trans (Bow.mer_box le_rfl).1))
      (h.safe x)
  · exact .eq_zero (h.lit_residual ⟨x,y⟩)

lemma exact_grad (a : Lit c U) :
    Notes U (0.7*hVal) (0.7*hVal) thirdNote (Bow.grad Gf) (fun _ => 0) := by
  refine .of_vec (h.grad_hol U) fun k => ?_
  change Notes _ _ _ _ (Bow.pd k Gf) _
  exact {
    zero := by simpa using h.lit_first a h.optic φ k
    first i := by rw [pd_const, sub_zero]; exact h.lit_second a h.optic φ k i
    second i j := by rw [pd_const, pd_const, sub_zero]; exact h.lit_third a h.optic φ k j i
  }

lemma grad (y : |U 3| ≤ 0.61 * c.ℓ) :
    Notes U gaugeNote gaugeNote thirdNote (Bow.grad Gf) (fun _ => 0) := by
  rcases le_total (1.10 * c.ℓ) |U 2| with x | x
  · exact (h.safe x).notes_zero ⟨by zprice [], by zprice [], by zprice []⟩
  · exact (h.exact_grad ⟨x,y⟩).mono (by zprice []) (by zprice []) le_rfl

end Record
end

/-!
## The three strata of an active disk metric

For the private-pencil core, the input to the eikonal solver is
a sharply stratified sheet expressed in ring coordinates (`Plate`).
From it:
* The inverse metric on the corridor is in the solver's rich
  class;
* apply `Tone` layer by layer, paying the jet thresholds from a
  separate purse for each correction;
* apply the solver and close the gauge criterion `Record`.

The operating metric itself is allowed one more, narrow, layer
away from the core: later this will account for quiet-zone repair.
-/

open Ultra ZoomCalc

open scoped Matrix

variable [Request] [Design] [Block]

open Duhamel Luma Set
local notation "D2" => KV 2
local notation "D4" => KV 4
local notation "M4" => KMat 4 4
local notation "η" => keta 4

/-- Chart sheet: meridian point in ring units and actual current phases. -/
abbrev FieldMap := D2 → D2 → M4

def showAt (c : Chart) (F : FieldMap) (φ : D2) (U : D4) : M4 :=
  F (c.mer U) (φ + c.phase U)

/-- Working region for the sheet. -/
def plain : Set D2 := {Z | Price 0 (εZ • Z)}

abbrev toll : ℝ := s 473

abbrev HardNote := 1.95*hVal

def Joint (F : FieldMap) (w : ℝ) : Prop :=
  ∀ Z ∈ plain, ∀ ψ, Hol (Function.uncurry F) (disc w Z ×ˢ disc 0 ψ)

/-- Layer conditions in ring units. -/
structure Laminate (F : FieldMap) (B : D2 → M4) (J : FieldMap) : Prop where
  film : Joint F toll
  naked : ∀ Z ∈ plain, Hol B (disc εVal Z)
  thread : Joint J εVal
  naked_price : ∀ Z ∈ plain, Price metricNote (B Z - η)
  peak : ∀ Z ∈ plain, ∀ ψ, Price HardNote (J Z ψ)
  weak : ∀ Z ∈ plain, ∀ ψ, Price (9*toll) (F Z ψ - (B Z + J Z ψ))
  pad : ∀ Z ∈ plain, ¬ Ring Z → ∀ ψ, J Z ψ = 0

/-- Sharp criterion. -/
structure Plate (c : Chart) (F : FieldMap) : Prop where
  reg : Luma.Reg c.wind plain F
  lift : LiftsOn (Function.uncurry F) (plain ×ˢ univ)
  layers : ∃ B J, Laminate F B J
  symm {Z} : Z ∈ c.Strip → ∀ ψ, (F Z ψ).IsSymm

/-- Last layer. -/
structure Glaze (c : Chart) (F : FieldMap) (φ : D2) (γ : D4 → M4) (w : ℝ) : Prop where
  fee : 2*toll ≤ w
  hol {U} : c.mer U ∈ plain → Hol γ (disc w U)
  weak {U} : c.mer U ∈ plain → Price (4*w) (γ U - showAt c F φ U)
  match_core {U} : Price 0 (c.mer U) → γ U = showAt c F φ U

/-! ## Region tools -/

variable {c : Chart} {U : D4} {Z : D2} {w r : ℝ}

lemma plain_eps : Z ∈ plain ↔ Price (-εVal) Z := by
  change Price 0 (εZ • Z) ↔ _
  constructor
  · intro h
    have e := (ExactPrice.mon εVal).inv.price.smul h
    simpa [εZ, inv_smul_smul₀ (mon_pos εVal).ne'] using e
  · intro h
    simpa [εZ] using (Price.mon εVal).smul h

lemma plain_price (h : Price 0 Z) : Z ∈ plain :=
  plain_eps.mpr (h.mono (by zprice []))

lemma plain_strip (h : Z ∈ c.Strip) : Z ∈ plain := plain_price h.1.price

lemma plain_disc (h : Z ∈ plain) : disc 0 Z ⊆ plain := by
  intro Y d; rw [← sub_add_cancel Y Z]
  exact plain_eps.mpr ((plain_eps.mp (plain_price d.price)).add (plain_eps.mp h))

lemma plain_iff :
    c.mer U ∈ plain ↔ Price 0 (U 2) ∧ Price 0 (U 3) := by
  rw [plain_eps]
  constructor
  · intro h
    rw [← c.recover₂ U, ← c.recover₃ U]
    constructor
    · zprice [h,c.aPrice,c.ringSize]
    · zprice [h,c.bPrice,c.ringSize]
  · rintro ⟨h,g⟩
    unfold Chart.mer Chart.x Chart.y
    zprice [h,g,c.aPrice,c.bPrice,c.ringSize]

lemma plain_of_four (c : Chart) (h : Bow.mer U ≤ 4) : c.mer U ∈ plain :=
  plain_iff.mpr ⟨Bow.price_of_abs ((Bow.mer_box h).1.trans (by norm_num)),
                  Bow.price_of_abs ((Bow.mer_box h).2.trans (by norm_num))⟩

lemma map_mer (c : Chart) (U) (h : r ≤ w-εVal) :
    MapsTo c.mer (disc w U) (disc r (c.mer U)) := by
  rintro Y ⟨q,hq,d⟩
  have f : Price q (eye 0 Y - eye 0 U) := by
    simp [eye]; exact Price.zero.pair (d.pair .zero)
  have g := c.state_base f
  rw [c.state_sub] at g
  exact g.fst.high (by karith [h,hq])

lemma mer_disc (p : c.mer U ∈ plain) (h : εVal ≤ w) {Y} (d : Y ∈ disc w U) :
    c.mer Y ∈ plain := plain_disc p (map_mer c U (by karith [h]) d)

lemma hol_mer (c : Chart) (S) : Hol c.mer S :=
  fun _ a _ => (c.state_arc ((Arc.const 0).pair (a.pair (.const 0)))).fst.fst

lemma eyeStable (φ U) : Bow.Stable w U (eye φ) :=
  .pair (.const _) (.pair .id (.const _))

def pairMap (c : Chart) (φ : D2) (U : D4) := (c.mer U, φ + c.phase U)

lemma pair_hol (c : Chart) (φ S) : Hol (pairMap c φ) S := by
  intro y h _
  have g := c.state_arc ((Arc.const φ).pair (h.pair (.const 0)))
  exact g.fst.fst.pair g.snd

lemma pair_map (c : Chart) (φ U)
    (a : Freq ≤ w) (b : r ≤ w-εVal) :
    MapsTo (pairMap c φ) (disc w U)
      (disc r (c.mer U) ×ˢ disc 0 (φ + c.phase U)) := by
  intro y d
  have e := (eyeStable (w := Freq) φ U).maps (disc_anti a d)
  exact ⟨map_mer c U b d, (c.state_box (eye φ U) e).1.snd⟩

lemma show_hol {F : FieldMap} (p : c.mer U ∈ plain) (f : Joint F r)
    (a : Freq ≤ w) (b : r ≤ w-εVal) (φ) :
    Hol (showAt c F φ) (disc w U) := by
  have h := (f (c.mer U) p (φ + c.phase U)).comp (pair_hol c φ (disc w U)) (pair_map c φ U a b)
  exact h

/-! ## Layer estimates -/

variable {F J : FieldMap} {B : D2 → M4}

namespace Laminate
variable (h : Laminate F B J)
include h

lemma edge (z : Z ∈ plain) (ψ) : Price metricNote (F Z ψ - η) :=
  (h.weak Z z ψ).mono (by zprice []) |>.sub_trans (by
    rw [add_sub_right_comm]
    exact (h.naked_price Z z).add ((h.peak Z z ψ).mono (by zprice [])))

lemma wave (z : Z ∈ plain) (ψ ψ') : Price HardNote (F Z ψ - F Z ψ') := by
  have g ξ : Price HardNote (F Z ξ - B Z) :=
    ((h.weak Z z ξ).mono (by zprice [])).sub_trans (by simpa using h.peak Z z ξ)
  exact (g ψ).sub_trans (g ψ').sub_symm

lemma show_film (p : c.mer U ∈ plain) (φ) :
    Hol (showAt c F φ) (disc (2*toll) U) :=
  show_hol p h.film (by zprice []) (by zprice []) _

lemma show_hard (p : c.mer U ∈ plain) (φ) :
    Hol (showAt c J φ) (disc Freq U) :=
  show_hol p h.thread le_rfl (by zprice []) _

variable [ArcTheory] (p : c.mer U ∈ plain)
include p

lemma start : Tone U slow cleanNote (fun y => B (c.mer y)) :=
  Tone.zero.add_layer (l := metricNote) {
    hol := ((h.naked _ p).comp (hol_mer c _) (map_mer c U (by zprice []))).sub (.const _)
    price _ d := h.naked_price _ (mer_disc p cheap d)
  } le_rfl ⟨le_rfl, by zprice [], by zprice []⟩

omit h p in
private def joint (c : Chart) (B : D2 → M4) (J : FieldMap) (φ : D2) (U : D4) :=
  B (c.mer U) + showAt c J φ U

private lemma finish {φ} (g : Tone U Freq r (joint c B J φ)) (b : r ≤ cleanNote) :
    Tone U (2*toll) r (showAt c F φ) := by
  have i : Freq ≤ 2*toll := by zprice []
  refine g.step (l := 9*toll) ?_ (fee.trans i) i ⟨by zprice [], by zprice [], by zprice [b]⟩
  refine ⟨(h.show_film p φ).sub ((hol_of_scale g.scale).mono (disc_anti i)), ?_⟩
  exact fun _ d => h.weak _ (mer_disc p (by zprice []) d) _

lemma play (φ) : Tone U (2*toll) ringNote (showAt c F φ) := by
  have b : ringNote ≤ cleanNote := by zprice []
  refine h.finish p (((h.start p).mono fee b).add_layer (l := HardNote) ?_
    fee ⟨by zprice [], by zprice [], by zprice []⟩) b
  simp only [joint, add_sub_cancel_left]
  exact ⟨h.show_hard p φ, fun _ d => h.peak _ (mer_disc p (cheap.trans fee) d) _⟩

lemma quiet (g : Warmth c) (x : 1.10 * c.ℓ ≤ Bow.mer U) (φ) :
    Tone U (2*toll) cleanNote (showAt c F φ) := by
  refine h.finish p ((h.start p).step (l := 5*toll) ?_ fee fee
    ⟨by zprice [], by zprice [], by zprice []⟩) le_rfl
  simp only [joint, add_sub_cancel_left]
  refine ⟨h.show_hard p φ, fun y d => ?_⟩
  rw [showAt, h.pad _ (mer_disc p (cheap.trans fee) d)
      (g.off_near (by karith [g.pos,x]) (d.mono (cheap.trans fee)))]
  exact .zero

end Laminate

namespace Plate
variable (h : Plate c F)
include h

lemma fixed_phase (z : Z ∈ plain) (ψ) : Hol (F Z) (disc 0 ψ) := by
  obtain ⟨_,_,b⟩ := h.layers
  exact (b.film Z z ψ).comp ((Hol.const Z).pair .id) (fun _ d => ⟨mem_disc_self,d⟩)

lemma glaze {γ : D4 → M4} {φ}
    (f : 2*toll ≤ w) (e : ∀ U, c.mer U ∈ plain → γ U = showAt c F φ U) :
    Glaze c F φ γ w where
  fee := f
  hol p := by
    obtain ⟨_,_,b⟩ := h.layers
    exact ((b.show_film p φ).mono (disc_anti f)).congr
      fun y d => (e y (mer_disc p (by zprice [f]) d)).symm
  weak p := by rw [e _ p,sub_self]; exact .zero
  match_core u := e _ (plain_price u)

end Plate

variable {φ : D2} {γ : D4 → M4}

namespace Glaze
variable [ArcTheory] (g : Glaze c F φ γ w) (p : c.mer U ∈ plain)
include g p

lemma tone (h : Tone U (2*toll) r (showAt c F φ)) (b : r ≤ cleanNote) :
    Tone U w r γ :=
  have f := g.fee
  h.step (l := 4*w) {
    hol := (g.hol p).sub ((hol_of_scale h.scale).mono (disc_anti f))
    price _ d := g.weak (mer_disc p (by zprice [f]) d)
  } (by zprice [f]) f ⟨by zprice [f], by zprice [f], by zprice [f,b]⟩

lemma play (h : Plate c F) : Tone U w ringNote γ := by
  obtain ⟨_,_,b⟩ := h.layers
  exact g.tone p (b.play p _) (by zprice [])

lemma quiet (h : Plate c F) (v : Warmth c) (x : 1.10 * c.ℓ ≤ Bow.mer U) :
    Tone U w cleanNote γ := by
  obtain ⟨_,_,b⟩ := h.layers
  exact g.tone p (b.quiet p v x _) le_rfl

end Glaze

/-! ## Sharp criterion

From sheet regularity and layers to the rich inverse metric.
-/

def viewed (c : Chart) (F : FieldMap) (t : Point) :=
  (showAt c F t.1 t.2.1)⁻¹

namespace Plate
variable (h : Plate c F)
include h

lemma like (z : Z ∈ plain) (ψ) : F Z ψ ∈ disc 0 η := by
  obtain ⟨_,_,b⟩ := h.layers
  exact (b.edge z ψ).high (by zprice [])

variable [ArcTheory]

lemma lift_viewed : LiftsOn (viewed c F) (c.D false) := by
  have l : LiftsOn (fun t : Point => showAt c F t.1 t.2.1) (c.D false) :=
    h.lift.comp ((c.state_lift.fst.fst.pair c.state_lift.snd).mono (subset_univ _))
      fun _ d => ⟨plain_strip d.1, trivial⟩
  exact ⟨fun x => (l.model x)⁻¹, fun _ d _ r =>
    (l.models d r).inv_mat (like_det (h.like (plain_strip d.1) _)).low.ne_zero⟩

variable [FourierTheory] [IntegrationTheory]

lemma reg_inv : Luma.Reg c.wind plain (fun Z ψ => (F Z ψ)⁻¹) :=
  h.reg.post (Hol.id.matrix_invZ (fun _ x => like_det x)) fun _ z ψ => h.like z ψ

omit h [ArcTheory] [FourierTheory] [IntegrationTheory] in
private lemma rich_of {l} {E : D2 → D2 → K} (reg : Luma.Reg c.wind plain E)
    (price : ∀ Z ∈ plain, ∀ ψ, Price l (E Z ψ))
    (lift : LiftsOn (fun t => E (c.state t).1.1 (c.state t).2) (c.D false)) :
    c.Rich false l (fun t => E (c.state t).1.1 (c.state t).2) := by
  refine ⟨fun t d => price _ (plain_strip d.1) _, lift, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Chart.profile, Chart.state_place]
  · exact fun _ _ => trivial
  · exact fun _ d => reg.trig (plain_strip d.1)
  · exact fun _ d => reg.soft (plain_strip d.1)
  · exact fun _ _ _ _ d => reg.arc d (fun _ e => plain_price (d.core_at e).price)

lemma rich (i j) :
    c.Rich false metricNote (fun t => viewed c F t i j - (η) i j) := by
  let E (Z ψ) := (F Z ψ)⁻¹ i j - (η) i j
  have reg : Luma.Reg c.wind plain E :=
    (h.reg_inv.linear (Matrix.entryLinearMap K K i j)).sub (.const _)
  refine rich_of reg ?_ ((h.lift_viewed.entry i j).sub (.const _))
  obtain ⟨_,_,b⟩ := h.layers
  intro Z z ψ
  have e := inv_lip (h.like z ψ) mem_disc_self (b.edge z _)
  rw [mink_inv] at e
  exact e.entry i j

lemma metric : c.Metric (viewed c F) where
  symm t d := (h.symm d.1 _).inv
  rich i j := by rw [mink_eq]; exact h.rich i j
  rigid i j t _ t' e f _ := by
    show (F _ (c.state t).2)⁻¹ i j = (F _ (c.state t').2)⁻¹ i j
    rw [e, f]
  pure _ _ _ _ _ := rfl
  small t d v i j := by
    obtain ⟨_,_,b⟩ := h.layers
    have z := plain_strip d.1
    unfold viewed showAt
    rw [show (Chart.shift t v).2.1 = t.2.1 by simp [Chart.shift]]
    exact ((inv_lip (h.like z _) (h.like z _) (b.wave z _ _)).entry i j).mono (by zprice [])

lemma record [Solver] {m} (v : Facing c m) (g : Glaze c F φ γ w) :
    ∃ R, Record c m (viewed c F) R φ γ w := by
  obtain ⟨R,e⟩ := Solver.optic h.metric
  refine ⟨R, v, e, fun d => ?_, fun b => g.quiet
    (plain_of_four _ (b.trans (by norm_num))) h v.toWarmth⟩
  exact congrArg Inv.inv (g.match_core d.1.1.price)

end Plate

lemma metric_change {G G' : Point → M4}
    (h : c.Metric G) (e : EqOn G G' (c.D false)) : c.Metric G' where
  symm t d := e d ▸ h.symm t d
  rich i j := (h.rich i j).congr (by intro t d; dsimp; rw [e d])
  rigid i j := (h.rigid i j).congr (by intro t d; dsimp; rw [e d])
  pure i j := (h.pure i j).congr (by intro t d; dsimp; rw [e d])
  small t d v i j := by rw [← e d, ← e (c.D_shift d v)]; exact h.small t d v i j

/-! ## Viewer-phase rate

At each spatial point in the region, analyticity at viewer width zero
is easy: on ring material, we agree exactly with the sheet;
off, we will require exact independence of viewer phase. The same
analyticity then persists under spatial differentiation.
-/

structure Portrait (c : Chart) (F : FieldMap) (hue : KV 3 → D2)
    (g : KV 3 → D4 → M4) (w : ℝ) : Prop extends Plate c F where
  stable (v) : Bow.Stable 0 v hue
  coat (v) : Glaze c F (hue v) (g v) w
  soft {U : D4} : c.mer U ∈ plain → ¬ Ring (c.mer U) → ∀ v v', g v U = g v' U

namespace Portrait
variable {hue g} (h : Portrait c F hue g w)
variable (p : c.mer U ∈ plain)
include h p

lemma light (v) : Hol (fun y => g y U) (disc 0 v) := by
  by_cases r : Ring (c.mer U)
  · have f := (h.stable v).add (.const (c.phase U))
    exact ((h.fixed_phase p _).comp f.hol f.maps).congr
      (fun y _ => ((h.coat y).match_core r.price).symm)
  · exact (Hol.const _).congr (fun y _ => h.soft p r v y)

variable [ArcTheory]

lemma box (v) : Hol (Function.uncurry g) (disc 0 v ×ˢ disc w U) := by
  have i : εVal ≤ w := (by zprice [] : εVal ≤ 2*toll).trans (h.coat v).fee
  exact hol_prod (fun y _ => (h.coat y).hol p)
    (fun _ d => h.light (mer_disc p i d) v)

lemma light_pd (v i) : Hol (fun y => Bow.pd i (g y) U) (disc 0 v) := by
  have f := (h.box p v).hol_difZ_const ((WideZ.disc ..).prod (.disc ..))
    (0, Pi.single i 1)
  refine (f.comp (Hol.id.pair (.const U)) (fun _ d => ⟨d,mem_disc_self⟩)).congr ?_
  intro y _
  change difZ (Function.uncurry g) (y,U) (0,_) = Bow.pd i (g y) U
  exact difZ_congr_line (.of_forall fun t => by simp)

lemma rate (v) {s} (a : Price 0 s) : Price 0 (difZ (fun y => g y U) v s) := by
  have n y : Price 0 (g y U) :=
    like_price (like_of_scale ((h.coat y).play p h.toPlate).scale mem_disc_self)
  simpa using (h.light p v).price_difZ_disc (fun y _ => n y) mem_disc_self a

lemma rate_pd (v i) {s} (a : Price 0 s) :
    Price 0 (difZ (fun y => Bow.pd i (g y) U) v s) := by
  have n y : Price 0 (Bow.pd i (g y) U) :=
    (((h.coat y).play p h.toPlate).jets.one i).mono (by zprice [])
  simpa using (h.light_pd p v i).price_difZ_disc (fun y _ => n y) mem_disc_self a

end Portrait

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Optics
