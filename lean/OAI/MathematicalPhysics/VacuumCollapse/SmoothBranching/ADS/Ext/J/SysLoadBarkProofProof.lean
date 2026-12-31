module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysLoadBark
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.PlaneAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.UniformZ.BRawRegularDif
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysBookTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldSiteDeriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldRatio
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Radial widths at a junction

Localization and product part of ADS jbelt, especially "Locality
of the band inversions" (hard boxes and order of neighborhoods).
We work with the relative radial widths `ratioDisc`: encoding,
in the exponent sense and via holomorphy, the bounds

    (1+|x|) |p_x| ≲ n,   |p_s| ≲ n

of that discussion. These bounds (not requiring a stronger
`√n` exterior rate away from a fixed interval), along with the
energy extent, are what we need stable under recentering.
Similarly with relative widths around the sites for soft fields,
with angular regularity at fixed adjusted radius (a common orbit
coordinate); modified radial rates outside the site zone as
encoded by `Rad`.

For a product we use a common phase convention also in the hard
case, centered implicitly through the label, so we can directly
compare meridian fields in the same adjusted variables. At every
radius where a hard factor is active the relevant radial fees
agree exactly with its own relative width. The phase defect at an
interaction is controlled because the pitch-action defect (`strut`
mismatch) is at most at scale n; `interference`. Thus the widths
can combine without enlargements; `stable_mul`. First the
single-label spacing abstraction, then the instantiation with
the catalog and its sector combinatorics.

A basic measure of radius is `bend`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

set_option genInjectivity false
set_option genSizeOf false

noncomputable section

namespace BarkProof

open ZoomCalc
open Params (Energy)
open Plane (scar)
open Label (strut)

variable [Zoom]

/-- Adjustment for a ratio width. -/
def bend (x : K) : ℝ :=
  (exists_exact (Roc.weight_low x).ne_zero).choose

theorem bend_exact (x : K) : ExactPrice (bend x) (1 + |x|) :=
  (exists_exact (Roc.weight_low x).ne_zero).choose_spec

section
variable {x y : K} {p : ℝ}

theorem bend_nonpos (x) : bend x ≤ 0 :=
  (bend_exact x).price.le (Roc.weight_low x)

theorem bend_price (x) : Price (bend x) x :=
  Roc.price_of_weight (bend_exact x).price

theorem lower (hx : Price p x) (hp : p ≤ 0) : p ≤ bend x :=
  (Roc.weight_price hp hx).le (bend_exact x).low

theorem bend_iff (hp : p ≤ 0) : Price p x ↔ p ≤ bend x :=
  ⟨fun h => lower h hp, (bend_price x).mono⟩

theorem low_iff : Low p (1 + |x|) ↔ bend x ≤ p :=
  (bend_exact x).low_iff

theorem bend_zero (hx : Price 0 x) : bend x = 0 :=
  le_antisymm (bend_nonpos _) (lower hx le_rfl)

theorem bend_eq (h : High (bend x) (y - x)) : bend y = bend x :=
  (bend_exact y).uniq (Roc.same_weight (bend_exact x) (.inr h))

theorem bend_close (h : Price 0 (y - x)) : bend y = bend x :=
  (bend_exact y).uniq (Roc.same_weight (bend_exact x) (.inl h))

theorem bend_mul (x) (h : ExactPrice 0 y) : bend (x * y) = bend x := by
  have d := (bend_price (x * y)).div h.low
  rw [sub_zero, mul_div_cancel_right₀ _ h.low.ne_zero] at d
  exact le_antisymm (lower d (bend_nonpos _)) (lower
    (by simpa using (bend_price x).mul h.price) (bend_nonpos _))

theorem disc_ratio (p x) : ratioDisc p x = disc (p + bend x) x :=
  Roc.ratioDisc_eq (bend_exact x)

variable [Request] [Design] [Forecast] {s : Params} {Z : Set K} {r : ℝ}

/-- Unscaled radius fee for the outer sleeve. -/
abbrev skirt (s : Params) := s.fy (0.1 * s.w) - s.peel

theorem garth_iff : x ∈ s.garth ↔ Price (skirt s) x := by
  change Price _ (s.α * x) ↔ _
  have a : ExactPrice s.peel s.α := .mon _
  constructor
  · intro h
    simpa [a.low.ne_zero] using h.div a.low
  · intro h
    simpa [skirt] using a.price.mul h

theorem garth_bend : x ∈ s.garth ↔ skirt s ≤ bend x :=
  garth_iff.trans (bend_iff (by eprice [s.weight_pos]))

theorem rad_full : s.Rad Z x s.bandN :=
  ⟨by eprice [s.weight_pos],
    low_iff.mpr ((bend_nonpos _).trans (by eprice [s.weight_pos])),
    fun _ _ _ => low_iff.mpr (by rw [sub_self]; exact bend_nonpos _)⟩

theorem nudge_bend (h : s.Rad Z x r) (g : Price (r - s.fy (0.01 * s.w)) (y - x)) :
    bend y = bend x :=
  bend_eq (g.high ((low_iff.mp h.far).trans_lt (by eprice [s.weight_pos])))

theorem nudge (h : s.Rad Z x r) (g : Price (r - s.fy (0.01 * s.w)) (y - x)) :
    s.Rad Z y r := by
  have e := nudge_bend h g
  refine ⟨h.sill, low_iff.mpr (e.trans_le (low_iff.mp h.far)), ?_⟩
  intro py z hz
  have n : -s.pitchR ≤ 0 := by eprice [s.weight_pos]
  have px : Price (-s.pitchR) x := by rwa [bend_iff n, ← e, ← bend_iff n]
  have q := low_iff.mp (h.site px z hz)
  have d : High (bend (x - z)) ((y - z) - (x - z)) := by
    rw [sub_sub_sub_cancel_right]
    exact g.high (q.trans_lt (by eprice [s.weight_pos]))
  rwa [low_iff, bend_eq d]

theorem bend_disc (h : s.Rad Z x r) (hy : y ∈ disc r x) : bend y = bend x :=
  nudge_bend h ((mem_disc.mp hy).price.mono (by eprice [s.weight_pos]))

theorem rad_disc (h : s.Rad Z x r) (hy : y ∈ disc r x) : s.Rad Z y r :=
  nudge h ((mem_disc.mp hy).price.mono (by eprice [s.weight_pos]))

theorem rad_edge (hg : x ∈ s.garth) (on : Price 0 x ∨ ¬ Price (-s.pitchR) x) :
    s.Rad Z x (s.bandN + bend x) :=
  ⟨by eprice [s.weight_pos, garth_bend.mp hg],
    low_iff.mpr (by eprice [s.weight_pos]),
    fun h z _ => low_iff.mpr (by
      rw [bend_zero (on.resolve_right (not_not.mpr h)), add_zero, sub_self]
      exact bend_nonpos _)⟩

end

/-- Coefficients act without fee on increments, above a width threshold. -/
structure Coef (w : ℝ) (f : K → K) : Prop where
  wide : UniformZ w f
  lip {p} (le : w ≤ p) {x y} (h : y ∈ disc p x) : High p (f y - f x)

structure UnitCoef (w : ℝ) (f : K → K) : Prop extends Coef w f where
  unit (x) : ExactPrice 0 (f x)

section
variable {f g : K → K} {w : ℝ} {x y : K}

private theorem of_dif [ArcTheory] (hf : UniformZ w f)
    (h : ∀ x, Price 0 (difZ f x 1)) : Coef w f where
  wide := hf
  lip le _ _ hd := by
    have h' (x v) (hv : Price 0 v) : Price 0 (difZ f x v) := by
      have p := hv.smul (h x)
      rwa [← (hf.holAt x).difZ_dir_smul, smul_eq_mul, mul_one, add_zero] at p
    simpa using (hf.hol _).high_sub_of_difZ (fun x _ => h' x) (disc_anti le hd)
      (mem_disc_self ..) (mem_disc.mp hd)

theorem Coef.add (hf : Coef w f) (hg : Coef w g) : Coef w (fun x => f x + g x) where
  wide := hf.wide.add' hg.wide
  lip le _ _ h := by rw [add_sub_add_comm]; exact (hf.lip le h).add (hg.lip le h)

/-- Two-factor increment. -/
theorem diff_mul {p q r : ℝ} {a b c d : K}
    (x : High r (a - c)) (y : Price 0 b) (z : Price q c) (t : High p (b - d)) (e : r ≤ q + p) :
    High r (a * b - c * d) := by
  rw [show a * b - c * d = (a - c) * b + c * (b - d) by ring]
  exact ((x.mul_price y).mono (le_of_eq (add_zero _).symm)).add ((z.mul_high t).mono e)

theorem Coef.mul (hf : Coef w f) (pf : Price 0 f)
    (hg : Coef w g) (pg : Price 0 g) : Coef w (fun x => f x * g x) where
  wide := hf.wide.mul' hg.wide
  lip le _ _ h :=
    diff_mul (hf.lip le h) (pg.apply _) (pf.apply _) (hg.lip le h) (by simp)

/-- Scaling on meridian boxes, without loss. -/
theorem UnitCoef.scale (hf : UnitCoef w f) {p q} (le : w ≤ p)
    (near : y ∈ disc p x) {a b : K} (pb : Price (q - p) b) (h : a ∈ disc q b) :
    a * f y ∈ disc q (b * f x) :=
  mem_disc.mpr (diff_mul (mem_disc.mp h) (hf.unit _).price pb
    (hf.lip le near) (by simp))

theorem UnitCoef.ratio (hf : UnitCoef w f)
    (near : y ∈ disc w x) {a b} (h : a ∈ ratioDisc w b) :
    a * f y ∈ ratioDisc w (b * f x) := by
  rw [disc_ratio, bend_mul _ (hf.unit _)]
  rw [disc_ratio] at h
  exact hf.scale le_rfl near ((bend_price b).mono (by simp)) h

theorem UnitCoef.inv [ArcTheory] (hf : UnitCoef w f) :
    UnitCoef w (fun x => (f x)⁻¹) where
  wide := hf.wide.inv hf.unit
  lip le x y h := by
    rw [inv_sub_inv (hf.unit _).low.ne_zero (hf.unit _).low.ne_zero, ← neg_sub]
    simpa using (hf.lip le h).neg.div ((hf.unit y).mul (hf.unit x)).low
  unit x := by simpa using (hf.unit x).inv

end

variable [Request] [Design] [Forecast]

abbrev inv (s : Stage) := fun x => (s.ξ x)⁻¹

abbrev deriv (s : Stage) := fun x => difZ s.ξ x 1

structure Gauge (s : Stage) : Prop where
  direct : UnitCoef s.bandN s.ξ
  reverse : UnitCoef s.bandN (inv s)
  slope : Coef s.bandN (deriv s)
  small : Price 0 (deriv s)
  angle : Coef s.bandN s.W
  even : Function.Even s.ξ
  geometry : s.Geometry (s.fy s.geom)
  valid : s.toPlane.Valid s.bandN

variable {s : Stage}

theorem gauge [PlaneTheory] [ArcTheory] [TransferTheory] [FilterTheory]
    (hs : s.Valid) : Gauge s := by
  have p : s.toPlane.Valid (s.fy s.geom) := hs.frame.plane
  have b := PlaneTheory.bounds p
  have c := PlaneTheory.calculus p
  have le : s.fy s.geom ≤ s.bandN := by eprice [s.weight_pos]
  have tiny (x) : Price 0 (deriv s x) := (b.ξ.dif x).price
  have d : UnitCoef s.bandN s.ξ :=
    ⟨of_dif (p.ξ_reg.uniform.mono' le) tiny, fun x => (b.ξ_unit x).exactPrice⟩
  refine ⟨d, d.inv, of_dif (d.wide.difZ_dir _) ?_, tiny,
    of_dif (c.W_uniform.mono' le) ?_, p.ξ_reg.even, PlaneTheory.geometry p, p.weakenField le⟩
  · intro x
    rw [eq_sub_of_add_eq (p.center x)]
    exact (b.f.value x).price.sub
      (by simpa using (b.k.value x).price.mul (d.unit x).price)
  · intro x
    rw [c.W_dif, one_div]
    simpa only [neg_zero, add_zero] using Price.sub
      (by simpa using ((b.A_unit x).pow 2).inv.price)
      ((b.f.value x).price.mul (d.unit x).price)

namespace Gauge
variable (g : Gauge s)
include g

theorem ne (x) : s.ξ x ≠ 0 := (g.direct.unit x).low.ne_zero

theorem twig_price (x) : Price 0 (s.twig x) := by
  simpa using! (g.small.apply x).mul (g.direct.unit x).price

theorem twig : Coef s.bandN (s.twig) :=
  g.slope.mul g.small g.direct.toCoef (fun x => (g.direct.unit x).price)

theorem branch : Coef s.bandN s.bough :=
  g.twig.add g.angle

theorem garth_mul {x t : K} : x * s.ξ t ∈ s.garth ↔ x ∈ s.garth := by
  rw [garth_bend, bend_mul _ (g.direct.unit _), ← garth_bend]

variable {A : Type} [Arcs A] {f : K4 → A}

private theorem slice {x u : K} {p r}
    (h : s.LitAt (x * inv s u) r f)
    (le : s.bandN ≤ p) (range : r - p ≤ bend x) :
    Hol (onSlice f) (disc p x ×ˢ disc p u) := by
  have eq : onSlice f = fun z => f (s.nook (z.1 * inv s z.2, z.2)) := by
    funext z
    simp [Stage.nook, onSlice, inv, g.ne]
  rw [eq]
  refine (h u).comp (.pair (.mul (.fst .id) ((g.reverse.wide.hol u).comp (.snd .id)
    (fun _ h => disc_anti le h.2))) (.snd .id)) fun z hz => ⟨?_, disc_anti le hz.2⟩
  exact g.reverse.scale le hz.2 ((bend_price x).mono range)
    (disc_anti (sub_nonpos.mp (range.trans (bend_nonpos x))) hz.1)

theorem edge {x : K} (hg : x ∈ s.garth) (on : Price 0 x ∨ ¬ Price (-s.pitchR) x)
    {Z : Set K} (soft : ∀ d r, d ∈ s.garth → s.Rad Z d r → s.LitAt d r f) (u) :
    Hol (onSlice f) (disc s.bandN x ×ˢ disc s.bandN u) := by
  let y := x * inv s u
  have yy : bend y = bend x := bend_mul _ (g.reverse.unit _)
  have g' : y ∈ s.garth := by rwa [garth_bend, yy, ← garth_bend]
  have on' : Price 0 y ∨ ¬ Price (-s.pitchR) y := by
    have np : -s.pitchR ≤ 0 := by eprice [s.weight_pos]
    rwa [bend_iff le_rfl, bend_iff np, yy, ← bend_iff le_rfl, ← bend_iff np]
  exact g.slice (soft _ _ g' (rad_edge g' on')) le_rfl (by rw [yy]; simp)

theorem shell
    (h : ∀ x ∈ s.garth, ∀ u, Hol (onSlice f) (disc s.sill x ×ˢ disc s.bandN u))
    {d r} (hg : d ∈ s.garth) (le : s.sill ≤ r) :
    s.LitAt d r f := by
  intro u
  have py : Price (s.sill - s.bandN) d := (garth_iff.mp hg).mono (by eprice [s.weight_pos])
  change Hol (fun z : K × K => onSlice f (z.1 * s.ξ z.2, z.2)) _
  refine (h (d * s.ξ u) (g.garth_mul.mpr hg) u).comp (.pair
    (.mul (.fst .id) ((g.direct.wide.hol u).comp (.snd .id) (fun _ h => h.2))) (.snd .id))
    fun z hz => ⟨?_, hz.2⟩
  exact g.direct.scale le_rfl hz.2 py (disc_anti le hz.1)

theorem full [Zero A]
    (supp : ∀ x, f x ≠ 0 → x 2 ∈ s.garth)
    {Z : Set K} (soft : ∀ d r, d ∈ s.garth → s.Rad Z d r → s.LitAt d r f)
    {d r} (h : s.Rad Z d r) : s.LitAt d r f := by
  by_cases hg : d ∈ s.garth
  · exact soft _ _ hg h
  intro u
  refine (Hol.const 0).congr ?_
  intro z hz
  by_contra n
  have mem : z.1 ∈ s.garth := g.garth_mul.mp (supp (s.nook z) (Ne.symm n))
  exact hg (garth_bend.mpr ((garth_bend.mp mem).trans_eq (bend_disc h hz.1)))

omit g [Arcs A] in
theorem read [SMul KC A] {l} (flo : Flo l f) (y t : K) (x : K4)
    (hx : x 2 = y * s.ξ t) (ht : x 3 = t) :
    f x = ph l (x 0) (x 1) 0 • f (s.nook (y, t)) := by
  rw [← flo _ _ _ _ IntK.zero]
  congr 1
  ext i; fin_cases i <;> simp [Stage.nook, section4, shift4, hx, ht]

open Set

/-- Differentiating on tilted boxes. Use translated copies, with
sufficiently tiny increments that we stay in the same box. -/
theorem diff [ArcTheory] [ElemTheory] {d r} {f : K4 → KC} {l}
    (flo : Flo l f) (hf : s.LitAt d r f) (i) :
    s.LitAt d r (Cal.D i f) := by
  intro u
  let B := disc r d ×ˢ disc s.bandN u
  let v : K4 := Pi.single i 1
  let wave := fun e => ph l (e * v 0) (e * v 1) 0
  have pv (j) : Price 0 (v j) := by
    unfold v; rw [Pi.single_apply]
    split
    · exact .one
    exact .zero
  have hw : HolAt wave 0 := HolAt.comp ⟨_, hol_phase _⟩
    (.add (.add (.mul (.const _) (.mul .id (.const _)))
      (.mul (.const _) (.mul .id (.const _)))) (.const _))
  obtain ⟨p, hp⟩ := hw
  obtain ⟨q, pq, wq, dq⟩ : ∃ q, p ≤ q ∧ s.bandN ≤ q ∧ r - q ≤ bend d :=
    ⟨max (max p s.bandN) (r - bend d), le_max_of_le_left (le_max_left ..),
      le_max_of_le_left (le_max_right ..), sub_le_comm.mpr (le_max_right ..)⟩
  let S := B ×ˢ disc q (0 : K)
  let T := fun z : (K × K) × K => z.1.2 + z.2 * v 3
  let X := fun z : (K × K) × K => (z.1.1 * s.ξ z.1.2 + z.2 * v 2) * inv s (T z)
  have high {z} (hz : z ∈ S) (j) : High q (z.2 * v j) := by
    simpa using (mem_disc.mp hz.2).mul_price (pv j)
  have t_maps {z} (hz : z ∈ S) : T z ∈ disc q z.1.2 := by
    simpa [T, mem_disc] using high hz 3
  have maps : MapsTo (fun z => (X z, T z)) S B := by
    intro z hz
    refine ⟨?_, disc_subset hz.1.2 (disc_anti wq (t_maps hz))⟩
    have eq : d * s.ξ z.1.2 * inv s z.1.2 = d := by simp [inv, g.ne]
    rw [← eq]
    apply g.reverse.scale wq (t_maps hz)
      (by simpa using ((bend_price d).mono dq).mul (g.direct.unit _).price)
    rw [mem_disc, add_sub_right_comm, ← sub_mul]
    refine High.add ?_ ((high hz 2).mono (sub_nonpos.mp (dq.trans (bend_nonpos _))))
    simpa using (mem_disc.mp hz.1.1).mul_price (g.direct.unit z.1.2).price
  have ht : Hol T S := .add (.snd (.fst .id)) (.mul (.snd .id) (.const _))
  have hx : Hol X S := .mul (.add
      (.mul (.fst (.fst .id)) ((g.direct.wide.hol u).comp (.snd (.fst .id)) (fun _ h => h.1.2)))
      (.mul (.snd .id) (.const _)))
    ((g.reverse.wide.hol u).comp ht (fun _ h => (maps h).2))
  let F := fun z : (K × K) × K => f (s.nook z.1 + z.2 • v)
  have hf' : Hol F S := by
    refine ((hp.comp (.snd .id) (fun _ h => disc_anti pq h.2)).mul
      ((hf u).comp (hx.pair ht) maps)).congr ?_
    intro z hz
    have e := read (s := s) flo (X z) (T z) (s.nook z.1 + z.2 • v)
      (by simp [Stage.nook, section4, X, inv, g.ne]) rfl
    symm
    simpa [F, Stage.nook, section4, wave] using e
  refine ((hf'.hol_difZ_const (.prod (.prod (.disc ..) (.disc ..)) (.disc ..)) (0, 1)).comp
    (.pair .id (.const 0)) (fun _ h => ⟨h, mem_disc_self ..⟩)).congr ?_
  intro z hz
  change difZ F (z, 0) (0, 1) = difZ f (s.nook z) v
  rw [← difZ_line]
  simpa [F] using (difZ_line (x := s.nook z) (v := v) (f := f))

end Gauge

/-! ## Geometry of energetic radii

A well-separated label meets radial discs of the hard band's own
relative widths wherever it is active. Only a mild condition on
pitch separation is needed, and that only in case of reduced axial
frequency.
-/

variable {Z : Set K} {l l' : Label} {x y d : K}

structure Spaced (s : Stage) (Z : Set K) (l : Label) : Prop where
  audible : s.Audible l
  anchor : ∃ z ∈ Z, Price 0 (l.pitch - z)
  space : ¬ Low (-s.bandN) l.q → ∀ z ∈ Z,
    Price (-s.bandN) (l.pitch - z) → Price 0 (l.pitch - z)

/-- Soft/hard pitch conditions. -/
structure Ready (s : Stage) (Z : Set K) (l : Label) : Prop where
  soft : l.q = 0 → Price (-skirt s.toParams) l.b
  hard : l.q ≠ 0 → Spaced s Z l

omit [Request] [Design] [Forecast] in
private theorem left {p} (h : Price p (x - y)) (k : Price p y) : Price p x :=
  sub_add_cancel x y ▸ h.add k

omit [Request] [Design] [Forecast] in
private theorem from_sq {q : K} {p v : ℝ} (hx : Price p (q * x ^ 2)) (hv : Low v q) :
    Price ((p - v) / 2) x := by
  by_cases h : x = 0
  · exact h ▸ Price.zero
  obtain ⟨r, e⟩ := exists_exact h
  exact e.price.mono (by eprice [hx.le (hv.mul (e.pow 2).low)])

private theorem soft_energy (h : l.q = 0) : s.Energy l d := by
  rw [Energy, h, zero_mul]; exact .zero

private theorem top_energy (h : Low (-s.bandN) l.q) (e : s.Energy l d) :
    Price 0 (d - l.pitch) := by simpa using from_sq e h

namespace Spaced
variable (a : Spaced s Z l)
include a

private theorem extent (e : s.Energy l d) : Price (-s.bandN / 2) (d - l.pitch) := by
  simpa using from_sq e a.audible.low

theorem near (e : s.Energy l d) : Price (-s.pitchR) d :=
  left ((a.extent e).mono (by eprice [s.weight_pos])) a.audible.pitch

theorem garth (e : s.Energy l d) : d ∈ s.garth :=
  garth_iff.mpr ((a.near e).mono (by eprice [s.weight_pos]))

private theorem relay (h : ¬ Low (-s.bandN) l.q) (b : Spaced s Z l')
    (p : Price (-s.bandN) (l.pitch - l'.pitch)) : Price 0 (l.pitch - l'.pitch) :=
  let ⟨z, hz, q⟩ := b.anchor
  (a.space h z hz (p.sub_trans (q.mono (by eprice [s.weight_pos])))).sub_trans q.sub_symm

private theorem site_le (e : s.Energy l d) (z : K) (hz : z ∈ Z) :
    bend (d - z) ≤ bend (d - l.pitch) := by
  by_cases h : Low (-s.bandN) l.q
  · rw [bend_zero (top_energy h e)]
    exact bend_nonpos _
  rcases le_total (bend (d - z)) (-s.bandN / 2) with l₁ | l₁
  · exact l₁.trans (lower (a.extent e) (by eprice [s.weight_pos]))
  apply le_of_eq
  apply bend_close
  rw [sub_sub_sub_cancel_left]
  exact a.space h z hz (((a.extent e).sub_symm.sub_trans
    ((bend_price _).mono l₁)).mono (by eprice [s.weight_pos]))

theorem radius (e : s.Energy l d) {r} :
    s.Rad Z d r ↔ s.bandN + bend (d - l.pitch) ≤ r := by
  constructor
  · intro rad
    obtain ⟨z, hz, p⟩ := a.anchor
    have eq : bend (d - z) = bend (d - l.pitch) :=
      bend_close (by rwa [sub_sub_sub_cancel_left])
    eprice [low_iff.mp (rad.site (a.near e) z hz), eq]
  intro le
  have cost : s.bandN / 2 ≤ r := by
    have b := lower (a.extent e) (by eprice [s.weight_pos])
    eprice [le, b]
  exact ⟨cost.trans' (by eprice [s.weight_pos]),
    low_iff.mpr ((bend_nonpos _).trans (by eprice [s.weight_pos, cost])),
    fun _ z hz => low_iff.mpr ((a.site_le e z hz).trans (by eprice [le]))⟩

end Spaced

abbrev slope (l : Label) (y : K) := l.b - l.q * y
abbrev rem (l : Label) (y : K) := l.q * y ^ 2 / 2 - l.b * y + strut l

omit [Request] [Design] [Forecast] in
private theorem slope_eq (h : l.q ≠ 0) (y) : slope l y = -(l.q * (y - l.pitch)) := by
  unfold slope Label.pitch
  field_simp; ring

omit [Request] [Design] [Forecast] in
private theorem rem_eq (h : l.q ≠ 0) (y) : rem l y = l.q * (y - l.pitch) ^ 2 / 2 := by
  unfold rem strut Label.pitch
  field_simp; ring

abbrev Active (s : Stage) (l : Label) (d : K) :=
  Price (-s.bandN) (slope l d)

private theorem Active.extent (h : Active s l d) {p} (hv : Low p l.q) :
    Price (-s.bandN - p) (d - l.pitch) := by
  rw [Active, slope_eq hv.ne_zero] at h
  simpa [mul_div_cancel_left₀ _ hv.ne_zero] using h.neg.div hv

private theorem Active.add (h : Active s l d) (k : Active s l' d) :
    Active s (l + l') d := by
  change Price _ (l.b + l'.b - (l.q + l'.q) * d)
  rw [add_mul, add_sub_add_comm]
  exact Price.add h k

private theorem Spaced.overlap (a : Spaced s Z l) (b : Spaced s Z l')
    (e : Active s l d) (e' : Active s l' d) :
    Price 0 (l.pitch - l'.pitch) := by
  have p := (e.extent a.audible.low).sub_symm.sub_trans (e'.extent b.audible.low)
  rw [sub_zero] at p
  by_cases h : Low (-s.bandN) l.q
  · by_cases k : Low (-s.bandN) l'.q
    · simpa using (e.extent h).sub_symm.sub_trans (e'.extent k)
    exact (b.relay k a p.sub_symm).sub_symm
  exact a.relay h b p

namespace Ready
variable (a : Ready s Z l)
include a

theorem top : Price (-s.bandN) l.q := by
  by_cases h : l.q = 0
  · rw [h]; exact .zero
  exact (a.hard h).audible.top

private theorem offset (e : s.Energy l d) {p} (hp : p ≤ 0) (near : Price p (y - d)) :
    Price (-s.bandN + p) (l.q * (y - l.pitch)) ∧
    Price (-s.bandN + 2 * p) (l.q * (y - l.pitch) ^ 2) := by
  by_cases h : l.q = 0
  · rw [h, zero_mul, zero_mul]; exact ⟨.zero, .zero⟩
  obtain ⟨v, k⟩ := exists_exact h
  have le := a.top.le k.low
  have py : Price ((-s.bandN - v) / 2 + p) (y - l.pitch) :=
    (near.mono (by eprice [le])).sub_trans ((from_sq e k.low).mono (by eprice [hp]))
  exact ⟨(k.price.mul py).mono (by eprice [le]),
    (k.price.mul (py.pow 2)).mono (by eprice [])⟩

private theorem soft_bounds (h : l.q = 0) (hy : y ∈ s.garth) :
    Price (-skirt s.toParams) (slope l y) ∧ Price 0 (rem l y) := by
  simp only [slope, rem, strut, h, zero_mul, zero_div, add_zero, zero_sub, sub_zero]
  exact ⟨a.soft h, by simpa using ((a.soft h).mul (garth_iff.mp hy)).neg⟩

private theorem bounds (e : s.Energy l d) {p} (hp : p ≤ 0)
    (hy : y ∈ s.garth) (near : Price p (y - d)) :
    Price (-s.bandN + p) (slope l y) ∧ Price (-s.bandN + 2 * p) (rem l y) := by
  by_cases h : l.q = 0
  · obtain ⟨x, y⟩ := a.soft_bounds h hy
    exact ⟨x.mono (by eprice [s.weight_pos, hp]), y.mono (by eprice [s.weight_pos, hp])⟩
  rw [slope_eq h, rem_eq h]
  have two : Low 0 (2 : K) := by
    simpa only [map_ofNat] using (ExactPrice.real (c := 2) (by norm_num)).low
  obtain ⟨x, y⟩ := a.offset e hp near
  exact ⟨x.neg, by simpa using y.div two⟩

private theorem rem_bound (e : s.Energy l d) (hy : d ∈ s.garth) :
    Price (-s.bandN) (rem l d) := by
  simpa using (a.bounds e (p := 0) le_rfl hy (by rw [sub_self]; exact .zero)).2

private theorem move (e : s.Energy l d) (near : l.q ≠ 0 → Price 0 (l.pitch - y)) :
    Price (-s.bandN) (l.q * (d - y) ^ 2) := by
  by_cases h : l.q = 0
  · rw [h, zero_mul]; exact .zero
  simpa using (a.offset (y := d - y + l.pitch) e (p := 0) le_rfl
    (by convert near h using 1; abel)).2

private theorem active (e : s.Energy l d) : Active s l d := by
  by_cases h : l.q = 0
  · simpa [Active, slope, h] using (a.soft h).mono (show -s.bandN ≤ _ by eprice [s.weight_pos])
  simpa using (a.bounds e (p := 0) le_rfl ((a.hard h).garth e) (by rw [sub_self]; exact .zero)).1

theorem energy_add (b : Ready s Z l') (c : Ready s Z (l + l'))
    (e : s.Energy l d) (e' : s.Energy l' d) :
    s.Energy (l + l') d := by
  by_cases h : (l + l').q = 0
  · exact soft_energy h
  rw [Energy, show (l + l').q = l.q + l'.q from rfl, add_mul]
  have u := a.active e
  have v := b.active e'
  exact (a.move e (fun g => (a.hard g).overlap (c.hard h) u (u.add v))).add
    (b.move e' (fun g => (b.hard g).overlap (c.hard h) v (u.add v)))

theorem interference (b : Ready s Z l') (c : Ready s Z (l + l'))
    (e : s.Energy l d) (e' : s.Energy l' d) (sum : s.Energy (l + l') d) :
    Price (-s.bandN) (strut (l + l') - strut l - strut l') := by
  have hq : (l + l').q = l.q + l'.q := rfl
  by_cases g : d ∈ s.garth
  · have hb : (l + l').b = l.b + l'.b := rfl
    rw [show strut (l + l') - strut l - strut l' = rem (l + l') d - rem l d - rem l' d by
      unfold rem; rw [hq, hb]; ring]
    exact ((c.rem_bound sum g).sub (a.rem_bound e g)).sub (b.rem_bound e' g)
  have h : l.q = 0 := by_contra fun n => g ((a.hard n).garth e)
  have k : l'.q = 0 := by_contra fun n => g ((b.hard n).garth e')
  simp [strut, hq, h, k]

end Ready

/-! ## The common phase convention -/

variable {f : K4 → KC}

private theorem active {z} : s.sparedSlice l f z ≠ 0 ↔ f (s.nook z) ≠ 0 := by
  simp [Stage.sparedSlice, KC.phase_ne_zero]

private abbrev translated (s : Stage) (l : Label) (y) (X : K4) :=
  l.q * X 1 + slope l y * X 0 + slope l y * X 2 * deriv s (X 3) -
    rem l y * s.bough (X 3)

private theorem translate (fl : Flo l f) {X : K4}
    (hx : X 2 = (d - y) * s.ξ (X 3)) :
    s.centered y f X =
      KC.phase (translated s l y X) * s.sparedSlice l f (d, X 3) := by
  have eq : (s.site y X) 2 = d * s.ξ (X 3) := by
    change X 2 + _ = _; rw [hx]; ring
  rw [Plane.centered, Gauge.read fl d _ _ eq rfl, smul_eq_mul, ph,
    Stage.sparedSlice, ← mul_assoc (KC.phase (translated s l y X)), ← KC.phase_add]
  congr 2
  unfold translated scar Plane.bough Plane.twig rem slope deriv
  simp only [Plane.site, Plane.getFour, hx]; ring

private theorem meridian (fl : Flo l f) (h : l.q ≠ 0) {x t}
    (hx : x = (d - l.pitch) * s.ξ t) :
    onSlice (s.centered l.pitch f) (x, t) = s.sparedSlice l f (d, t) := by
  have zero : translated s l l.pitch (section4 x t) = 0 := by
    simp [translated, slope_eq h, rem_eq h, section4]
  simpa [zero] using! translate fl (X := section4 x t) hx

omit [Request] [Design] [Forecast] in
private theorem hol_active {A : Type} [Arcs A] {F : A → KC} {S : Set A}
    (h : ∀ z ∈ S, F z ≠ 0 → Hol F S) : Hol F S := by
  by_cases b : ∃ z ∈ S, F z ≠ 0
  · obtain ⟨z, hz, n⟩ := b; exact h z hz n
  push Not at b
  exact (Hol.const 0).congr (fun z hz => (b z hz).symm)

/-! ## Hard equivalence -/

namespace Gauge
variable (g : Gauge s)
include g

theorem short {A : Type} [Zero A] {F : K4 → A} (h : l.q ≠ 0)
    (w : Within s.bandN l.q (s.centered l.pitch F)) : Short F := by
  obtain ⟨v, e⟩ := exists_exact h
  refine ⟨min ((-s.bandN - v) / 2) (bend l.pitch), ?_⟩
  intro X n
  have p := from_sq (w (s.site (-l.pitch) X)
    (by simpa [Plane.centered, Plane.site_site, Plane.site_zero])) e.low
  apply left (y := l.pitch * s.ξ (X 3))
  · rw [sub_eq_add_neg (X 2), ← neg_mul l.pitch]
    exact p.mono (min_le_left ..)
  · exact ((bend_price _).mul (g.direct.unit _).price).mono (by simp)

private theorem point (x y t) :
    x = (x * inv s t + y - y) * s.ξ t := by simp [inv, g.ne]

private theorem scale_energy {t} (hx : x = (d - l.pitch) * s.ξ t) :
    Price (-s.bandN) (l.q * x ^ 2) ↔ s.Energy l d := by
  rw [hx, mul_pow, ← mul_assoc, Energy]
  have e : ExactPrice 0 (s.ξ t ^ 2) := by simpa using (g.direct.unit t).pow 2
  constructor
  · intro h; simpa [e.low.ne_zero, g.ne] using h.div e.low
  · intro h; simpa using h.mul e.price

private theorem at_nook (k : s.Spared Z l f)
    {t} (n : f (s.nook (d, t)) ≠ 0) : s.Energy l d := by
  simpa [Stage.nook, section4, g.ne] using k.energy _ n

private theorem within (fl : Flo l f) (k : s.Spared Z l f) :
    Within s.bandN l.q (s.centered l.pitch f) := by
  intro X n
  have eq := g.point (X 2) l.pitch (X 3)
  rw [translate fl eq, mul_ne_zero_iff, active] at n
  exact (g.scale_energy eq).mpr (g.at_nook k n.2)

private theorem from_hard (a : Spaced s Z l) (k : s.hard l f) :
    s.Spared Z l f := by
  have h := a.audible.low.ne_zero
  have pitch (d t) := meridian k.flo h (s := s) (d := d) (t := t) rfl
  have en (d t) (n : f (s.nook (d, t)) ≠ 0) : s.Energy l d :=
    (g.scale_energy (t := t) rfl).mp
      (k.within (section4 _ t) ((pitch d t).trans_ne (active.mpr n)))
  refine ⟨?_, ?_⟩
  · intro X n
    have e : X 2 = (X 2 / s.ξ (X 3)) * s.ξ (X 3) := by simp [g.ne]
    rw [read (s := s) k.flo _ _ _ e rfl, smul_eq_mul, mul_ne_zero_iff] at n
    exact en _ _ n.2
  intro d r _ rad t
  apply hol_active
  rintro ⟨b, u⟩ hu n
  have le := (a.radius (en b u (active.mp n))).mp (rad_disc rad hu.1)
  rw [← disc_eq hu.1]
  refine ((k.hol ((b - l.pitch) * s.ξ t) t).comp (.pair
    (.mul (.sub (.fst .id) (.const _)) ((g.direct.wide.hol t).comp (.snd .id) (fun _ h => h.2)))
    (.snd .id)) ?_).congr (fun z _ => pitch _ _)
  intro z hz
  refine ⟨g.direct.ratio hz.2 ?_, hz.2⟩
  rw [disc_ratio, mem_disc, sub_sub_sub_cancel_right]
  exact (mem_disc.mp hz.1).mono le

omit g in
private theorem ratio_eq (hy : y ∈ ratioDisc s.bandN x) :
    ratioDisc s.bandN y = ratioDisc s.bandN x := by
  rw [disc_ratio] at hy
  rw [disc_ratio, disc_ratio,
    bend_eq ((mem_disc.mp hy).mono (by eprice [s.weight_pos])), disc_eq hy]

private theorem to_hard (a : Spaced s Z l) (reg : Reg f) (fl : Flo l f)
    (k : s.Spared Z l f) : s.hard l f := by
  have h := a.audible.low.ne_zero
  have pitch (x t) := meridian fl h (g.point x l.pitch t)
  have w := g.within fl k
  refine ⟨⟨reg, g.short h w, fl⟩, w, ?_⟩
  intro x t
  apply hol_active
  rintro ⟨b, u⟩ hu n
  rw [← ratio_eq hu.1, ← disc_eq hu.2]
  rw [pitch, active] at n
  have e := g.at_nook k n
  refine ((k.hol (a.garth e) ((a.radius e).mpr le_rfl) u).comp (.pair
    (.add (.mul (.fst .id) ((g.reverse.wide.hol u).comp (.snd .id) (fun _ h => h.2))) (.const _))
    (.snd .id)) ?_).congr (fun z _ => (pitch _ _).symm)
  intro z hz
  refine ⟨?_, hz.2⟩
  rw [add_sub_cancel_right, mem_disc, add_sub_add_right_eq_sub, ← mem_disc, ← disc_ratio]
  exact g.reverse.ratio hz.2 hz.1

variable [ElemTheory]

omit g [Request] [Design] [Forecast] in
private theorem twist {A : Type} [Arcs A] {S : Set A} {p : A → K} {c}
    (hp : Hol p S) (near : ∀ z ∈ S, High 0 (p z - c)) (F : A → KC) :
    Hol (fun z => KC.phase (-p z) * F z) S ↔ Hol F S := by
  constructor
  · intro h
    refine (((hol_phase c).comp hp (fun z hz => near z hz)).mul h).congr ?_
    intro z _
    simp [← mul_assoc, ← KC.phase_add]
  intro h
  refine ((hol_phase (-c)).comp hp.neg ?_).mul h
  intro z hz
  simpa only [mem_disc, neg_sub'] using (near z hz).neg

private theorem soft_box (a : Ready s Z l) (h : l.q = 0)
    {r} (hd : d ∈ s.garth) (rad : s.Rad Z d r) (t) :
    Hol (s.sparedSlice l f) (disc r d ×ˢ disc s.bandN t) ↔
    Hol (f ∘ s.nook) (disc r d ×ˢ disc s.bandN t) := by
  have eq (d t) : s.scar l 0 0 d t = l.b * (d * s.twig t) := by
    simp [scar, strut, h, mul_assoc]
  unfold Stage.sparedSlice
  simp_rw [eq]
  refine twist (c := l.b * (d * s.twig t)) (.mul (.const _) (.mul (.fst .id)
    ((g.twig.wide.hol t).comp (.snd .id) (fun _ h => h.2)))) ?_ (f ∘ s.nook)
  intro z hz
  rw [← mul_sub]
  have le : skirt s.toParams ≤ r := by
    eprice [s.weight_pos, garth_bend.mp hd, low_iff.mp rad.far]
  have high := diff_mul ((mem_disc.mp hz.1).mono le) (g.twig_price _)
    (garth_iff.mp hd) (g.twig.lip le_rfl hz.2) (by eprice [s.weight_pos])
  simpa using (a.soft h).mul_high high

theorem stable (a : Ready s Z l) (hf : s.Lit Z l f) : s.Spared Z l f := by
  by_cases h : l.q = 0
  · exact ⟨fun _ _ => soft_energy h, fun hd rad t =>
      (g.soft_box a h hd rad t).mpr (hf.soft h _ _ hd rad t)⟩
  exact g.from_hard (a.hard h) (hf.hard h)

theorem lit (a : Ready s Z l) (reg : Reg f) (fl : Flo l f)
    (k : s.Spared Z l f) : s.Lit Z l f :=
  ⟨reg, fl, fun h => g.to_hard (a.hard h) reg fl k,
    fun h _ _ hd rad t => (g.soft_box a h hd rad t).mp (k.hol hd rad t)⟩

/-! ## The product

Phases need not match exactly. But interference estimates ensure
variation of the defect stays holomorphic on all the boxes in question.
-/

theorem stable_mul {f' : K4 → KC}
    (k : s.Spared Z l f) (k' : s.Spared Z l' f')
    (add : ∀ d, s.Energy l d → s.Energy l' d → s.Energy (l + l') d)
    (defect : Price (-s.bandN) (strut (l + l') - strut l - strut l')) :
    s.Spared Z (l + l') (fun X => f X * f' X) := by
  refine ⟨?_, ?_⟩
  · intro X n
    obtain ⟨u, v⟩ := mul_ne_zero_iff.mp n
    exact add _ (k.energy _ u) (k'.energy _ v)
  intro d r hd rad t
  let c := strut (l + l') - strut l - strut l'
  have w : Hol (fun t => KC.phase (c * s.bough t)) (disc s.bandN t) := by
    refine (hol_phase (c * s.bough t)).comp (.mul (.const _) (g.branch.wide.hol t)) ?_
    intro u hu
    rw [mem_disc, ← mul_sub]
    simpa using defect.mul_high (g.branch.lip le_rfl hu)
  refine ((w.comp (.snd .id) (fun _ h => h.2)).mul
    ((k.hol hd rad t).mul (k'.hol hd rad t))).congr ?_
  intro z _
  simp only [Stage.sparedSlice]
  rw [mul_mul_mul_comm _ (f _), ← mul_assoc, ← KC.phase_add, ← KC.phase_add]
  unfold scar c
  rw [show (l + l').b = l.b + l'.b from rfl]; congr 2; ring

/-! ## Widths seen from translated charts -/

private abbrev addr (s : Stage) (y : K) (X : K4) :=
  X 2 * inv s (X 3) + y

variable {X : K4}

omit [ElemTheory] in
private theorem look (fl : Flo l f) :
    s.centered y f X = KC.phase (translated s l y X) *
      s.sparedSlice l f (addr s y X, X 3) :=
  translate fl (g.point (X 2) y (X 3))

omit [ElemTheory] in
private theorem center_energy (fl : Flo l f) (k : s.Spared Z l f)
    (n : s.centered y f X ≠ 0) : s.Energy l (addr s y X) := by
  rw [g.look fl, mul_ne_zero_iff, active] at n
  exact g.at_nook k n.2

omit [ElemTheory] in
theorem near (a : Spaced s Z l) (k : s.Spared Z l f)
    (n : f X ≠ 0) : Price (-s.pitchR) (X 2) := by
  have px := a.near (k.energy _ n)
  simpa [g.ne] using px.mul (g.direct.unit (X 3)).price

variable {p r : ℝ}

private theorem phase (le : s.bandN ≤ p) (hq : Price (-p) l.q)
    (hb : Price (-p) (BarkProof.slope l y))
    (hx : Price (-p) (BarkProof.slope l y * X 2))
    (hr : Price (-p) (rem l y)) :
    Hol (fun X => KC.phase (translated s l y X)) (disc p X) := by
  have go : Set.MapsTo (fun Y : K4 => Y 3) (disc p X) (disc s.bandN (X 3)) :=
    fun _ h => disc_anti le ((mem_disc.mp h).apply _)
  have w : Hol (translated s l y) (disc p X) :=
    .sub (.add (.add (.mul (.const _) (.apply .id _)) (.mul (.const _) (.apply .id _)))
        (.mul (.mul (.const _) (.apply .id _)) ((g.slope.wide.hol _).comp (.apply .id _) go)))
      (.mul (.const _) ((g.branch.wide.hol _).comp (.apply .id _) go))
  refine (hol_phase (translated s l y X)).comp w ?_
  intro Y h
  have e (i) : High p (Y i - X i) := (mem_disc.mp h).apply _
  have t : Y 3 ∈ disc p (X 3) := e _
  unfold translated
  rw [mem_disc, sub_sub_sub_comm, add_sub_add_comm, add_sub_add_comm,
    ← mul_sub, ← mul_sub, ← mul_sub (rem ..)]
  apply High.sub
  · refine High.add (High.add ?_ ?_) ?_
    · simpa using hq.mul_high (e 1)
    · simpa using hb.mul_high (e 0)
    · refine diff_mul ?_ (g.small.apply _) hx (g.slope.lip le t) (by simp)
      rw [← mul_sub]
      simpa using hb.mul_high (e 2)
  · simpa using hr.mul_high (g.branch.lip le t)

omit [ElemTheory] in
private theorem addr_price :
    Price (bend (X 2)) (addr s y X - y) := by
  simpa [addr] using (bend_price (X 2)).mul (g.reverse.unit (X 3)).price

private theorem local_hol
    (a : Ready s Z l) (fl : Flo l f) (k : s.Spared Z l f) (n : s.centered y f X ≠ 0)
    (le : s.bandN ≤ p) (hy : y ∈ s.garth) (hx : X 2 ∈ s.garth)
    (reach : l.q ≠ 0 → s.bandN - p ≤ 2 * bend (X 2))
    (rad : s.Rad Z (addr s y X) r) (range : r - p ≤ bend (X 2)) :
    Hol (s.centered y f) (disc p X) := by
  have lo := garth_bend.mp hx
  have hi := bend_nonpos (X 2)
  have q := a.top.mono (neg_le_neg le)
  have w : Hol (fun X => KC.phase (translated s l y X)) (disc p X) := by
    by_cases h : l.q = 0
    · obtain ⟨b, c⟩ := a.soft_bounds h hy
      exact g.phase le q (b.mono (by eprice [s.weight_pos, le]))
        ((b.mul (bend_price _)).mono (by eprice [s.weight_pos, le, lo]))
        (c.mono (by eprice [s.weight_pos, le]))
    obtain ⟨b, c⟩ := a.bounds (g.center_energy fl k n) hi hy g.addr_price.sub_symm
    exact g.phase le q (b.mono (by eprice [reach h, hi]))
      ((b.mul (bend_price _)).mono (by eprice [reach h]))
      (c.mono (by eprice [reach h]))
  have hg : addr s y X ∈ s.garth :=
    garth_iff.mpr (left (g.addr_price.mono lo) (garth_iff.mp hy))
  have hz : Hol (addr s y) (disc p X) :=
    .add (.mul (.apply .id _) ((g.reverse.wide.hol (X 3)).comp (.apply .id _)
      (fun _ h => disc_anti le ((mem_disc.mp h).apply _)))) (.const _)
  refine (w.mul ((k.hol hg rad (X 3)).comp (hz.pair (.apply .id _)) ?_)).congr
    (fun _ _ => (g.look fl).symm)
  intro Y h
  have e (i) : Y i ∈ disc p (X i) := (mem_disc.mp h).apply _
  refine ⟨?_, disc_anti le (e _)⟩
  change addr s y Y ∈ _
  rw [mem_disc, addr, addr, add_sub_add_right_eq_sub]
  exact g.reverse.scale le (e _) ((bend_price _).mono range)
    (disc_anti (sub_nonpos.mp (range.trans hi)) (e _))

theorem centered (a : Ready s Z l) (fl : Flo l f) (k : s.Spared Z l f)
    (hy : y ∈ s.garth) (hx : Price 0 (X 2)) :
    Hol (s.centered y f) (disc s.bandN X) := by
  apply hol_active
  intro B h n
  have b : Price 0 (B 2) :=
    left (((mem_disc.mp h).apply 2).price.mono (by eprice [s.weight_pos])) hx
  have hg : B 2 ∈ s.garth := garth_iff.mpr (b.mono (by eprice [s.weight_pos]))
  rw [← disc_eq h]
  exact g.local_hol a fl k n le_rfl hy hg (fun _ => by simp [bend_zero b])
    rad_full (by simp [bend_zero b])

theorem broad (a : Ready s Z l) (fl : Flo l f) (k : s.Spared Z l f)
    (hx : X 2 ∈ s.garth) : Hol f (disc s.bandR X) := by
  apply hol_active
  intro B h n
  have hb : B 2 ∈ s.garth := garth_iff.mpr (left
    (((mem_disc.mp h).apply 2).price.mono (by eprice [s.weight_pos])) (garth_iff.mp hx))
  have eq : s.centered 0 f = f := by ext1; rw [Plane.centered, Plane.site_zero]
  have n' : s.centered 0 f B ≠ 0 := by rwa [eq]
  rw [← disc_eq h, ← eq]
  have hy : 0 ∈ s.garth := garth_iff.mpr .zero
  have le : s.bandN ≤ s.bandR := by eprice [s.weight_pos]
  have np : -s.pitchR ≤ 0 := by eprice [s.weight_pos]
  by_cases b : Price (-s.pitchR) (B 2)
  · have v := lower b np
    have bs : s.bandN - s.bandR ≤ 2 * (-s.pitchR) := by eprice [s.weight_pos]
    exact g.local_hol a fl k n' le hy hb
      (fun _ => bs.trans (mul_le_mul_of_nonneg_left v zero_le_two))
      rad_full ((bs.trans (by rw [two_mul]; exact add_le_of_nonpos_left np)).trans v)
  have v : bend (addr s 0 B) = bend (B 2) := by
    rw [addr, add_zero, bend_mul _ (g.reverse.unit _)]
  exact g.local_hol a fl k n' le hy hb
    (fun u => (b (g.near (a.hard u) k n)).elim)
    (rad_edge (by rwa [garth_bend, v, ← garth_bend])
      (.inr (by rwa [bend_iff np, v, ← bend_iff np])))
    (by rw [v]; eprice [le])

end Gauge
end BarkProof

end

noncomputable section

namespace BarkProof

open ZoomCalc
open scoped ComplexConjugate

/-! ## Linear operations -/

variable [Zoom] [Request] [Design] [Forecast] {s : Stage} {Z : Set K} {l : Label}

theorem lit_matrix {ι κ : Type} [Finite ι] [Finite κ] {f : K4 → Matrix ι κ KC} :
    s.Lit Z l f ↔ ∀ i j, s.Lit Z l (fun X => f X i j) := by
  constructor
  · intro h i j
    exact ⟨h.reg.entry i j, h.flo.entry i j, fun q => (h.hard q).entry i j,
      fun q d r hg rad t => ((h.soft q d r hg rad t).apply i).apply j⟩
  · intro h
    exact ⟨.matrix (fun i j => (h i j).reg), .matrix (fun i j => (h i j).flo),
      fun q => Hard.matrix fun i j => (h i j).hard q,
      fun q d r hg rad t =>
        hol_pi_iff.mpr fun i => hol_pi_iff.mpr fun j => (h i j).soft q d r hg rad t⟩

variable {f g : K4 → KC}

theorem lit_zero : s.Lit Z l (fun _ => (0 : KC)) :=
  ⟨.zero, .zero, fun _ => Hard.zero, fun _ _ _ _ _ _ => .const 0⟩

theorem lit_add (a : s.Lit Z l f) (b : s.Lit Z l g) : s.Lit Z l (fun X => f X + g X) :=
  ⟨a.reg.add b.reg, a.flo.add b.flo, fun q => (a.hard q).add (b.hard q),
   fun q d r hg rad t => (a.soft q d r hg rad t).add (b.soft q d r hg rad t)⟩

theorem lit_smul (c : KC) (a : s.Lit Z l f) : s.Lit Z l (fun X => c * f X) :=
  ⟨a.reg.const_smul c, a.flo.const_smul c, fun q => (a.hard q).const_smul c,
    fun q d r hg rad t => .mul (.const _) (a.soft q d r hg rad t)⟩

theorem lit_star (a : s.Lit Z l f) : s.Lit Z (-l) (fun X => conj (f X)) :=
  ⟨a.reg.conjKC, a.flo.conjKC,
    fun q => (a.hard (neg_ne_zero.mp q)).conjKC, fun q d r hg rad t =>
    (a.soft (neg_eq_zero.mp q) d r hg rad t).linear (starLinearEquiv K (A := KC)).toLinearMap⟩

namespace Gauge
variable (G : Gauge s)
include G

theorem lit_rev (a : s.Lit Z l f) : s.Lit Z (-l) (fun X => f (rev X)) := by
  refine ⟨a.reg.pre_rev, a.flo.pre_rev, ?_, ?_⟩
  · intro q
    have h := a.hard (neg_ne_zero.mp q)
    have eq : s.centered (-l).pitch (fun X => f (rev X)) =
        fun X => s.centered l.pitch f (rev X) := by
      funext X
      rw [Plane.centered, Plane.centered, G.geometry.site_rev,
        show (-l).pitch = l.pitch from neg_div_neg_eq _ _]
    refine ⟨h.toProfile.pre_rev, ?_, ?_⟩
    · rw [eq]; exact fun X => h.within.neg_q (rev X)
    rw [eq]
    exact fun x t => hol_slice_rev (h.hol ..)
  intro q d r hg rad t
  refine ((a.soft (neg_eq_zero.mp q) d r hg rad (-t)).comp
    (.pair (.fst .id) (.neg (.snd .id))) ?_).congr ?_
  · intro z hz
    exact ⟨hz.1, mem_disc.mpr (by simpa only [neg_sub'] using (mem_disc.mp hz.2).neg)⟩
  · intro z _
    change f (s.nook (z.1, -z.2)) = f (rev (s.nook z))
    congr 1
    ext i; fin_cases i <;> simp [Stage.nook, rev, section4, G.even z.2]

theorem lit_integral [IntegrationTheory] {I R : Type} [Reps I R] {μ : MeasureZ I} [μ.Finite]
    {f : I → K4 → KC} (lifts : LiftsOn (Function.uncurry f) (μ.set ×ˢ Set.univ))
    (reg : Reg (fun X => ∫ᶻ i, f i X ∂μ)) (a : ∀ i ∈ μ.set, s.Lit Z l (f i)) :
    s.Lit Z l (fun X => ∫ᶻ i, f i X ∂μ) := by
  have fl := Flo.integral fun i hi => (a i hi).flo
  refine ⟨reg, fl, fun q => ?_, fun q d r hg rad t =>
    band_hol_integral lifts (v := s.nook) fun i hi => (a i hi).soft q d r hg rad t⟩
  have w := Within.integral fun i hi => ((a i hi).hard q).within
  exact ⟨⟨reg, G.short q w, fl⟩, w, fun x t =>
    band_hol_integral lifts (v := fun z : K × K => s.site l.pitch (section4 z.1 z.2))
      fun i hi => ((a i hi).hard q).hol x t⟩

variable [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]
variable [Cal.ZoomTheory] [PlaneTheory]

theorem lit_diff (a : s.Lit Z l f) (h : K4) :
    s.Lit Z l (fun X => difZ f X h) := by
  have hd i : s.Lit Z l (Cal.D i f) :=
    ⟨a.reg.D i, a.flo.D a.reg.holAt i, fun q => (a.hard q).D_site G.valid i,
      fun q d r hg rad => G.diff a.flo (a.soft q d r hg rad) _⟩
  have eq : (fun X => difZ f X h) = ∑ i, fun X => (h i : KC) * Cal.D i f X := by
    funext X
    have e : ∑ i, h i • (Pi.single i 1 : K4) = h := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [← e, (a.reg.holAt X).difZ_dir_sum, e, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(a.reg.holAt X).difZ_dir_smul, Algebra.smul_def]; rfl
  rw [eq]
  exact Finset.sum_induction _ _ (fun _ _ => lit_add) lit_zero (fun i _ => lit_smul _ (hd i))

theorem stage [IntegrationTheory] : s.Bark where
  wide _ _ := rad_full
  easing r :=
    ⟨r.sill.trans' (by eprice [s.weight_pos]), r.far.mono (by eprice [s.weight_pos])⟩
  nudge := nudge
  of_shell h _ _ := G.shell (fun _ hx _ => h _ _ hx)
  edge h q _ u hg on := G.edge hg on (h.soft q) u
  full h supp :=
    ⟨⟨h.reg, ⟨_, fun _ n => garth_iff.mp (supp _ n)⟩, h.flo⟩,
      fun q _ _ => G.full supp (h.soft q)⟩
  matrix := lit_matrix
  zero _ _ := lit_zero
  add := lit_add
  smul := lit_smul
  star := lit_star
  reversal := G.lit_rev
  diff v h := G.lit_diff h v
  integral := G.lit_integral

end Gauge

/-! ## Wrapping book geometry -/

variable {b : Book} {m n : Ink b.Wave} {δ ε d : K}

structure Lane (s : Stage) (b : Book) (m : Ink b.Wave) (δ : K) : Prop where
  sector : b.Sector s m
  seed : s.seed δ
  cap : m.card ≤ s.shelves

theorem Lane.small (x : Lane s b m δ) : m.card ≤ s.storeCap :=
  x.cap.trans (by eprice [])

theorem flip_tine : b.tine s m.flip (-δ) = -(b.tine s m δ) := by
  rw [Book.tine, Book.strand_flip, Frame.lab_neg]

theorem add_tine : b.tine s (m + n) (δ + ε) = b.tine s m δ + b.tine s n ε := by
  rw [Book.tine, Book.strand_add, Frame.lab_add]

private theorem q_tine (m : Ink b.Wave) (δ : K) :
    (b.tine s m δ).q = (s.frame.lab (b.charge m.word)).q := by
  simp [Label.q, Book.tine, Frame.lab, Book.strand]

private theorem axial (h : (b.tine s m δ).q ≠ 0) : (b.charge m.word).2 ≠ 0 :=
  fun g => h (by rw [q_tine]; simp [Frame.lab, Label.q, g])

structure Roads (s : Stage) (b : Book) : Prop where
  hs : s.Valid
  hb : b.Valid s

namespace Roads
variable [BookTheory] (R : Roads s b)
include R

theorem laws : b.Laws s := R.hb.laws R.hs

private theorem shift (x : Lane s b m δ) (h : (b.charge m.word).2 ≠ 0) :
    s.Audible (b.tine s m δ) ∧ Price 0 ((b.tine s m δ).pitch - b.hub s m) := by
  have e := R.laws.shift x.small x.sector h (x.seed.mono (by eprice [s.weight_pos]))
  exact ⟨e.1, e.2.mono (by eprice [s.weight_pos])⟩

private theorem soft (x : Lane s b m δ) (h : (b.tine s m δ).q = 0) :
    Price (-skirt s.toParams) (b.tine s m δ).b := by
  have zero := not_ne_iff.mp (fun g => (R.shift x g).1.low.ne_zero h)
  have cue := R.hb.charge_of_clear (R.hb.clear_of_sector x.sector x.small zero)
  have cu : s.seed (s.sound (b.cue m)) :=
    (R.hs.price_sound (R.hb.allows_cue m).2).mono (by eprice [s.weight_pos])
  have α : Price s.peel s.α := .mon _
  simp [Book.tine, Book.strand, cue, Frame.lab, Label.b]
  exact (α.mul (R.hs.frame.drift.ct_price.mul (cu.add x.seed))).mono (by eprice [s.weight_pos])

private theorem hard (x : Lane s b m δ) (h : (b.charge m.word).2 ≠ 0) :
    Spaced s (b.sites s) (b.tine s m δ) := by
  have p := R.shift x h
  obtain ⟨i, oi⟩ := R.laws.origin x.small x.sector h
  have g := p.2.sub_trans oi.near
  refine ⟨p.1, ⟨_, .inr ⟨_, rfl⟩, g⟩, ?_⟩
  intro n z hz t
  rw [q_tine] at n
  have nt := fun e => n (oi.tanner e).low
  have d := (g.sub_symm.mono (by eprice [s.weight_pos])).sub_trans t
  rcases hz with rfl | ⟨j, rfl⟩
  · rw [sub_zero] at d
    have := d.le (R.laws.exact_pitch i.2).low
    exact ((show -s.belt < -s.bandN by eprice [s.weight_pos]).not_ge this).elim
  exact g.sub_trans (R.hb.spacing _ j nt (d.mono (by eprice [s.weight_pos])))

theorem ready (x : Lane s b m δ) : Ready s (b.sites s) (b.tine s m δ) :=
  ⟨R.soft x, fun h => R.hard x (axial h)⟩

theorem combine (hm : b.Sector s m) (hn : b.Sector s n) (pd : s.seed δ) (pe : s.seed ε)
    (cap : (m + n).card ≤ s.shelves) :
    let l := b.tine s m δ
    let l' := b.tine s n ε
    let t := b.tine s (m + n) (δ + ε)
    s.Energy l d → s.Energy l' d →
    b.Sector s (m + n) ∧ s.Energy t d ∧ Price (-s.bandN) (t.strut - l.strut - l'.strut) := by
  rw [add_tine]
  intro l l' _ e e'
  have size := cap
  rw [Multiset.card_add] at size
  have x : Lane s b m δ := ⟨hm, pd, by omega⟩
  have y : Lane s b n ε := ⟨hn, pe, by omega⟩
  have a := R.ready x
  have b' := R.ready y
  have sector := R.laws.combine x.small y.small hm hn fun h k =>
    (R.shift x h).2.sub_symm.sub_trans
      (((R.hard x h).overlap (R.hard y k) (a.active e) (b'.active e')).sub_trans (R.shift y k).2)
  have c := R.ready ⟨sector, pd.add pe, cap⟩
  rw [add_tine] at c
  have sum := a.energy_add b' c e e'
  exact ⟨sector, sum, a.interference b' c e e' sum⟩

variable (G : Gauge s)
include G

theorem mul [ElemTheory] (hf : b.Cane s m δ f) (hg : b.Cane s n ε g)
    (pd : s.seed δ) (pe : s.seed ε) (cap : (m + n).card ≤ s.shelves) :
    b.Cane s (m + n) (δ + ε) (f * g) := by
  by_cases z : f * g = 0
  · rw [z]
    exact ⟨lit_zero, fun h => (h rfl).elim⟩
  have hm := hf.sector (left_ne_zero_of_mul z)
  have hn := hg.sector (right_ne_zero_of_mul z)
  have size := cap
  rw [Multiset.card_add] at size
  have k := G.stable (R.ready ⟨hm, pd, by omega⟩) hf.toLit
  have k' := G.stable (R.ready ⟨hn, pe, by omega⟩) hg.toLit
  obtain ⟨X, hX⟩ := Function.ne_iff.mp z
  obtain ⟨h, h'⟩ := mul_ne_zero_iff.mp hX
  obtain ⟨sector, _, defect⟩ := R.combine hm hn pd pe cap (k.energy X h) (k'.energy X h')
  have a := R.ready ⟨sector, pd.add pe, cap⟩
  refine ⟨?_, fun _ => sector⟩
  rw [add_tine] at defect a ⊢
  refine G.lit a (hf.reg.mul hg.reg) (hf.flo.mul hg.flo) (G.stable_mul k k' ?_ defect)
  intro d e e'
  rw [← add_tine]
  exact (R.combine hm hn pd pe cap e e').2.1

theorem broad [ElemTheory] (hf : b.Cane s m δ f) (pd : s.seed δ)
    (cap : m.card ≤ s.shelves) (X) (hx : X 2 ∈ s.garth) : Hol f (disc s.bandR X) := by
  by_cases z : f = 0
  · rw [z]; exact .const 0
  have a := R.ready ⟨hf.sector z, pd, cap⟩
  exact G.broad a hf.flo (G.stable a hf.toLit) hx

omit G [BookTheory] R in
theorem wave [ElemTheory] (hs : s.Valid) (pd : s.seed δ) :
    b.Cane s 0 δ (fun X => KC.phase (δ * s.frame.t X)) := by
  refine ⟨?_, fun _ => Book.Sector.zero⟩
  rw [Book.tine, Book.strand_zero]
  refine ⟨s.frame.reg_phase _, s.frame.flo_phase _, fun n => (n (mul_zero _)).elim, ?_⟩
  intro _ d r _ _ t
  have p := pd.mul hs.frame.drift.τ_price
  have w : Hol (fun u => KC.phase (δ * s.frame.τ * u)) (disc s.bandN t) := by
    refine (hol_phase (δ * s.frame.τ * t)).comp (.mul (.const _) .id) ?_
    intro u hu
    rw [mem_disc, ← mul_sub]
    exact (p.mul_high (mem_disc.mp hu)).mono (by eprice [s.weight_pos])
  refine (w.comp (.snd .id) (fun _ h => h.2)).congr ?_
  intro z _
  simp [Stage.nook, section4, Frame.t, mul_assoc]

theorem book [ElemTheory] (stage : s.Bark) : b.Bark s where
  stage := stage
  star hf :=
    ⟨by rw [flip_tine]; exact stage.star hf.toLit,
      fun n => Book.Sector.flip (hf.sector fun z => n (by rw [z]; funext X; simp))⟩
  reversal hf :=
    ⟨by rw [flip_tine]; exact stage.reversal hf.toLit,
      fun n => Book.Sector.flip (hf.sector fun z => n (by rw [z]; rfl))⟩
  wave := wave R.hs
  mul := R.mul G
  near {_ _ f} hf pd cap h := by
    have p (X) (n : f X ≠ 0) : Price (-s.pitchR) (X 2) :=
      have a := R.ready ⟨hf.sector (Function.ne_iff.mpr ⟨X, n⟩), pd, cap⟩
      G.near (a.hard h) (G.stable a hf.toLit) n
    exact ⟨fun X n => garth_iff.mpr ((p X n).mono (by eprice [s.weight_pos])), p⟩
  centered {_ _ f} hf pd cap y X py px := by
    by_cases z : f = 0
    · rw [z]; exact .const 0
    have a := R.ready ⟨hf.sector z, pd, cap⟩
    exact G.centered a hf.flo (G.stable a hf.toLit)
      (garth_iff.mpr (py.mono (by eprice [s.weight_pos]))) px
  centered_lifts hf y := (G.geometry.site_uniform y).lifts.post hf.reg.lifts
  broad := R.broad G
  uniform {_ _ f} hf pd cap supp := by
    refine ⟨hf.reg.lifts, ?_⟩
    intro X
    by_cases z : ∀ Y ∈ disc s.bandR X, f Y = 0
    · exact (Hol.const 0).congr (fun Y h => (z Y h).symm)
    push Not at z
    obtain ⟨Y, h, n⟩ := z
    rw [← disc_eq h]
    exact R.broad G hf pd cap Y (supp Y n)
  spared_iff hm pd cap reg fl :=
    have a := R.ready ⟨hm, pd, cap⟩
    ⟨fun k => ⟨G.lit a reg fl k, fun _ => hm⟩, fun hf => G.stable a hf.toLit⟩
  energy_radius hm pd cap h e :=
    have a := (R.ready ⟨hm, pd, cap⟩).hard h
    ⟨a.near e, fun _ => by rw [a.radius e, low_iff, le_sub_iff_add_le']⟩
  interference := R.combine

end Roads

end BarkProof
end

public section

open ZoomCalc BarkProof

theorem makeBarkTheory [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]
    [Cal.ZoomTheory] [PlaneTheory] [IntegrationTheory] [BookTheory] : BarkTheory where
  lit hs := (gauge hs).stage
  cane hs hb := Roads.book ⟨hs, hb⟩ (gauge hs) (gauge hs).stage

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.makeBarkTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
