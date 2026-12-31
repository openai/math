module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Heng
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Lining
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastCash
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastTruck
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Armor.Axle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Blend
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Ending
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim.Receipt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Lens
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastWardrobeAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KSolve.Solver

/-!
# Strike angles of fly and rim

Incidence estimates for glider–rim interactions. The peg (normalized
axial momentum) separates them; in particular we can do the strong
pairing in either order. The tile gradients on the glider are
sufficiently close to null for mixed crossings and the yaw margin
test. Cf. layers A and C respectively in ADS (`dann`; also `rgeo`).

* `Line`, `FastLine`, `RimLine`: momenta, yaw margin and angle data.
* `Fast`, `Soft`: hypothesis on a half, in the fly and rim layers
  respectively; `strong` and `sync` pass from this data to the
  price tests.
* `Admission`: budgets in a glider run. In particular even
  the (large) allowance has very small cost compared to `η`;
  in contrast `Δ` has high price compared to `η`.
* `Waters`: ambient localization and frame data.
* `Run.haze`: every bright haze sample is a `FastLine` on a glider
  run. This is also where stage and crop independence of our
  mixed angle checks comes from: the local peg and symbol tests
  don't need a joint lift across the two runs.
* `glides`, `coasts`: assembling the hypotheses.
* `blend`: mixed-layer contract.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Strike

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

section

open ZoomCalc ZoomCalc.Cart Silo Stave Spark Heng
open scoped Matrix ZoomCalc.Fast.Table ZoomCalc.Fast

noncomputable section
open scoped KSolve

variable [Zoom]

/-! ## Physical data -/

/-- Physical data for crossings. -/
structure Line (s : K) (x : K4) (g : Geod.Mat4 K) (v : K4) : Prop where
  tiny : s ≤ 1e-30
  frame : Heng.Frame s x g
  ray : Ray g v

/-- Oriented tile or heading co-vector, in either orientation, with its
normalization matched up to high price with normalized null momentum.
Here σ is the conditioning budget. -/
def Song (σ : ℝ) (g : Geod.Mat4 K) (v k : K4) : Prop :=
  ∃ c : K, Price (-σ / 100) c ∧ Low (σ / 100) c ∧
    Price (5 * σ) (c • k - g *ᵥ Heng.dir v)

structure FastLine (σ : ℝ) (s : K) (x : K4) (g : Geod.Mat4 K) (v k : K4)
    : Prop extends Line s x g v where
  pos : 0 < σ
  peg : 4 ≤ |peg x g v|
  wave : Song σ g v k
  head : Song σ g v (g *ᵥ v)

structure RimLine (s : K) (x : K4) (g : Geod.Mat4 K) (v : K4)
    : Prop extends Line s x g v where
  peg : |peg x g v| ≤ 1

section

variable {σ : ℝ} {s : K} {x v w k : K4} {g h : Geod.Mat4 K}

variable [GenericTheory]

namespace Line

theorem dir (l : Line s x g v) : Price 0 (Heng.dir v) :=
  price_size.mp <| (Price.ofNat 2).of_le (size_nonneg _) (l.frame.size_dir l.ray)

theorem metric (l : Line s x g v) : Price 0 g :=
  price_size.mp <| (Price.ofNat 5).of_le (size_nonneg _) l.frame.norm

theorem inverse (l : Line s x g v) : Price 0 g⁻¹ :=
  price_size.mp <| (Price.ofNat 5).of_le (size_nonneg _) l.frame.inv

theorem axis (l : Line s x g v) : Price 0 (AxK.axis x) := by
  have h : Price 0 (ksp x) :=
    price_size.mp <| (Price.ofNat 4).of_le (size_nonneg _)
      (l.frame.position.trans (show (3.01 : K) ≤ 4 by ksolve []))
  intro i
  fin_cases i
  · exact Price.zero
  · exact (h 1).neg
  · exact h 0
  · exact Price.zero

theorem apart (l : Line s x g v) (r : Line s x h w)
    (gap : 1 ≤ |peg x g v - peg x h w|) :
    Apart x g h v w 1 := by
  refine ⟨one_pos, le_rfl, ?_, .inr gap⟩
  rw [← sub_sub_sub_cancel_right g h (Geod.Round.schwarz x), sub_eq_add_neg]
  apply (size_add_le ..).trans
  rw [size_neg]
  exact (add_le_add l.frame.close r.frame.close).trans (by ksolve [l.tiny])

end Line

section Change
omit [GenericTheory]
variable {u u₁ u₂ u₃ u₄ : ℝ} {z : K4}

theorem dot_sub (hv : Price u₁ (v - k)) (hw : Price u₂ (w - z))
    (hk : Price u₃ k) (h : Price u₄ w) (h₁ : u ≤ u₁ + u₄) (h₂ : u ≤ u₃ + u₂) :
    Price u (v ⬝ᵥ w - k ⬝ᵥ z) := by
  apply Price.sub_trans (b := k ⬝ᵥ w)
  · rw [← sub_dotProduct]
    exact (hv.dotZ h).mono h₁
  · rw [← dotProduct_sub]
    exact (hk.dotZ hw).mono h₂

theorem mulVec_sub (hv : Price u (g - h)) (hw : Price u (w - z))
    (hk : Price 0 h) (h' : Price 0 w) :
    Price u (g *ᵥ w - h *ᵥ z) := by
  apply Price.sub_trans (b := h *ᵥ w)
  · rw [← Matrix.sub_mulVec]
    exact (hv.mulVec h').mono (by rw [add_zero])
  · rw [← Matrix.mulVec_sub]
    exact (hk.mulVec hw).mono (by rw [zero_add])

end Change

theorem Line.momentum (l : Line s x g v) : Price 0 (g *ᵥ Heng.dir v) :=
  (l.metric.mulVec l.dir).mono (by rw [zero_add])

/-- Keeping the axial distance on approximate momentum. -/
structure Tone (x : K4) (g : Geod.Mat4 K) (k : K4) (σ : ℝ) : Prop where
  price : Price 0 k
  time : Low 0 (k 0)
  axial : Low 0 (k ⬝ᵥ AxK.axis x)
  null : High (4 * σ) (quadForm g k)

omit [GenericTheory] in
theorem axial_dot : v ⬝ᵥ AxK.axis x = x 1 * v 2 - x 2 * v 1 := by
  rw [dotProduct, Fin.sum_univ_four]
  change v 0 * 0 + v 1 * (-x 2) + v 2 * x 1 + v 3 * 0 = _
  ring

theorem Line.tone (l : Line s x g v) (hp : 4 ≤ |peg x g v|) :
    Tone x g (g *ᵥ Heng.dir v) σ := by
  have e := l.frame.energy_dir l.ray
  have ht : Low 0 ((g *ᵥ Heng.dir v) 0) :=
    (show Low 0 (0.1 : K) by zprice []).of_abs_le (by ksolve [e.1, e.2])
  refine ⟨l.momentum, ht, ?_, ?_⟩
  · rw [axial_dot]
    rw [← peg_dir l.ray.time] at hp
    unfold peg at hp
    exact ht.of_abs_le (by dsimp only at hp; ksolve [hp, ht.ne_zero])
  · rw [quadForm, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr l.frame.det_ne),
      Matrix.one_mulVec, dotProduct_comm]
    change High _ (Geod.bil ..)
    rw [l.ray.norm_null]
    exact High.zero

omit [GenericTheory] in
theorem Tone.stable (t : Tone x g v σ) (hk : Price (5 * σ) (k - v))
    (hs : 0 < σ) (ha : Price 0 (AxK.axis x)) (hi : Price 0 g⁻¹) :
    Tone x g k σ := by
  have gap : 4 * σ < 5 * σ := by price [hs]
  have pos : 0 < 5 * σ := by price [hs]
  have pk : Price 0 k := by
    simpa only [sub_add_cancel] using (hk.mono pos.le).add t.price
  refine ⟨pk, ?_, ?_, ?_⟩
  · have d : High 0 (k 0 - v 0) := (hk.high pos).apply 0
    simpa only [add_sub_cancel] using t.time.add d
  · have d := hk.dotZ ha
    rw [sub_dotProduct, add_zero] at d
    simpa only [add_sub_cancel] using t.axial.add (d.high pos)
  · have d : Price (5 * σ) (quadForm g k - quadForm g v) :=
      dot_sub hk (mulVec_sub (by rw [sub_self]; exact Price.zero) hk hi pk)
        t.price (hi.mulVec pk) (by simp) (by simp)
    simpa only [sub_add_cancel] using (d.high gap).add t.null

omit [GenericTheory] in
theorem Tone.attire {c : K} (t : Tone x g (c • k) σ)
    (hs : 0 < σ) (hp : Price (-σ / 100) c) (hl : Low (σ / 100) c) :
    Price (-σ / 100) k ∧ Attire σ g x k := by
  have pk := hl.inv.smul t.price
  rw [inv_smul_smul₀ hl.ne_zero, add_zero, ← neg_div] at pk
  let d := ((c • k) 0)⁻¹
  have pd : ExactPrice 0 d :=
    ⟨t.time.inv.mono (by rw [neg_zero]),
      ((t.price 0).inv t.time.ne_zero).mono (by rw [neg_zero])⟩
  have eq : D.Geo.Pair.normed k = d • (c • k) := by
    dsimp [d, D.Geo.Pair.normed]
    rw [mul_inv_rev, smul_smul, inv_mul_cancel_right₀ hl.ne_zero]
  refine ⟨pk, ?_, pk 0, ?_, ?_, ?_⟩
  · have ht := (hp.inv hl.ne_zero).mul t.time
    rwa [Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hl.ne_zero, add_zero,
      ← neg_div, neg_neg] at ht
  all_goals rw [eq]
  · exact (pd.price.smul t.price).mono (by rw [zero_add])
  · rw [smul_dotProduct]
    exact (pd.low.mul t.axial).mono (by price [hs])
  · rw [quadForm, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul]
    exact (pd.price.mul_high (pd.price.mul_high t.null)).mono (by simp)

namespace FastLine

variable (f : FastLine σ s x g v k)
include f

theorem yaw {q : K4} (u : Song σ g v q) :
    Price (-σ / 100) q ∧ Attire σ g x q := by
  obtain ⟨_, hp, hl, e⟩ := u
  exact ((f.toLine.tone f.peg).stable e f.pos f.toLine.axis f.toLine.inverse).attire f.pos hp hl

variable (r : RimLine s x h w)
include r

theorem apart : Apart x g h v w 1 :=
  f.toLine.apart r.toLine (by ksolve [f.peg, r.peg])

theorem ring : ExactPrice 0 (Geod.bil g (Heng.dir v) (Heng.dir w)) :=
  ((f.apart r).ring f.frame r.frame f.ray r.ray).exact_zero ExactPrice.one.low

theorem reverse : ExactPrice 0 (Geod.bil h (Heng.dir w) (Heng.dir v)) :=
  ((r.toLine.apart f.toLine (by ksolve [f.peg, r.peg])).ring r.frame f.frame r.ray f.ray).exact_zero
    ExactPrice.one.low

theorem chime : Low (σ / 100) (k ⬝ᵥ Heng.dir w) := by
  obtain ⟨c, hp, hl, hk⟩ := f.wave
  have e := (price_size.mpr hk).high (show 0 < 5 * σ by price [f.pos])
  have z := (f.apart r).chime f.frame r.frame f.ray r.ray
    (c := c) (k := k) ((le_abs_self _).trans <|
      (e.abs_lt (show Low 0 (1e-20 : K) by zprice [])).le.trans (by ksolve []))
  have uc := (hp.inv hl.ne_zero).mul (z.exact_zero ExactPrice.one.low).low
  rwa [inv_mul_cancel_left₀ hl.ne_zero, add_zero, ← neg_div, neg_neg] at uc

end FastLine

end

/-! ## Audio tests -/

open DSL

def SeenA (short : Bool) (f : Half K) (z : Coord K) : Prop :=
  Bright (f.light z) ∨ Bright (f.mark short z)

def Fast (σ : ℝ) (s : K) (short : Bool) (f : Half K) : Prop :=
  ∀ ⦃z⦄, SeenA short f z →
    FastLine σ s (f.win.pos z) (f.shot.g (f.win.pos z))
      (f.shot.head 0 z) (f.shot.gradient z)

structure Soft (s : K) (short : Bool) (f : Half K) : Prop where
  rim {z} : Bright (f.light z) →
    RimLine s (f.win.pos z) (f.shot.g (f.win.pos z)) (f.shot.head 0 z)
  no {z} : ¬ Bright (f.mark short z)

/-- A crossing. -/
structure Crossing (σ : ℝ) (s : K) (f g : Half K) (a b : Coord K) : Prop where
  fast : FastLine σ s (f.win.pos a) (f.shot.g (f.win.pos a))
    (f.shot.head 0 a) (f.shot.gradient a)
  rim : RimLine s (f.win.pos a) (g.shot.g (g.win.pos b)) (g.shot.head 0 b)

section

variable {s : K} {σ : ℝ} {t u : Bool} {f g : Half K} {a b : Coord K}

theorem Fast.strike (hf : Fast σ s t f) (hg : Soft s u g)
    (hx : f.win.pos a = g.win.pos b)
    (ha : SeenA t f a) (hb : Bright (g.light b)) :
    Crossing σ s f g a b := by
  refine ⟨hf ha, ?_⟩
  rw [hx]
  exact hg.rim hb

variable [GenericTheory]

namespace Crossing

theorem ring (p : Crossing σ s f g a b) : ExactPrice 0 (f.shot.ring g.shot a b) :=
  p.fast.ring p.rim

theorem reverse (p : Crossing σ s f g a b) : ExactPrice 0 (g.shot.ring f.shot b a) :=
  p.fast.reverse p.rim

theorem chime (p : Crossing σ s f g a b) : Low (σ / 100) (f.shot.chime g.shot a b) :=
  p.fast.chime p.rim

theorem gradient (p : Crossing σ s f g a b) : Price (-σ / 100) (f.shot.gradient a) :=
  (p.fast.yaw p.fast.wave).1

variable {c d : Coord K} {i j : Half K} {m : ℝ}

theorem ring_change (p : Crossing σ s f g a b) (q : Crossing σ s i j c d)
    (h : Price m (pointers f.shot a - pointers i.shot c))
    (r : Price m (f.shot.g (f.win.pos a) - i.shot.g (i.win.pos c)))
    (k : Price m (g.shot.dir b - j.shot.dir d)) :
    Price m (f.shot.ring g.shot a b - i.shot.ring j.shot c d) :=
  dot_sub h.snd.fst (mulVec_sub r k q.fast.toLine.metric p.rim.toLine.dir) q.fast.toLine.dir
    (p.fast.toLine.metric.mulVec p.rim.toLine.dir) (by simp) (by simp)

theorem chime_change (p : Crossing σ s f g a b) (q : Crossing σ s i j c d)
    (h : Price m (pointers f.shot a - pointers i.shot c))
    (k : Price m (g.shot.dir b - j.shot.dir d)) :
    Price (-σ / 100 + m) (f.shot.chime g.shot a b - i.shot.chime j.shot c d) :=
  dot_sub h.fst k q.gradient p.rim.toLine.dir (by price [p.fast.pos]) le_rfl

end Crossing

theorem strong (hf : Fast σ s t f) (hg : Soft s u g) {p : ℝ}
    (hn : 0 ≤ p) (hp : σ / 100 ≤ p) : Strong p t f g ∧ Strong p u g f :=
  ⟨⟨fun a b e => (hf.strike hg e (.inl a) b).ring.low.mono hn,
    fun a b e => (hf.strike hg e (.inr a) b).chime.mono hp⟩,
   ⟨fun b a e => (hf.strike hg e.symm (.inl a) b).reverse.low.mono hn,
    fun b => False.elim (hg.no b)⟩⟩

omit [GenericTheory] in
private theorem certain {z : K → K} {q w : ℝ} (hw : 0 ≤ w) (h : Low q (z 0))
    (dz : Moves (q + w) z) : Certain w z := by
  obtain ⟨p, e⟩ := exists_exact h.ne_zero
  have l := e.price.le h
  refine ⟨p, ?_, fun _ x hx => (dz x hx).mono (by price [l])⟩
  intro x hx
  simpa using e.add ((dz x hx).mono (by price [l, hw]))

end

theorem sync [GenericTheory] {s : K} {σ u w : ℝ} {e p q : Bool} {a b : Label} {f g : K → Half K}
    (hw : 0 ≤ w) (hu : w < u) (hσ : σ ≤ u)
    (hf : ∀ t, Fast σ s p (f t)) (hg : ∀ t, Soft s q (g t))
    (same : ∀ t ∈ delta, (f t).win.pos (a t) = (g t).win.pos (b t))
    (ptr : Moves (3 * u) (fun t => pointers (f t).shot (a t)))
    (met : Moves (3 * u) (fun t => (f t).shot.g ((f t).win.pos (a t))))
    (rim : Lit g b → Moves (100 * u) (fun t => (g t).shot.dir (b t))) :
    Spark.Sync w .clear p e f g a b := by
  refine ⟨?_, ?_, by nofun, by nofun⟩
  · intro _ A B
    have k t ht := (hf t).strike (hg t) (same t ht) (.inl (A t ht)) (B t ht)
    apply certain hw (k 0 zero_mem_delta).ring.low
    intro t ht
    exact ((k t ht).ring_change (k 0 zero_mem_delta) (ptr t ht).price (met t ht).price
      ((rim B t ht).price.mono (by price [hw, hu]))).high (by price [hw, hu])
  · intro _ A B
    have k t ht := (hf t).strike (hg t) (same t ht) (.inr (A t ht)) (B t ht)
    apply certain hw (k 0 zero_mem_delta).chime
    intro t ht
    exact ((k t ht).chime_change (k 0 zero_mem_delta) (ptr t ht).price
      ((rim B t ht).price.mono (by price [hw, hu]))).high (by price [hw, hu, hσ])

/-! ## Fees and allowance -/

open T.Glide Stage

variable [Request] [Design] [Forecast] [Block]

structure Admission (t : Toll) (b : Brochure) : Prop where
  pos : 0 < t.η
  high : t.η ≤ t.cap
  wide : 0 ≤ t.wide
  cap : t.wide < t.cap
  fee : t.η / 100 ≤ t.charge / 10 ^ 51
  funded : 0 < allowance b.hall
  rate : Price (-t.η / 100) (allowance b.hall)
  fine : 10 * t.η ≤ b.slip.dialPrices.Δ

theorem admission [Desk] [Calendar] [AlmanacTables] [Bell]
    {s : Stagebill} {t : Toll} {k : Crop} (h : Audit s)
    (hd : s.b.hall.d = Calendar.scale)
    (f : Fees t s.i s.b.slip s.w k 4) :
    Admission t s.b := by
  have m := h.means f
  have η : t.fee = t.η :=
    m.fee.resolve_right fun g => (by decide : ¬ (6 : Year.Rank) ≤ 4) g.1
  have u := h.margin (f.resolve_right fun g => g.1 rfl)
  have pos : 0 < t.η := by price [m.η, Calendar.dw_nonneg]
  have hi : t.η ≤ t.cap := η ▸ m.cap_fee
  have lo := u.2.resolve_left (pos.trans_le hi).ne'
  refine ⟨pos, hi, by price [η, pos], ?_, by price [pos, hi, u.1], ?_, ?_, ?_⟩
  · price [η, lo, h.capital.Δ, m.η_bound, pos]
  · rw [allowance, hd]
    exact inv_pos.mpr (pow_pos Calendar.stamp_scale.pos _)
  · rw [allowance, hd]
    exact (Calendar.stamp_scale.exactPrice.pow _).inv.price.mono
      (by price [m.η, Calendar.dw_nonneg])
  · price [h.capital.Δ, m.η_bound, pos]

namespace Admission

variable {t : Toll} {b : Brochure} (a : Admission t b)
include a

theorem time {x : K} (h : Between (allowance b.hall) |x|) :
    Price (-t.η / 100) x ∧ Low (t.η / 100) x := by
  have hp := a.rate.inv a.funded.ne'
  rw [← neg_div, neg_neg] at hp
  exact ⟨a.rate.of_abs_le (h.2.trans (le_abs_self _)), hp.of_abs_le (by
    rw [abs_of_pos (inv_pos.mpr a.funded), ← one_div]
    exact h.1)⟩

theorem slack_price {c : K} (hc : c ≤ 1) {x : K}
    (hx : 0 ≤ x) (h : x ≤ allowance b.hall * slack b c) :
    Price (6 * t.η) x := by
  have Δ : Price b.slip.dialPrices.Δ b.slip.dial.Δ := Price.mon _
  apply ((a.rate.mul (Δ.pow 4)).mono (by price [a.fine, a.pos])).of_le hx
  exact h.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left
    (by positivity) hc) a.funded.le)

theorem songs [GenericTheory] {g : Geod.Mat4 K} {v k : K4} {c z : K}
    (hv : Between (allowance b.hall) |v 0|) (hc : c ≤ 1) (hz : |z - 1| ≤ 1 / 1000)
    (h : size (z • k + g *ᵥ v) ≤ allowance b.hall * slack b c) :
    Song t.η g v k ∧ Song t.η g v (g *ᵥ v) := by
  have hp : Price (6 * t.η) (z • k + g *ᵥ v) :=
    price_size.mp (a.slack_price hc (size_nonneg _) h)
  have e : ExactPrice 0 z :=
    ⟨(Price.ofNat 2).of_abs_le (show |z| ≤ |(2 : K)| by ksolve [hz]),
      (show Low 0 (0.5 : K) by zprice []).of_abs_le (by ksolve [hz])⟩
  have p := (a.time hv).2.inv
  have q := (a.time hv).1.inv (a.time hv).2.ne_zero
  rw [← neg_div] at p
  rw [← neg_div, neg_neg] at q
  refine ⟨⟨_, by simpa only [add_zero] using p.neg.mul e.price, ?_, ?_⟩,
    ⟨_, p, q, ?_⟩⟩
  · simpa only [add_zero] using q.neg.mul e.low
  · rw [Heng.dir, Matrix.mulVec_smul, mul_smul, sub_eq_add_neg, ← neg_smul,
      ← smul_add]
    exact (p.neg.smul hp).mono (by price [a.pos])
  · rw [Heng.dir, Matrix.mulVec_smul, sub_self]
    exact Price.zero

end Admission

/-! ## Waters for all traffic -/

structure Waters (b : Brochure) : Prop where
  d : 0 < b.hall.d
  small : b.hall.d ≤ 1
  tiny : b.hall.s ≤ 1e-30
  range (m) : Fly.range b.hall m ≤ 10
  region {x} : b.hall.level x ≤ 2 * tip b.hall → b.hall.off x ≤ 0 ∧ x ∈ Geod.Round.band
  frame (v) {x} : x ∈ Geod.Round.band → Heng.Frame b.hall.s x (b.nom v x)

theorem waters [T.Ridge] [Loop] [Cap] [Aperture] [Vista] [Bell] [T.Bridge.Outlook]
    [Geod.RoundTheory] [Margin] [Rider] [Province.Trust]
    [AlmanacTables] [Desk] [Calendar]
    {p : Province} {i b w} (hp : p.OK) (e : Event p i b w) :
    Waters b := by
  have h := hp.depot
  have hd : p.hall.d ≤ 1 := h.d_small.trans (by ksolve [])
  have sp : 0 < p.hall.s := h.s_eq.symm ▸ season.pos _
  have st : p.hall.s ≤ 1e-30 := by
    refine le_trans ?_ (h.d_small.trans (by ksolve []))
    rw [h.s_eq, h.d_eq, ← season.one]
    apply season.anti
    rw [T.sVal, T.hVal, T.εVal]
    price []
  constructor <;> rw [e.hall]
  · exact h.toPantry.d_pos
  · exact hd
  · exact st
  · obtain ⟨_, r⟩ := h.echo
    rintro (_ | _ | _) <;> rw [Fly.range]
    · ksolve [r.regular.offR.2]
    · ksolve [r.regular.offL.2]
    · have lt : K.pi ≤ 4 := by
        simpa only [K.pi, map_ofNat] using K.real_strictMono.monotone Real.pi_le_four
      ksolve [lt]
  · intro x hx
    have m : tip p.hall ≤ p.hall.d ^ s 603 :=
      pow_le_pow_of_le_one h.toPantry.d_pos.le hd (by price [])
    obtain ⟨u, _, v⟩ := h.main_tiny' (hx.trans (mul_le_mul_of_nonneg_left m (by ksolve [])))
    refine ⟨v.trans (by ksolve []), ?_⟩
    change |Hall.radius x - 3| ≤ 0.01
    rw [Hall.R] at u
    ksolve [sp, st, u]
  · intro v x hx
    exact Heng.of_slate (by ksolve [st]) hx (e.taut.symm v x)
      ((h.service (h.round e.taut v)).slate x hx)

namespace Waters

variable {b : Brochure} (w : Waters b)
include w

theorem depth {v : View} {k : Crop}
    (h : Viewer.Envelope b.hall b.slip.dial k v) :
    v.Span b.hall ∧ 0 ≤ v.x ∧ v.x ≤ tip b.hall := by
  have l : 0 < gap b.hall := pow_pos w.d _
  obtain ⟨lo, hi⟩ := le_min_iff.mp h.depth
  refine ⟨⟨h.good.1, (mul_pos (by ksolve []) l).trans_le h.good.2⟩, ?_, ?_⟩
  · have pos : 0 < b.slip.dial.a := mon_pos _
    ksolve [pos, lo]
  · have pos : 0 < b.slip.dial.Δ := mon_pos _
    ksolve [pos, hi]

theorem seen {v : View} {k : Crop} {m : LensMap K} {u}
    (h : Viewer.Envelope b.hall b.slip.dial k v)
    (r : ViewRules b.hall) (p : Projects b.hall (b.nom u) m) :
    b.hall.level (m.fwd (v.cart b.hall.ann)) ∈ Set.Icc 0 (2 * tip b.hall) := by
  obtain ⟨s, lo, hi⟩ := w.depth h
  have a := p.level (v.cart b.hall.ann)
  rw [r.level s, abs_of_nonneg lo] at a
  have d : b.hall.d ^ Block.s 626 ≤ 1 := pow_le_one₀ w.d.le w.small
  constructor <;> ksolve [d, a, lo, hi]

end Waters

/-! ## Glider strikes -/

theorem Admission.fastLine [GenericTheory] {b : Brochure} {t : Toll}
    (a : Admission t b) {g : Geod.Background K} {e : Bool} {z : Geod.Phase K}
    {u} (w : Armor.Wheel b.hall e g z u)
    (s : b.hall.s ≤ 1e-30) (f : Heng.Frame b.hall.s z.1 (g z.1))
    {v k : K4} {c tilt r : K}
    (hv : Between (allowance b.hall) |v 0|) (hc : c ≤ 1) (hz : |tilt - 1| ≤ 1 / 1000)
    (h : size (tilt • k - r • z.2) ≤ allowance b.hall * slack b c)
    (eq : v = r • Geod.vel g z) :
    FastLine t.η b.hall.s z.1 (g z.1) v k := by
  have vel : Geod.vel g z = u := by
    rw [Geod.vel, w.momentum, Matrix.mulVec_neg, neg_neg, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr f.det_ne), Matrix.one_mulVec]
  subst u
  have ht := (a.time hv).2.ne_zero
  subst v
  have sg := a.songs hv hc hz (g := g z.1) (k := k) (by
    rw [Matrix.mulVec_smul, f.momentum, smul_neg, ← sub_eq_add_neg]
    exact h)
  refine ⟨⟨s, f, ht, ?_⟩, a.pos, ?_, sg.1, sg.2⟩
  · rw [Geod.bil, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, f.momentum,
      dotProduct_neg, dotProduct_comm, w.null, neg_zero, smul_zero, smul_zero]
  rw [← peg_dir ht]
  rw [Pi.smul_apply, smul_eq_mul] at ht
  obtain ⟨hr, he⟩ := mul_ne_zero_iff.mp ht
  have ed : Heng.dir (r • Geod.vel g z) = Heng.dir (Geod.vel g z) := by
    rw [Heng.dir, Pi.smul_apply, smul_eq_mul, mul_inv_rev,
      smul_smul, inv_mul_cancel_right₀ hr]
    rfl
  rw [ed, peg_dir he, f.peg_vel]
  change 4 ≤ |Hall.pPhi z.1 (Hall.spatialPart z.2) / z.2 0|
  ksolve [w.peg.2]

variable [PiecerAll]

section
omit [Request] [Design] [Forecast] [Block] [PiecerAll]

private theorem pos {x : K} (h : Bright x) : 0 < x := by
  obtain ⟨_, n, l⟩ := h
  exact lt_of_lt_of_le (by simpa only [map_zero] using K.real_strictMono n) l

private theorem white : Bright (1 : K) :=
  ⟨1, one_pos, by rw [map_one]⟩

theorem bright {f : Half K} {r p z} (g : f.Groom r) (h : SeenA p f z) :
    f.haze p z = 1 := by
  rcases h with h | h
  · exact g.haze_light p (pos h)
  · exact g.haze_mark (pos h)

end

omit [Block] in
theorem groom {a : Take} (u : a.Clean) (e : Bool) (v : K) :
    (a.half e v).Groom (a.gear (Toll.base a.b.slip.year)) :=
  (u.solo.fit.broad e).groom v

omit [Block] in
theorem metric {a : Take} (u : a.Clean) (e : Bool) (v : K) :
    (a.half e v).shot.g = a.b.nom v :=
  u.solo.fit.metric e v

section

variable [T.Ridge] [Loop] [Cap] [FlightTheory] [Cinema] [Fly.Show] [Spindle]

structure Run (a : Take) (t : Toll) : Prop where
  sea : Waters a.b
  role : a.role = .fly
  adm : Admission t a.b
  cut : Cut a
  dial : Dialed a
  lit : ∃ P, Illuminated a P
  clean : a.Clean
  wheels (v m e) : Armor.Rolls a.b.hall m e (a.b.nom v)
  rules : ViewRules a.b.hall
  projects (v) : Projects a.b.hall (a.b.nom v) (Cinema.camera.move a.b.hall (a.b.nom v))

namespace Run

variable {a : Take} {t : Toll} (r : Run a t)
variable {v : K} {e : Bool} {z : Coord K}

include r

theorem cost {c} (g : Engaged a z c) : c ≤ 1 := by
  have lo := ((r.cut.shelves.good a.crop).bound g.post.1 g.post.2.1).2
  rw [r.cut.shelves.high, Wheel.endcut] at lo
  have Δ : 0 < a.b.slip.dial.Δ := mon_pos _
  exact le_trans (lo.trans (sub_le_self _ (by ksolve [Δ])))
    (pow_le_one₀ r.sea.d.le r.sea.small)

theorem line [GenericTheory] (base : Base a.b.hall z.1) {c} (g : Engaged a z c)
    (band : (a.half e v).win.pos z ∈ Geod.Round.band) :
    let f := a.half e v
    FastLine t.η a.b.hall.s (f.win.pos z) (f.shot.g (f.win.pos z)) (f.shot.head 0 z)
      (f.shot.gradient z) := by
  obtain ⟨_, l⟩ := r.lit
  have map : (a.half e v).win.pos z = (ray a e v z).1 := by
    have n := r.cut.ride g e v
    rw [← l.bare] at n
    exact n
  dsimp only
  rw [map, metric r.clean]
  rw [map] at band
  change FastLine _ _ _ _ ((a.half e v).bare.shot.head 0 z)
    ((a.half e v).bare.shot.gradient z)
  rw [l.bare]
  have w : Armor.Wheel a.b.hall e (a.b.nom v) (ray a e v z) _ :=
    r.wheels v (model a.color) e base (g.lap.trans (r.sea.range _))
  refine r.adm.fastLine w r.sea.tiny (r.sea.frame v band)
    (r.dial.clock e v g).time (r.cost g) ?_ (r.dial.gradient e v g) (r.dial.head e v g)
  rw [r.cut.fringe]
  exact Wheel.tilt_close r.cut.phase _

variable [GenericTheory]

theorem haze (h : Bright ((a.half e v).haze a.short z)) :
    let f := a.half e v
    let x := f.win.pos z
    a.Places x ∧ FastLine t.η a.b.hall.s x (f.shot.g x) (f.shot.head 0 z) (f.shot.gradient z) := by
  obtain ⟨_, l⟩ := r.lit
  obtain ⟨env, map⟩ := (l.seen.lights e v).shows (.inr (.inr ⟨a.short, pos h⟩))
  have level : a.b.hall.level ((a.half e v).win.pos z) ∈ Set.Icc 0 (2 * tip a.b.hall) := by
    change _ = (a.half e v).win.pos z at map
    rw [← map]
    exact r.sea.seen env r.rules (r.projects v)
  obtain ⟨off, band⟩ := r.sea.region level.2
  refine ⟨⟨by rw [r.role]; exact level.2, level.1, off, by rw [r.role]; nofun⟩, ?_⟩
  have ink : 0 < (a.half e v).ink z := by
    rw [(groom r.clean e v).check (.inl (.inl ⟨a.short, pos h⟩))]
    exact one_pos
  obtain ⟨_, _, g, _⟩ := l.ink e v ink
  apply r.line _ g band
  have n : 0 < tip a.b.hall := pow_pos r.sea.d _
  exact env.good.1.trans (show 2 * tip a.b.hall ≤ 5 * tip a.b.hall by ksolve [n])

theorem fast (e v) : Fast t.η a.b.hall.s a.short (a.half e v) := by
  intro z h
  exact (r.haze (by rw [bright (groom r.clean e v) h]; exact white)).2

theorem clad (v) : a.Clad t v := by
  intro e z
  dsimp only
  rw [← metric r.clean e v]
  refine fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · have f := r.fast e v (.inl h)
    exact (f.yaw f.head).2
  · have f := r.fast e v (.inr h)
    exact (f.yaw f.wave).2

end Run

end

/-! ## Mixed pairs and yearly criteria -/

structure Glides (p : Province) (a : Take) (t : Toll) : Prop where
  adm : Admission t a.b
  fast (e v) : Fast t.η p.hall.s a.short (a.half e v)
  plays : a.RoleAt t

structure Coasts (p : Province) (a : Take) : Prop where
  soft (e v) : Soft p.hall.s a.short (a.half e v)

section

variable {p : Province} {a b : Take} {t : Toll} [GenericTheory]

theorem Glides.strong (g : Glides p a t) (r : Coasts p b) (e i v) :
    let w := (a.costume t).h + (b.costume t).h
    Strong w a.short (a.half e v) (b.half i v) ∧
      Strong w b.short (b.half i v) (a.half e v) := by
  apply Strike.strong (g.fast e v) (r.soft i v)
  · change 0 ≤ t.charge / 10 ^ 51 + t.charge / 10 ^ 51
    price [g.adm.fee, g.adm.pos]
  · change _ ≤ t.charge / 10 ^ 51 + t.charge / 10 ^ 51
    price [g.adm.fee, g.adm.pos]

omit [GenericTheory] [Block] in
theorem duet {i} (h : ∀ e v, Strong ((a.costume t).h + (b.costume t).h) a.short
    (a.half e v) (b.half i v)) (r : ¬ 6 ≤ a.role.rank) : a.Duet b t i .clear :=
  ⟨⟨fun _ => h, nofun, nofun, nofun, nofun, nofun⟩, nofun, fun k => (r k).elim⟩

end

variable [Aperture] [Vista] [Bell] [AlmanacTables] [Desk] [Calendar]

theorem valid {p : Province} {s : Stagebill} {a : Take} {t}
    (hs : s.OK p) (ha : a.Pays s t) : a.Valid p :=
  ⟨ha.plays, ⟨s.i, s.w, by rw [ha.eq]; exact hs⟩⟩

end

open DSL T.Glide Stage

variable [Request] [Design] [Forecast] [Block] [PiecerAll]
variable [Aperture] [Vista] [Bell] [Rider]
variable [T.Ridge] [Loop] [Cap] [T.Bridge.Outlook] [Geod.RoundTheory]
variable [Margin] [Province.Trust] [Film]
variable [Rim.Receipt] [Geod.LensTheory]

section

variable [AlmanacTables] [Zoom] [Desk] [Calendar]

theorem coasts {p : Province} {s : Stagebill} {a : Take} {t} (hp : p.OK) (hs : s.OK p)
    (hr : a.role = .rim) (ha : a.Pays s t) : Coasts p a := by
  have u := Film.clean hp (valid hs ha)
  have w : Waters a.b := ha.eq.symm ▸ waters hp hs
  have hall : a.b.hall = p.hall := ha.eq.symm ▸ hs.hall
  refine ⟨fun e v => ⟨?_, ?_⟩⟩
  · intro z hz
    have g := groom u e v
    have b : (a.half e v).Visible z := by
      exact .inl ⟨a.short, by rw [bright g (.inl hz)]; exact one_pos⟩
    obtain ⟨f, ray, _, peg⟩ := Rim.Receipt.ray hp hr (valid hs ha) v e z (.inl b)
    rw [← hall, metric u, g.head (by rw [g.check (.inl b)]; exact white)]
    exact ⟨⟨w.tiny, f, ray⟩, peg.2.trans (pow_le_one₀ w.d.le w.small)⟩
  · intro z hz
    have h := pos hz
    rw [((groom u e v).plain (by change a.role.tiled = false; rw [hr]; rfl)).2] at h
    exact lt_irrefl _ h

end

variable [GenericTheory] [Cash] [FlightTheory] [Cinema] [Fly.Show] [Spindle]
variable [Fly.Fit] [Cellar] [Armor.Axle] [Shuttle] [Lining] [Recut]

section

variable [AlmanacTables] [Zoom] [Desk] [Calendar]

omit [GenericTheory] [Rim.Receipt] [Geod.LensTheory] [Recut] in
theorem run {p : Province} {s : Stagebill} {a : Take} {t} (hp : p.OK) (hs : s.OK p)
    (hr : a.role = .fly) (ha : a.Pays s t) : Run a t := by
  have ad : Admission t a.b := by
    rw [ha.eq]
    apply admission (k := a.crop) (Cash.audit hp hs)
    · rw [hs.hall]; exact hp.depot.d_eq
    · have f := ha.fees
      rw [ha.eq, hr] at f
      exact f
  have load : Loaded a s := by
    refine ⟨ha.eq, hr, ?_⟩
    have h := ha.plays
    rwa [Take.plays, hr, Fit.eq, Show.colors] at h
  have spindle := Shuttle.pencils hp hs load
  have valid := valid hs ha
  obtain ⟨_, g⟩ := Lining.scene hp
  have c := Cellar.screens hp
  have d : Studio s.b.hall Calendar.dw Cinema.camera :=
    hs.hall.symm ▸ Cinema.plays c.palace.camera
  have reel v := (c.film hs).reel v (le_max_left ..) (le_max_right ..)
  refine ⟨ha.eq.symm ▸ waters hp hs, hr, ad, spindle.cut, spindle.dialed, ⟨_, g.lit valid hr⟩,
    Film.clean hp valid, ?_, ha.eq.symm ▸ d.rules, fun v => ha.eq.symm ▸ d.projects (reel v)⟩
  intro v m e
  rw [ha.eq, hs.hall]
  exact Armor.Axle.rolls hp hs.taut (hs.hall ▸ (reel v).toAir) (reel v).fare m e

omit [Rim.Receipt] [Geod.LensTheory] in
theorem glides {p : Province} {s : Stagebill} {a : Take} {t} (hp : p.OK) (hs : s.OK p)
    (hr : a.role = .fly) (ha : a.Pays s t) : Glides p a t := by
  have r := run hp hs hr ha
  have hall : a.b.hall = p.hall := ha.eq.symm ▸ hs.hall
  refine ⟨r.adm, fun e v => hall ▸ r.fast e v, ?_,
    fun _ _ _ h => (r.haze h).1, fun _ v => r.clad v, ?_⟩
  · exact Recut.survey hp (valid hs ha) hr
  · intro h
    rw [hr] at h
    exact False.elim ((by decide : ¬ 6 ≤ Role.fly.rank) h)

theorem mixed : Role.fly.Mixed .rim := by
  intro p g hp hg d a d' b t _ role ha hb i
  rcases role with ⟨r, s⟩ | ⟨r, s⟩
  · have h := (glides hp (hg.day d) r ha).strong (coasts hp (hg.day d') s hb)
    exact duet (fun e v => (h e i v).1) (by rw [r]; decide)
  · have h := (glides hp (hg.day d') s hb).strong (coasts hp (hg.day d) r ha)
    exact duet (fun e v => (h i e v).2) (by rw [r]; decide)

end

/-- The mixed-layer contract. -/
public theorem blend : Blend where
  years := by
    intro _ _ _ _ _ _ hp hs _ _ r ha
    exact (glides hp hs r ha.pays).plays
  mixed := by intro _ _ _ _; exact mixed
  sync hp hs r s ha hb _ _ v e i z y same ptr met rim := by
    have g := glides hp hs r ha.pays
    have c := coasts hp hs s hb.pays
    exact sync g.adm.wide g.adm.cap g.adm.high
      (fun t => g.fast e (v t)) (fun t => c.soft i (v t)) same ptr met rim

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Fly.Strike.blend

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Strike
