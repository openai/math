module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Island.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.RateTools

/-!
# Moving in the stationary annulus

For sharp pose tests of glider pencils. We can lift through
any near anchor on a sufficiently slowly moving cartesian arc. The key
quantitative issue will be maintaining *relative* depth precision:
the wages obtained by taking cheap bounds on the whole inverse chart
would not suffice.

Here we also set up arc accounting along the lift, using the
`Flutter` vocabulary given for station islands.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Lace

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide Set J.Ray.Island

variable [Zoom]

variable {w p d : ℝ} {t s : K}

/-! ## Moving arcs -/

section
variable {A B R S : Type}
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  {f : K → A} {g : K → K}

/-- Division by a scale. -/
theorem unit_div (h : Flutter p g) {v : K} (k : Low w v) :
    Flutter (p - w) (fun t => g t / v) := by
  constructor
  · simp only [div_eq_mul_inv]; exact h.arc.mul (.const _)
  · intro _ ht; rw [← sub_div]; exact (h.change ht).div k

theorem unit_mul (h : Flutter p g) {v : K} (k : Price (-w) v) :
    Flutter (p - w) (fun t => g t * v) := by
  constructor
  · exact h.arc.mul (.const _)
  · intro _ ht; rw [← sub_mul, sub_eq_add_neg p w]; exact (h.change ht).mul k

variable [ArcTheory]

theorem high_between (h : Flutter p f) (ht : t ∈ delta) (hs : s ∈ delta) :
    High p (f t - f s) :=
  (h.high ht).sub_trans (h.high hs).sub_symm

variable [Reps A R] [Reps B S]

theorem slip {U : Set A} {b : A → B} (h : ShiftRate w U b) (k : Flutter p f)
    (hp : w ≤ p) (ht : t ∈ delta) (hx : f t ∈ U) :
    Flutter (p - w) (fun s => b (f s)) := by
  have m : MapsTo f delta (disc w (f t)) := fun _ hs => (high_between k hs ht).mono hp
  exact ⟨h.hol _ hx k.arc m, fun hs =>
    h.price_diff_disc hx (m hs) (m zero_mem_delta) (k.change hs)⟩

end

section

theorem low {x : K} (h : Pos w x) : Low w x := by
  simpa using (h.inv.inv (inv_ne_zero h.pos.ne'))

theorem pocketUnit {b : Ann K} (h : b.Regular w) : Pos (w + w) b.pocketUnit := by
  refine ⟨h.pocketUnit_pos, ?_, ?_⟩
  · rw [neg_add, ← sub_eq_add_neg]
    exact h.len.val.div (low h.a)
  · rw [Spine.pocketUnit, inv_div, neg_add, ← sub_eq_add_neg]
    exact h.a.val.div (low h.len)

theorem exact_red {b : Ann K} (h : b.Regular w) : ExactPrice 0 b.red := by
  rw [h.red]
  zprice +sign []

variable {b : Ann K} (h : b.Regular w) {u : K → KV 4}
include h

theorem px {x : K → K} (f : Flutter p x) : Flutter (p - w) (fun t => b.x (x t)) := by
  simp only [Ann.x, mul_comm b.a]
  exact unit_mul (f.sub (.const _)) h.a.val

theorem ax {x : K → K} (f : Flutter p x) : Flutter (p - w) (fun t => b.atDepth (x t)) :=
  .add (.const _) (unit_div f (low h.a))

theorem pocket (f : Flutter p u) : Flutter (p - (w + w)) (fun t => b.pocket (u t)) := by
  have f' i := unit_mul (f.apply i) (pocketUnit h).val
  have w2 : p - (w + w) ≤ p - w := by linarith only [h.width]
  apply Flutter.pi; intro i; fin_cases i
  · exact (unit_mul (f' 0) (w := 0) (by simpa using (exact_red h).price)).mono (by simp)
  · exact (unit_div (f' 1) (by zprice [] : Low 0 (3 : K))).mono (by simp)
  · exact (ax h (f.apply 2)).mono w2
  · exact (unit_div (f.apply 3) (low h.a)).mono w2

theorem unpocket (f : Flutter p u) : Flutter (p - (w + w)) (fun t => b.unpocket (u t)) := by
  have w2 : p - (w + w) ≤ p - w := by linarith only [h.width]
  apply Flutter.pi; intro i; fin_cases i
  · exact unit_div ((unit_div (f.apply 0) (exact_red h).low).mono (by simp))
      (low (pocketUnit h))
  · exact unit_div ((unit_mul (w := 0) (v := 3) (f.apply 1) (by zprice [])).mono (by simp))
      (low (pocketUnit h))
  · exact (px h (f.apply 2)).mono w2
  · exact (unit_mul (f.apply 3) h.a.val).mono w2

theorem level_pocket {q : KV 4} (k : q ∈ b.pocketBand) :
    b.level (b.pocketChart q) = q 2 := by
  have k' : b.pocket q ∈ b.band := k
  rw [Ann.level, Ann.pocketChart, Function.comp_apply, h.pitch_chart k']
  exact b.x_atDepth h.a.pos.ne' _

variable [ArcTheory]

theorem pocketChart (f : Flutter p u) (k : u 0 ∈ b.pocketBand) (e : 3 * w ≤ p) :
    Flutter (p - 3 * w) (fun t => b.pocketChart (u t)) :=
  (slip h.chart_reg (pocket h f) (by linarith only [e]) zero_mem_delta k).mono
    (by linarith only [])

theorem liftBranch {c : K × K} (f : Flutter p u) (ht : t ∈ delta)
    (k : b.Branch c (u t)) (e : w ≤ p) :
    Flutter (p - 3 * w) (fun s => b.unpocket (b.unchart c (u s))) :=
  (unpocket h (slip h.unchart_reg (.pair (.const c) f) e ht k)).mono
    (by linarith only [])

/-! ## Analytic lift of slow paths -/

private theorem room {q y : KV 4} (k : b.Near (q 2))
    (e : 2 * w ≤ p) (hdy : High p (y - b.chart q)) :
    b.Branch (q 1, q 3) y := by
  have e' : w ≤ p := by linarith only [e, h.width]
  have k' : q ∈ b.band := h.near_wide k
  have u : y ∈ b.tube := by
    have m := h.pitch_reg.high_diff (h.toCharted.into k') hdy e'
    rw [h.pitch_chart k'] at m
    have v : Low 0 (b.wide / 2) := by zprice [low h.wide]
    have s := (m.mono (sub_nonneg.mpr e)).abs_lt v
    rw [abs_of_pos (half_pos h.wide.pos)] at s
    exact (abs_sub_le _ _ _).trans_lt <|
      (add_lt_add s k).trans_le (by linarith only [h.near_small, h.wide.pos])
  let r := b.len / 1000
  have rp : 0 < r := div_pos h.len.pos (by norm_num)
  have rs : 100 * r < b.len := by unfold r; linarith only [h.len.pos]
  have near' i : |y i - b.chart q i| ≤ r :=
    (abs_of_pos rp) ▸ ((hdy.mono e').apply i).abs_lt
      (b := r) (by dsimp [r]; zprice [low h.len]) |>.le
  obtain ⟨z, hz, e, m⟩ := h.branch_near r k' u near' rs
  have m' i := (m i).trans_lt (((div_lt_one h.len.pos).mpr rs).trans (by norm_num : (1 : K) < 2))
  exact ⟨z, hz, m' 1, m' 3, e⟩

/-- Lifting through an arbitrary near anchor. A single chart
branch works since even our weakest motion hypothesis allows
level control. -/
theorem lift {q : KV 4} (f : Flutter p u) (ht : t ∈ delta) (k : b.Near (b.atDepth (q 2)))
    (e : 2 * w ≤ p) (hct : b.pocketChart q = u t) :
    ∃ v, v t = q ∧ Flutter (p - 3 * w) v ∧
      ∀ s ∈ delta, v s ∈ b.pocketBand ∧ b.pocketChart (v s) = u s := by
  let z := b.pocket q
  let c := (z 1, z 3)
  change b.chart z = _ at hct
  change b.Near (z 2) at k
  have m {s} (hs : s ∈ delta) : b.Branch c (u s) :=
    room h k e (hct.symm ▸ high_between f hs ht)
  refine ⟨_, ?_, liftBranch h f ht (m ht) (by linarith only [e, h.width]), ?_⟩
  · rw [← hct, h.unchart_chart (h.near_wide k)]
    · exact h.unpocket_pocket q
    all_goals norm_num [c]
  · intro s hs
    rcases m hs with ⟨z', k', m₁, m₃, hz'⟩
    rw [←hz', h.unchart_chart k' m₁ m₃]
    change (b.pocket (b.unpocket z')) ∈ b.band ∧ b.chart _ = b.chart z'
    rw [h.pocket_unpocket]
    exact ⟨k', rfl⟩

omit [ArcTheory] in
theorem level_high {x y : KV 4} (v : High p (x - y)) :
    High (p - w) (b.level x - b.level y) := by
  obtain ⟨i, -, hi⟩ :=
    Finset.exists_max_image Finset.univ (fun i => |(x - y) i|) Finset.univ_nonempty
  have hz := h.pitch_lip x y _ fun j => hi j (Finset.mem_univ _)
  have high : High (p - w) (b.pitch x - b.pitch y) :=
    (High.div (by
      simpa only [zero_add] using
        (show Price 0 (100 : K) by zprice []).mul_high (v.apply i).abs) (low h.len)).of_abs_le
      (hz.trans (le_abs_self _))
  rw [Ann.level, Ann.level, Ann.x, Ann.x, ←mul_sub, sub_sub_sub_cancel_right]
  simpa only [zero_add] using
    (Price.one.of_le h.a.pos.le h.a_le).mul_high high

end

/-! ## Retaining relative depth precision -/

/-- A motion test through any base, up to a maximum
valuation of interest set by a crop-depth scale `α`. The
`depth` requirement on a path asks for high-price differences at any
tested valuation X reached by the depth at any point. -/
structure Held (b : Ann K) (α : K) (p : ℝ) (z : K → KV 4) : Prop where
  float : Flutter p z
  depth {t s : K} : t ∈ delta → s ∈ delta →
    ∀ {X}, Price X α → Price X (b.level (z t)) →
      High (X + p) (b.level (z s) - b.level (z t))

variable {b : Ann K} {α : K} {z y : K → KV 4} {X : ℝ}

/-- It suffices to test at zero. -/
theorem held (hp : 0 ≤ p) (f : Flutter p z)
    (v : ∀ X, Price X α → Price X (b.level (z 0)) →
      ∀ t ∈ delta, High (X + p) (b.level (z t) - b.level (z 0))) :
    Held b α p z := by
  refine ⟨f, fun {t s} ht hs {X} ha hX => ?_⟩
  have h0 : Price X (b.level (z 0)) := by
    by_contra h
    obtain ⟨Y, hY⟩ := exists_exact (Low.of_not h).ne_zero
    have hx : Y < X := not_le.mp fun l => h (hY.price.mono l)
    zprice [hx, hp, hX, hY, v Y (ha.mono hx.le) hY.price t ht]
  exact (v X ha h0 s hs).sub_trans (v X ha h0 t ht).sub_symm

/-- Relative depth motion required only when the depth
has price higher than a cutoff. -/
theorem held_edge [ArcTheory] (h : b.Regular w) {e : ℝ}
    (ha : 0 < α) (f : Flutter p z)
    (v : High e (b.level (z 0)) → ∀ t ∈ delta,
      High p ((b.level (z t) - b.level (z 0)) / (α + |b.level (z 0)|)))
    (hd : 0 ≤ d) (hl : d ≤ p) (hk : d + e ≤ p - w) :
    Held b α d z := by
  refine held hd (f.mono hl) fun X haX hX t ht => ?_
  rcases le_or_gt X e with xx | xx
  · exact (level_high h (f.high ht)).mono
      ((add_comm X d).le.trans <| (add_le_add le_rfl xx).trans hk)
  have u := (v (hX.high xx) t ht).mul_price (haX.add hX.abs)
  rw [div_mul_cancel₀ _ (by positivity), add_comm] at u
  exact u.mono (add_le_add le_rfl hl)

/-- Motion test on pocket coordinates. -/
theorem held_view [ArcTheory] (h : b.Regular w) (ha : 0 < α)
    (f : Flutter p z) (hb : ∀ t ∈ delta, z t ∈ b.pocketBand)
    (v : ∀ t ∈ delta, High p ((z t 2 - z 0 2) / max |z 0 2| α))
    (hk : 3 * w ≤ p) :
    Held b α (p - 3 * w) (fun t => b.pocketChart (z t)) := by
  refine held (sub_nonneg.mpr hk) (pocketChart h f (hb _ zero_mem_delta) hk)
    fun X haX hX t ht => ?_
  rw [level_pocket h (hb _ zero_mem_delta)] at hX ⊢
  rw [level_pocket h (hb t ht)]
  have m : Price X (max |z 0 2| α) := by
    rcases max_choice |z 0 2| α with k | k
    · rw [k]; exact hX.abs
    · rw [k]; exact haX
  have u := (v t ht).mul_price m
  rw [div_mul_cancel₀ _ (ha.trans_le (le_max_right _ _)).ne'] at u
  exact u.mono (by linarith only [h.width])

theorem Held.mono (h : Held b α p z) (k : d ≤ p) : Held b α d z :=
  ⟨h.float.mono k, fun ht hs _ ha e => (h.depth ht hs ha e).mono (add_le_add le_rfl k)⟩

theorem Held.congr (h : Held b α p z) (e : EqOn z y delta) : Held b α p y := by
  refine ⟨h.float.congr e, ?_⟩
  intro _ _ ht hs
  rw [←e ht, ←e hs]
  exact fun hx => h.depth ht hs hx

/-! ## Challenges

Pose tests include nearby paths. The relative precision statement
still costs no appreciable extra width: we invoke it at a depth valuation
matched by the challenge path. -/

variable {r : ℝ}

/-- Tracking level differences even across the two paths. -/
theorem Held.cross (h : b.Regular w) (f : Held b α p z) (hp : 0 ≤ p)
    (ht : t ∈ delta) (ht' : High r (y t - z t))
    (ha : Price X α) (hX : Price X (b.level (y t))) (e : X + p ≤ r - w)
    (hs : s ∈ delta) :
    High (X + p) (b.level (z s) - b.level (y t)) := by
  have n := (level_high h ht').mono e
  have c : Price X (b.level (z t)) := by
    simpa only [sub_sub_cancel] using hX.sub (n.mono (le_add_of_nonneg_right hp)).price
  exact (f.depth ht hs ha c).sub_trans n.sub_symm

/-- Challenge through a matched depth. -/
structure Fitted (b : Ann K) (X p : ℝ) (y : K → KV 4) : Prop where
  float : Flutter p y
  depth : ∀ s ∈ delta, High (X + p) (b.level (y s) - b.level (y 0))

theorem Held.fitted (h : b.Regular w) (f : Held b α p z) (hp : 0 ≤ p) (pr : p ≤ r)
    (a : Arc y) (v : ∀ t ∈ delta, High r (y t - z t))
    (ht : t ∈ delta) (ha : Price X α) (hX : Price X (b.level (y t))) (e : X + p ≤ r - w) :
    Fitted b X p y := by
  have hst {s} (hs : s ∈ delta) :=
    ((level_high h (v s hs)).mono e).sub_trans (f.cross h hp ht (v t ht) ha hX e hs)
  refine ⟨⟨a, fun hs => ?_⟩, fun _ hs => (hst hs).sub_trans (hst zero_mem_delta).sub_symm⟩
  exact (((v _ hs).mono pr).price.sub_trans (f.float.change hs)).sub_trans
    ((v _ zero_mem_delta).mono pr).price.sub_symm

/-- Precision after stationary lifting. Only an absolute precision
fee is incurred. -/
theorem Fitted.lift [ArcTheory] (h : b.Regular w) (u : Fitted b X p y)
    {q : KV 4} (ht : t ∈ delta) (k : b.Near (b.atDepth (q 2)))
    (e : 2 * w ≤ p) (hct : b.pocketChart q = y t) :
    ∃ v, v t = q ∧ Flutter (p - 3 * w) v ∧ Flutter (X + p) (fun s => v s 2) ∧
      ∀ s ∈ delta, v s ∈ b.pocketBand ∧ b.pocketChart (v s) = y s := by
  obtain ⟨v, hq, vm, vy⟩ := Lace.lift h u.float ht k e hct
  have eq {s} (hs : s ∈ delta) : b.level (y s) = v s 2 :=
    (vy s hs).2 ▸ level_pocket h (vy s hs).1
  refine ⟨v, hq, vm, ⟨vm.arc.apply 2, fun hs => ?_⟩, vy⟩
  rw [←eq hs, ←eq zero_mem_delta]
  exact (u.depth _ hs).price

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Lace
