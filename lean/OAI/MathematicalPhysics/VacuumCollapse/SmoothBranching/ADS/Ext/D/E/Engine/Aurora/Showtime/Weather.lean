module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Showtime.Seats

/-!
# Layout and tracking

Second part of show geometry. Moving within a cell or along a ray,
we study stability of the working regions, incidence and births,
and arc probes. Assuming the `Rig`, we establish:

* `Atlas.Layout` and the move estimate,
* `Jar.Weather` (the whole system of tracking estimates).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Showtime

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped KArith RealArith

open ZoomCalc Place T.Glide
variable [Request] [Design] [Forecast] [Zoom]
open scoped FastAdd ZoomCalc.Fast.Table ZoomCalc.Fast
variable {b : Book} {a : Atlas b} {j : Jar b}

/-!
## Perturbations within a cell

Defining stall membership by shutter membership, we show invariance
under narrow changes in just two spatial coordinates using the gauge
comparison. Row slots are stable as well, since the intercept hardly
changes. We also get a rough diameter estimate in *all* coordinates,
including fibers, under price-zero changes.

The final lemma here pays for longer moves along a row, yielding the
move estimate of the show geometry.
-/

section

section Prices
omit [Request] [Design] [Forecast]
variable {u : ℝ} {x y : K}

theorem price_step (p : Price u x) (d : Price u (y-x)) : Price u y := by
  simpa using d.add p

theorem high_step (p : High u x) (d : High u (y-x)) : High u y := by
  simpa using d.add p

theorem strict (p : High u x) (l : Low u y) : x ≺ₖ y :=
  ((high_iff_kstrict.mp p).trans_bound (low_iff_kbound.mp l)).down

theorem strict_step {z : K} (p : x ≺ₖ z) (d : y-x ≺ₖ z) : y ≺ₖ z := by
  simpa using d.add p

theorem price_sq {x : K} (p : Price 0 x) : Price 0 (x^2) := by
  simpa using p.pow 2

theorem exact_sq {x : K} (p : ExactPrice u x) : ExactPrice (2*u) (x^2) := by
  simpa using p.pow 2

theorem exact_two : ExactPrice 0 (2 : K) := by
  simpa only [map_ofNat] using (ExactPrice.real (by karith : (2:ℝ) ≠ 0))

end Prices

/-- Change in pen space. The first point is the target. -/
def Nigh (u : ℝ) (q' q : KV 4) :=
  High u (q' 2 - q 2) ∧ High u (q' 3 - q 3)

variable {q q' : KV 4} {u : ℝ} {c : a.Cell}

namespace Nigh
omit [Request] [Design] [Forecast] in
theorem of_high (d : High u (q' - q)) : Nigh u q' q :=
  ⟨d.apply 2, d.apply 3⟩

omit [Request] [Design] [Forecast] in
theorem symm (d : Nigh u q' q) : Nigh u q q' :=
  ⟨d.1.sub_symm, d.2.sub_symm⟩

omit [Request] [Design] [Forecast] in
theorem trans {q''} (d : Nigh u q'' q') (e : Nigh u q' q) : Nigh u q'' q :=
  ⟨d.1.sub_trans e.1, d.2.sub_trans e.2⟩

omit [Request] [Design] [Forecast] in
theorem mono (d : Nigh u q' q) {v : ℝ} (l : v ≤ u) : Nigh v q' q :=
  ⟨d.1.mono l, d.2.mono l⟩

omit [Request] [Design] [Forecast] in
theorem patch (d : Nigh 0 q' q) (m : q ∈ Glass.patch) : q' ∈ Glass.patch :=
  ⟨price_step m.1 d.1.price, price_step m.2 d.2.price⟩

theorem node (d : Nigh u q' q) {n} (m : a.OnNode c q u n) : a.OnNode c q' u n :=
  ⟨d.1.price.sub_trans m.1, d.2.price.sub_trans m.2⟩

end Nigh

omit [Request] [Design] [Forecast] in
theorem patch_step (m : q ∈ Glass.patch) (d : Price 0 (q'-q)) : q' ∈ Glass.patch :=
  ⟨price_step m.1 (d 2), price_step m.2 (d 3)⟩

namespace Rig
variable (h : Rig a)
include h

theorem write (c : a.Cell) (job) (m : q ∈ Glass.patch) :
    a.Link c job (a.mark c job q) ((a.lensAt c).port q) 0 q := by
  simpa only [send_zero] using h.meter.write c job 0 m

theorem space (c : a.Cell) (n : q' ∈ Glass.patch) (m : q ∈ Glass.patch)
    (l : u ≤ 0.2*b.d) :
    High (2*b.d + u) ((a.lensAt c).port q' 2 - (a.lensAt c).port q 2) ∧
    High (b.d + u) ((a.lensAt c).port q' 3 - (a.lensAt c).port q 3) ↔ Nigh u q' q := by
  obtain ⟨job⟩ := (inferInstance : Nonempty (Job b.page))
  exact (h.meter.gauge (h.write c job n) (h.write c job m) l).spatial

theorem depth_step (c : a.Cell) (m : q ∈ Glass.patch) (d : Nigh 0 q' q) :
    High (2*b.d) ((a.lensAt c).port q' 2 - (a.lensAt c).port q 2) := by
  simpa only [add_zero] using
    ((h.space c (d.patch m) m (by karith [h.d])).mpr d).1

theorem stalls_make (m : q ∈ Glass.patch)
    (v : Fuzzy b.baseboard ((a.lensAt c).port q 2)) : q ∈ a.Stalls c :=
  have w := h.into c m
  ⟨m, h.win_head w, w.1, (Floor.iff b).mpr v⟩

theorem stalls_step (m : q ∈ a.Stalls c) (d : Nigh 0 q' q) : q' ∈ a.Stalls c :=
  h.stalls_make (d.patch m.1)
    ((depth m.2).1.perturb_right (Floor.base_low b) (h.depth_step c m.1 d))

theorem seats_step (m : q ∈ a.Seats c) (d : Nigh 0 q' q) : q' ∈ a.Seats c :=
  ⟨h.stalls_step m.1 d,
    strict_step m.2.1 (strict d.2 h.tariff.stretch.low),
    strict_step m.2.2 (strict d.1 (by simpa using (exact_sq h.tariff.stretch).low))⟩

variable {r : Ray b.page}

theorem line (w : a.works c r.node.job) : a.LineOK c r := (h.turf w).line rfl

omit h in
theorem intercept_sub :
    a.intercept c r q' - a.intercept c r q =
      (q' 2 - q 2) - (a.line c r).vX * (q' 3 - q 3) := by
  rw [Atlas.intercept, Atlas.intercept, sub_sub_sub_cancel_right, sub_sub_sub_comm, mul_sub]

theorem intercept_step (w : a.works c r.node.job) (d : Nigh u q' q) :
    High u (a.intercept c r q' - a.intercept c r q) := by
  rw [intercept_sub]
  exact d.1.sub (by simpa using (h.line w).x.mul_high d.2)

theorem row_step (w : a.works c r.node.job) (m : q ∈ a.rowSeats c r)
    (d : Nigh 0 q' q) : q' ∈ a.rowSeats c r :=
  ⟨h.seats_step m.1 d, high_step m.2 (h.intercept_step w d)⟩

/-! ### Diameter

Use the cell's rough diameter *after sliding BOTH points into the
price-zero slab*. -/

private theorem port_zero (c : a.Cell) (n : Price 0 q') (m : Price 0 q) :
    Price (0.8*b.d) ((a.lensAt c).port q' - (a.lensAt c).port q) :=
  (((h.lit c).drift n).sub_trans ((h.lit c).drift m).sub_symm).mono (by karith [h.d])

omit h [Request] [Design] [Forecast] in
private theorem slide_sub (t z) : slide t z q' - slide t z q = q'-q :=
  add_sub_add_right_eq_sub ..

theorem diameter (c : a.Cell) (m : q ∈ Glass.patch) (d : Price 0 (q'-q)) :
    Price (0.8*b.d) ((a.lensAt c).port q' - (a.lensAt c).port q) := by
  have p : Price 0 (slide (-q 0) (-q 1) q) := by
    apply quad
    · rw [slideT, add_neg_cancel]; exact .zero
    · rw [slideZ, add_neg_cancel]; exact .zero
    · rw [slideX]; exact m.1
    · rw [slideY]; exact m.2
  have n : Price 0 (slide (-q 0) (-q 1) q') := by
    rw [← slide_sub (-q 0) (-q 1)] at d
    simpa using d.add p
  have k := h.port_zero c n p
  rwa [(h.lit c).slide_eq, (h.lit c).slide_eq, slide_sub] at k

/-! ### Vert and mark -/

theorem cube : Price (0.6*b.d) (a.lamp.τ^3) := by
  have k := h.clear.price.price.pow 3
  norm_num only [Nat.cast_ofNat] at k
  exact k.mono (by karith)

theorem vert_step (d : High u (q'-q)) : High u (a.vert q' - a.vert q) := by
  rw [Atlas.vert, Atlas.vert, sub_sub_sub_comm, ← mul_sub]
  exact (d.apply 1).sub ((h.cube.mul_high (d.apply 0)).mono (by karith [h.d]))

theorem mark_step (c : a.Cell) (job) (m : q ∈ Glass.patch) (n : q' ∈ Glass.patch)
    (l : u ≤ 0.2*b.d) (v : High (b.clock + u) (a.vert q' - a.vert q)) :
    High u (a.mark c job q' - a.mark c job q) :=
  (h.meter.gauge (h.write c job n) (h.write c job m) l).pulse.mpr v

theorem vZ (w : a.works c r.node.job) : Price 0 (a.line c r).vZ :=
  (h.line w).z.mono (Rates.narrow_pos b).le

theorem cost (w : a.works c r.node.job) : Price 0 (a.line c r).cost := by
  have k := (price_sq (h.vZ w)).add (price_sq (h.line w).x)
  simpa only [sub_self] using! k.div exact_two.low

theorem slope_price (w : a.works c r.node.job) : Price b.narrow (slope a c r) :=
  (h.line w).z.sub ((h.cube.mul (h.cost w)).mono (by karith [Rates.narrow_le b, h.d]))

theorem ruling (w : a.works c r.node.job) : Price 0 (a.line c r).ruling :=
  quad (h.cost w) (h.vZ w) (h.line w).x Price.one

theorem move_price (w : a.works c r.node.job) (q) {z} (p : Price 0 z) :
    Price 0 (move a c r q z - q) := by
  rw [move, add_sub_cancel_left]
  simpa only [add_zero] using p.smul (h.ruling w)

omit h in
theorem moveX (z) : move a c r q z 2 = q 2 + z * (a.line c r).vX := rfl

omit h in
theorem moveY (z) : move a c r q z 3 = q 3 + z :=
  congrArg _ (mul_one z)

omit h in
theorem move_intercept (z) : a.intercept c r (move a c r q z) = a.intercept c r q := by
  rw [Atlas.intercept, moveX, moveY, Atlas.intercept]
  karith

theorem move_high (w : a.works c r.node.job) (q) {z z'} (dz : High u (z'-z)) :
    High u (move a c r q z' - move a c r q z) := by
  rw [move, move, add_sub_add_left_eq_sub, ← sub_smul]
  simpa only [add_zero] using dz.smul_price (h.ruling w)

theorem move_nigh (w : a.works c r.node.job) (d : Nigh u q' q) {z z'} (dz : High u (z'-z)) :
    Nigh u (move a c r q' z') (move a c r q z) := by
  refine (Nigh.of_high (h.move_high w q' dz)).trans ?_
  simpa only [Nigh, moveX, moveY, add_sub_add_right_eq_sub] using d

theorem move_mark (w : a.works c r.node.job) (m : q ∈ Glass.patch) {z} (p : Price 0 z) :
    move a c r q z ∈ Glass.patch ∧
      High b.band (a.mark c r.node.job (move a c r q z) - a.mark c r.node.job q) := by
  have n := patch_step m (h.move_price w q p)
  have l : b.band ≤ 0.2*b.d := by
    karith [Rates.band_clock b, Rates.narrow_le b, Rates.clock_pos b]
  refine ⟨n, h.mark_step _ _ m n l ?_⟩
  have eq : a.vert (move a c r q z) - a.vert q = z * slope a c r := by
    change (q 1 + z * (a.line c r).vZ) - _ * (q 0 + z * (a.line c r).cost) - _ = _
    rw [slope, Atlas.vert]
    karith
  rw [eq]
  exact (p.mul (h.slope_price w)).high (by karith [Rates.band_clock b])

end Rig

end

/-!
## Layout of rays

Relate cell-coordinate depth to intrinsic depth and hence calendar
day. Turn the runway bounds from the venue into fuzzy comparisons with
birth depth; for points within a positive-price width of the node,
we get comparisons both ways and control on day itself. We also give
the incidence rules for rays in terms of intercept widths.
-/

section

variable {c : a.Cell} {q q' : KV 4} {u : ℝ} {n : Node b.page} {r : Ray b.page}

omit [Request] [Design] [Forecast] in
theorem fuzzy_pair {x y : K} (h : x-y ≺ₖ y) : Fuzzy x y ∧ Fuzzy y x := by
  have l := klittle_base_iff.mp h.little
  refine ⟨fun ε p => (sub_le_iff_le_add').mp ((le_abs_self _).trans (l ε p)),
    Fuzzy.neg_iff.mp (fun ε p => ?_)⟩
  rw [abs_neg, ← sub_le_iff_le_add', neg_sub_neg]
  exact (le_abs_self _).trans (by rw [abs_sub_comm]; exact l ε p)

namespace Rig
variable (h : Rig a)
include h

/-! ### Deep and day -/

theorem deep_error (c : a.Cell) (m : q ∈ Glass.patch) :
    Price (2.9*b.d) ((a.lensAt c).port q 2 - a.deep c q) := by
  obtain ⟨job⟩ := (inferInstance : Nonempty (Job b.page))
  exact (h.write c job m).depth

theorem deep_high (c : a.Cell) (m : q ∈ Glass.patch) :
    High (2*b.d) ((a.lensAt c).port q 2 - a.deep c q) :=
  (h.deep_error c m).high (by karith [h.d])

theorem deep_pair (m : q ∈ a.Stalls c) :
    Fuzzy (a.deep c q) ((a.lensAt c).port q 2) ∧
    Fuzzy ((a.lensAt c).port q 2) (a.deep c q) :=
  fuzzy_pair (strict (h.deep_high c m.1).sub_symm (depth m.2).2.2)

theorem unit_pos : 0 < a.stretch * b.δ^2 :=
  mul_pos h.pos (pow_pos h.tariff.δ_pos _)

theorem unit_rate : ExactPrice (2*b.d) (a.stretch * b.δ^2) := by
  simpa only [zero_add] using h.tariff.stretch.mul (exact_sq h.tariff.δ)

theorem day_value (t x) :
    t - a.toFieldData.day b x = (x - a.depth t)/(a.stretch * b.δ^2) := by
  rw [FieldData.day, Atlas.depth, FieldData.depth, sub_div, mul_div_cancel_right₀ _ h.unit_pos.ne']
  abel

theorem day_high {x y} (d : High (2*b.d) (x-y)) :
    High 0 (a.toFieldData.day b x - a.toFieldData.day b y) := by
  rw [FieldData.day, FieldData.day, sub_sub_sub_cancel_left, ← sub_div]
  simpa only [sub_self] using d.sub_symm.div h.unit_rate.low

theorem tall_base (w : a.works c n.job) : Fuzzy b.baseboard (a.depth (a.birth c n)) := by
  refine .of_le (le_trans ?_ ((h.gap w).tall rfl))
  change 1e-20 * (1e-14 * b.δ^2) ≤ _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by karith) (sq_nonneg _)

theorem tall (w : a.works c n.job) : Low (2*b.d) (a.depth (a.birth c n)) :=
  (h.tall_base w).low (Floor.base_pos b).le (Floor.base_low b)

theorem tall_bound (w : a.works c n.job) : b.δ^2 ≲ₖ a.depth (a.birth c n) := by
  refine kbound_iff.mpr ⟨10, by karith, ?_⟩
  rw [abs_of_nonneg (sq_nonneg _), abs_of_pos ((h.tall_base w).pos (Floor.base_pos b)),
    map_ofNat]
  karith [(h.gap w).tall (n := n) rfl, sq_nonneg b.δ]

theorem born (w : a.works c r.node.job) (m : q ∈ a.Stalls c) (y : High 0 (a.intercept c r q)) :
    q ∈ a.rowSeats c r ∧ Fuzzy ((a.lensAt c).port q 2) (a.depth (a.birth c r.node)) := by
  have f := (h.deep_pair m).2
  have s := f.nonneg (depth m.2).2.1.le
  refine ⟨⟨⟨m, (h.line w).bounds m.1 y ((neg_nonpos.mpr (sq_nonneg _)).trans s)⟩, y⟩, f.trans ?_⟩
  rcases le_total (a.deep c q) (a.depth (a.birth c r.node)) with g|g
  · exact Fuzzy.of_le g
  have k := (h.line w).born m.1 y
  rw [Atlas.penDay, h.day_value,
    max_eq_left (div_nonneg (sub_nonneg.mpr g) h.unit_pos.le)] at k
  have k := (mul_kstrict_mul_iff_right h.unit_pos.ne').mpr k
  rw [div_mul_cancel₀ _ h.unit_pos.ne', inv_mul_cancel_left₀ h.pos.ne'] at k
  exact (fuzzy_pair (k.trans_bound (h.tall_bound w))).1

/-! ### Intersections -/

omit h in
theorem wing_job (g : r ∈ n.wing) : r.node.job = n.job := by
  rcases g with g | ⟨_, g⟩
  · rw [g]
  cases n using Node.cases
  · rw [Node.prev_root] at g; cases g
  · rw [Node.prev_kid] at g
    cases g; rfl

omit h in
theorem wing_works (w : a.works c n.job) (g : r ∈ n.wing) : a.works c r.node.job :=
  (wing_job g).symm ▸ w

theorem intercept_zero (w : a.works c n.job) (g : r ∈ n.wing) :
    a.intercept c r (a.center c n) = 0 := by
  rcases g with rfl | ⟨_, g⟩
  · exact sub_self _
  · exact (h.turf w).prev rfl g

theorem intercept (w : a.works c n.job) (g : r ∈ n.wing) :
    a.intercept c r q = q 2 - a.x c n - (a.line c r).vX * (q 3 - a.s c n) := by
  have e := intercept_sub (c := c) (r := r) (q' := q) (q := a.center c n)
  rw [h.intercept_zero w g, sub_zero] at e
  exact e

theorem edge_price (w : a.works c n.job) (g : r ∈ n.wing) (v : a.OnNode c q u n) :
    Price u (a.intercept c r q) := by
  rw [h.intercept w g]
  exact v.1.sub (by simpa using (h.line (wing_works w g)).x.mul v.2)

omit h in
theorem nigh_node (pos : 0 < u) (v : a.OnNode c q u n) : Nigh 0 q (a.center c n) :=
  ⟨v.1.high pos, v.2.high pos⟩

theorem node (w : a.works c n.job) (pos : 0 < u) (v : a.OnNode c q u n) :
    (∀ r ∈ n.wing, Price u (a.intercept c r q)) ∧
    (∀ r : Ray b.page, r.node.job = n.job → High 0 (a.intercept c r q) → r ∈ n.wing) := by
  refine ⟨fun _ g => h.edge_price w g v, fun r e y => ?_⟩
  have rwk : a.works c r.node.job := e.symm ▸ w
  exact (h.turf w).incidence rfl e (high_step y (h.intercept_step rwk (nigh_node pos v).symm))

theorem wing (w : a.works c n.job) {s : Ray b.page} (g : r ∈ n.wing) (f : s ∈ n.wing)
    (ne : r ≠ s) (p : Price u (a.intercept c r q)) (l : Price u (a.intercept c s q)) :
    a.OnNode c q u n := by
  rw [h.intercept w g] at p
  rw [h.intercept w f] at l
  have d := (h.turf w).slope (wing_job g) (wing_job f) ne
  have y := (l.sub p).div d
  rw [sub_zero, sub_sub_sub_cancel_left, ← sub_mul, mul_div_cancel_left₀ _ d.ne_zero] at y
  exact ⟨price_step (by simpa using (h.line (wing_works w g)).x.mul y) p, y⟩

/-! ### The central seat -/

theorem center_seats (w : a.works c n.job) : a.center c n ∈ a.Seats c := by
  have p := (h.turf w).center rfl
  have m : a.center c n ∈ Glass.patch := ⟨p 2, p 3⟩
  have d := h.deep_high c m
  rw [(h.turf w).depth rfl] at d
  have v := h.stalls_make m ((h.tall_base w).perturb_right (Floor.base_low b) d)
  obtain ⟨i⟩ := (inferInstance : Nonempty (Leg n.kind))
  have y : High 0 (a.intercept c (n.ray i) (a.center c n)) := by
    rw [h.intercept_zero w (.inl rfl)]
    exact .zero
  exact (h.born w v y).1.1

omit h in
theorem deep_diff (c : a.Cell) (q' q) :
    a.deep c q' - a.deep c q = a.lamp.D^2 *
      ((a.lensAt c).α * (q' 2 - q 2) -
        (a.lensAt c).κ * ((q' 3 + q 3) * (q' 3 - q 3))) := by
  rw [Atlas.deep, Atlas.deep, ← mul_sub, sub_sub_sub_comm,
    ← mul_sub, ← mul_sub, ← sq_sub_sq]

theorem deep_step (c : a.Cell) (m' : q' ∈ Glass.patch) (m : q ∈ Glass.patch)
    (x : Price u (q' 2 - q 2)) (y : Price u (q' 3 - q 3)) :
    Price (2*b.d + u) (a.deep c q' - a.deep c q) := by
  rw [deep_diff]
  apply (exact_sq h.tariff.dilation).price.mul
  exact Price.sub (by simpa using (h.tariff.α c).price.mul x)
    (by simpa using (h.tariff.κ c).price.mul ((m'.2.add m.2).mul y))

theorem born_node (w : a.works c n.job) (pos : 0 < u) (l : u ≤ 0.2*b.d)
    (v : a.OnNode c q u n) :
    q ∈ a.Seats c ∧ Price u (a.day ((a.lensAt c).port q) - a.birth c n) ∧
    Fuzzy (a.depth (a.birth c n)) ((a.lensAt c).port q 2) ∧
    Fuzzy ((a.lensAt c).port q 2) (a.depth (a.birth c n)) := by
  have s := h.center_seats w
  have t := h.seats_step s (nigh_node pos v)
  have d := h.deep_step c t.1.1 s.1.1 v.1 v.2
  rw [(h.turf w).depth rfl] at d
  have d := ((h.deep_error c t.1.1).mono (by karith [l, h.d])).sub_trans d
  have f := fuzzy_pair (strict (d.high (by karith [pos])) (h.tall w))
  refine ⟨t, Price.sub_symm ?_, f.symm⟩
  rw [Atlas.day, h.day_value]
  simpa using d.div h.unit_rate.low

/-! ### Placement by zone -/

private def Zone (b : Book) (d : Date b.page) (k : Kind) (x : K) :=
  (d.val : K) - 0.33 ≤ x ∧ (d.val ≠ Rung.steps b.page → x ≤ (d.val : K) + 0.73) ∧
    (k = .cut → |x| ≤ 0.20)

omit h in
private theorem zone_self {k : Kind} (d : Date b.page) (ne : k ≠ .cut) :
    Zone b d k d.val :=
  ⟨sub_le_self _ (by karith), fun _ => le_add_of_nonneg_right (by karith),
    fun e => (ne e).elim⟩

private theorem zone_job {job} (w : a.works c job) :
    Zone b job.date job.kind (a.rho c) := by
  have g := h.on_day c
  rw [h.purpose w] at g
  cases job with
  | cut _ =>
    have p : |a.rho c| ≤ 0.20 := g
    change Zone _ 0 _ _
    unfold Zone
    rw [Fin.val_zero, Nat.cast_zero]
    exact ⟨by karith [abs_le.mp p], fun _ => by karith [abs_le.mp p], fun _ => p⟩
  | star d _ =>
    simp only [Job.purpose, Atlas.Zone] at g
    change Zone b d .star _
    refine ⟨by karith [g.1], fun ne => ?_, by intro e; cases e⟩
    rw [ite_eq_right ne] at g
    exact sub_le_iff_le_add'.mp g.2
  | loom d =>
    rw [show a.rho c = d.val from g.2]
    exact zone_self d (by intro e; cases e)

private theorem zone (w : a.works c n.job) :
    Zone b n.date n.kind (a.birth c n) := by
  cases n using Node.cases
  · exact h.zone_job w
  · rw [Atlas.birth, Node.prev_kid]
    exact zone_self _ (by intro e; cases e)

/-! ### Layout -/

theorem layout : a.Layout where
  mark _ _ _ _ _ m n _ l d := h.mark_step _ _ m n l (h.vert_step d)
  neighbors _ _ _ m d :=
    ⟨h.stalls_step m (.of_high d), h.depth_step _ m.1 (.of_high d),
      h.diameter _ m.1 d.price⟩
  seats _ _ _ m d := h.seats_step m (.of_high d)
  wide _ _ w _ _ m d := h.row_step w m (.of_high d)
  born _ _ w _ := h.born w
  node _ _ w _ _ := h.node w
  wing _ _ w _ _ _ _ := h.wing w
  born_node _ _ w _ _ := h.born_node w
  later _ _ w := (h.zone w).1
  earlier _ _ w := (h.zone w).2.1
  cut _ _ w := (h.zone w).2.2
  tall _ _ := h.tall

end Rig

end

/-!
## Weather probes at the shutter

Near an occupied seat, the various probe criteria simplify. We give
the direct criterion in terms of widths within a cell and prove
that probes for which a seat is occupied can always be adjusted to
stay within that cell.
-/

section

open G.Wx

variable {w : Widths}

theorem xpos {u} (m : w.Moderate b u) : 0 < w.x :=
  (Rates.pad_pos b).trans_le (Rates.pad b m)

theorem upos {u} (m : w.Moderate b u) : 0 < u :=
  (Rates.blank_pos b).trans_le m.beat.1

private theorem zone_price {x} (m : x ∈ field b.yr) : Price (Rates.zone b) x := by
  rw [← price_abs_iff]
  refine Fuzzy.price m (abs_nonneg _) ?_
  have c : Price 0 (2.5 : K) := by
    have e : K.real 2.5 = 2.5 := by norm_num [map_ofNat]
    rw [← e]
    exact .real _
  simpa only [zero_add] using! c.mul b.yr.nextScale.Hdiam.price

private theorem zone_add {x} (d : High (Rates.zone b) x) : x ∈ field b.yr := by
  have g := d.abs_lt b.yr.nextScale.Hdiam.low
  have p := b.yr.nextScale.Hdiam_pos
  rw [abs_of_pos p] at g
  exact Fuzzy.of_le (g.le.trans (le_mul_of_one_le_left p.le (by karith)))

theorem cap (b : Book) {p : KV 4} (k : kappa b.yr (p 2) = 2*b.d) :
    (w.scope b).width p = w.pocket b := by
  have e : b.d + w.x + kappa b.yr (p 2)/2 = 2*b.d + w.x := by rarith [k]
  exact congrArg (fun x => ![w.time, w.time, x, b.d + w.x]) e

namespace Rig
variable (h : Rig a)
include h

theorem shutter_zone {p} (s : b.Shutter p) : p 2 ∈ field b.yr :=
  zone_add (s.depth.high ((Rates.zone_lt b).trans (by rarith [h.d])))

variable {v : K → KV 3} {p : K → KV 4}

theorem probe_iff (s : b.Shutter (p 0)) :
    Probe b.ann (w.scope b) v p ↔ Fair b.ann (w.gauge b) v ∧ Arc p ∧
      Set.MapsTo p delta (box (w.pocket b) (p 0)) := by
  rw [← cap b (p := p 0) (kappa_of_price _ s.depth)]
  exact ⟨fun r => ⟨r.fair, r.arc, r.move⟩, fun ⟨f, g, m⟩ => ⟨f, g, h.shutter_zone s, m⟩⟩

private theorem probe_band (wx : 0 < w.x)
    (r : Probe b.ann (w.scope b) v p) {t} (m : t ∈ delta) :
    p t ∈ b.ann.pocketBand ∧ kappa b.yr (p t 2) = kappa b.yr (p 0 2) := by
  have i : kappa b.yr (p 0 2) ≤ 2*b.d := kappa_le ..
  have d : High (b.d + w.x + kappa b.yr (p 0 2)/2) (p t 2 - p 0 2) := r.move m 2
  have k := kappa_congr b.yr (x := p 0 2) (d.mono (by rarith [i, wx]))
  have l : Rates.zone b ≤ kappa b.yr (p t 2) := by
    rw [k, le_kappa]
    exact ⟨(Rates.zone_lt b).le.trans (show b.d ≤ 2*b.d by rarith [h.d]), zone_price r.zone⟩
  have wi := Rates.zone_wide b
  rw [← h.ready.width] at wi
  refine ⟨Door.band h.regular (h.shallow ((price_kappa b.yr _).high ?_)), k⟩
  exact lt_of_lt_of_le (by rarith [wi, h.tariff.w]) l

private theorem deck_step {p q p' q' : KV 4}
    (m : p ∈ b.ann.pocketBand) (n : q ∈ b.ann.pocketBand)
    (m' : p' ∈ b.ann.pocketBand) (n' : q' ∈ b.ann.pocketBand)
    (k : b.ann.pocketChart q = b.ann.pocketChart p)
    (e : q'-p' = q-p) :
    b.ann.pocketChart q' = b.ann.pocketChart p' := by
  rw [Curtain.chart_eq h.regular n m] at k
  rw [Curtain.chart_eq h.regular n' m']
  have f (i) : q' i - p' i = q i - p i := congrFun e i
  rw [← sub_eq_zero, ← sub_eq_zero (a := q' 2), f, f, f, f, sub_eq_zero, sub_eq_zero]
  exact k

private theorem shutter_step (wx : 0 < w.x) {c p q}
    (s : b.Shutter p) (wp : p ∈ a.window c) (d : q ∈ box (w.pocket b) p) :
    b.Shutter q ∧ q ∈ a.window c := by
  have x : High (2*b.d) (q 2 - p 2) := (d 2).mono (le_add_of_nonneg_right wx.le)
  have y : Price b.d (q 3 - p 3) := (d 3).price.mono (le_add_of_nonneg_right wx.le)
  have xp := price_step wp.1 x.price
  refine ⟨fuzzy s xp ((Fuzzy.refl _).perturb_right (depth s).2.2 x) ?_, xp, y.sub_trans wp.2⟩
  exact y.mono (by karith [h.d])

theorem adjust (wx : 0 < w.x) (r : Probe b.ann (w.scope b) v p)
    {t} (m : t ∈ delta) {c q} (s : b.Shutter q) (wq : q ∈ a.window c)
    (eq : b.ann.pocketChart q = b.ann.pocketChart (p t)) :
    ∃ f : K → KV 4, Probe b.ann (w.scope b) v f ∧ f t = q ∧
      ∀ u ∈ delta, b.Shutter (f u) ∧ f u ∈ a.window c ∧
        b.ann.pocketChart (f u) = b.ann.pocketChart (p u) := by
  obtain ⟨bp, k⟩ := h.probe_band wx r m
  have bq := h.wide (h.shutter s)
  rw [← ((Curtain.chart_eq h.regular bq bp).mp eq).2.2.1, kappa_of_price _ s.depth] at k
  have d := r.move
  rw [cap b k.symm] at d
  let f := fun u => p u + (q-p t)
  have et : f t = q := add_sub_cancel ..
  have step {u u'} (i : u ∈ delta) (j : u' ∈ delta) : f u ∈ box (w.pocket b) (f u') := by
    rw [mem_box]; simp only [f, Pi.add_apply, add_sub_add_right_eq_sub]
    rw [← mem_box, box_eq (d j)]
    exact d i
  have seat {u} (i : u ∈ delta) : b.Shutter (f u) ∧ f u ∈ a.window c := by
    apply h.shutter_step wx s wq
    rw [← et]
    exact step i m
  refine ⟨f, (h.probe_iff (seat zero_mem_delta).1).mpr
    ⟨r.fair, r.arc.add (.const _), fun _ i => step i zero_mem_delta⟩, et, fun u i => ?_⟩
  obtain ⟨su, wu⟩ := seat i
  exact ⟨su, wu, h.deck_step bp bq (h.probe_band wx r i).1 (h.wide (h.shutter su))
    eq (add_sub_cancel_left ..)⟩

end Rig

omit [Request] [Design] [Forecast] in
theorem probe_congr {b : Ann K} {s : Scope} {v v' p p'} (r : Probe b s v p)
    (a : Set.EqOn v' v delta) (e : Set.EqOn p' p delta) : Probe b s v' p' where
  fair := {
    arc := r.fair.arc.congr a.symm
    time := fun t => by rw [a t, a zero_mem_delta]; exact r.fair.time t
    axis := fun t => by rw [a t, a zero_mem_delta]; exact r.fair.axis t
    pass := fun t => by rw [a t, a zero_mem_delta]; exact r.fair.pass t
  }
  arc := r.arc.congr e.symm
  zone := by rw [e zero_mem_delta]; exact r.zone
  move := fun _ t => by rw [e t, e zero_mem_delta]; exact r.move t

namespace Rig
variable (h : Rig j.a) {d : K → SeatPoint} {c : j.a.Cell} {t : K} {job : Job b.page}
include h

/-! ### Beat poses -/

private theorem beat_pose {u : ℝ} (l : 0 < u) {ξ : K → K}
    (a : Arc ξ) (x : Set.MapsTo ξ delta (disc u (ξ 0)))
    (k : ∀ r ∈ delta, IntK ((d r).2.1 - (ξ r - j.yaw (d r).1 (d r).2.2)))
    (m : t ∈ delta) (n : High 0 (j.beat (d t) - j.a.pulse c job)) :
    Arc (j.beat ∘ d) ∧ Set.MapsTo (j.beat ∘ d) delta (disc u (j.beat (d 0))) := by
  have change_beat {r} (i : r ∈ delta) : j.beat (d r) - j.beat (d t) = ξ r - ξ t := by
    refine h.beat_step n (High.mono (High.sub_trans (x i) (High.sub_symm (x m))) l.le) ?_
    rw [sub_sub_sub_comm, ← sub_sub_eq_add_sub, ← sub_sub_eq_add_sub]
    exact (k r i).sub (k t m)
  refine ⟨((a.sub (.const _)).add (.const _)).congr
    (fun _ i => (sub_eq_iff_eq_add.mp (change_beat i)).symm), fun r i => ?_⟩
  change High u (j.beat (d r) - _)
  rw [sub_eq_iff_eq_add.mp (change_beat i),
    sub_eq_iff_eq_add.mp (change_beat zero_mem_delta), add_sub_add_right_eq_sub,
    sub_sub_sub_cancel_right]
  exact x i

theorem pose {s : Show j} {q₀} (l : w.Moderate b s.x)
    (z : s.ZoomPose (w.scope b) d) (m : t ∈ delta)
    (p : j.Point c (d t) q₀) (n : High 0 (j.beat (d t) - j.a.pulse c job)) :
    ∃ q, j.Track w s.x c d q ∧ q t = q₀ := by
  obtain ⟨v, ξ, g, r, a, x, k⟩ := z
  obtain ⟨beat, width⟩ := h.beat_pose (upos l) a x (fun u i => (k u i).2.2) m n
  obtain ⟨f, r', ft, view⟩ := h.adjust (xpos l) r m p.stalls.2 (h.into c p.stalls.1)
    (p.screen.trans (k t m).2.1)
  refine ⟨fun u => (j.a.lensAt c).back (f u), ⟨?_, (h.hol_back c).arc r'.arc
    (fun u i => (view u i).2.1), ?_, beat, width⟩, ?_⟩
  · intro u i
    obtain ⟨sf, wf, e⟩ := view u i
    refine ⟨⟨h.into_back c wf, ?_⟩, ?_⟩
    · rwa [h.right c wf]
    · rw [Atlas.screen, h.right c wf, e, (k u i).2.1]
  · exact probe_congr r' (fun u i => (k u i).1) (fun u i => h.right c (view u i).2.1)
  · exact (congrArg _ ft).trans (h.left c p.stalls.1)

omit h in
theorem zoom {s : Show j} {q} (r : j.Track w s.x c d q) : s.ZoomPose (w.scope b) d := by
  refine ⟨_, _, _, r.probe, r.beat, r.width, fun u i => ⟨rfl, (r.point i).screen.symm, ?_⟩⟩
  rw [sub_sub_eq_add_sub]
  exact wrap.int _

end Rig

end

/-!
## Tracking

The one-cell estimates needed in the field geometry for a weather
probe, once adjusted to a spot on the screen. We use the atlas meter
to recover widths in cell coordinates. Throughout the probe,
membership in the various program slots and on the ray strips is
stable.
-/

section

/-- Given a rig, widths in the working range, a probe in one cell. -/
structure Test (j : Jar b) (w : Widths) (u : ℝ) (c : j.a.Cell)
    (d : K → SeatPoint) (q : K → KV 4) : Prop extends j.Track w u c d q where
  rig : Rig j.a
  mod : w.Moderate b u

variable {w : Widths} {u : ℝ} {c : j.a.Cell} {d : K → SeatPoint} {q : K → KV 4} {t t' : K}

namespace Test
variable (z : Test j w u c d q)
include z

theorem patch (i : t ∈ delta) : q t ∈ Glass.patch :=
  (z.point i).stalls.1

theorem seated (i : t ∈ delta) : j.Seated c (d t) (q t) :=
  z.rig.seated (z.point i)

theorem box_port (i : t ∈ delta) :
    (j.a.lensAt c).port (q t) ∈ box (w.pocket b) ((j.a.lensAt c).port (q 0)) :=
  ((z.rig.probe_iff (z.point zero_mem_delta).stalls.2).mp z.probe).2.2 i

theorem spatial (i : t ∈ delta) : Nigh w.x (q t) (q 0) :=
  (z.rig.space c (z.patch i) (z.patch zero_mem_delta) z.mod.x.2).mp
    ⟨z.box_port i 2, z.box_port i 3⟩

theorem nigh (i : t' ∈ delta) (k : t ∈ delta) : Nigh w.x (q t') (q t) :=
  (z.spatial i).trans (z.spatial k).symm

theorem nigh₀ (i : t' ∈ delta) (k : t ∈ delta) : Nigh 0 (q t') (q t) :=
  (z.nigh i k).mono (xpos z.mod).le

/-! ### Flying -/

theorem booth : Arc fun t => j.booth c (d t) (q t) := by
  unfold Jar.booth Book.fly slide
  simp only [div_eq_mul_inv]
  apply z.probe.arc.add
  apply quad
  · exact ((z.probe.fair.arc.apply 0).mul (.const _)).mul (.const _)
  · exact ((z.probe.fair.arc.apply 1).mul (.const _)).mul (.const _)
  · exact Arc.const _
  · exact Arc.const _

theorem week (i : t ∈ delta) :
    let dp := j.booth c (d t) (q t) - j.booth c (d 0) (q 0)
    High w.time (dp 0) ∧ (¬w.axial → High w.time (dp 1)) ∧
      High (2*b.d + w.x) (dp 2) ∧ High (b.d + w.x) (dp 3) := by
  have g := z.box_port i
  simp only [Jar.booth, Book.fly, Pi.sub_apply, slideT, slideZ, slideX, slideY]
  refine ⟨?_, fun ax => ?_, g 2, g 3⟩
  · rw [add_sub_add_comm, ← sub_div, ← sub_div]
    exact (g 0).add (z.probe.fair.time i)
  · rw [add_sub_add_comm, ← sub_div, ← sub_mul]
    exact (g 1).add (z.probe.fair.axis i ax)

/-! ### The link to the pen -/

private theorem linked_arc {B : Type} [Arcs B] {f : K → KV 4 → B}
    (a : Hol (Function.uncurry f) (Set.univ ×ˢ j.a.window c)) :
    Arc fun t => f (j.beat (d t)) (j.booth c (d t) (q t)) :=
  a.arc (z.beat.pair z.booth)
    (fun _ i => ⟨trivial, (z.seated i).view⟩)

theorem pen_arc (job) : Arc fun t => j.pen c job (d t) (q t) :=
  z.linked_arc (z.rig.meter.hol_unroll c job)

theorem time_arc (job) : Arc fun t => j.time c job (d t) (q t) :=
  z.linked_arc (z.rig.meter.hol_time c job)

theorem link (job) (i : t ∈ delta) :
    j.a.Link c job (j.beat (d t)) (j.booth c (d t) (q t))
      (j.time c job (d t) (q t)) (j.pen c job (d t) (q t)) :=
  z.rig.meter.read _ _ (z.seated i).view

theorem spatial_pen (job) (i : t ∈ delta) :
    Nigh w.x (j.pen c job (d t) (q t)) (j.pen c job (d 0) (q 0)) :=
  (z.rig.meter.gauge (z.link job i) (z.link job zero_mem_delta)
    z.mod.x.2).spatial.mp (z.week i).2.2

theorem vert (job) (i : t ∈ delta) :
    High (b.clock + u)
      (j.a.vert (j.pen c job (d t) (q t)) - j.a.vert (j.pen c job (d 0) (q 0))) :=
  (z.rig.meter.gauge (z.link job i) (z.link job zero_mem_delta)
    z.mod.beat.2).pulse.mp (z.width i)

theorem time_width (job) (i : t ∈ delta) :
    High w.time (j.time c job (d t) (q t) - j.time c job (d 0) (q 0)) :=
  ((z.rig.meter.gauge (z.link job i) (z.link job zero_mem_delta)
    z.mod.time.2).fibers ((z.vert job i).price.mono
      (add_nonneg (Rates.clock_pos b).le (upos z.mod).le))).1.mp (z.week i).1

/-! ### The tuple of launch coordinates -/

omit z in
private theorem tuple_arc {f : K → KV 4} {t v : K → K}
    (r : Ray b.page) (p : Arc f) (k : Arc t) (g : Arc v) :
    Arc (fun x => tuple j.a c r (f x) (t x) (v x)) := by
  apply quad
  · exact ((p.apply 2).sub ((Arc.const _).mul (p.apply 3))).sub (.const _)
  · exact ((p.apply 1).sub ((Arc.const _).mul (p.apply 0))).sub
      ((Arc.const _).mul (p.apply 3))
  · exact k
  · exact g

omit z in
private theorem tuple_box (h : Rig j.a) {r : Ray b.page} (a : j.a.works c r.node.job)
    {p p' : KV 4} {t t' v v' : K} (n : Nigh w.x p' p)
    (g : High (w.x + b.clock) (j.a.vert p' - j.a.vert p))
    (k : High w.time (t' - t)) (l : High w.pass (v'-v)) :
    tuple j.a c r p' t' v' ∈ box (w.spark b) (tuple j.a c r p t v) := by
  refine quad (h.intercept_step a n) ?_ k l
  change High (w.x + b.clock) (row j.a c r p' - row j.a c r p)
  rw [row, row, sub_sub_sub_comm, ← mul_sub]
  exact g.sub (((h.slope_price a).mul_high n.2).mono
    (by rarith [Rates.band_clock b, Rates.band_pos b]))

theorem mark (r : Ray b.page) (a : j.a.works c r.node.job) (l : w.x ≤ u) :
    let f := fun t => mark j.a c r (j.beat (d t)) (j.booth c (d t) (q t)) ((d t).1 2)
    Arc f ∧ Set.MapsTo f delta (box (w.spark b) (f 0)) :=
  ⟨tuple_arc r (z.pen_arc _) (z.time_arc _) (z.probe.fair.arc.apply 2),
   fun _ i => tuple_box z.rig a (z.spatial_pen _ i)
     ((z.vert _ i).mono (by rarith [l])) (z.time_width _ i) (z.probe.fair.pass i)⟩

/-! ### Status stability -/

theorem beat_pair (i : t' ∈ delta) (k : t ∈ delta) :
    High u (j.beat (d t') - j.beat (d t)) :=
  High.sub_trans (z.width i) (High.sub_symm (z.width k))

theorem active {s : Show j} (hs : s.Sound) {job} (i : t ∈ delta) (k : t' ∈ delta)
    (a : s.Active (d t) c job) : s.Active (d t') c job := by
  have v := z.seated k
  refine ⟨v.lit, a.slot.works, a.slot.booked, v.shutter, v.window, ?_⟩
  have l := hs.program.pulse.2.trans ((Rates.pulse b).trans z.mod.beat.1)
  exact ((z.beat_pair k i).price.mono l).sub_trans a.slot.pulse

theorem hit {s : Show j} (hs : s.Sound) {job} (w : j.a.works c job)
    (i : t ∈ delta) (k : t' ∈ delta) {r} (a : s.program.Hit c job (j.here c (d t)) r) :
    s.program.Hit c job (j.here c (d t')) r := by
  refine ⟨a.job, a.allows, ?_⟩
  rw [Program.OnRay, (z.seated k).intercept]
  have b₀ := a.onRay
  rw [Program.OnRay, (z.seated i).intercept] at b₀
  have l := hs.program.pad.2.trans (Rates.pad b z.mod)
  exact price_step b₀ ((z.rig.intercept_step (a.job.symm ▸ w) (z.nigh k i)).price.mono l)

theorem level (i : t ∈ delta) :
    b.ann.level (d t).2.2 = (j.a.lensAt c).port (q t) 2 := by
  rw [← (z.point i).screen]
  exact z.rig.level (z.rig.shutter (z.point i).stalls.2)

omit z [Request] [Design] [Forecast] in
private theorem high_max {x y : K} (g : High 0 (x-y)) :
    High 0 (max x 0 - max y 0) :=
  High.of_abs_le g (abs_max_sub_max_le_abs _ _ _)

theorem stays_open {s : Show j} (i : t ∈ delta) (k : t' ∈ delta) :
    s.Open (d t).2.2 → s.Open (d t').2.2 := by
  rw [Show.Open, Show.Open, z.level i, z.level k]
  refine Or.imp_right fun a => strict_step a (strict (high_max ?_) ExactPrice.one.low)
  rw [sub_sub_sub_cancel_right]
  exact z.rig.day_high (z.rig.depth_step c (z.patch i) (z.nigh₀ k i))

theorem tracking : j.Tracking w u c d q where
  arc := z.booth
  week := z.week
  pen := z.pen_arc
  time := z.time_arc
  spatial := z.spatial
  vert job _ := z.vert job
  time_width job _ := z.time_width job
  mark := z.mark
  active _ hs _ _ _ := z.active hs
  hit _ hs _ wk _ _ _ i k := z.hit hs wk i k
  node l i k := ((z.nigh k i).mono l).node
  seats i k m := z.rig.seats_step m (z.nigh₀ k i)
  rowSeats _ wk _ _ i k m := z.rig.row_step wk m (z.nigh₀ k i)
  open_iff _ _ _ i k := ⟨z.stays_open i k, z.stays_open k i⟩

end Test

end

/-!
## Shifting a track

Make a track by moving a short distance in a cell while holding the
clock fixed. Moved tracks are tested at one slot, away from the dial
seam. Crucially, the test extends to *longer* moves along the row:
the line has the required small vertical slope.

This finishes the weather clauses.
-/

section

variable {w : Widths} {u : ℝ} {c : j.a.Cell} {d : K → SeatPoint} {q : K → KV 4}

open G.Wx

namespace Test
variable (z : Test j w u c d q) {job : Job b.page} {q' : K → KV 4}
include z

private theorem fiber {t} (i : t ∈ delta) (p : Price 0 (q' t - q t)) :
    High w.time ((j.a.lensAt c).port (q' t) - (j.a.lensAt c).port (q t)) :=
  (z.rig.diameter _ (z.patch i) p).high (by karith [z.mod.time.2, z.rig.d])

private theorem shift_probe
    (m : ∀ t ∈ delta, q' t ∈ j.a.Stalls c) (a : Arc q')
    (p : ∀ t ∈ delta, Price 0 (q' t - q t)) (n : ∀ t ∈ delta, Nigh w.x (q' t) (q' 0)) :
    Probe b.ann (w.scope b) (Prod.fst ∘ d) ((j.a.lensAt c).port ∘ q') := by
  apply (z.rig.probe_iff (m _ zero_mem_delta).2).mpr
  refine ⟨z.probe.fair, (z.rig.lit c).hol.arc a (fun t i => (m t i).1), fun t i => ?_⟩
  obtain ⟨x, y⟩ := (z.rig.space c (m t i).1 (m _ zero_mem_delta).1 z.mod.x.2).mpr (n t i)
  have vt := z.fiber i (p _ i)
  have v0 := (z.fiber zero_mem_delta (p _ zero_mem_delta)).sub_symm
  have g := z.box_port i
  exact quad ((vt.apply 0).sub_trans ((g 0).sub_trans (v0.apply 0)))
    ((vt.apply 1).sub_trans ((g 1).sub_trans (v0.apply 1))) x y

/-- Motion in a cell which preserves track width and pays particularly
little in vertical drift. -/
theorem perturb (pulse : High 0 (j.beat (d 0) - j.a.pulse c job))
    (a : Arc q') (p : ∀ t ∈ delta, Price 0 (q' t - q t))
    (n : ∀ t ∈ delta, Nigh w.x (q' t) (q' 0)) (hit : ∃ t ∈ delta, q' t ∈ j.a.Stalls c)
    (slip : ∀ t ∈ delta, q' t ∈ Glass.patch →
      High u (j.a.mark c job (q' t) - j.a.mark c job (q t))) :
    j.Track w u c (fun t => j.patron c (d t) (q' t)) q' := by
  obtain ⟨t₀, i, v⟩ := hit
  have m (t) (k : t ∈ delta) := z.rig.stalls_step v
    (((n t k).trans (n t₀ i).symm).mono (xpos z.mod).le)
  have l := (upos z.mod).le
  have eq {t} (k : t ∈ delta) :=
    z.rig.beat_patron (z.point k) (m t k) ((High.mono (z.width k) l).sub_trans pulse)
      ((slip t k (m t k).1).mono l)
  have h := z.rig.meter.hol_mark c job
  refine ⟨fun {t} k => ⟨m t k, rfl⟩, a, z.shift_probe m a p n, ?_, ?_⟩
  · exact (((h.arc a (fun t k => (m t k).1)).sub
      (h.arc z.arc (fun _ k => z.patch k))).add z.beat).congr
      (fun _ k => (sub_eq_iff_eq_add.mp (eq k)).symm)
  · have g {t} (k : t ∈ delta) :
        High u (j.beat (j.patron c (d t) (q' t)) - j.beat (d t)) := by
      rw [eq k]
      exact slip t k (m t k).1
    exact fun _ k => (g k).sub_trans (High.sub_trans (z.width k) (g zero_mem_delta).sub_symm)

theorem shift (bu : u ≤ b.band) (r : Ray b.page)
    (pulse : High 0 (j.beat (d 0) - j.a.pulse c r.node.job))
    (g : j.a.works c r.node.job) (v : K → K) (a : Arc v) (p : Price 0 (v 0))
    (m : Set.MapsTo v delta (disc w.x (v 0))) :
    let q' := fun t => move j.a c r (q t) (v t)
    (∃ t ∈ delta, q' t ∈ j.a.Stalls c) →
    j.Track w u c (fun t => j.patron c (d t) (q' t)) q' := by
  intro q' hit
  have pt {t} (i : t ∈ delta) : Price 0 (v t) :=
    price_step p ((High.price (m i)).mono (xpos z.mod).le)
  refine z.perturb pulse (z.arc.add (a.smul (.const _)))
    (fun _ i => z.rig.move_price g _ (pt i))
    (fun _ i => z.rig.move_nigh g (z.spatial i) (m i)) hit ?_
  exact fun _ i _ => (z.rig.move_mark g (z.patch i) (pt i)).2.mono bu

end Test

namespace Rig
variable (h : Rig j.a)
include h

theorem const {d : SeatPoint} {q} (p : j.Point c d q) :
    j.Track w u c (fun _ => d) (fun _ => q) where
  point _ := p
  arc := .const _
  probe := (Fair.const _).probe_const (h.shutter_zone p.stalls.2)
  beat := .const _
  width := fun _ _ => mem_disc_self ..

theorem small {d : SeatPoint} {job} (l : w.Moderate b u)
    (pulse : High 0 (j.beat d - j.a.pulse c job))
    (a : Arc q) {t} (i : t ∈ delta) (p : j.Point c d (q t))
    (m : Set.MapsTo q delta (disc (max w.x (b.clock + u)) (q t))) :
    j.Track w u c (fun r => j.patron c d (q r)) q := by
  have z : Test j w u c (fun _ => d) (fun _ => q t) := ⟨h.const p, h, l⟩
  have x {r} (k : r ∈ delta) : High w.x (q r - q t) :=
    High.mono (m k) (le_max_left ..)
  refine z.perturb pulse a (fun _ k => (x k).price.mono (xpos l).le)
    (fun _ k => .of_high ((x k).sub_trans (x zero_mem_delta).sub_symm))
    ⟨t, i, p.stalls⟩ ?_
  exact fun _ k v => h.layout.mark p.stalls.1 v (upos l).le l.beat.2
    (High.mono (m k) (le_max_right ..))

theorem weather : j.Weather where
  tracking _ _ _ _ _ l r := Test.tracking ⟨r, h, l⟩
  pose _ _ _ _ _ _ _ := h.pose
  zoom _ _ _ _ _ := zoom
  shift _ _ _ _ _ r l bu g := Test.shift ⟨g, h, l⟩ bu r
  small _ _ _ _ _ l pulse _ a _ := h.small l pulse a

end Rig

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Showtime
