module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Wire
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Head.HeadRoll
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastAdd

/-!
# Shearing probes

Linear shifts of E+G labels used in checking that a mask-localized wave
still satisfies the satellite localization. A probe selects a G hue, pool
and knot index, and an E tag. On the simple-label branch, we can pick a tag
the ray does not see, so that only a mask harmonic shifts. In general
there is also motion in E foil entries, to reconcile the copayment
when a cut relation collapses E rays to a G mode. The works here are:

* `a`, `b`: knot and tick charges; `cost`: corresponding probe center.
* `slide`: shift by any amount, respecting these functionals.
* `a_wire`, `b_wire`, `slide_wire`: action with a chosen representative,
  under a youth condition on that word (no descendants yet in cut jobs).
* `Hidden`: probe with no motion except a G mask harmonic; then the
  charge detects just the G remainder.

See also `Place.Wire` on code operations (`knotShift` for the
specialization of its shift API relevant here).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Place G.Head
open scoped FastAdd

variable [Request] [Design] [Forecast] [Zoom] {m : Menu}

/-- A probe used in checking one scalar Satellite condition. -/
structure Shear (m : Menu) where
  hue : G.Hue m
  pool : G.Pool m
  pin : Fin 23
  tag : Tag

namespace Shear

open Classical

abbrev Data (m : Menu) := Code m K × Score m K

/-- One mask component embedded in the score. -/
def mask (h : G.Hue m) : K →ₗ[K] Score m K :=
  (LinearMap.single K (fun _ => Row m K) h).comp (LinearMap.inr ..)

variable (q : Shear m)

/-- Detector's direction on a job: 0 unless it is about our hue, and then
the ±1 or 0 coefficient of our knot on the copied vertex. -/
def dir : Job m → K
  | .cut t => if q.hue = t.hue then t.embed 1 q.pool q.pin else 0
  | _ => 0

def bump (n : K) (j : Job m) (γ : Tag) : K :=
  if γ = q.tag then n * q.dir j else 0

def digit : Bool → Dot
  | false => .knot
  | true => .tick

/-- Detector on the G knot or tick. -/
def read (β : Bool) : Score m K →ₗ[K] K where
  toFun g := cond β ((g.hard q.hue).tick q.pool q.pin) ((g.hard q.hue).knot q.pool q.pin)
  map_add' := by cases β <;> intros <;> rfl
  map_smul' := by cases β <;> intros <;> rfl

abbrev knot := q.read false
abbrev tick := q.read true

abbrev edge (t : Target m) (i : Bool) := (Node.root (.cut t)).ask i
abbrev badge (t : Target m) (i : Bool) := (edge t i).hit (dims.badge q.tag)

/-- The root badge contribution from the detector's tagged leg of each edge. -/
def bond (β : Bool) : Slate m K →ₗ[K] K where
  toFun y := ∑ t : Target m, ∑ i : Bool, q.dir (.cut t) * y (q.badge t i) (0, digit β)
  map_add' := by intros; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro c y
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, mul_smul_comm]

def tally (β : Bool) : Data m →ₗ[K] K where
  toFun l := q.read β l.2 + q.bond β l.1.1
  map_add' := by
    intro l l'
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    exact add_add_add_comm ..
  map_smul' := by
    intros
    rw [Prod.smul_fst, Prod.smul_fst, Prod.smul_snd, map_smul, map_smul,
      RingHom.id_apply, smul_add]

/-- Knot detector charge. -/
def a : Data m →ₗ[K] K := q.tally false

/-- Tick detector charge. -/
def b : Data m →ₗ[K] K := q.tally true

/-- Probe center, in turns. -/
def cost (R : Roll m K) : Data m →ₗ[K] K :=
  R.pool q.pool • q.a + (R.mesh q.hue)⁻¹ • q.b

abbrev slip (n : K) := Slate.shift 0 .knot (q.bump n)

/-- Slide the label. The knot charge sets how fast the mask index should move. -/
def slide (n : K) : Data m →ₗ[K] Data m :=
  ((Code.shift 0 .knot (q.bump n)).comp (LinearMap.fst ..)).prod
    (LinearMap.snd .. + (mask q.hue).comp (n • q.a))

/-- No Cut descendants in this word. -/
def Young (y : Slate m K) : Prop :=
  ∀ r t, r.node.job = .cut t → 0 < r.node.date → y r = 0

def YoungRay (r : Ray m) : Prop :=
  ∀ t, r.node.job = .cut t → r.node.date = 0

/-! ## Elementary formulas -/

theorem a_apply (l : Data m) : q.a l = q.knot l.2 + q.bond false l.1.1 := rfl

theorem b_apply (l : Data m) : q.b l = q.tick l.2 + q.bond true l.1.1 := rfl

theorem cost_apply (R : Roll m K) (l : Data m) :
    q.cost R l = q.a l * R.pool q.pool + q.b l / R.mesh q.hue := by
  rw [div_eq_inv_mul, mul_comm (q.a _)]
  rfl

theorem slide_apply (n : K) (l : Data m) :
    q.slide n l = (Code.shift 0 .knot (q.bump n) l.1, l.2 + mask q.hue (n * q.a l)) := rfl

theorem a_zero (g : Score m K) : q.a (0,g) = q.knot g := by
  change _ + q.bond false 0 = _
  rw [map_zero, add_zero]

theorem b_zero (g : Score m K) : q.b (0,g) = q.tick g := by
  change _ + q.bond true 0 = _
  rw [map_zero, add_zero]

theorem slide_G (n : K) (g : Score m K) :
    q.slide n (0,g) = (0, g + mask q.hue (n * q.knot g)) := by
  rw [slide_apply, Prod.fst, Prod.snd, map_zero, a_zero]

theorem bond_apply (β : Bool) (y : Slate m K) :
    q.bond β y = ∑ t : Target m, ∑ i : Bool, q.dir (.cut t) * y (q.badge t i) (0, digit β) :=
  rfl

theorem dir_mem (j : Job m) : q.dir j = 0 ∨ q.dir j = 1 ∨ q.dir j = -1 := by
  cases j with
  | star | loom => exact Or.inl rfl
  | cut t =>
    rw [dir]
    split
    · simp only [Target.embed, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply]
      split
      · simp only [Label.single, Label.ofCounts]
        split <;> split <;> simp
      · exact Or.inl rfl
    · exact Or.inl rfl

theorem mask_apply (h : G.Hue m) (x : K) (h' : G.Hue m) :
    mask h x h' = if h' = h then (0,x) else 0 :=
  Pi.single_apply ..

theorem hard_mask (h : G.Hue m) (x : K) (h' : G.Hue m) :
    (mask h x).hard h' = 0 := by
  rw [Score.hard, mask_apply]; split <;> rfl

theorem mask_mask (h : G.Hue m) (x : K) (h' : G.Hue m) :
    (mask h x).mask h' = if h' = h then x else 0 := by
  rw [Score.mask, mask_apply]; split <;> rfl

theorem read_mask (β : Bool) (h : G.Hue m) (x : K) :
    q.read β (mask h x) = 0 := by
  simp only [read, LinearMap.coe_mk, AddHom.coe_mk, hard_mask]; cases β <;> rfl

theorem hard_slide (n : K) (l : Data m) (h : G.Hue m) :
    (q.slide n l).2.hard h = l.2.hard h := by
  change l.2.hard h + (mask _ _).hard _ = _
  rw [hard_mask, add_zero]

theorem mask_slide (n : K) (l : Data m) (h : G.Hue m) :
    (q.slide n l).2.mask h = l.2.mask h + if h = q.hue then n * q.a l else 0 := by
  rw [← mask_mask]; rfl

/-! ## Shifting a slate -/

theorem bump_zero : q.bump 0 = 0 := by
  funext j γ; simp [bump]

theorem bump_add (n n' : K) : q.bump (n+n') = q.bump n + q.bump n' := by
  funext j γ
  simp only [bump, add_mul, Pi.add_apply]
  split
  · rfl
  · exact (zero_add 0).symm

private theorem bump_apply (n : K) (j : Job m) (x : Chit m K) (i : Index m) :
    Chit.bump 0 .knot (q.bump n j) x i =
      if i = (0,.foil q.tag) then n * q.dir j * x (0,.knot) else 0 := by
  simp only [← tagAt_some]
  change (tagAt 0 i).elim 0 _ = _
  cases tagAt 0 i <;> simp [bump]

theorem chit_apply (n : K) (j : Job m) (x : Chit m K) (i : Index m) :
    Chit.shift 0 .knot (q.bump n j) x i =
      x i + if i = (0,.foil q.tag) then n * q.dir j * x (0,.knot) else 0 := by
  rw [← bump_apply]; rfl

theorem ray_apply (n : K) (r : Ray m) (x : Chit m K) (i : Index m) :
    r.shift 0 .knot (q.bump n r.node.job) x i =
      x i + if i = (0,.foil q.tag) ∧ r.Sees i then
        n * q.dir r.node.job * x (0,.knot) else 0 := by
  change x i + r.cap _ i = _
  rw [Ray.cap_at, bump_apply]
  by_cases h : r.Sees i <;> simp only [h, and_true, and_false, ↓reduceIte]

theorem slip_ne (n : K) (y : Slate m K) (r : Ray m) {i : Index m}
    (hi : i ≠ (0,.foil q.tag)) : q.slip n y r i = y r i := by
  rw [slip, Slate.shift_apply, ray_apply, ite_eq_right (fun h => hi h.1), add_zero]

theorem Young.slip {y : Slate m K} (hy : Young y) (n : K) : Young (q.slip n y) := by
  intro r t h d
  rw [Shear.slip, Slate.shift_apply, hy r t h d, map_zero]

section

variable [Wire]

theorem knotShift : Wiring.Shift (0 : Date m) .knot :=
  Wire.law.shift 0 (.inr rfl)

theorem code_shift_ne (n : K) (e : Code m K) (r : Ray m) {i : Index m}
    (hi : i ≠ (0,.foil q.tag)) :
    (Code.shift 0 .knot (q.bump n) e).1 r i = e.1 r i ∧
    (Code.shift 0 .knot (q.bump n) e).2 r i = e.2 r i := by
  suffices h : ∀ y : Slate m K, rect (q.slip n y - y) r i = 0 from
    ⟨add_eq_left.mpr (h e.1), add_eq_left.mpr (h e.2)⟩
  intro y
  let F : Fund m := fun j => if j = i then ⊥ else ⊤
  have h : F.Backs (q.slip n y - y) := by
    intro s j
    unfold F
    split
    · subst j
      exact show _ = 0 from sub_eq_zero.mpr (q.slip_ne n y s hi)
    · trivial
  have H := Wire.law.funded_rect h r i
  rw [show F i = ⊥ from ite_eq_left rfl] at H
  exact H

theorem tally_slide (β : Bool) (q' : Shear m) (n : K) (l : Data m) :
    q.tally β (q'.slide n l) = q.tally β l := by
  change q.read β (l.2 + mask q'.hue (n * q'.a l)) + q.bond β _ = q.read β l.2 + q.bond β _
  rw [map_add, read_mask, add_zero]
  congr 1
  rw [bond_apply, bond_apply]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => ?_
  exact congrArg (_ * ·) (q'.code_shift_ne n l.1 (q.badge t i) (by cases β <;> simp [digit])).1

theorem a_slide (q' : Shear m) (n : K) (l : Data m) :
    q.a (q'.slide n l) = q.a l :=
  q.tally_slide false q' n l

theorem b_slide (q' : Shear m) (n : K) (l : Data m) :
    q.b (q'.slide n l) = q.b l :=
  q.tally_slide true q' n l

theorem cost_slide (R : Roll m K) (q' : Shear m) (n : K) (l : Data m) :
    q.cost R (q'.slide n l) = q.cost R l := by
  rw [cost_apply, a_slide, b_slide, cost_apply]

theorem slide_zero (l : Data m) : q.slide 0 l = l := by
  rw [slide_apply, zero_mul, map_zero, add_zero, bump_zero, knotShift.code_zero]

theorem slide_add (n n' : K) (l : Data m) :
    q.slide (n+n') l = q.slide n (q.slide n' l) := by
  rw [slide_apply, bump_add, knotShift.code_add, add_mul, map_add, add_comm (mask _ _),
    ← add_assoc, slide_apply, a_slide]
  rfl

end

/-! ## Shifting the copy

Decompose copy into receipts at the cut edges. For knot/tick the badge
digit in a rectified word equals the unrectified badge digit minus the
payment. For mask the payment shifts by (a multiple of) just such an
unrectified knot digit. Thus detector charges account for both the copy and
an extra score. -/

/-- Single receipt at target `t`. -/
def receipt (t : Target m) : Chit m K →ₗ[K] Score m K :=
  (LinearMap.single _ _ t.hue).comp t.copy

theorem copy_eq (y : Slate m K) :
    Slate.copy y = ∑ t : Target m, ∑ i : Bool, receipt t (tap y (edge t i)) := by
  rw [Slate.copy, LinearMap.sum_apply]
  symm
  refine Fintype.sum_of_injective Job.cut (fun _ _ => Job.cut.inj) _ _ ?_ ?_
  · rintro (t|_|_) h
    · exact False.elim (h ⟨_, rfl⟩)
    · rfl
    · rfl
  · intro t; rw [← map_sum]; rfl

theorem receipt_apply (t : Target m) (x : Chit m K) (h : G.Hue m) :
    receipt t x h = if h = t.hue then
      ((t.embed (x (0,.knot)), t.embed (x (0,.tick))), ∑ γ, x (0,.foil γ)) else 0 :=
  Pi.single_apply ..

theorem read_receipt (β : Bool) (t : Target m) (x : Chit m K) :
    q.read β (receipt t x) = q.dir (.cut t) * x (0, digit β) := by
  have he (z : K) : t.embed z q.pool q.pin = t.embed 1 q.pool q.pin * z := by
    have hz : t.embed z = z • t.embed 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    rw [hz, mul_comm]; rfl
  simp only [read, LinearMap.coe_mk, AddHom.coe_mk, Score.hard, receipt_apply, dir]
  split
  · cases β <;> exact he _
  · rw [zero_mul]
    cases β <;> rfl

section

variable [Wire] {y : Slate m K}

theorem rect_edge (hy : Young y) (β : Bool) (t : Target m) (i : Bool) :
    rect y (q.badge t i) (0, digit β) =
    y (q.badge t i) (0, digit β) - tap y (edge t i) (0, digit β) := by
  have hr : (q.badge t i).Sees (0, digit β) :=
    ⟨le_rfl, by cases β <;> trivial⟩
  unfold badge
  rw [Wire.law.rect_root (edge t i) (.inl rfl) (fun r => hy r t), Pi.sub_apply,
    Ray.cap_at, ite_eq_left hr]

theorem bond_rect (hy : Young y) (β : Bool) :
    q.bond β (rect y) = q.bond β y - q.read β (Slate.copy y) := by
  rw [bond_apply, bond_apply, copy_eq]
  simp only [rect_edge q hy, mul_sub, Finset.sum_sub_distrib, map_sum, read_receipt]

theorem a_rect {e : Code m K} (hy : Young y) (he : e.1 = rect y) (g : Score m K) :
    q.a (e,g) = q.knot (g - Slate.copy y) + q.bond false y := by
  change q.knot g + q.bond false e.1 = _
  rw [he, q.bond_rect hy, map_sub, add_sub_left_comm]
  exact add_comm ..

theorem b_rect {e : Code m K} (hy : Young y) (he : e.1 = rect y) (g : Score m K) :
    q.b (e,g) = q.tick (g - Slate.copy y) + q.bond true y := by
  change q.tick g + q.bond true e.1 = _
  rw [he, q.bond_rect hy, map_sub, add_sub_left_comm]
  exact add_comm ..

theorem a_wire (k : K) (hy : Young y) (d : Score m K) :
    q.a (wire k y, Slate.copy y + d) = q.knot d + q.bond false y := by
  rw [q.a_rect hy rfl, add_sub_cancel_left]

theorem b_wire (k : K) (hy : Young y) (d : Score m K) :
    q.b (wire k y, Slate.copy y + d) = q.tick d + q.bond true y := by
  rw [q.b_rect hy rfl, add_sub_cancel_left]

theorem tap_slip_ne (n : K) (z : Slate m K) (e : Ask m) {j : Index m}
    (hj : j ≠ (0,.foil q.tag)) :
    tap (q.slip n z) e j = tap z e j := by
  have h := Wire.law.tap_ok.band (q.slip n z - z) e j ⊥
    (fun r _ _ => sub_eq_zero.mpr (q.slip_ne _ _ r hj))
  rw [map_sub] at h
  exact sub_eq_zero.mp h

theorem tap_slip (n : K) (hy : Young y) (t : Target m) (i : Bool) :
    tap (q.slip n y) (edge t i) (0,.foil q.tag) =
      tap y (edge t i) (0,.foil q.tag) +
      n * (q.dir (.cut t) * y (q.badge t i) (0,.knot)) := by
  rw [slip, knotShift.tap_root _ (edge t i) (.inl rfl) (fun r => hy r t) rfl]
  change _ + q.bump n (.cut t) _ * (_ + rect y (q.badge t i) (0, digit false)) = _
  rw [q.rect_edge hy, digit, add_sub_cancel, bump, ite_eq_left rfl, mul_assoc]

theorem receipt_tap_slip (n : K) (hy : Young y) (t : Target m) (i : Bool) :
    receipt t (tap (q.slip n y) (edge t i)) =
      receipt t (tap y (edge t i)) +
      mask q.hue (n * (q.dir (.cut t) * y (q.badge t i) (0,.knot))) := by
  have hue : mask q.hue (n * (q.dir (.cut t) * y (q.badge t i) (0,.knot))) =
      mask t.hue (n * (q.dir (.cut t) * y (q.badge t i) (0,.knot))) := by
    by_cases h : q.hue = t.hue
    · rw [h]
    · rw [dir, ite_eq_right h, zero_mul, mul_zero, map_zero, map_zero]
  rw [hue]
  funext h
  rw [receipt_apply, Pi.add_apply, receipt_apply, mask_apply]
  split
  · rw [q.tap_slip_ne _ _ _ (by simp), q.tap_slip_ne _ _ _ (by simp), Prod.mk_add_mk, add_zero]
    congr 1
    rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, Finset.sum_eq_single q.tag]
    · rw [q.tap_slip n hy, add_sub_cancel_left]
    · intro γ _ hγ
      rw [q.tap_slip_ne _ _ _ (by simp [hγ]), sub_self]
    · simp
  · exact (add_zero _).symm

theorem copy_slip (n : K) (hy : Young y) :
    Slate.copy (q.slip n y) = Slate.copy y + mask q.hue (n * q.bond false y) := by
  rw [copy_eq, copy_eq]
  simp only [receipt_tap_slip q n hy, Finset.sum_add_distrib, bond_apply, Finset.mul_sum,
    map_sum, digit]

theorem extra_slide {e : Code m K} (n : K) (hy : Young y) (he : e.1 = rect y)
    (g : Score m K) :
    (q.slide n (e,g)).2 - Slate.copy (q.slip n y) =
      (g - Slate.copy y) + mask q.hue (n * q.knot (g - Slate.copy y)) := by
  rw [slide_apply, q.copy_slip n hy, q.a_rect hy he, mul_add, map_add]
  dsimp only
  rw [← add_assoc, add_sub_add_right_eq_sub, add_sub_right_comm]

theorem slide_wire (n k : K) (hy : Young y) (d : Score m K) :
    q.slide n (wire k y, Slate.copy y + d) =
      (wire k (q.slip n y), Slate.copy (q.slip n y) + (d + mask q.hue (n * q.knot d))) := by
  refine Prod.ext (knotShift.through _ _ _) ?_
  dsimp only
  rw [← sub_eq_iff_eq_add', q.extra_slide n hy rfl, add_sub_cancel_left]

end

/-! ## Single rays -/

theorem YoungRay.put {r : Ray m} (hr : YoungRay r) (x : Chit m K) :
    Young (r.put x) := by
  intro s t hj hd
  rw [Ray.put_apply, ite_eq_right]
  rintro rfl
  exact hd.ne' (hr t hj)

omit [Zoom] in
private theorem root_date {n : Node m} (h : n.date = 0) :
    n = .root n.job := by
  cases n using Node.cases with
  | root => rfl
  | kid _ _ d lt =>
    change d = 0 at h
    exact absurd (h ▸ lt) (not_lt.mpr (Fin.zero_le _))

omit [Zoom] in
theorem YoungRay.cut {r : Ray m} (hr : YoungRay r)
    {t : Target m} (ht : r.node.job = .cut t) :
    ∃ i : Bool, r = (edge t i).hit r.part := by
  rcases r with ⟨n, l⟩
  have hn : n = .root (.cut t) := (root_date (hr t ht)).trans (congrArg Node.root ht)
  subst n
  exact ⟨l.1, rfl⟩

omit [Zoom] in
theorem badge_inj {t u : Target m} {i j : Bool} (h : q.badge t i = q.badge u j) :
    t = u ∧ i = j := by
  have ht : t = u := Job.cut.inj (congrArg (fun r => r.node.job) h)
  subst u
  refine ⟨rfl, ?_⟩
  have hl := eq_of_heq (Ray.mk.inj h).2
  exact congrArg Prod.fst hl

theorem bond_badge (β : Bool) (t : Target m) (i : Bool) (x : Chit m K) :
    q.bond β ((q.badge t i).put x) = q.dir (.cut t) * x (0, digit β) := by
  rw [bond_apply, Finset.sum_eq_single t, Finset.sum_eq_single i]
  · have h : (q.badge t i).Sees (0, digit β) :=
      ⟨le_rfl, by cases β <;> trivial⟩
    rw [Ray.put_apply, ite_eq_left rfl, Ray.cap_at, ite_eq_left h]
  · intro j _ hj
    rw [Ray.put_apply, ite_eq_right (fun e => hj (q.badge_inj e).2), Pi.zero_apply, mul_zero]
  · simp
  · intro u _ hu
    apply Finset.sum_eq_zero; intro j _
    rw [Ray.put_apply, ite_eq_right (fun e => hu (q.badge_inj e).1), Pi.zero_apply, mul_zero]
  · simp

theorem dir_of_not_cut {j : Job m} (h : ∀ t, j ≠ .cut t) : q.dir j = 0 := by
  cases j
  · exact (h _ rfl).elim
  · rfl
  · rfl

theorem bond_put (β : Bool) {r : Ray m} (hr : YoungRay r) (x : Chit m K) :
    q.bond β (r.put x) = if r.part = dims.badge q.tag then
      q.dir r.node.job * x (0, digit β) else 0 := by
  by_cases h : ∃ t i, q.badge t i = r
  · obtain ⟨t,i,rfl⟩ := h
    rw [bond_badge, ite_eq_left (by rfl)]; rfl
  have z : q.bond β (r.put x) = 0 := by
    rw [bond_apply]
    apply Finset.sum_eq_zero; intro t _
    apply Finset.sum_eq_zero; intro i _
    rw [Ray.put_apply, ite_eq_right (fun e => h ⟨_, _, e⟩), Pi.zero_apply, mul_zero]
  rw [z]
  split
  · rename_i he
    rw [dir_of_not_cut, zero_mul]
    intro t ht
    obtain ⟨i, hi⟩ := hr.cut ht
    rw [he] at hi
    exact h ⟨t,i,hi.symm⟩
  · rfl

/-- This probe leaves the chosen slate alone and obtains no charge from it. -/
structure Hidden (y : Slate m K) : Prop where
  young : Young y
  bond (β) : q.bond β y = 0
  slip (n) : q.slip n y = y

theorem hidden_of_not_cut {y : Slate m K}
    (h : ∀ r t, r.node.job = .cut t → y r = 0) : q.Hidden y where
  young := fun r t ht _ => h r t ht
  bond β := by
    rw [bond_apply]
    apply Finset.sum_eq_zero; intro t _
    apply Finset.sum_eq_zero; intro i _
    rw [h (q.badge t i) t rfl, Pi.zero_apply, mul_zero]
  slip n := by
    funext r
    rw [Shear.slip, Slate.shift_apply]
    by_cases he : y r = 0
    · rw [he, map_zero]
    have hz := q.dir_of_not_cut (fun t ht => he (h r t ht))
    funext i
    rw [q.ray_apply, hz, mul_zero, zero_mul, ite_self, add_zero]

theorem hidden_zero : q.Hidden 0 :=
  q.hidden_of_not_cut (fun _ _ _ => rfl)

theorem ray_hidden {r : Ray m} (hr : YoungRay r) (h : ¬ dims.sees r.part q.tag)
    (n : K) (x : Chit m K) :
    r.shift 0 .knot (q.bump n r.node.job) x = x := by
  funext i
  rw [ray_apply]
  split
  · rename_i hi
    rw [dir_of_not_cut, mul_zero, zero_mul, add_zero]
    intro t ht
    apply h
    rw [← r.sees_foil, hr t ht, ← hi.1]
    exact hi.2
  · exact add_zero _

section
variable [Wire]

theorem hidden_put {r : Ray m} (hr : YoungRay r) (h : ¬ dims.sees r.part q.tag)
    (x : Chit m K) : q.Hidden (r.put x) where
  young := hr.put x
  bond β := by
    rw [bond_put _ _ hr, ite_eq_right]
    intro he
    apply h; rw [he]; exact dims.sees_badge _
  slip n := by rw [Shear.slip, knotShift.put, q.ray_hidden hr h]

namespace Hidden
variable {q} {y : Slate m K} (hy : q.Hidden y)
include hy

theorem a (k : K) (d : Score m K) :
    q.a (wire k y, Slate.copy y + d) = q.knot d := by
  rw [q.a_wire k hy.young, hy.bond, add_zero]

theorem b (k : K) (d : Score m K) :
    q.b (wire k y, Slate.copy y + d) = q.tick d := by
  rw [q.b_wire k hy.young, hy.bond, add_zero]

theorem slide (n k : K) (d : Score m K) :
    q.slide n (wire k y, Slate.copy y + d) =
      (wire k y, Slate.copy y + (d + mask q.hue (n * q.knot d))) := by
  rw [q.slide_wire n k hy.young, hy.slip]

end Hidden
end

/-! ## Lattice and lifting -/

theorem int_dir (j : Job m) : IntK (q.dir j) := by
  rcases q.dir_mem j with h|h|h <;> rw [h]
  exacts [.zero, .one, IntK.one.neg]

theorem int_bump {n : K} (hn : IntK n) (j : Job m) (γ : Tag) :
    IntK (q.bump n j γ) := by
  rw [bump]
  split
  · exact hn.mul (q.int_dir _)
  · exact .zero

theorem int_mask (h : G.Hue m) {x : K} (hx : IntK x) :
    CartInt (mask h x) := by
  rintro ⟨h',i⟩
  change IntK (Cart.coord (mask h x h') i)
  rw [mask_apply]
  split
  · rcases i with i|_
    · exact CartInt.zero i
    · exact hx
  · exact CartInt.zero _

theorem int_read (β : Bool) {g : Score m K} (hg : CartInt g) :
    IntK (q.read β g) := by
  cases β
  · exact hg ⟨q.hue, .inl (.inl ⟨q.pool,q.pin,()⟩)⟩
  · exact hg ⟨q.hue, .inl (.inr ⟨q.pool,q.pin,()⟩)⟩

theorem int_bond (β : Bool) {y : Slate m K} (hy : CartInt y) :
    IntK (q.bond β y) := by
  rw [bond_apply]
  apply Finset.sum_induction _ _ (fun _ _ => IntK.add) .zero
  intro t _
  apply Finset.sum_induction _ _ (fun _ _ => IntK.add) .zero
  intro i _
  exact (q.int_dir _).mul (hy ⟨_,_,()⟩)

theorem int_tally (β : Bool) {l : Data m} (hl : CartInt l) :
    IntK (q.tally β l) :=
  (q.int_read β (g := l.2) (fun i => hl (.inr i))).add
    (q.int_bond β (y := l.1.1) (fun i => hl (.inl (.inl i))))

theorem int_a {l : Data m} (hl : CartInt l) : IntK (q.a l) := q.int_tally false hl
theorem int_b {l : Data m} (hl : CartInt l) : IntK (q.b l) := q.int_tally true hl

theorem int_slide [Wire] {n : K} (hn : IntK n) {l : Data m} (hl : CartInt l) :
    CartInt (q.slide n l) := by
  have he : CartInt l.1 := fun i => hl (.inl i)
  have hg : CartInt l.2 := fun i => hl (.inr i)
  rintro (i|i)
  · exact Wire.law.int_shift _ _ (q.int_bump hn) he i
  · exact hg.add (int_mask _ (hn.mul (q.int_a hl))) i

theorem slide_affine (n : K) (l : Data m) :
    q.slide n l = l + n • (q.slide 1 l - l) := by
  have h (y : Slate m K) :
      rect (q.slip n y - y) = n • rect (q.slip 1 y - y) := by
    rw [← map_smul]
    congr 1
    funext r i
    simp only [Pi.smul_apply, Pi.sub_apply, slip, Slate.shift_apply, ray_apply,
      add_sub_cancel_left, smul_eq_mul, one_mul]
    split
    · rw [mul_assoc]
    · rw [mul_zero]
  rw [slide_apply, slide_apply, Code.shift_apply, Code.shift_apply, one_mul]
  apply Prod.ext
  · apply Prod.ext
    · change _ = _ + n • ((_ + _) - _)
      rw [add_sub_cancel_left]
      exact congrArg (l.1.1 + ·) (h _)
    · change _ = _ + n • ((_ + _) - _)
      rw [add_sub_cancel_left]
      exact congrArg (l.1.2 + ·) (h _)
  · change _ = _ + n • ((_ + _) - _)
    rw [add_sub_cancel_left, ← map_smul]
    rfl

theorem lifts_slide : Lifts (fun p : K × Data m => q.slide p.1 p.2) := by
  have h : Lifts (fun p : K × Data m => p.2) := LiftsOn.id.snd
  conv => arg 1; ext; rw [slide_affine]
  exact h.add (LiftsOn.id.fst.smul ((h.linear (q.slide 1)).sub h))

end Shear

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E
