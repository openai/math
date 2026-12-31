module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Lab.Route
import OAI.MathematicalPhysics.NewtonianGravity.NC.Product
import OAI.MathematicalPhysics.NewtonianGravity.Analytic

/-!
# Installing raw calls (§CA and "Parabolic")

* Common construction in W coordinates.
* Sensors from detector joins.
* Long call by parabolic sandwich.

## Raw call maker

The detectors and the parabolic matches furnish analytic crossed
maps on fixed buffers, in unscaled seat coordinates. During execution
we need direct calls, not crossed maps. We work on small buffers in
direct coordinates (provided by routedness); for each orientation
we will thicken a domain which covers all the entered points of the
crossed graph. We translate the wide positions and scale momenta to
go between seat and work coordinates.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Lab
open Two Final Filter Metric Set NC
open scoped Topology

namespace Batch

variable {D : Dim} {A : CB.Alphabet D.d} {E : CB.Engine A} {b : Batch D E}

@[expose] public section

variable (b : Batch D E) (p : Ports A)

/-- Wide positions on the seat bands. -/
def wide := spots b.plan.grid.center p

def here : Cross D.d := (b.ref, b.wide p)

/-- W to seat translation vector in the paired wide coordinates. -/
def shift : Cross D.d := (0, b.wide p - spots E.score.origin p)

/-- Column-wide argument given W-wide argument. -/
def back (z : Cross D.d) := b.shift p + z

def legs (rev : Bool) : Option (SyncBranch D.d) := some (b.res.leg (p (!rev)))

variable (V : ℕ → Cross D.d → PC D.d)

/-- Depth-edge place at a putative match (argument in seat coordinates).
`f = true` is sending, as in Lab. -/
def place (f : Bool) (n : ℕ) (z : Cross D.d) : Loc D.d :=
  Wing.seat b.P (some (b.res.leg (p f))) (b.i n) (z.1, pick f z.2, pick f (V n z))

/-- Narrow readings in level coordinates. -/
def narrow (n : ℕ) (z : Cross D.d) := b.τ n • V n (b.back p z)

/-- Call ticket, adding the crossed resolution to an existing link. -/
def ticket (link : Link D.d) : Ticket A :=
  ⟨p, link, b.narrow p V⟩

/-- Well-covered matched calls about the center. No estimates on the
link itself are included here: for that we use Readable. -/
structure Covered (a : ℕ → Arr D.d) (s : Bool → ℕ → Set (Loc D.d)) : Prop where
  est : AEst atTop (fun _ => b.here p) 1 V 1
  predict : ∃ r > 0, Parallel (fun _ => closedBall (b.here p) r) V
  fits : ∀ᶠ w in atTop ×ˢ 𝓝 (b.here p),
    (∀ f, b.place p V f w.1 w.2 ∈ s f w.1) ∧
    (a w.1).eval (b.place p V true w.1 w.2) = b.place p V false w.1 w.2

end

public lemma back_center (b : Batch D E) (p : Ports A) :
    b.back p (b.center p) = b.here p :=
  Prod.ext (zero_add _) (sub_add_cancel _ _)

variable {p : Ports A}

public lemma back_ball {z : Cross D.d} {r : ℝ} (hz : z ∈ closedBall (b.center p) r) :
    b.back p z ∈ closedBall (b.here p) r := by
  rw [← b.back_center, back, back, mem_closedBall, dist_add_left]
  exact hz

public lemma Valid.fits (h : b.Valid) {sl} (hp : Correct sl p) :
    Detect.Fits b.P (b.legs p) (b.wide p) := by
  constructor
  · intro rev
    cases rev
    · exact h.choice (hp.out true)
    · exact h.choice (hp.out false)
  · intro rev
    cases rev
    · exact h.wide _
    · exact h.wide _

/-- The translation rule for matched points. -/
public lemma Valid.loc (h : b.Valid)
    (p : Ports A) (V : ℕ → Cross D.d → PC D.d) (link : Link D.d)
    (f : Bool) (n : ℕ) (z : Cross D.d) :
    (b.ticket p V link).raw.loc f n z = b.place p V f n (b.back p z) := by
  have wide_eq :
      pick f z.2 =
        pick f (b.back p z).2 + (E.score.origin (p f) - b.plan.grid.center (p f)) := by
    have eq (x y z : Rn D.d) : z = x - y + z + (y - x) := by
      rw [← neg_sub x y, add_comm (x - y), add_neg_cancel_right]
    cases f
    · exact eq _ _ _
    · exact eq _ _ _
  refine Prod.ext (zero_add _).symm ?_
  change (pick f z.2, pick f (b.narrow p V n z)) =
    (b.res.leg (p f)).word.act (pick f (b.back p z).2, b.τ n • pick f (V n (b.back p z)))
  rw [h.res.leg_act]
  refine Prod.ext wide_eq ?_
  cases f <;> exact (add_zero _).symm

variable {V : ℕ → Cross D.d → PC D.d} {a : ℕ → Arr D.d}
  {s : Bool → ℕ → Set (Loc D.d)}

private lemma shift_runs (h : b.Valid) (p : Ports A) {ι : Type} (C : Ctx ι) :
    RunsR .nc C (fun _ => b.shift p) := by
  have o x : RunsR .nc C (fun _ => E.score.origin x) := by
    apply RunsR.pi
    intro j
    change RunsR .nc C (fun _ => (E.score.port x j : ℝ))
    rw [← Rat.cast_natCast]
    exact RunsR.real_ratCast _
  have c x : RunsR .nc C (fun _ => b.plan.grid.center x) := by
    apply RunsR.pi
    intro j
    obtain ⟨k, z, hz⟩ := h.plan.grid.dyadic x j
    have eq : b.plan.grid.center x j = ((z / 2 ^ k : ℚ) : ℝ) := by
      push_cast
      exact (eq_div_iff (pow_ne_zero _ two_ne_zero)).mpr hz
    rw [eq]
    exact RunsR.real_ratCast _
  exact .pair .zero (.sub (.pair (c _) (c _)) (.pair (o _) (o _)))

private lemma predict (h : b.Valid) (hc : b.Covered p V a s) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Parallel (fun _ => closedBall (b.center p) r) (b.narrow p V) := by
  obtain ⟨R, hR, pred⟩ := hc.predict
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hR)] with r hr
  intro ι C x hn hx hm
  exact (h.depth_pred C).2.2.smul
    (pred hn ((shift_runs h p C).add hx)
      (hm.mono fun _ hi => closedBall_subset_closedBall hr (back_ball hi)))

public lemma on_ball {X ι : Type} [PseudoMetricSpace X] {x : X}
    {l : Filter ι} {q : ι × X → Prop} (hq : ∀ᶠ y in l ×ˢ 𝓝 x, q y) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ i in l, ∀ z ∈ closedBall x r, q (i, z) := by
  obtain ⟨_, hi, _, hz, hh⟩ := eventually_prod_iff.mp hq
  obtain ⟨δ, hp, hδ⟩ := nhds_basis_closedBall.eventually_iff.mp hz
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hp)] with r hr
  exact hi.mono fun _ h _ he => hh h (hδ (closedBall_subset_closedBall hr he))

private lemma small_half (h : b.Valid) (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ n in atTop, ‖b.τ n‖ * C ≤ size n (-b.k.b / 2) := by
  have gap : -b.k.b < -b.k.b / 2 := by linarith only [show 0 < b.k.b from b.k.lo_pos _]
  filter_upwards [size_gap gap (C * b.P.M)] with n hn
  rw [Real.norm_of_nonneg (b.tau_pos n).le, mul_comm]
  exact (mul_le_mul_of_nonneg_left (h.depth.scale n).2 hC).trans
    (by rw [← mul_assoc]; exact hn.le)

private lemma bound (h : b.Valid) (hc : b.Covered p V a s) :
    ∃ δ > 0, ∀ᶠ n in atTop, ∀ z ∈ closedBall (b.center p) δ,
      ABound δ (b.narrow p V n) z (size n (-b.k.b / 2)) := by
  obtain ⟨-, r, hr, M, hM, hest⟩ := hc.est
  refine ⟨r / 2, half_pos hr, ?_⟩
  filter_upwards [hest, small_half h M hM.le] with n hn hn'
  change ABound (r * 1) (V n) (b.here p) (M * |1|) at hn
  rw [mul_one, abs_one, mul_one] at hn
  intro z hz
  have move : dist (b.back p z) (b.here p) + r / 2 ≤ r :=
    (add_le_add_left (mem_closedBall.mp (back_ball hz)) (r / 2)).trans (add_halves r).le
  exact ((ABound.const _).smul ((hn.move move).translate (c := b.shift p))).mono hn'

/-- Variation of starting location has no loss of width once the narrow
momentum is small on a fixed buffer. -/
private lemma variation {d : ℕ} (t : Raw d) {n : ℕ} {z : Cross d}
    {r δ M : ℝ} (hr : 0 < r) (hrδ : r ≤ δ) (hm : M ≤ δ / 2)
    (hn : ABound δ (t.narrow n) z M) :
    ABound r (fun y => t.loc true n y - t.loc true n z) z r := by
  have small := (hn.variation hrδ).mono (show 2 * M * r / δ ≤ r from by
    rw [div_le_iff₀ (hr.trans_le hrδ), mul_comm r]
    exact mul_le_mul_of_nonneg_right (by linarith only [hm]) hr.le)
  have hd : ABound r (fun y => y - z) z r := ABound.sub_center
  have res := hd.fst.prodMk (hd.snd.fst.prodMk small.fst)
  rw [max_self, max_self] at res
  exact res

private lemma yaw {d : ℕ} (t : Raw d) {n : ℕ} {z : Cross d}
    {g : ℕ → Prim d} {w δ M : ℝ} (hr : size n (-w) ≤ δ) (hm : M ≤ δ / 2)
    (hn : ABound δ (t.narrow n) z M) (hl : t.link.Bounds g w n)
    (hx : t.loc true n z ∈ t.link.dom true n) :
    ABound (size n (-w)) (t.yaw g n) z (size n w) := by
  let pos := size_pos n (-w)
  exact (hl.control true _ hx).bound.snd.snd.comp (variation t pos hr hm hn) pos

/-- Make a call. The centers for isolated read bounds are chosen to cover
the matched locations (`Covered`). -/
public lemma Valid.permit (h : b.Valid)
    (hc : b.Covered p V a s) {v w : ℝ} (hd : b.Readable v a s)
    (hw : 0 < w) (hgap : v < w) :
    b.Permitted w (b.ticket p V (buffered v a s)) := by
  let t := (b.ticket p V (buffered v a s)).raw
  obtain ⟨δ, hδ, est⟩ := bound h hc
  filter_upwards [predict h hc, on_ball hc.fits,
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hδ)] with r pred fit rδ
  refine ⟨⟨hd.predict, pred⟩, ?_⟩
  have small : ∀ᶠ n in atTop, size n (-b.k.b / 2) ≤ δ / 2 := by
    rw [neg_div]
    exact (size_small (half_pos (b.k.lo_pos _))).eventually (ge_mem_nhds (half_pos hδ))
  filter_upwards [fit, est, hd.bounds hgap.le, small, size_gap (neg_lt_neg hgap) 1,
    (size_small hw).eventually (ge_mem_nhds hδ)] with n fit est hl small gap hr
  rw [one_mul] at gap
  change size n (-w) ≤ δ at hr
  have reach f z (hz : z ∈ closedBall (b.center p) r) :
      closedBall (t.loc f n z) (size n (-w)) ⊆ t.link.dom f n := by
    rw [show t.loc f n z = _ from h.loc p V _ f n z]
    intro x hx
    exact mem_thickening_iff.mpr ⟨_, (fit _ (back_ball hz)).1 f, (mem_closedBall.mp hx).trans_lt gap⟩
  refine ⟨hl, ?_, reach, ?_, ?_⟩
  · intro z hz
    rw [h.loc, h.loc]
    exact (fit _ (back_ball hz)).2
  · intro z hz
    exact (est z (closedBall_subset_closedBall rδ hz)).shrink hr
  · intro z hz
    exact yaw t hr small (est z (closedBall_subset_closedBall rδ hz)) hl
      (reach true z hz (mem_closedBall_self (size_pos _ _).le))

end Batch
end OAI.MathematicalPhysics.NewtonianGravity.Three.Lab

end

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Lab
open Two Final Filter Metric Set NC
open scoped Topology

namespace Batch

variable {D : Dim} {A : CB.Alphabet D.d} {E : CB.Engine A} {b : Batch D E}

/-! ### Requests -/

private def grid (b : Batch D E) (j : Job D.d) : Detect.Grid D.d :=
  ⟨fun n => b.wide (b.plan.ports j n), fun n => b.legs (b.plan.ports j n)⟩

private lemma grid_shift (h : b.Valid) (j) : (b.grid j).Shift b.P where
  spans := h.plan.spans j
  fits n := h.fits (h.plan.ok j n)
  translates n rev t ht z := by
    change some _ = some t at ht
    cases Option.some.inj ht
    rw [h.res.leg_act, h.res.leg_act, zero_add]

private def axis {d : ℕ} : Detect.Axis d → Axis d
  | (false, i) => .inl i
  | (true, i) => .inr i

private lemma axis_coord {d : ℕ} (a : Detect.Axis d) (x : PC d) :
    (pairsPC d).symm x (axis a) = Detect.coord a x := by
  rcases a with ⟨_ | _, i⟩ <;> rfl

/-! ### Putting in a compact detector -/

private structure Installed (b : Batch D E) (J : Detect.Join D.d)
    (Z : Detect.Draw D.d) (p : Ports A) (t : Ticket A) : Prop where
  port : t.ports = p
  direct (a n z v) :
    measure t (axis a) n z v =
      Detect.coord a (Z.direct b.P J (b.legs p) (b.i n) (b.back p z) v)
  yaw (i n z) :
    fderiv ℝ (t.raw.yaw b.gauge n) z (0, Pi.single i 1, 0) =
      Z.yawSlope b.P J (b.legs p) (b.i n) (b.back p z) (false, i)

private lemma install (h : b.Valid)
    {J : Detect.Join D.d} {Z : Detect.Draw D.d}
    (hz : Z.Valid b.P 12 b.N J b.ref) (hc : Z.Precise b.P b.H J b.ref)
    {sl} {p : Ports A} (hp : Correct sl p) :
    ∃ t, b.Short sl t ∧ b.Installed J Z p t := by
  let L := b.legs p
  obtain ⟨est, r, hr, pred, travel⟩ := hc L _ (h.fits hp)
  let V := Z.read b.P L ∘ b.i
  let T := Wing.join b.P L J.atom
  let a := Detect.call b.P J L ∘ b.i
  let s f n := Z.place b.P L (!f) (b.i n) '' closedBall (b.here p) r
  have loc f n z : b.place p V f n z = Z.place b.P L (!f) (b.i n) z := by
    cases f <;> rfl
  have cover : b.Covered p V a s := by
    refine ⟨est.reindex h.depth.tendsto, ⟨r, hr, h.parallel pred⟩, ?_⟩
    filter_upwards [(h.depth.tendsto.prodMap tendsto_id).eventually
        (hz.agrees _ _ (h.fits hp)), tendsto_snd.eventually (closedBall_mem_nhds _ hr)]
      with w hw hw'
    simp only [loc]
    exact ⟨fun _ => ⟨_, hw', rfl⟩, hw.2⟩

  have route f : Compact.Routed (route b.k) (T ∘ b.i) (!f) (s f) := by
    refine h.route_work (travel (!f)) (.of_forall fun _ => Subset.rfl)
      (fun _ => rfl) (fun _ => rfl) ?_
    intro i
    apply List.append_ne_nil_of_left_ne_nil
    exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  obtain ⟨read, slot⟩ := h.short (fun _ => rfl) (fun _ => rfl) route
  let t := b.ticket p V (buffered (shortRead b.k) a s)
  refine ⟨t, ⟨hp, h.permit cover read (b.k.lo_pos _) h.budget.compact_loss, slot⟩, ?_⟩

  have here n z : t.raw.loc true n z = Z.place b.P L false (b.i n) (b.back p z) :=
    (h.loc p V _ _ _ _).trans (loc true _ _)
  refine ⟨rfl, ?_, ?_⟩
  · intro a' n z v
    rw [measure, here, axis_coord]
    rfl
  · intro i n z
    have offset rev : (Detect.offset L rev).2 = 0 := by
      change ((b.res.leg (p (!rev))).word.act 0).2 = 0
      rw [h.res.leg_act, zero_add]
    have eq : t.raw.yaw b.gauge n = fun y => Z.yaw b.P J L (b.i n) (b.shift p + y) := by
      funext y
      rw [Raw.yaw, here, Detect.Draw.yaw, offset, offset, zero_dotProduct, zero_dotProduct,
        sub_self, mul_zero, sub_zero]
      rfl
    rw [eq, fderiv_comp_add_left]
    rfl

/-! ### The power margins -/

private lemma sensor_gap (h : b.Valid) {δ : ℝ} (hδ : 0 < δ)
    {m : ℕ} (hm : m ≤ 6) :
    ∀ᶠ n in atTop, size n (-(compact b.k)) ≤ δ * b.τ n ^ m := by
  have em : (m : ℝ) ≤ 6 := by exact_mod_cast hm
  have gap : -(compact b.k) < -(b.k.b * m) :=
    neg_lt_neg ((mul_le_mul_of_nonneg_left em (b.k.lo_pos _).le).trans_lt h.budget.sensor)
  filter_upwards [size_gap gap (δ⁻¹)] with n hn
  exact (inv_mul_le_iff₀ hδ).mp (hn.le.trans (h.size_le_pow _ _))

private lemma sensor_band (h : b.Valid) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ (t : Ticket A) (p), t.ports = p → ∀ z ∈ b.test t n,
      b.back p z ∈ Detect.band b.P δ (b.i n) b.ref (b.wide p) := by
  filter_upwards [sensor_gap h hδ (by decide : 3 ≤ 6),
    sensor_gap h hδ (by decide : 0 ≤ 6)] with n h3 h0
  rw [pow_zero, mul_one] at h0
  rintro t _ rfl z hz
  have hb := back_ball hz
  rw [mem_closedBall, Prod.dist_eq, max_le_iff] at hb
  exact ⟨hb.1.trans h3, hb.2.trans h0⟩

/-- Installing the three probes and the slider. -/
public lemma Valid.sensors (h : b.Valid) : b.Sensors := by
  obtain ⟨J, hJ⟩ := h.sensitive.rank
  obtain ⟨cross, rank⟩ := hJ.self_of_nhds
  choose Z hz hc using fun i => h.wings.draw _ _ (cross i)
  have detected := h.sensitive.detected _ _ _ cross rank hz
  constructor
  · let job (i : Fin 3) : Job D.d := .inl (probe i)
    obtain ⟨pick, δ, hδ, test⟩ := (detected.direct (fun i _ => b.grid (job i))
      (fun _ _ => grid_shift h _)).fixed
    let axis' i := (pick i).1.2
    let j i := (pick i).1.1
    let p i := b.plan.ports (job i) (pick i).2
    have calls i : ∃ t, b.Short none t ∧ b.Installed (J (j i)) (Z (j i)) (p i) t :=
      install h (hz _) (hc _) (h.plan.ok (job i) (pick i).2)
    choose t ht ok using calls
    refine ⟨t, ht, fun i => axis (axis' i), ?_⟩
    filter_upwards [h.depth.tendsto.eventually test, sensor_band h hδ,
        sensor_gap h hδ (by decide : 4 ≤ 6)] with n hn band gap
    intro z hz v
    have lower := (hn (fun i => b.back (p i) (z i))
      (fun i => band _ _ (ok i).port _ (hz i))).lower v
    rw [← inv_mul_le_iff₀ (size_pos _ _), ← size_neg]
    simp only [fun i => (ok i).direct]
    exact (mul_le_mul_of_nonneg_right gap (norm_nonneg v)).trans lower
  · obtain ⟨⟨i, node⟩, δ, hδ, test⟩ := (detected.slider (fun a => b.grid (.inr a))
      (fun _ => grid_shift h _)).fixed
    obtain ⟨t, ht, ok⟩ := install h (hz 0) (hc 0) (h.plan.ok (.inr i) node)
    refine ⟨i, t, ht, ?_⟩
    filter_upwards [h.depth.tendsto.eventually test, sensor_band h hδ, sensor_gap h hδ le_rfl]
      with n hn band gap
    intro z hz
    rw [ok.yaw]
    exact gap.trans (hn _ (band _ _ ok.port _ hz))

end Batch
end OAI.MathematicalPhysics.NewtonianGravity.Three.Lab

end

/-!
## Installing a parabolic measurement

The long excursion connects two cuts reached by ordinary continuations
of the wings. It is convenient that the "sandwich" theorem for slots
asks us to align the three itineraries only on the nominal set of
initial points. We take as nominal set the inputs where all three
align, so we just check alignment for our matched pairs.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Lab
open Two Final Filter Metric Set NC
open scoped Topology

namespace Batch

variable {D : Dim} {A : CB.Alphabet D.d} {E : CB.Engine A} {b : Batch D E}
variable {p : Ports A}
  {a : Bool → Atom D.d} {X : PC D.d} {m : ℕ → Compact.Middle D.d}
  {V : ℕ → Loc D.d → PC D.d}

private abbrev wing (b : Batch D E) (p : Ports A) (a : Bool → Atom D.d)
    (r : Bool) (n : ℕ) := Wing.further b.P r (b.legs p r) (a r) (b.i n)

/-- Route one wing (both ways). -/
private lemma sides (h : b.Valid)
    (hV : Parabolic.Matched b.k b.M b.P b.i (b.legs p) (b.wide p) a X m V)
    (r : Bool) :
    ∃ u v,
      Compact.Routed (route b.k) (b.wing p a r) r u ∧
      Compact.Routed (route b.k) (b.wing p a r) (!r) v ∧
      ∀ᶠ w in atTop ×ˢ 𝓝 (b.here p),
        let x := b.place p V (!r) w.1 w.2
        let y := Parabolic.tip b.P r (b.legs p r) (a r) (b.i w.1) w.2 (V w.1 w.2)
        x ∈ u w.1 ∧ y ∈ v w.1 ∧ ((b.wing p a r w.1).map r).eval x = y := by
  obtain ⟨δ, hδ, h₁, h₂, h₃⟩ := (h.wings.continuation (hV.patch r)).travel
  let x := Parabolic.unscaled r (b.here p) X
  let K := closedBall x δ
  refine ⟨fun n => Wing.seat b.P (b.legs p r) (b.i n) '' K,
    fun n => (Wing.extended b.P r (b.legs p r) (a r) (b.i n) ∘ Wing.units b.P (b.i n)) '' K,
    h.route_further h₁ (.of_forall fun _ => Subset.rfl),
    h.route_further h₂ (.of_forall fun _ => Subset.rfl), ?_⟩
  have ht : Tendsto (fun w => Parabolic.unscaled r w.2 (V w.1 w.2))
      (atTop ×ˢ 𝓝 (b.here p)) (𝓝 x) := by
    have hz : Tendsto Prod.snd (atTop (α := ℕ) ×ˢ 𝓝 (b.here p)) (𝓝 (b.here p)) :=
      tendsto_snd
    cases r
    · exact hz.fst_nhds.prodMk_nhds (hz.snd_nhds.fst_nhds.prodMk_nhds hV.tends.fst_nhds)
    · exact hz.fst_nhds.prodMk_nhds (hz.snd_nhds.snd_nhds.prodMk_nhds hV.tends.snd_nhds)
  filter_upwards [ht.eventually (closedBall_mem_nhds x hδ),
    (h.depth.tendsto.comp tendsto_fst).eventually h₃] with w hw hw'
  exact ⟨⟨_, hw, rfl⟩, ⟨_, hw, rfl⟩, (hw' _ hw).2⟩

private def centers {d : ℕ} (q : Compact.Sandwich d) : Bool → ℕ → Set (Loc d)
  | true => q.s
  | false => fun n => (q.iso n).eval '' q.s n

private lemma sandwich (h : b.Valid)
    (hV : Parabolic.Matched b.k b.M b.P b.i (b.legs p) (b.wide p) a X m V) :
    ∃ q : Compact.Sandwich D.d,
      q.src = b.anchor ∧ q.dst = b.anchor ∧
      q.Ready b.k b.M ∧ b.Covered p V q.iso (centers q) := by
  obtain ⟨u, v, fu, fv, front⟩ := sides h hV false
  obtain ⟨z, w, rz, rw, rear⟩ := sides h hV true
  let F := b.wing p a false
  let R := b.wing p a true
  let s n : Set (Loc D.d) := {x |
    let y := (F n).go.eval x
    let y' := (m n).iso.eval y
    x ∈ u n ∧ y ∈ v n ∧ y ∈ (m n).dom ∧ y' ∈ w n ∧ (R n).go.eval y' ∈ z n}
  let q : Compact.Sandwich D.d := ⟨F, m, R, s, (a false).dst, (a true).src, u, v, w, z⟩
  refine ⟨q, rfl, rfl, ⟨⟨fu, fv⟩, hV.middle, ⟨rw, rz⟩, .of_forall fun _ => ⟨rfl, rfl⟩,
    ?_⟩, hV.est, hV.predict, ?_⟩
  · refine .of_forall fun n x hx => ?_
    simp only [Compact.Sandwich.iso, Arr.eval_mul]
    exact hx
  filter_upwards [front, rear, hV.through] with i fi ri mid
  let x f := b.place p V f i.1 i.2
  let y rev :=
    Parabolic.tip b.P rev (b.legs p rev) (a rev) (b.i i.1) i.2 (V i.1 i.2)
  have f : (F i.1).go.eval (x true) = y false := fi.2.2
  have g : (m i.1).iso.eval (y false) = y true := mid.2
  have r : (R i.1).go.eval (y true) = x false := by
    rw [← show ((R i.1).go⁻¹).eval (x false) = y true from ri.2.2,
      Arr.eval_eval_inv]
  have hx : x true ∈ s i.1 := by
    simp only [s, mem_ofPred_eq, f, g, r]
    exact ⟨fi.1, fi.2.1, mid.1, ri.2.1, ri.1⟩
  have reach : (q.iso i.1).eval (x true) = x false := by
    simp only [q, Compact.Sandwich.iso, Arr.eval_mul, f, g, r]
  refine ⟨?_, reach⟩
  rintro (_ | _)
  · exact ⟨_, hx, reach⟩
  · exact hx

/-- The long slot is used physically just in the forward direction. -/
public lemma Valid.parabolic (h : b.Valid) : b.Long := by
  let p := b.plan.ports (.inl 3) 0
  have hp : Correct none p := h.plan.ok (.inl 3) 0
  have fit := h.fits hp
  obtain ⟨a, X, m, V, hV⟩ := h.para _ (b.wide p) fit.legs
    (by rintro (_ | _); exact fit.wide false; exact fit.wide true)
  obtain ⟨q, src, dst, ready, cover⟩ := sandwich h hV
  obtain ⟨forward, backward, time, slot⟩ := h.slots.long ready
  rw [src, dst] at forward backward slot
  rw [dst] at time
  have read : b.Readable (longRead b.k) q.iso (centers q) := by
    rintro (_ | _)
    · exact backward
    · exact forward
  obtain ⟨r, hr, amp⟩ := slot b.S.idx
  let t := b.ticket p V (buffered (longRead b.k) q.iso (centers q))
  refine ⟨t, hp, h.permit cover read (b.k.lo_pos _) h.budget.long_loss, r, hr, ?_⟩
  filter_upwards [on_ball cover.fits] with δ fit
  let K := closedBall (b.center p) δ
  have reach : ∀ᶠ n in atTop, ∀ z ∈ K, t.raw.loc true n z ∈ q.s n := by
    filter_upwards [fit] with n hn z hz
    dsimp only [t]
    rw [h.loc]
    exact (hn _ (back_ball hz)).1 true
  constructor
  · intro j hj hM _ l n x hn hx
    apply amp j hj hM hn
    filter_upwards [hn.eventually reach, hx] with i h m
    obtain ⟨z, hz, e⟩ := m
    exact e ▸ h z hz
  · filter_upwards [reach, time] with n hn ht z hz
    exact ht _ (hn z hz)

end Batch
end OAI.MathematicalPhysics.NewtonianGravity.Three.Lab

end
