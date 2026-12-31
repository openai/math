module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Line
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Mesh.Fare
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
import OAI.MathematicalPhysics.NavierStokes.StableCascade.RegularStages.Basic
import OAI.MathematicalPhysics.NavierStokes.StableCascade.RegularStages.Arrow.Rising
import OAI.Analysis.AsymptoticField.Tropical.LargeParameterEstimates

/-!
# Installing the posing wire

Paper IV §GP. On open raw sessions, install the posing operator
(Motor, prior to the mesh choice): reach through model comparison at
the actual input to pay pose warranties for later use.

* Mesh request: short slices, oscillation of reference score, and
  of motor under level input.
* Firmware comparison: pose with zero offset; the model solution
  gives output and small input. Thus claim the fare by
  `Motor.Law.rep`. Also, posing payload is near the nominal one (via rest representation) by
  Lipschitz (small input!).
* In particular, compare the **whole** raw posed bundle at every
  time to nominal, charging polynomial losses for the pose
  calculations. Thus the kinematic guarantees are live.
* On slices, level input is secured, so we get the pose oscillation
  needed for downstream wires too.
* Causality: watch the rate read before current regular; narrow
  slices suffice.

Outputs: `request`, `wire`.
-/

open OAI.Analysis.AsymptoticField Hyperfinite
open SeparatedParameters Tropical
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

/-!
## Comparing poses (IV GP)

Deterministic local algebra for charging `Snug` and `Parallel`. A pair
of `look` snapshots within radius r of zero and δ of each other yields
`Parallel` at cost r^100 δ (for r ≥ 16). Globally Lipschitz Cayley
transform; polynomial Lipschitz costs for the composed arm placement
and ride speed; inverse scale controlled even at the unused times.

In particular to prove `Snug` it suffices to price distance to a
rest payload plus the two sizes.

The local conclusions are `comparison` and `snug_of_near_rest`.
-/

namespace StableCascade.FrameRegistration.Raw

open scoped FastVector Matrix

/-! ## Elementary two-point arithmetic

Grade k means both values ≤ r^k and distance ≤ r^k * δ.
-/

private structure Price where
  r : ℝ
  δ : ℝ
  large : 16 ≤ r
  nn : 0 ≤ δ

private theorem Price.two (p : Price) : 2 ≤ p.r :=
  (by norm_num : (2 : ℝ) ≤ 16).trans p.large

private theorem Price.one (p : Price) : 1 ≤ p.r := one_le_two.trans p.two

private structure Pair (p : Price) (k : ℕ) {E : Type} [NormedAddCommGroup E] (x y : E) :
    Prop where
  left : ‖x‖ ≤ p.r ^ k
  right : ‖y‖ ≤ p.r ^ k
  diff : ‖x - y‖ ≤ p.r ^ k * p.δ

namespace Pair
variable {p : Price} {k l : ℕ}
  {E G : Type} [NormedAddCommGroup E] [NormedAddCommGroup G]

private theorem fst {x y : E × G} (h : Pair p k x y) : Pair p k x.1 y.1 :=
  ⟨(le_max_left ..).trans h.left, (le_max_left ..).trans h.right,
   (le_max_left ..).trans h.diff⟩

private theorem snd {x y : E × G} (h : Pair p k x y) : Pair p k x.2 y.2 :=
  ⟨(le_max_right ..).trans h.left, (le_max_right ..).trans h.right,
   (le_max_right ..).trans h.diff⟩

variable {x y : E}

private theorem self (p : Price) (hx : ‖x‖ ≤ 1) : Pair p 0 x x := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [hx, p.nn]

private theorem mono (h : Pair p k x y) (e : k ≤ l) : Pair p l x y :=
  let f := pow_le_pow_right₀ p.one e
  ⟨h.left.trans f, h.right.trans f, h.diff.trans (mul_le_mul_of_nonneg_right f p.nn)⟩

private theorem out (h : Pair p k x y) {ε : ℝ} (e : p.r ^ 100 * p.δ ≤ ε)
    (k100 : k ≤ 100 := by decide) : ‖x - y‖ ≤ ε :=
  (h.mono k100).diff.trans e

private theorem budget {p : Price} {x y C : ℝ} (hx : x ≤ C) (hy : y ≤ C) (hC : 0 ≤ C) :
    x + y ≤ p.r * C :=
  (add_le_add hx hy).trans (by rw [← two_mul]; gcongr; exact p.two)

private theorem add {u v : E} (h : Pair p k x y) (g : Pair p l u v) :
    Pair p (max k l + 1) (x + u) (y + v) := by
  have a := h.mono (le_max_left k l)
  have b := g.mono (le_max_right k l)
  have lp : 0 ≤ p.r ^ max k l := pow_nonneg (zero_le_one.trans p.one) _
  constructor
  · rw [pow_succ']
    exact (norm_add_le ..).trans (budget a.left b.left lp)
  · rw [pow_succ']
    exact (norm_add_le ..).trans (budget a.right b.right lp)
  · rw [pow_succ', mul_assoc, add_sub_add_comm]
    exact (norm_add_le ..).trans (budget a.diff b.diff (mul_nonneg lp p.nn))

private theorem bilinear {H : Type} [NormedAddCommGroup H] (op : E → G → H)
    (bound : ∀ a b, ‖op a b‖ ≤ ‖a‖ * ‖b‖) {u v : G}
    (h : Pair p k x y) (g : Pair p l u v)
    (diff : op x u - op y v = op (x - y) u + op y (u - v)) :
    Pair p (k + l + 1) (op x u) (op y v) := by
  have mul {x : E} {u : G} {A B} (hx : ‖x‖ ≤ A) (hu : ‖u‖ ≤ B) :
      ‖op x u‖ ≤ A * B :=
    (bound ..).trans (mul_le_mul hx hu (norm_nonneg _) ((norm_nonneg _).trans hx))
  have bill : p.r ^ k * p.r ^ l ≤ p.r ^ (k + l + 1) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ p.one (Nat.le_succ _)
  refine ⟨(mul h.left g.left).trans bill, (mul h.right g.right).trans bill, ?_⟩
  rw [diff, pow_succ', mul_assoc]
  refine (norm_add_le ..).trans (budget ?_ ?_
    (mul_nonneg (pow_nonneg (zero_le_one.trans p.one) _) p.nn))
  · rw [pow_add, mul_right_comm]
    exact mul h.diff g.left
  · rw [pow_add, mul_assoc]
    exact mul h.right g.diff

private theorem smul [NormedSpace ℝ E] {u v : ℝ}
    (h : Pair p k u v) (g : Pair p l x y) :
    Pair p (k + l + 1) (u • x) (v • y) :=
  bilinear (· • ·) (fun _ _ => (norm_smul ..).le) h g
    (by rw [sub_smul, smul_sub, sub_add_sub_cancel])

private theorem act {A B : Mat 3 3} {u v : R3}
    (h : Pair p k A B) (g : Pair p l u v) :
    Pair p (k + l + 1) (A u) (B v) :=
  bilinear (fun (A : Mat 3 3) u => A u) (fun A u => A.le_opNorm u) h g
    (by rw [sub_apply, map_sub, sub_add_sub_cancel])

private theorem un_cost (p : Price) {x C : ℝ} (hx : 0 ≤ x) (h : x ≤ p.r ^ k)
    (hc : C ≤ 16) : C * x ≤ p.r ^ (k + 1) := by
  rw [pow_succ']
  exact mul_le_mul (hc.trans p.large) h hx (zero_le_one.trans p.one)

private theorem d_cost (h : Pair p k x y) {C : ℝ} (hc : C ≤ 16) :
    C * ‖x - y‖ ≤ p.r ^ (k + 1) * p.δ := by
  rw [pow_succ', mul_assoc]
  exact mul_le_mul (hc.trans p.large) h.diff (norm_nonneg _) (zero_le_one.trans p.one)

private theorem spin {x y : Triple ℝ} (h : Pair p k x y) :
    Pair p (k + 1) (rot x) (rot y) :=
  ⟨(norm_rot _).trans (one_le_pow₀ p.one), (norm_rot _).trans (one_le_pow₀ p.one),
   (rot_lip ..).trans (h.d_cost (by norm_num))⟩

private theorem euclid {x y : Triple ℝ} (h : Pair p k x y) :
    Pair p (k + 1) (vec x) (vec y) :=
  ⟨(vec.le_of_opNorm_le norm_vec _).trans (un_cost p (norm_nonneg _) h.left (by norm_num)),
   (vec.le_of_opNorm_le norm_vec _).trans (un_cost p (norm_nonneg _) h.right (by norm_num)),
   (vec.le_of_opNorm_le norm_vec (x - y)).trans (h.d_cost (by norm_num))⟩

private theorem length {x y : ℝ} (h : Pair p k x y) :
    Pair p k (max x (1 / 4)) (max y (1 / 4)) := by
  have len {x : ℝ} (hx : ‖x‖ ≤ p.r ^ k) : ‖max x (1 / 4)‖ ≤ p.r ^ k := by
    rcases max_choice x (1 / 4) with e | e <;> rw [e]
    · exact hx
    · exact (le_trans (by norm_num) (one_le_pow₀ p.one))
  exact ⟨len h.left, len h.right,
    (abs_max_sub_max_le_abs _ _ _).trans h.diff⟩

private theorem reciprocal {x y : ℝ} (h : Pair p k x y) (hx : 1 / 4 ≤ x) (hy : 1 / 4 ≤ y) :
    Pair p (k + 1) x⁻¹ y⁻¹ := by
  have recip {x : ℝ} (hx : 1 / 4 ≤ x) : ‖x⁻¹‖ ≤ 4 := by
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ((by norm_num : (0 : ℝ) < 1 / 4).trans_le hx))]
    simpa using inv_anti₀ (by norm_num) hx
  have four := (by norm_num : (4 : ℝ) ≤ 16).trans (p.large.trans
    (le_self_pow₀ p.one (n := k + 1) (by omega)))
  refine ⟨(recip hx).trans four, (recip hy).trans four, ?_⟩
  rw [inv_sub_inv (by linarith : x ≠ 0) (by linarith : y ≠ 0), div_eq_mul_inv,
    mul_inv, norm_mul, norm_mul, norm_sub_rev, mul_comm]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul (recip hx) (recip hy) (norm_nonneg _)
    (by norm_num)) (norm_nonneg _)).trans (h.d_cost (by norm_num))

end Pair

/-! ## Applying the arithmetic to two pose reports -/

open Analysis.AsymptoticField Score

set_option synthInstance.maxSize 1000

private theorem one (p : Price) : Pair p 0 (1 : ℝ) 1 :=
  Pair.self p norm_one.le

variable [Scale] [Params]
variable {i : ℕ} {b d : Bundle} {t u r δ ε : ℝ}

private theorem comparison (i : ℕ) (large : 16 ≤ r)
    (hb : ‖look b t‖ ≤ r) (hd : ‖look d u‖ ≤ r)
    (close : ‖look b t - look d u‖ ≤ δ) (cost : r ^ 100 * δ ≤ ε) :
    Parallel i b d t u ε := by
  let p : Price := ⟨r, δ, large, (norm_nonneg _).trans close⟩
  have g : Pair p 1 (look b t) (look d u) :=
    ⟨hb.trans_eq (pow_one _).symm, hd.trans_eq (pow_one _).symm,
     close.trans (le_mul_of_one_le_left p.nn (one_le_pow₀ p.one))⟩
  have slotting := g.fst.fst.fst
  have feed := g.fst.fst.snd
  have note := g.fst.snd.fst
  have travel := g.fst.snd.snd
  have α := (one p).add slotting.snd.fst
  have a := (one p).add feed.snd.fst.fst
  have fr := note.fst.snd
  have l := fr.snd.fst.length
  have R := fr.fst.spin
  have c := fr.snd.snd.fst.euclid
  have boost := fr.snd.snd.snd.euclid
  have P := travel.snd.snd
  refine {
    look := g.out cost
    travel := travel.out cost
    scale := feed.snd.snd.snd.snd.out cost
    rate := α.out cost
    pace := a.out cost
    regular := slotting.fst.out cost
    port := feed.snd.snd.snd.fst.out cost
    frame := ⟨⟨l.out cost, R.out cost, c.out cost⟩, boost.out cost⟩
    main := ⟨P.snd.fst.length.out cost, P.fst.spin.out cost, P.snd.snd.euclid.out cost⟩
    track := ?_
    speed := ?_
  }
  · have C := note.snd.snd
    have li := l.reciprocal (le_max_right ..) (le_max_right ..)
    have n : ‖(Age.R.n i)⁻¹‖ ≤ 1 := by
      rw [norm_inv]
      exact inv_le_one_of_one_le₀
        (one_le_two.trans ((Age.R.good i).two_le.trans (le_abs_self _)))
    exact ⟨⟨(l.smul (Pair.self p n)).out cost, R.out cost,
      (c.add (l.smul (R.act C.fst.euclid))).out cost⟩,
        (boost.add (li.smul (R.act C.snd.euclid))).out cost⟩
  · have z := note.snd.fst.snd.snd.euclid
    exact ((α.smul boost).add ((a.smul l).smul (R.act z))).out cost


variable [Score]

private def Resting (i : ℕ) (b : Bundle) : Prop :=
  ∀ t, look b t = Mask.bundle t (preset i (rawH i) (rawJ i) t)

namespace Resting
open Mask

private theorem scale (h : Resting i b) : m b = 1 :=
  congrArg (·.1.1.2.2.2.2.2) (h 0)

private theorem rate (h : Resting i b) (t) : α b t = 1 :=
  (congrArg (fun x => 1 + x.1.1.1.2.1) (h t)).trans (add_zero _)

private theorem pace (h : Resting i b) (t) : a b t = 1 := by
  have z : (feed b).2.1.1 t = cut 1 (Age.R.last i) t 0 :=
    congrArg (·.1.1.2.2.1.1) (h t)
  simp [a, z, cut]

private theorem reg (h : Resting i b) (ht : t ∈ Age.R.life i) :
    regular b t = rawH i t := by
  have g : regular b t = cut 0 (Age.R.last i) t (rawH i t) :=
    congrArg (·.1.1.1.1) (h t)
  exact g.trans (ite_eq_left ht)

private theorem port (h : Resting i b) (ht : t ∈ cavity i) :
    portJ b t = rawJ i (Age.R.up i t) := by
  have g : portJ b t = cut 1 (Age.R.last i) t (rawJ i (Age.R.up i t)) :=
    congrArg (·.1.1.2.2.2.2.1) (h t)
  exact g.trans (ite_eq_left ht)

private theorem still (h : Resting i b) (ht : t ∈ Age.R.life i) :
    lookTravel (travel b) t = bystander := by
  have g : lookTravel (travel b) t =
      (let s : Sim ℝ := (0, cut 0 (Age.R.last i) t 1, 0)
       ((s, 0), (s, 0), s)) :=
    congrArg (·.1.2.2) (h t)
  rwa [cut, ite_eq_left (And.intro ht.1 ht.2)] at g

private theorem f (h : Resting i b) (ht : t ∈ Age.R.life i) :
    F b t = .refl := by
  have g : lookFrame (note b).1.2 t = (0, cut 0 (Age.R.last i) t 1, 0, 0) :=
    congrArg (·.1.2.1.1.2) (h t)
  rw [F, g, cut, ite_eq_left (And.intro ht.1 ht.2)]
  exact frame_id

private theorem p (h : Resting i b) (ht : t ∈ Age.R.life i) :
    P b t = .refl := by
  have g : lookChart (travel b).2.2 t = (0, 1, 0) :=
    congrArg (·.2.2) (h.still ht)
  rw [P, g, frame_id]

private theorem speed (h : Resting i b) (ht : t ∈ Age.R.life i) :
    (mainRide b t).c' = 0 := by
  have z : zBoost b t = 0 :=
    congrArg (fun x => WithLp.toLp 2 x.1.2.1.2.1.2.2) (h t)
  have u : (F b t).u = 0 := by rw [h.f ht]; rfl
  simp [mainRide, z, u]

private theorem track (h : Resting i b) (ht : t ∈ cavity i) :
    arm i b t = PhysicalCascade.nominal i t := by
  have g : ((note b).2.2.1 t, (note b).2.2.2 t) =
      cut 1 (Age.R.last i) t (center i t, -boost i) :=
    congrArg (·.1.2.1.2.2) (h t)
  rw [cut, ite_eq_left (And.intro ht.1 ht.2)] at g
  rw [arm, h.f ⟨zero_le_one.trans ht.1, ht.2⟩, Frame.refl_comp]
  exact Frame.ext rfl rfl
    (congrArg (fun x => WithLp.toLp 2 x.1) g)
    (congrArg (fun x => WithLp.toLp 2 x.2) g)

end Resting

/-- Proximity to an exact rest payload suffices for the pose bill. -/
private theorem snug_of_near_rest
    (large : 16 ≤ tariff i)
    (hb : ∀ t, ‖look b t‖ ≤ tariff i)
    (rest : ∀ t, look d t = Mask.bundle t (preset i (rawH i) (rawJ i) t))
    (hd : ∀ t, ‖look d t‖ ≤ tariff i)
    (close : ∀ t, ‖look b t - look d t‖ ≤ δ) (cost : tariff i ^ 100 * δ ≤ thinness i) :
    Snug i b := by
  have h t := comparison i large (hb t) (hd t) (close t) cost
  change Resting i d at rest
  exact {
    pose := hb
    scale := rest.scale ▸ (h 0).scale
    rate := fun t => rest.rate t ▸ (h t).rate
    travel := fun ht => rest.still ht ▸ (h _).travel
    frame := fun ht => rest.f ht ▸ (h _).frame
    main := fun ht => rest.p ht ▸ (h _).main
    track := fun ht => rest.track ht ▸ (h _).track
    speed := fun {t} ht => by simpa only [rest.speed ht, sub_zero] using (h t).speed
    pace := fun t => rest.pace t ▸ (h t).pace
    regular := fun ht => rest.reg ht ▸ (h _).regular
    port := fun ht => rest.port ht ▸ (h _).port
  }

end StableCascade.FrameRegistration.Raw

namespace StableCascade.Mesh.PoseLine.Install

open Analysis.AsymptoticField Calendar Set Filter
open FrameRegistration.Raw FrameRegistration.Score
open FrameRegistration.Windows
open scoped FastCol

/-! # Installation

## Calendar request -/

section
variable [Scale] [p : Params]

private theorem quiet (f : ℕ → Jet) :
    ∀ᶠ _c : Calendar in fine,
      ∀ i {a j t u}, a ≤ PhysicalCascade.maxAge → t ∈ slice i a j → u ∈ slice i a j →
        ‖f i t - f i u‖ ≤ faded i := by
  have pos (i) : 0 < faded i / 2 := half_pos (Real.exp_pos _)
  filter_upwards [fine_osc (fun i => (f i).isCad) pos] with _ o i a j t u ha ht hu
  rw [← dist_eq_norm]
  exact (dist_triangle_right _ _ _).trans
    ((add_le_add (o i a ha j t ht).le (o i a ha j u hu).le).trans_eq (add_halves _))

private theorem large : Ev i, 16 ≤ tariff i :=
  holds_le_scalePower (mul_pos (p.B_pos _) (by norm_num)) _

variable [FrameRegistration.Score]

variable [Helm.Pinpoint] [Motor]

private theorem reserve [FrameRegistration.Ops] [Motor.Law] :
    Request := by
  have pos (i) : 0 < bar i := lt_min (Real.exp_pos _) (Helm.Pinpoint.pos _)
  have pwr (i) : 0 < tariff i ^ 100 := pow_pos (scalePower_pos _ _) _
  choose! cuts charge using fun i (hi : Motor.Service i) =>
    hi.osc _ (div_pos (pos i) (pwr i))
  constructor
  filter_upwards [quiet rawH, quiet rawH', quiet rawJ,
    fine_delta pos, fine_cut cuts] with _ h h' j delta cut
  constructor
  filter_upwards [Motor.Law.good, large] with i fee big
  have tune : Tuned i := ⟨fun ha ht hu => ⟨h i ha ht hu, h' i ha ht hu, j i ha ht hu⟩⟩
  refine ⟨tune, delta i, ?_⟩
  intro x a j t u hx size snug ha ht hu h
  refine comparison i big (snug.pose t) (snug.pose u) ?_
    (mul_div_cancel₀ _ (pwr i).ne').le
  have life : slice i a j ⊆ Age.R.life i :=
    slice_window.trans ((Age.R.good i).window_lifespan a)
  refine charge i fee x hx size t (life ht) u (life hu) (fun c hc => ?_) h
  rcases le_or_gt c (time i a j) with h | h
  · exact iff_of_true (h.trans ht.1) (h.trans hu.1)
  · have d := cut i a ha j c hc h
    exact iff_of_false (ht.2.trans_le d).not_ge (hu.2.trans_le d).not_ge

end

public theorem request :
    WStep (Helm.Pinpoint Motor.Law) (: Request) := by
  filter_upwards
  intros
  exact reserve

/-! ## Timing

On a slice the regular input is held (even identically zero on late
years by cutoff).
And if measured times lie in the cavity their child times are in
the preceding slice position (same knot index, preceding year).
Thus `Level` is secured.

Of the causality claims the one to watch is `HasRate` -- when
wiring out of a child, rate and accumulated messages precede
current regular. So here the current regular isn't yet assumed
to match. But even if looking only to *before* this knot for the
necessary (beat) input, by the time the posing rate ramps it has
already been seen.
-/

section
variable [Scale] [p : Params] [Calendar] {i : ℕ}

private theorem held {X : Type} [Zero X] {f : ℝ → X} (h : EdgeHeld i f)
    {a j : ℕ} {t u : ℝ} (ht : t ∈ slice i a j) (hu : u ∈ slice i a j) :
    f t = f u := by
  by_cases ha : a ≤ Budget.width
  · exact (h.held a ha j t ht).trans (h.held a ha j u hu).symm
  have z {x} (hx : x ∈ slice i a j) : f x = 0 :=
    h.support x (fun h => h.2.not_ge <|
      ((Age.R.good i).start_strict.monotone (show Budget.width + 1 ≤ a by omega)).trans
        (slice_window hx).1)
  exact (z ht).trans (z hu).symm

variable [Width] [SlotSession] [Intake] [Intake.Charged]

private theorem level (s : Session i) {a j t u}
    (ht : t ∈ slice i a j) (hu : u ∈ slice i a j) :
    Level i (input s) t u := by
  have child {X : Type} [Zero X] {f : ℝ → X} (h : EdgeHeld i f) (ht' : 1 ≤ t) :
      f (Age.R.up i t) = f (Age.R.up i u) := by
    cases a with
    | zero => exact False.elim (ht'.not_gt (ht.2.trans_le (epoch_le_one ..)))
    | succ a => exact held h (up_slice.mpr ht) (up_slice.mpr hu)
  exact ⟨held (Intake.Charged.heldK s) ht hu,
    fun h _ => child (Intake.Charged.heldD s) h, fun h _ => child (Intake.Charged.heldJ s) h⟩

variable [Motor] [FrameRegistration.Score] [Helm.Pinpoint]

private def sent (s : Session i) := Motor.run i (input s)
private abbrev line : PoseLine := ⟨sent⟩

variable [Separated p] [Tropical.Funded i]

private theorem assemble (calm : Calm i) (fee : Motor.Service i)
    (size : ∀ s : Session i, ‖input s‖ ≤ 1)
    (snug : ∀ s : Session i, Snug i (sent s)) :
    let _ : PoseLine := line; Given i :=
  let _ : PoseLine := line
  have early {a j} (h : 0.126 < time i a (j + 1)) : 0.12 ≤ time i a j := by
    have short : delta i a j ≤ 0.006 :=
      (calm.short a j).trans ((min_le_left _ _).trans (by bank))
    unfold delta at short
    linear_combination h + short
  { geared := fun s => fee.geared rfl (fun t =>
      (near_one (((snug s).pace t).trans (by bank))).1)
    snug := snug
    tuned := calm.tuned
    elapsed := fun {a j _ _} ht hu => by
      refine le_trans ?_ ((calm.short a j).trans (min_le_right _ _))
      exact abs_sub_le_iff.mpr
        ⟨sub_le_sub ht.2.le hu.1, sub_le_sub hu.2.le ht.1⟩
    osc := fun s {_ _ _ _} ha ht hu => calm.osc rfl (size s) (snug s) ha ht hu (level s ht hu)
    past := fun h => fee.through rfl rfl
      (fun _ => Intake.Charged.regular h _)
      (fun t ht => (Intake.Charged.child h t ht).2.1)
      (fun t ht => (Intake.Charged.child h t ht).1)
    hasRate := fun h => fee.rate rfl rfl
      (fun late t ht =>
        Intake.Charged.regular h.toPast t ((mem_Iio.mp ht).trans_le (early late)))
      (fun t ht => (Intake.Charged.rate h t ht).1)
    hasReg := fun h => fee.regular rfl rfl
      (fun _ => Intake.Charged.reg h _)
      (fun t ht => (Intake.Charged.rate h.toHasRate t ht).1)
    now := fun h => fee.through rfl rfl
      (fun _ => Intake.Charged.reg h.toHasReg _)
      (fun t ht => (Intake.Charged.rate h.toHasRate t ht).1)
      (fun _ => Intake.Charged.now h _) }

end

/-! ## Passing charges through representation

Snapshot evaluation is compatible with `Represents` and non-expanding in
the valuation. To pass back to raw norm prices we allow strict
exponent margins, both for payloads and at arbitrary times.
-/

open scoped RegularStages.Arrow.RawVS
open ControllerOperation FrameRegistration.Ops
open Budget (vp)
open Real (exp)

set_option synthInstance.maxSize 1000

section
open RegularStages in
private theorem raw_bounds [Scale] {A B : VS}
    [∀ i, SeminormedAddCommGroup (B.raw i)] [∀ i, NormedSpace ℝ (B.raw i)] [ModelNorm B.X B.raw]
    {f : A.X → Hyper ℝ → B.X}
    {r : ∀ i, A.raw i → ℝ → B.raw i} (reads : FrameRegistration.ReadsOut A B f r)
    {a b} {x y : A.X} (ha : Represents a x) (hb : Represents b y) {L D : ℝ}
    (hx : ‖x‖ < exp L) (hy : ‖y‖ < exp L) (hd : ‖x - y‖ < exp D) :
    Ev i, ∀ t, ‖r i (a i) t‖ ≤ scalePower L i ∧ ‖r i (b i) t‖ ≤ scalePower L i ∧
      ‖r i (a i) t - r i (b i) t‖ ≤ scalePower D i := by
  rw [holds_all_dep]
  intro t
  have p := reads.rep ha t
  have q := reads.rep hb t
  have pq := p.sub q
  rw [← reads.sub] at pq
  filter_upwards [p.eventually_lt ((reads.norm_le ..).trans_lt hx),
    q.eventually_lt ((reads.norm_le ..).trans_lt hy),
    pq.eventually_lt ((reads.norm_le ..).trans_lt hd)] with _ h k l
  exact ⟨h.le, k.le, l.le⟩

variable [Scale] [p : Params]
variable [FrameRegistration.Score] [FrameRegistration.Ops] [FrameRegistration.Stage]

private theorem ok_zero : pose.Ok 0 :=
  (FrameRegistration.Stage.ok _).mpr (norm_zero.trans_le (inv_nonneg.mpr (Real.exp_pos _).le))

private theorem pose_near [sep : Separated p] {x}
    (h : ‖x‖ ≤ exp (-0.5 * vp 936)) :
    ‖pose.out x - FrameRegistration.rest H J‖ < exp (-vp 935) := by
  have tiny : ‖x - 0‖ ≤ (FrameRegistration.stepFee 550)⁻¹ := by
    rw [sub_zero]
    exact h.trans (by trop [])
  rw [← FrameRegistration.Stage.zero]
  refine (FrameRegistration.Stage.reg.lip ok_zero tiny).trans_lt ?_
  rw [sub_zero]
  refine (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans_lt ?_
  trop []

private theorem raw_snug [sep : Separated p] [FrameRegistration.Rest.Law]
    {b : ℕ → Bundle} {x} (hx : pose.Ok x) (h : Represents b (pose.out x))
    (small : ‖x‖ ≤ exp (-0.5 * vp 936)) :
    Ev i, Snug i (b i) := by
  obtain ⟨d, k, nom⟩ := FrameRegistration.Rest.Law.rep (represents_reprSeq H) (represents_reprSeq J)
  have size : ‖FrameRegistration.rest H J‖ ≤ FrameRegistration.stepFee 550 :=
    FrameRegistration.Stage.zero ▸ FrameRegistration.Stage.norm ok_zero
  have bill : FrameRegistration.stepFee 550 < exp (Expo.visc * 0.00001) := by trop []
  filter_upwards [raw_bounds FrameRegistration.reads h k
    ((FrameRegistration.Stage.norm hx).trans_lt bill)
    (size.trans_lt bill) (pose_near small), large, eventually_funded] with i c big fund
  exact snug_of_near_rest big (fun t => (c t).1) (nom i)
    (fun t => (c t).2.1) (fun t => (c t).2.2) (by bank)

end

/-! ## Pricing against firmware -/

public theorem wire :
    WStep (Ready Motor.Law
      FrameRegistration.Rest.Law FrameRegistration.Stage
      Rider Vouched Intake.Fare Intake.Charged)
      (PoseLine Fare Installed : Charged) := by
  filter_upwards [eventually_isSeparated] with p sep
  intros
  let _ : PoseLine := line
  let filmIn (s : Test) := (model s).film.poseIn.val
  have ride (s : Test) := Rider.response (Vouched.small s)
  have ok (s : Test) : pose.Ok (filmIn s) := (ride s).valid.pose.1
  have small (s : Test) : ‖filmIn s‖ ≤ exp (-0.5 * vp 936) :=
    (ride s).pose_small
  have inRep (s : Test) : Represents (fun i => input (s i)) (filmIn s) := by
    have o : Represents (fun _ => 0) (model s).film.offset.val := by
      rw [(ride s).noOffset]
      exact Represents.zero
    exact (Intake.Fare.k s).prod ((Intake.Fare.d s).prod ((Intake.Fare.j s).prod o))
  have outRep (s : Test) : Represents (fun i => sent (s i)) (pose.out (filmIn s)) :=
    Motor.Law.rep (inRep s) (ok s)
  have fare : Fare :=
    ⟨fun s => by rw [← (ride s).valid.pose.val]; exact outRep s⟩

  have size : Ev i, ∀ s : Session i, ‖input s‖ ≤ (PhysicalCascade.high 935 i)⁻¹ := by
    rw [holds_all_dep]
    intro s
    have lt : ‖filmIn s‖ < exp (-Budget.vp 935) := (small s).trans_lt (by trop [])
    have ev := (inRep s).eventually_lt lt
    rw [scalePower_neg] at ev
    exact ev.mono fun _ h => h.le
  have snug : Ev i, ∀ s : Session i, Snug i (sent s) := by
    rw [holds_all_dep]
    exact fun s => raw_snug (ok s) (outRep s) (small s)
  refine ⟨line, fare, ⟨(fun _ => rfl), size⟩, ⟨?_⟩⟩
  filter_upwards [eventually_funded, Ready.fee, Motor.Law.good, size, snug]
    with i _ calm fee sz sn
  exact assemble calm fee (fun s => (sz s).trans (by bank)) sn

end StableCascade.Mesh.PoseLine.Install

end

end OAI.MathematicalPhysics.NavierStokes
