module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.TrialAverage
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.FlowZoom
import OAI.NumberTheory.Langlands.Sb.Prod
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat.LatPeek
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat.LatStructure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowCylinder
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowRectangle
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Amplify.Lens

/-!
# Zoom of a flow and averaging of trials

Tensor a stream on the left by a fixed register; contact transfers by multiplying
expected mass and error by the rank; in a zoom the change of request exactly
compensates. The new play is just one tensor operation, hence in the hull.
Similarly biproduct adds the masses and errors and uses one biproduct operation;
fold up a finite tree to average offers, retaining visibility in a canopy at
each step.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Amplify
open Arith

variable {p : Nat.Primes} {R : Arith} {v : R.Place} {X Y Z : R.Bundle}
  {s : Stream p v X}

theorem amp_pos (hz : 0 < Z.rank) (hx : 0 < X.rank) : 0 < (Z.tensor X).rank :=
  ((Z.row hz) * (X.row hx)).dim_pos

theorem amp_Y (s : Stream p v X) (Z : R.Bundle) (y) (t) :
    (0 : v.Lat Z).tensor (s.Y y t) = (s.amp Z).Y y t :=
  v.zero_tensor_grow ..

variable [LMS.RevalueAPI.{0}] (e : v.Eval) (hz : 0 < Z.rank) (hx : 0 < X.rank)

private def amplify (x : Screen e X hx) : Screen e (Z.tensor X) (amp_pos hz hx) :=
  ⟨e.system.mul (0 : e.system (Z.row hz)) x.val⟩

private theorem amplify_rank (x : Screen e X hx) :
    rk (amplify e hz hx x) = Z.rank * rk x := by
  rw [Weight.rk_def, Weight.rk_def]
  change ((Z.row hz) * (X.row hx)).dim * rk (e.system.mul (A := Z.row hz) 0 x.val) = _
  rw [Row.dim_mul, LMS.rk_mul, LMS.rk_zero, zero_add, mul_assoc]
  rfl

private theorem amplify_gap (x y : Screen e X hx) :
    gap (amplify e hz hx x) (amplify e hz hx y) = Z.rank * gap x y := by
  rw [Weight.gap_eq_mul, Weight.gap_eq_mul]
  change ((Z.row hz) * (X.row hx)).dim *
    gap (e.system.mul (A := Z.row hz) 0 x.val) (e.system.mul (A := Z.row hz) 0 y.val) = _
  rw [Row.dim_mul, LMS.gap_mul_right, mul_assoc]
  rfl

private theorem amplify_pt (x : v.Lat X) :
    amplify e hz hx (showPt e hx x) = showPt e (amp_pos hz hx) ((0 : v.Lat Z).tensor x) := by
  have h := e.mul_pt (A := Z.row hz) (B := X.row hx) 0 x
  rw [Place.Eval.pt_zero] at h
  exact Weight.ext h

private theorem amplify_display (s : Stream p v X) y t :
    amplify e hz hx (s.display e hx y t) = (s.amp Z).display e (amp_pos hz hx) y t := by
  rw [Stream.display, amplify_pt, amp_Y]; rfl

theorem play_amp (s : Stream p v X) (c : Cue p) :
    (s.amp Z).play e (amp_pos hz hx) c =
      fun z => e.system.mul (A := Z.row hz) 0 (s.play e hx c z) :=
  funext fun z => congrArg Weight.val (amplify_display e hz hx s (c.y z) (c.t z)).symm

variable {e hx} [HaveCanSpec] {F : GField} {ι : F →+* Cp p} {a : Scope}

theorem meets_amp [Full R] {r r' : Request F} {q : Target F X} {q' : Target F (Z.tensor X)}
    {ε ε'} (hc : s.Meets e hx ι r q a ε)
    (hrate : r.rate p = r'.rate p)
    (hclose : r.Close ι = r'.Close ι) (hhits : r.Hits ι = r'.Hits ι)
    (he : ε' = Z.rank * ε)
    (hm : q'.mass = Z.rank * q.mass)
    (hl : ∀ k h t, q'.level k h t = (tLeft Z.gen).sub (q.level k h t)) :
    (s.amp Z).Meets e (amp_pos hz hx) ι r' q' a ε' := by
  have hc' : s.Meets e hx ι r q (deep 1 one_pos a) ε := by rw [deep_one]; exact hc
  refine regrade one_pos hz.le hc' (by rw [hrate, one_mul]) hclose hhits
    (by rw [mul_one, he]) (by rw [mul_one]; exact hm)
    (amplify e hz hx) (amplify_rank e hz hx) (amplify_gap e hz hx) ?_ ?_
  · intro y t; rw [one_mul, amplify_display]
  · intro k h s t
    dsimp only [Target.schedule]
    rw [one_mul, amplify_pt, v.canSpec.zero_tensor_strip, hl, Sb.top_tensor]

section Zoom

variable {B : Base} {T : PlaceTower} {sp : Spindle B.R} {d : Flow B sp}
  {ζ : B.R.Bundle} (c : ℝ) {w : ℝ} {u : (B.prime p).Eval} {r : Request F}

omit [LMS.RevalueAPI.{0}] [HaveCanSpec] in
private theorem zoom_allowed (h : Flow.Allowed B T w u ι r) :
    Flow.Allowed B T (zoomFactor c * w) u ι ((Glass.zoom c).request r) :=
  ⟨h.1, request_fit _ h.2, h.3⟩

omit [LMS.RevalueAPI.{0}] [HaveCanSpec] in
private theorem back_pos (hp : 0 < ζ.rank) (hx : 0 < ((sp.zoom c ζ).X w).rank) :
    0 < (sp.X (zoomFactor c * w)).rank := by
  apply pos_of_mul_pos_right _ hp.le
  exact hx.trans_eq (B.R.rank_tensor ..)

private theorem zoom_good [Full B.R] (gd : d.Good T)
    (hr : ζ.rank = Real.exp c) : (d.zoom c ζ).Good T where
  meets {p F w e ι r} ha hx a := by
    have hp : 0 < ζ.rank := by rw [hr]; exact Real.exp_pos c
    refine meets_amp hp (gd.meets (zoom_allowed c ha) (back_pos c hp hx) a)
      ?_ rfl rfl (mul_zero _).symm ?_ ?_
    · rw [request_rate]; exact one_mul _
    · change r.mean = ζ.rank * (Request.mean _)
      rw [request_mean, hr, ← mul_assoc]
      change _ = (Real.exp c * Real.exp (-c)) * _
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    · intro k h t
      dsimp only [Spindle.target]
      rw [request_level]; rfl

omit [HaveCanSpec] in
private theorem zoom_mark (hp : 0 < ζ.rank) :
    (d.zoom c ζ).marking T ≤ Marking.hull (d.marking T) := by
  apply Flow.marking_le
  intro p w F e ι r ha hx a S U hu cue hcue
  have hx' := back_pos c hp hx
  have h := d.visible (zoom_allowed c ha) hx' a hu hcue
  let s := d.stream (zoomFactor c * w) p ι ((Glass.zoom c).request r)
  change Rack.Word _ _ _ ((s.amp ζ).play e (amp_pos hp hx') cue)
  rw [play_amp]
  exact Rack.Word.mul (A := ζ.row hp) (B := (sp.X _).row hx') (.const 0) (.var h)

end Zoom

omit [LMS.RevalueAPI.{0}] in
theorem zoomAPI : Flow.ZoomAPI where
  good := by
    intro _ _ _ _ _ _ _ c _ _ gd _ hr
    exact ⟨zoom_good c gd hr, zoom_mark c ((Real.exp_pos c).trans_eq hr.symm)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Amplify

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Amplify
open Arith

variable {p : Nat.Primes} {F : GField} {ι : F →+* Cp p} {a : Scope} {r : Request F}

section Add

variable {R : Arith} {v : R.Place} {X Y : R.Bundle}
  (s : Stream p v X) (j : Stream p v Y)

private def join : Stream p v (X.bip Y) where
  win y t := ((s.Y y t).bip (j.Y y t)).peek 0 t

private theorem join_Y y t :
    (s.Y y t).bip (j.Y y t) = (join s j).Y y t := by
  have sc (u) : v.scalarLat (X.bip Y) u = (v.scalarLat X u).bip (v.scalarLat Y u) :=
    by simpa only [Place.Lat.zero_bip_zero] using!
      (Place.Lat.bip_shift (0 : v.Lat X) (0 : v.Lat Y) u).symm
  have hu : (s.Y y t).bip (j.Y y t) ≤ v.scalarLat _ t := by
    rw [sc]
    exact (Form.bip_le_bip_iff ..).mpr ⟨s.upper y t, j.upper y t⟩
  have hl : v.scalarLat _ (min 0 t) ≤ (s.Y y t).bip (j.Y y t) := by
    rw [sc]
    exact (Form.bip_le_bip_iff ..).mpr ⟨v.grow_lower 0 t X _, v.grow_lower 0 t Y _⟩
  symm
  change v.grow _ _ _ (((s.Y y t).bip (j.Y y t)).peek 0 t) = _
  rw [Place.Lat.grow_peek, inf_eq_left.mpr hu, sup_eq_left.mpr hl]

private theorem strip_join [HaveCanSpec] [Full R] (v : R.Place) (t) (x : X.Cut) (y : Y.Cut) :
    (v.canSpec.strip 0 t X x).bip (v.canSpec.strip 0 t Y y) =
      v.canSpec.strip 0 t (X.bip Y) (x.prod y) := by
  apply Place.Lat.ext
  obtain ⟨hl, hr⟩ := Sb.prod_le.mp (le_refl (x.prod y))
  refine le_antisymm ((Form.bip_le_iff ..).mpr ⟨?_, ?_⟩) ((Form.le_bip_iff ..).mpr ⟨?_, ?_⟩)
  · rw [← X.map_inl Y]; apply Specialization.integral_strip
    rw [Bundle.map_inl, Mor.push_le_iff]; exact hl
  · rw [← X.map_inr Y]; apply Specialization.integral_strip
    rw [Bundle.map_inr, Mor.push_le_iff]; exact hr
  · rw [← X.map_fst Y]; apply Specialization.integral_strip
    rw [Bundle.map_fst, Sb.push_fst_prod]
  · rw [← X.map_snd Y]; apply Specialization.integral_strip
    rw [Bundle.map_snd, Sb.push_snd_prod]

variable (hx : 0 < X.rank) (hy : 0 < Y.rank)

private theorem join_pos (hx : 0 < X.rank) (hy : 0 < Y.rank) : 0 < (X.bip Y).rank :=
  ((X.row hx).bdl_same (Y.row hy)).sum.dim_pos

variable [LMS.RevalueAPI.{0}] (e : v.Eval)

private def both (x : Screen e X hx) (y : Screen e Y hy) :
    Screen e (X.bip Y) (join_pos hx hy) :=
  ⟨e.system.sum ((X.row hx).bdl_same (Y.row hy)) x.val y.val⟩

private theorem both_pt (x : v.Lat X) (y : v.Lat Y) :
    both hx hy e (showPt e hx x) (showPt e hy y) =
      showPt e (join_pos hx hy) (x.bip y) :=
  Weight.ext (e.sum_pt (A := X.row hx) (B := Y.row hy) x y (Row.bdl_same _ _))

private theorem both_display y t :
    both hx hy e (s.display e hx y t) (j.display e hy y t) =
      (join s j).display e (join_pos hx hy) y t := by
  simp only [Stream.display, both_pt, join_Y]

private theorem join_play (c : Cue p) :
    (join s j).play e (join_pos hx hy) c =
      fun z => e.system.sum ((X.row hx).bdl_same (Y.row hy))
        (s.play e hx c z) (j.play e hy c z) :=
  funext fun z => congrArg Weight.val (both_display s j hx hy e (c.y z) (c.t z)).symm

variable {s j hx hy e}

private theorem meets_join [HaveCanSpec] [Full R]
    {q : Target F X} {b : Target F Y} {d : Target F (X.bip Y)}
    {ε η} (h : s.Meets e hx ι r q a ε) (k : j.Meets e hy ι r b a η)
    (hm : d.mass = q.mass + b.mass)
    (hl : ∀ k h t, d.level k h t = (q.level k h t).prod (b.level k h t)) :
    (join s j).Meets e (join_pos hx hy) ι r d a (ε + η) := by
  refine plus h k hm (both hx hy e) ?_ ?_ (both_display s j hx hy e) ?_
  · intro x y
    exact e.system.rk_sum ((X.row hx).bdl_same (Y.row hy)) x.val y.val
  · intro x y u w
    simp only [Weight.gap_eq_mul]
    exact e.system.gap_sum ((X.row hx).bdl_same (Y.row hy)) x.val u.val y.val w.val
  · intro k h s t
    dsimp only [Target.schedule]
    rw [both_pt, strip_join, hl]

end Add

private def target {R : Arith} (x : Hub R) (p : Nat.Primes) (r : Request F) (w : ℝ) :
    Target F x.X := { x.target p r with mass := w * r.mean }

variable [HaveCanSpec] [Marking.HullAPI]

section Fold
variable [LMS.RevalueAPI.{0}] {B : Base} [Full B.R] {T : PlaceTower} {m : Marking B}
  {ε w u : ℝ}

omit [HaveCanSpec] [Full B.R] in
private theorem closed (hm : m.Canopy) {e : (B.prime p).Eval}
    {S : Study (Tilt p (Cp p))} {U} (hu : S.Domain U) :
    m.hull p e S U ≤ m p e S U :=
  (hm p e hu).2 (hm.joint.hull p e hu) (m.le_hull p e S U)

private theorem amp (hm : m.Canopy) {x : Hub B.R} {Z : B.R.Bundle}
    (hp : 0 < Z.rank) (h : Offers m T ι r (x.target p r) a ε) :
    Offers m T ι r (target (x.amp Z) p r Z.rank) a (Z.rank * ε) := by
  obtain ⟨s, h⟩ := h
  refine ⟨s.amp Z, amp_pos hp h.pos, fun hi =>
    meets_amp hp (h.meets hi) rfl rfl rfl rfl rfl (fun _ _ _ => rfl), ?_⟩
  intro e hi S U hu cue hc
  apply closed hm hu
  change Rack.Word _ _ _ ((s.amp Z).play e (amp_pos hp h.pos) cue)
  rw [play_amp]
  exact Rack.Word.mul (A := Z.row hp) (B := x.X.row h.pos) (.const 0)
    (.var (h.visible hi hu hc))

private theorem add_offers (hm : m.Canopy) {x y : Hub B.R}
    (hx : Offers m T ι r (target x p r w) a (w * ε))
    (hy : Offers m T ι r (target y p r u) a (u * ε)) :
    Offers m T ι r (target (x.bip y) p r (w + u)) a ((w + u) * ε) := by
  obtain ⟨s, h⟩ := hx
  obtain ⟨j, k⟩ := hy
  rw [add_mul]
  refine ⟨join s j, join_pos h.pos k.pos, fun hi =>
    meets_join (h.meets hi) (k.meets hi) (add_mul w u r.mean) (fun _ _ _ => rfl), ?_⟩
  intro e hi S U hu cue hc
  apply closed hm hu
  change Rack.Word _ _ _ ((join s j).play e (join_pos h.pos k.pos) cue)
  rw [join_play]
  exact Rack.Word.sum ((x.X.row h.pos).bdl_same (y.X.row k.pos))
    (.var (h.visible hi hu hc)) (.var (k.visible hi hu hc))

private theorem tree (hm : m.Canopy) {J : Type} (t : Fold J) {x : J → Hub B.R}
    (h : ∀ j, Offers m T ι r (target (x j) p r w) a (w * ε)) :
    Offers m T ι r (target (t.hub x) p r (t.size * w)) a ((t.size * w) * ε) := by
  induction t with
  | leaf j =>
    rw [Fold.size_leaf, Nat.cast_one, one_mul]; exact h j
  | pair s t hs ht =>
    rw [Fold.size_pair, Nat.cast_add, add_mul _ _ w]
    exact add_offers hm hs ht

end Fold

theorem trialAverage : TrialAverage where
  avg := by
    intro _ B _ T m hm p F ι r a ε J x d hd h
    let := d.finite
    let := d.nonempty
    have hp : (0 : ℝ) < Nat.card J := by exact_mod_cast Nat.card_pos (α := J)
    have hr : 0 < d.ribbon.rank := hd.rank ▸ one_div_pos.mpr hp
    have H := tree hm d.tree (fun j => amp hm hr (h j))
    have e : d.tree.size = Nat.card J :=
      (Nat.card_eq_fintype_card ..).symm.trans
        (Nat.card_congr (Equiv.ofBijective _ d.bijective))
    rw [e, hd.rank, mul_one_div_cancel hp.ne', one_mul] at H
    simp only [target, one_mul] at H
    exact H

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Amplify
