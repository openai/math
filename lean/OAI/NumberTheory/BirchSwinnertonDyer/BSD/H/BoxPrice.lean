module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bounds
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.RecordImpl


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

open NumberField MeasureTheory Filter
open scoped Topology

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
variable {ι L D E I : Type} [Finite L] [Nonempty L]
variable {a : BoxShape p K} {z : D → 𝓞 K} {u v : Base} {x y : Stain} {M : ℕ}
    {b : Module.Basis I ℤ (𝓞 K)} {X Y : Reel Temp (CPlus p) D}
    {l : Lens ι (CPlus p)} {F : Reel ι (CPlus p) L} {c : ι → Base} {s : L → D}

lemma Lens.record_fee {r : L → 𝓞 K}
    (h : l.Good F) (old : l.Bounds F c r a x) (fx : x.Fit a.shell)
    (hM : a.Width M) (cube : ∀ i, InCube b M (r i)) (u : Base) :
    l.inc F (Reel.record (locs (jog c u)) r) ≤ a.diff M x (.linear u) := by
  exact RecordImpl.record_fee h old fx hM cube u

/-- Branch condition at a holding; here the old data needed are just the
branch depth lower bounds. -/
lemma Detector.branch_fee {f j : Plane → ℝ}
    (hx : Detector (a.gaze z f) X)
    (hf : LowerSemicontinuousOn f a.shell.region)
    {B : ℝ} (hb : ∀ q ∈ a.shell.region, f q ∈ Set.Icc 0 B)
    (hi : Integrable f a.shell.μ) (hj : Integrable j a.shell.μ)
    (h : l.Good F) (hs : l.Holds F (locs c) s)
    (old : a.gaze z j _ (l.mic F c s)) :
    l.inc F (l.play c s X) ≤
      ∫ q, (a.m * max (f q - j q) 0) ∂a.shell.μ := by
  exact RecordImpl.branch_fee hx hf hb hi hj h hs old

namespace BoxOp

omit [Finite L] [Nonempty L] in
lemma held_play (hx : BoxOp a z X u x)
    (Z : Zoom ι) (c : ι → Base) (s : L → D) :
    Z.Holds (Z.play c s X) (locs (jog c u)) s := by
  exact .of_forall fun i => ((hx.held _).pull s).map _

lemma safe_bounds (hx : BoxOp a z X u x)
    (h : l.Good F) (old : l.Bounds F c (fun i => z (s i)) a y) :
    l.Good (F * l.play c s X) ∧ 0 ≤ l.inc F (l.play c s X) := by
  obtain ⟨v,hs⟩ := old.somewhere
  exact hx.safe h (hs.of fun _ _ e => hx.injective e)

lemma center (hx : BoxOp a z X u x)
    (h : l.Good F) (hs : l.Holds F (locs c) s) :
    l.Good (F * l.play c s X) ∧ 0 ≤ l.inc F (l.play c s X) :=
  hx.safe (v := 0) h (by simpa)

lemma enforces (hx : BoxOp a z X u x) {Z : Zoom ι} {F : Reel ι (CPlus p) L}
    (live : Z.Live (F * Z.play c s X)) :
    Z.Bounds (F * Z.play c s X) c (fun i => z (s i)) a x :=
  hx.enforce live (.of_forall fun _ => dvd_mul_left ..)

lemma range (hx : BoxOp a z X u x)
    (h : l.Good F) (old : l.Bounds F c (fun i => z (s i)) a y)
    (fy : y.Fit a.shell)
    (hM : a.Width M) (cube : ∀ i, InCube b M (z (s i))) :
    l.Range F (l.play c s X) 0 (a.diff M y x) :=
  ⟨(hx.safe_bounds h old).1,(hx.safe_bounds h old).2,hx.fee h old fy hM cube⟩

lemma mul (hx : BoxOp a z X u x) (hy : BoxOp a z Y v y) :
    BoxOp a z (X*Y) u (x.join y) where
  injective := hx.injective
  fit := hx.fit.join hy.fit
  floor := hx.floor.mono fun _ h => h.trans (le_max_left ..)
  held t := (hx.held t).mul _
  enforce live dvd := by
    rw [map_mul] at dvd
    exact (hx.enforce live (dvd.mono fun _ d => dvd_of_mul_right_dvd d)).join
      (hy.enforce live (dvd.mono fun _ d => dvd_of_mul_left_dvd d))
  safe h hs := by
    rw [map_mul, ← mul_assoc, Lens.inc_mul]
    have fx := hx.safe h hs
    have fy := hy.safe fx.1 (hs.mul _)
    exact ⟨fy.1, add_nonneg fx.2 fy.2⟩
  fee h old f _ hM _ _ cube := by
    rw [map_mul, Lens.inc_mul]
    have g := (hx.safe_bounds h old).1
    have bnd := (old.mul g.live).join (hx.enforces g.live)
    refine (add_le_add (hx.fee h old f hM cube)
      (hy.fee g bnd (f.join hx.fit) hM cube)).trans ?_
    rw [a.diff_eq _ f hx.fit, a.diff_eq _ (f.join hx.fit) hy.fit,
      a.diff_eq _ f (hx.fit.join hy.fit), Stain.join_assoc]
    linarith

lemma shift (hx : BoxOp a z X u x) (v : Base) :
    BoxOp a z (Reel.shift (fun _ => v) X) (u+v) (x.shift v) where
  injective := hx.injective
  fit := hx.fit.shift v
  floor := hx.floor.mono fun _ h => by
    rw [Stain.shift_h,pitch_add]
    exact add_le_add h le_rfl
  held t := (hx.held t).map _
  enforce live dvd := by
    rw [Zoom.play_shift] at dvd
    exact (hx.enforce live dvd).shift
  safe {_ _} _ _ {_ _ c _ w} h hs := by
    rw [Zoom.play_shift]
    refine hx.safe (v := w-v) h ?_
    change Zoom.Holds _ _ (locs (jog (jog c v) (w-v))) _
    simpa
  fee h old f _ hM _ _ cube := by
    rw [Zoom.play_shift]
    have ub := hx.fee h (old.recenter v) (f.shift (-v)) hM cube
    rw [← a.diff_shift _ _ _ v, Stain.shift_shift, neg_add_cancel, Stain.shift_zero] at ub
    exact ub

lemma pull (hx : BoxOp a z X u x) {e : E → D} (he : Function.Injective e) :
    BoxOp a (fun d => z (e d)) (Reel.pull e X) u x where
  injective := hx.injective.comp he
  fit := hx.fit
  floor := hx.floor
  held t := fun _ _ h => he (((hx.held t).pull e) h)
  enforce live dvd := by rw [Zoom.play_pull] at dvd; exact hx.enforce live dvd
  safe h hs := by rw [Zoom.play_pull]; exact hx.safe h (hs.comp e)
  fee h old f _ hM _ _ cube := by rw [Zoom.play_pull]; exact hx.fee h old f hM cube

end BoxOp

lemma Lens.Good.record_bound {r : L → 𝓞 K}
    (h : l.Good F) (old : l.Bounds F c r a x) (fx : x.Fit a.shell)
    (hM : a.Width M) (cube : ∀ i, InCube b M (r i)) (u : Base) :
    l.Range F (Reel.record (locs (jog c u)) r) 0 (a.diff M x (.linear u)) :=
  let ⟨_,hs⟩ := old.somewhere
  ⟨(h.record_safe hs u).1,(h.record_safe hs u).2,Lens.record_fee h old fx hM cube u⟩

namespace BoxOp

lemma record (hz : Function.Injective z) (u) :
    BoxOp a z (Reel.record (locs fun _ => u) id) u (.linear u) where
  injective := hz
  fit := .linear
  floor := .of_forall fun _ => le_rfl
  held t := Factor.holds_record ..
  enforce live dvd := by
    rw [Zoom.play_record] at dvd
    exact .linear live (((Zoom.holds_record ..).of_dvd dvd).comp z)
  safe h hs := by rw [Zoom.play_record]; exact h.record_safe hs _
  fee h old f _ hM _ _ cube := by
    have ub := Lens.record_fee h old f hM cube u
    rw [Zoom.play_record]
    rwa [Reel.record_congr _ (fun _ _ => hz.eq_iff)] at ub

lemma record_zero (hz : Function.Injective z) :
    BoxOp a z (Reel.record 0 id) 0 0 := by
  rw [← Stain.linear_zero]; exact record hz 0

/-- Branch ray constructor: convert a Detector to a box observation. -/
lemma branch (hz : Function.Injective z) {f : Plane → ℝ}
    (det : Detector (a.gaze z f) X)
    (hf : LowerSemicontinuousOn f a.shell.region)
    {B : ℝ} (hb : ∀ q ∈ a.shell.region, f q ∈ Set.Icc 0 B)
    (hi : Integrable f a.shell.μ) :
    BoxOp a z (Reel.record 0 id * X) 0 (.branch f) where
  injective := hz
  fit := .branch hi (a.shell.ae_region.mono fun _ m => (hb _ m).1)
  floor := by rw [Stain.branch_h,pitch_zero]
  held t := (Factor.holds_record ..).mul _
  enforce live dvd := by
    rw [map_mul, Zoom.play_record_zero] at dvd
    have hs := (Zoom.holds_record ..).of_dvd (dvd.mono fun _ e => dvd_of_mul_right_dvd e)
    have r := det.enforce live hs (dvd.mono fun _ e => dvd_of_mul_left_dvd e)
    rw [BoxShape.gaze_branch, Zoom.mic_readK] at r
    exact .of_center live (hs.comp z) r
  safe h hs := by
    have p := (record_zero (a := a) hz).safe h hs
    rw [Zoom.play_record_zero] at p
    rw [map_mul, Zoom.play_record_zero, ← mul_assoc, Lens.inc_mul]
    have d := det.safe p.1 ((Zoom.holds_record ..).mul_left _)
    exact ⟨d.1, add_nonneg p.2 (sub_nonneg.mpr d.2)⟩
  fee {_ _} _ _ {l F c s y} h old fy M hM _ _ cube := by
    rw [map_mul, Lens.inc_mul]
    let A := l.play (K := CPlus p) c s (Reel.record 0 id)
    have op := record_zero (a := a) hz
    have r := op.range h old fy hM cube
    have held : l.Holds (F*A) (locs c) s := by
      simpa only [jog_zero] using (op.held_play l.toZoom c s).mul_left F
    have bnd := (old.mul r.1.live).join (op.enforces r.1.live)
    have g := bnd.mic (u := 0) (s := s) (z := z) (by rw [jog_zero]; exact held)
    rw [jog_zero] at g
    have e : a.gaze z (y.join 0).j _ (l.mic (F*A) c s) := by
      filter_upwards [g] with q g
      simpa only [pitch_zero,Pi.zero_apply,sub_zero] using g.tint
    have ij := (fy.join .zero).ij
    refine (add_le_add r.hi (det.branch_fee hf hb hi ij r.1 held e)).trans ?_
    rw [BoxShape.diff, ← integral_add (a.integrable_diff M fy .zero)]
    swap; · exact ((hi.sub ij).sup (integrable_zero ..)).const_mul _
    apply le_of_eq
    apply integral_congr_ae
    filter_upwards [a.shell.ae_region] with q m
    have hp := (hb q m).1
    have alg : max (f q - y.j q) 0 = max (0 - y.j q) 0 + max (f q - max (y.j q) 0) 0 := by
      clear * - hp
      grind
    simp only [Stain.zero_h, Stain.zero_j, Stain.join_j, Stain.branch_h,
      Stain.branch_j, Pi.zero_apply, alg]
    ring

end BoxOp

lemma BoxShape.diff_small (hM : a.Width M) (fx : x.Fit a.shell)
    {ε : ℝ} (he : 0 < ε) :
    ∃ u v, a.diff M ((Stain.linear u).join (.linear v)) x < ε := by
  obtain ⟨d,hd⟩ := a.shell.exists_opposites
  let S (n : ℕ) := (Stain.linear (d n)).join (.linear (-d n))
  have hm := hM.gamma_nonneg
  have ht : Tendsto (fun n => a.diff M (S n) x) atTop (𝓝 0) := by
    rw [← integral_zero (G := ℝ) (μ := a.shell.μ)]
    refine tendsto_integral_of_dominated_convergence _ (fun n =>
      (a.integrable_diff M (.join .linear .linear) fx).aestronglyMeasurable)
      (a.integrable_diff M .zero fx) ?_ ?_
    · refine fun n => .of_forall fun q => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have h : 0 ≤ max (pitch (d n) q) (pitch (-d n) q) := by
        rw [pitch_neg, ← abs_eq_max_neg]; exact abs_nonneg _
      gcongr <;> exact h
    · filter_upwards [a.shell.ae_region] with q hq
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(hd q hq).eventually_ge_atTop (x.h q),
        (hd q hq).eventually_ge_atTop (x.j q)] with n h j
      change _ ≤ (S n).h q at h
      change _ ≤ (S n).j q at j
      rw [max_eq_right (sub_nonpos.mpr h), max_eq_right (sub_nonpos.mpr j)]
      simp
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds he)).exists
  exact ⟨_,_,hn⟩

namespace BoxOp

variable [Finite D] [Nonempty D]
variable (l c)

lemma good_alone (hx : BoxOp a z X u x) :
    l.Good (l.play c id X) := by
  have g := (hx.safe (l.record_id _).1 (v := u) (c := c) (l.holds_record ..)).1
  rw [mul_comm] at g
  exact g.congr (hx.held_play l.toZoom c id).mul_record

lemma press_alone_le (hx : BoxOp a z X u x)
    (hM : a.Width M) (cube : ∀ i, InCube b M (z i)) :
    l.press (l.play c id X) ≤ a.area M x := by
  have r := l.record_id (L := D) (locs (jog c u))
  have ub := hx.fee r.1 (s := id) (.linear r.1.live ((l.holds_record ..).comp z))
    .linear hM cube
  rw [Lens.inc, r.2, sub_zero, mul_comm,
    Lens.press_congr (hx.held_play l.toZoom c id).mul_record,
    a.diff_eq_of_le M .linear hx.fit hx.floor (hx.floor.trans hx.fit.le),
    a.area_linear, sub_zero] at ub
  exact ub

lemma compare_alone (hx : BoxOp a z X u x) (hy : BoxOp a z Y v y)
    (hM : a.Width M) (cube : ∀ i, InCube b M (z i)) :
    l.press (l.play c id Y) - l.press (l.play c id X) ≤ a.diff M x y := by
  have gx := hx.good_alone l c
  refine le_trans ?_ (hy.fee gx (hx.enforce gx.live (.of_forall fun _ => dvd_refl _)) hx.fit hM cube)
  rw [Lens.inc, mul_comm]
  exact sub_le_sub_right (sub_nonneg.mp (hx.safe
    (hy.good_alone l c) (hy.held_play l.toZoom c id)).2) _

/-- Exact isolated price on a full box. -/
theorem price_alone (hx : BoxOp a z X u x)
    (hM : a.Width M) (cube : ∀ i, InCube b M (z i))
    (size : Real.log (Nat.card D) = Module.finrank ℚ K * Real.log M) :
    l.press (l.play c id X) = a.area M x := by
  apply (hx.press_alone_le l c hM cube).antisymm
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨v,w,hvw⟩ := BoxShape.diff_small hM hx.fit he
  have hy := (record (a := a) hx.injective v).mul (record hx.injective w)
  have ub := hx.compare_alone l c hy hM cube
  rw [map_mul, Zoom.play_record, Zoom.play_record] at ub
  have pair := l.record_pair (L := D) (x := locs (jog c v)) (y := locs (jog c w))
    (d := dist v w) (by simp only [dist_jog]; exact tendsto_const_nhds)
  rw [size, ← a.area_pair] at pair
  rw [a.diff_eq M hx.fit hy.fit, x.join_comm] at ub
  rw [a.diff_eq M hy.fit hx.fit] at hvw
  have p := pair.2
  change l.press (Reel.record (locs (jog c v)) id * Reel.record (locs (jog c w)) id) - _ ≤ _ at ub
  linarith

end BoxOp
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
