module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Wide
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Trap

/-!
# From presentations to the cloud

Extending operations from programs to the completion.
`Approaches` (OAI/NumberTheory/BirchSwinnertonDyer/BSD/Ad/Cloud.lean) is a presentation by convergent sequence;
all primary operations preserve this relation, as we show by
fee estimates, integrating to metric estimates.

Includes API on `ofProg`, representing an admitted program in Cloud.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cloud

open H.Row Mat H2 MeasureTheory _root_.Filter Filter Topology

variable {A B C : Slot} [Live A] [Live B] [Live C] {e : Env}

section

variable {F : Program e A → Program e B → Program e C}
  {x : Program e A} {y : Program e B}

private def gd (x x' : Program e A) := gap (ofProg x) (ofProg x')

private theorem gd_eq (hx : x.Admitted) {x' : Program e A} (hx' : x'.Admitted) :
    e.cash (gd x x') = x.fee A.own x' := gap_ofProg hx hx'

private theorem gd_ratio (hx : x.Admitted) {x' : Program e A} (hx' : x'.Admitted)
    (h : e.Fits B.own A) :
    e.cash (e.ratio A B * gd x x') = x.fee B.own x' := by
  rw [← Place.resize_ratio, gd_eq hx hx', ← Program.fee_resize hx.pp hx'.pp h.gle]

private theorem tendsto_bound {ι : Type*} {l : Filter ι} {g h k : ι → ℝ}
    (r s : ℝ) (hg : Tendsto g l (𝓝 0)) (hh : Tendsto h l (𝓝 0))
    (hn : ∀ i, 0 ≤ k i) (hle : ∀ i, k i ^ 2 ≤ r * g i ^ 2 + s * h i ^ 2) :
    Tendsto k l (𝓝 0) := by
  apply squeeze_zero hn (fun i => Real.le_sqrt_of_sq_le (hle i))
  simpa using (((hg.pow 2).const_mul r).add ((hh.pow 2).const_mul s)).sqrt

variable {x : ℕ → Program e A} {X : Cloud e A} {y : ℕ → Program e B} {Y : Cloud e B}

private theorem approaches_sq (hx : Approaches x X) (hy : Approaches y Y) (r s : ℝ)
    (hf : ∀ ⦃x y⦄, x.Admitted → y.Admitted → (F x y).Admitted)
    (h : ∀ ⦃x y x' y'⦄, x.Admitted → y.Admitted → x'.Admitted → y'.Admitted →
      dist (ofProg (F x y)) (ofProg (F x' y')) ^ 2 ≤
        r * dist (ofProg x) (ofProg x') ^ 2 + s * dist (ofProg y) (ofProg y') ^ 2) :
    Approaches (fun n => F (x n) (y n)) (byLim F X Y) := by
  have p := X.approaches
  have q := Y.approaches
  let u := fun n => ofProg (F (X.seq n) (Y.seq n))
  have k : CauchySeq u :=
    cauchySeq_iff_tendsto_dist_atTop_0.mpr (tendsto_bound r s
      (cauchySeq_iff_tendsto_dist_atTop_0.mp p.limit.cauchySeq)
      (cauchySeq_iff_tendsto_dist_atTop_0.mp q.limit.cauchySeq) (fun _ => dist_nonneg)
      (fun _ => h (p.ok _) (q.ok _) (p.ok _) (q.ok _)))
  obtain ⟨Z, hu⟩ := cauchySeq_tendsto_of_complete k
  rw [show byLim F X Y = Z from hu.limUnder_eq]
  have d : Tendsto (fun n => dist (ofProg (F (x n) (y n))) (u n)) atTop (𝓝 0) := by
    refine tendsto_bound r s ?_ ?_ (fun _ => dist_nonneg)
      (fun n => h (hx.ok n) (hy.ok n) (p.ok n) (q.ok n))
    · simpa using hx.limit.dist p.limit
    · simpa using hy.limit.dist q.limit
  refine ⟨fun n => hf (hx.ok n) (hy.ok n), tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  apply squeeze_zero (fun _ => dist_nonneg) (fun n => dist_triangle _ (u n) Z)
  simpa using d.add (tendsto_iff_dist_tendsto_zero.mp hu)

private theorem area_bound {x x' : Cloud e A} {y y' : Cloud e B} {z z' : Cloud e C}
    {r s : ℝ} (h : ∀ t, gap z (shift t z') ≤ r * gap x (shift t x') + s * gap y (shift t y')) :
    area z z' ≤ r * area x x' + s * area y y' := by
  rw [area, area, area, mul_left_comm r, mul_left_comm s, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrableOn_gap ..).const_mul _) ((integrableOn_gap ..).const_mul _)]
  exact integral_mono (integrableOn_gap ..)
    (((integrableOn_gap ..).const_mul _).add ((integrableOn_gap ..).const_mul _)) h

private theorem approaches_gap (hx : Approaches x X) (hy : Approaches y Y) (r s : ℝ)
    (hf : ∀ ⦃x y⦄, x.Admitted → y.Admitted → (F x y).Admitted)
    (hs : ∀ x y t, (F x y).shift t = F (x.shift t) (y.shift t))
    (h : ∀ ⦃x y x' y'⦄, x.Admitted → y.Admitted → x'.Admitted → y'.Admitted →
      gd (F x y) (F x' y') ≤ r * gd x x' + s * gd y y') :
    Approaches (fun n => F (x n) (y n)) (byLim F X Y) := by
  refine approaches_sq hx hy r s hf fun a b c d ha hb hc hd => ?_
  simp only [← (near _ _).area_sum]
  rw [mul_add, mul_add, add_add_add_comm]
  apply add_le_add
  · refine area_bound (fun t => ?_)
    rw [← ofProg_shift (hf hc hd), hs, ← ofProg_shift hc, ← ofProg_shift hd]
    exact h ha hb (hc.shift t) (hd.shift t)
  · refine area_bound (fun t => ?_)
    rw [← ofProg_shift (hf ha hb), hs, ← ofProg_shift ha, ← ofProg_shift hb]
    exact h hc hd (ha.shift t) (hb.shift t)

end

private theorem dist_ten_step {x x' : Program e A} {y : Program e B}
    (hx : x.Admitted) (hx' : x'.Admitted) (hy : y.Admitted) :
    dist (ofProg (x.ten y)) (ofProg (x'.ten y)) = dist (ofProg x) (ofProg x') := by
  rw [dist_ofProg (hx.ten hy) (hx'.ten hy), dist_ofProg hx hx']
  apply Program.dist_point (hx.ten hy).toWarm (hx'.ten hy).toWarm hx.toWarm hx'.toWarm <;> intro s
  · rw [Shape.own_mul, ← Program.shift_ten hx'.pp.rep hy.pp.rep,
      hx.nice.fee_ten (hx'.shift s).nice hy.nice, Place.weight_own]
  · rw [Shape.own_mul, ← Program.shift_ten hx.pp.rep hy.pp.rep,
      hx'.nice.fee_ten (hx.shift s).nice hy.nice, Place.weight_own]

private theorem dist_ten_step' {x : Program e A} {y y' : Program e B}
    (hx : x.Admitted) (hy : y.Admitted) (hy' : y'.Admitted) :
    dist (ofProg (x.ten y)) (ofProg (x.ten y')) = dist (ofProg y) (ofProg y') := by
  rw [← dist_ten_step hy hy' hx, dist_ofProg (hy.ten hx) (hy'.ten hx),
    dist_ofProg (hx.ten hy) (hx.ten hy'), ← Program.ten_swap hx.pp.rep hy.pp.rep,
    ← Program.ten_swap hx.pp.rep hy'.pp.rep,
    Program.dist_point_perm _ (hx.ten hy).toWarm (hx.ten hy').toWarm]

namespace Approaches

variable {x : ℕ → Program e A} {X : Cloud e A}
  {y : ℕ → Program e B} {Y : Cloud e B}

theorem ten (hx : Approaches x X) (hy : Approaches y Y) :
    Approaches (fun n => (x n).ten (y n)) (X.ten Y) := by
  refine approaches_sq hx hy 2 2 (fun _ _ h k => h.ten k) (fun a b c d ha hb hc hd => ?_)
  apply le_trans (pow_le_pow_left₀ dist_nonneg (dist_triangle _ (ofProg (c.ten b)) _) 2)
  rw [dist_ten_step ha hc hb, dist_ten_step' hc hb hd]
  linarith only [sq_nonneg (dist (ofProg a) (ofProg c) - dist (ofProg b) (ofProg d))]

theorem sum (hx : Approaches x X) (hy : Approaches y Y) :
    Approaches (fun n => (x n).sum (y n)) (X.sum Y) := by
  refine approaches_gap hx hy (e.ratio A (A + B)) (e.ratio B (A + B))
    (fun _ _ h k => h.sum k) (fun _ _ _ => Program.shift_sum ..)
    (fun _ _ _ _ h k l m => ?_)
  have hp := e.fits_own (A + B)
  rw [← e.cash_le, gd_eq (h.sum k) (l.sum m), map_add, gd_ratio h l hp.left,
    gd_ratio k m hp.right]
  exact (Program.fee_sum (h.pp_mono hp.left) (l.pp_mono hp.left)
    (k.pp_mono hp.right) (m.pp_mono hp.right)).le

theorem extend (hx : Approaches x X) (hy : Approaches y Y)
    {f : Op B A} (hf : e.Admits f) :
    Approaches (fun n => (x n).extend f (y n)) (X.extend f Y) := by
  unfold Cloud.extend
  apply approaches_gap hx hy (e.ratio A B) 1
    (fun _ _ h k => h.extend k hf) (fun _ _ _ => Program.shift_extend ..)
  intro _ _ _ _ h k l m
  have p := hf.peers.fits
  rw [one_mul, ← e.cash_le, gd_eq (h.extend k hf) (l.extend m hf), map_add,
    gd_ratio h l p, gd_eq k m]
  exact Program.fee_extend (h.pp_mono p) (l.pp_mono p) k.pp m.pp f

theorem cut (hx : Approaches x X) (hy : Approaches y Y)
    {f : Op B A} (hf : e.Admits f) :
    Approaches (fun n => (x n).cut f (y n)) (X.cut f Y) := by
  unfold Cloud.cut
  apply approaches_gap hx hy 1 (e.ratio B A)
    (fun _ _ h k => h.cut k hf) (fun _ _ _ => Program.shift_cut ..)
  intro _ _ _ _ h k l m
  have p := hf.peers.fits'
  rw [one_mul, ← e.cash_le, gd_eq (h.cut k hf) (l.cut m hf), map_add, gd_eq h l,
    gd_ratio k m p]
  exact Program.fee_cut h.pp l.pp (k.pp_mono p) (m.pp_mono p) f

theorem act (hx : Approaches x X) {u : BasisChange B A} (hu : e.Ready u) :
    Approaches (fun n => (x n).push u.mat) (act u X) := by
  unfold Cloud.act
  apply approaches_gap hx hx 1 0 (fun _ _ h _ => h.change hu)
    (fun _ _ _ => Program.shift_push ..)
  intro _ _ _ _ h _ k _
  rw [one_mul, zero_mul, add_zero, ← e.cash_le, gd_eq (h.change hu) (k.change hu),
    gd_eq h k, u.own, Program.fee_change h.pp k.pp]

theorem perm (hx : Approaches x X) (r : Reindex A B) :
    Approaches (fun n => (x n).push (r.mat ℂ)) (perm r X) :=
  hx.act (Program.ready_unitary (.perm r))

theorem zero : Approaches (fun _ => 0) (0 : Cloud e A) := by
  simpa using approaches_const (Program.Admitted.zero (e:=e) (A:=A))

theorem shift (hx : Approaches x X) (s) :
    Approaches (fun n => (x n).shift s) (shift s X) := by
  refine ⟨fun n => (hx.ok n).shift s, ?_⟩
  have c : Continuous (H2.shift s : Cloud e A → _) := by fun_prop
  exact (c.continuousAt.tendsto.comp hx.limit).congr (fun n => (ofProg_shift (hx.ok n) s).symm)

variable {w : ℕ → Program e A} {W : Cloud e A}

theorem sup (hx : Approaches x X) (hw : Approaches w W) :
    Approaches (fun n => x n ⊔ w n) (X ⊔ W) := by
  refine ⟨fun n => (hx.ok n).sup (hw.ok n), ?_⟩
  exact (hx.limit.sup_nhds hw.limit).congr (fun n => (ofProg_sup (hx.ok n) (hw.ok n)).symm)

theorem inf (hx : Approaches x X) (hw : Approaches w W) :
    Approaches (fun n => x n ⊓ w n) (X ⊓ W) := by
  refine ⟨fun n => (hx.ok n).inf (hw.ok n), ?_⟩
  exact (hx.limit.inf_nhds hw.limit).congr (fun n => (ofProg_inf (hx.ok n) (hw.ok n)).symm)

theorem vol (hx : Approaches x X) :
    Tendsto (fun n => vol (ofProg (x n))) atTop (𝓝 (vol X)) :=
  (continuous_vol.tendsto X).comp hx.limit

theorem eq (hx : Approaches x X) (hw : Approaches w W) (h : ∀ n, x n = w n) :
    X = W :=
  tendsto_nhds_unique_of_eventuallyEq hx.limit hw.limit
    (Eventually.of_forall fun n => congrArg ofProg (h n))

theorem le (hx : Approaches x X) (hw : Approaches w W) (h : ∀ n, x n ≤ w n) : X ≤ W :=
  sup_eq_right.mp ((hx.sup hw).eq hw (fun n => sup_eq_right.mpr (h n)))

theorem const_eq {u : Program e A} (h : Approaches (fun _ => u) X) :
    ofProg u = X := tendsto_nhds_unique tendsto_const_nhds h.limit

theorem carry (hx : Approaches x X) (hy : Approaches y Y)
    (p : e.Peers A B) {f : Op B A} (h : ∀ n, (x n).push f ≤ y n) :
    X.Carry f Y := by
  have hf := (hx.ok 0).admits (hy.ok 0) p (h 0)
  exact ⟨hf, (hx.extend hy hf).eq hy (fun n => sup_eq_right.mpr (h n))⟩

end Approaches

variable {x : Program e A} {y : Program e B}

theorem ofProg_ten (hx : x.Admitted) (hy : y.Admitted) :
    ofProg (x.ten y) = (ofProg x).ten (ofProg y) :=
  ((approaches_const hx).ten (approaches_const hy)).const_eq

theorem ofProg_sum (hx : x.Admitted) (hy : y.Admitted) :
    ofProg (x.sum y) = (ofProg x).sum (ofProg y) :=
  ((approaches_const hx).sum (approaches_const hy)).const_eq

theorem ofProg_extend (hx : x.Admitted) (hy : y.Admitted) {f : Op B A} (hf : e.Admits f) :
    ofProg (x.extend f y) = (ofProg x).extend f (ofProg y) :=
  ((approaches_const hx).extend (approaches_const hy) hf).const_eq

theorem ofProg_cut (hx : x.Admitted) (hy : y.Admitted) {f : Op B A} (hf : e.Admits f) :
    ofProg (x.cut f y) = (ofProg x).cut f (ofProg y) :=
  ((approaches_const hx).cut (approaches_const hy) hf).const_eq

theorem ofProg_act (hx : x.Admitted) {u : BasisChange B A} (hu : e.Ready u) :
    ofProg (x.push u.mat) = act u (ofProg x) :=
  ((approaches_const hx).act hu).const_eq

theorem ofProg_perm (hx : x.Admitted) (r : Reindex A B) :
    ofProg (x.push (r.mat ℂ)) = perm r (ofProg x) :=
  ((approaches_const hx).perm r).const_eq

theorem carry_ofProg (hx : x.Admitted) (hy : y.Admitted)
    (p : e.Peers A B) {f : Op B A} (h : x.push f ≤ y) :
    (ofProg x).Carry f (ofProg y) :=
  (approaches_const hx).carry (approaches_const hy) p (fun _ => h)

theorem leak_ofProg (hx : x.Admitted) (hy : y.Admitted) {f : Op B A} (hf : e.Admits f) :
    e.cash ((ofProg x).leak f (ofProg y)) =
      (x.extend f y).v B.own - y.v B.own := by
  rw [leak, ← ofProg_extend hx hy hf, map_sub, vol_ofProg (hx.extend hy hf), vol_ofProg hy]

theorem vol_ratio (h : e.Fits B.own A) (hx : x.Admitted) :
    e.cash (e.ratio A B * vol (ofProg x)) = x.v B.own := by
  rw [← Place.resize_ratio, vol_ofProg hx, ← Program.v_resize hx.pp h.gle]

/-- Any carrying relation can be realized strictly between
representing sequences; fix a source sequence and enlarge a target one. -/
theorem Approaches.realize {x : ℕ → Program e A} {y : ℕ → Program e B}
    {X : Cloud e A} {Y : Cloud e B}
    (hx : Approaches x X) (hy : Approaches y Y) {f} (h : X.Carry f Y) :
    ∃ w, Approaches w Y ∧ (∀ n, (x n).push f ≤ w n) ∧ ∀ n, y n ≤ w n := by
  have hw := hx.extend hy h.admits
  rw [h.eq] at hw
  exact ⟨_, hw, fun _ => le_sup_left, fun _ => le_sup_right⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cloud
