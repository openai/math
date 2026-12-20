module
public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Launch
public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Evaluate
public import OAI.NumberTheory.HeckeWeil.AR.AngleAPI
import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Starting
import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Pay
import OAI.NumberTheory.BSD.RADCOM.C04.Age.Measure
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.BoxBasic

/-!
# Launch: providing the multiscale search input

Full torsion labels on positive axes; a family of small, well-separated
boxes on axis zero, chosen **before** the scales. Chart coordinates
inside each of these boxes, after rescaling, give the atlas. The boxes
are small enough to fit in the tape but large enough that the scale-
dependent simplex flags give levels described within these coordinates.

Choosing sufficiently negative launch locations makes the entire peak
very cheap, for each of the finitely many allowed scale choices in the
given stage (no need for uniformity between stages).
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Real MeasureTheory Search

variable {E : Curve} {g : ℕ}

namespace Stage

/-! ## Coordinate installation within one box -/

variable (s : Stage E g)

/-- Absolute distance unit for the search coordinates (offset and axis 0). -/
private def step := √(s.W * s.deg)

/-- A box for reading coordinates; `x` the center. -/
private def hull (x : ℝ) : Box :=
  region (x - s.step * (1/s.n)) (2 * (s.step * (1/s.n))) (s.step * (1/s.n))

private abbrev rect (x : ℝ) :=
  Age.rectangle (s.hull x) (fun _ : Fin g => s.R)

private abbrev law (x : ℝ) :=
  Age.law (s.hull x) (fun _ : Fin g => s.R)

private def expand (x : ℝ) (r : Coord g s.n) : Age (Fin g) :=
  (x + s.step * r.x, s.step * r.u 0, fun i => s.R * r.u i.succ)

private lemma span_zero (n : ℕ) :
    uspan n (0 : Axis g) = ⟨0,1/n⟩ := by simp [uspan,bound]

private lemma span_succ (n : ℕ) (i : Fin g) :
    uspan n i.succ = ⟨0,1⟩ := by simp [uspan,bound]

private lemma u_zero {n} (r : Coord g n) : r.u 0 ∈ Set.Ioc 0 (1 / (n:ℝ)) :=
  (span_zero n ▸ r.umem 0 : r.u 0 ∈ (Seg.mk 0 (1/n)).set)

private lemma u_succ {n} (r : Coord g n) (i : Fin g) : r.u i.succ ∈ Set.Ioc 0 1 :=
  (span_succ n i ▸ r.umem i.succ : r.u i.succ ∈ (Seg.mk 0 1).set)

namespace Basic
variable {s} (h : s.Basic) (x : ℝ)
include h

private lemma sp : 0 < s.step :=
  sqrt_pos.2 (mul_pos h.Wp h.dp)

private lemma sq : s.step * s.step = s.W * s.deg :=
  mul_self_sqrt (mul_pos h.Wp h.dp).le

private lemma wid : 2 * (s.step * (1/s.n)) ∈ Set.Ioc 0 0.54 := by
  unfold step; money only [h.huge,h.dBox,h.Wbox]

private lemma hull_dims :
    Dimensions (s.hull x) (x - s.step * (1/s.n))
      (2 * (s.step * (1/s.n))) (s.step * (1/s.n)) :=
  dimensions_region _ h.wid (mul_pos h.sp (one_div_pos.mpr h.np)).le

private lemma hull_lo : (s.hull x).lo = x + s.step * (-(1/s.n)) := by
  rw [(h.hull_dims x).lo]; ring

private lemma hull_hi : (s.hull x).hi = x + s.step * (1/s.n) := by
  rw [(h.hull_dims x).hi]; ring

private lemma hull_h : (s.hull x).h = s.step * (1 / s.n) := (h.hull_dims x).height

private lemma hull_mass : (s.hull x).mass ≤ s.W := by
  rw [(h.hull_dims x).mass]
  money only [h.wid,h.Wbox]

private lemma hull_pos : 0 < (s.hull x).h := by
  rw [(h.hull_dims x).height]; exact mul_pos h.sp (one_div_pos.mpr h.np)

private lemma expand_inj : Function.Injective (s.expand x) := by
  intro a b e
  simp only [expand,Prod.mk.injEq,add_right_inj, mul_right_inj' h.sp.ne',
    funext_iff, mul_right_inj' h.Rp.ne'] at e
  have u : a.u = b.u := funext (Fin.cases e.2.1 e.2.2)
  cases a; cases b; exact Coord.mk.injEq .. |>.mpr ⟨e.1,u⟩

private lemma exp_mem (a : Coord g s.n) : s.expand x a ∈ s.rect x := by
  simp only [rect,expand,Age.mem_rectangle,Age.x,Age.u,Age.y,Band.oc,h.hull_lo,h.hull_hi,
    (h.hull_dims x).height,Set.mem_Ioc,add_lt_add_iff_left,add_le_add_iff_left,
    mul_lt_mul_iff_right₀ h.sp,mul_le_mul_iff_right₀ h.sp]
  exact ⟨a.xmem,⟨mul_pos h.sp (u_zero a).1,(u_zero a).2⟩,
    fun i => by money only [u_succ a i,h.Rp]⟩

private lemma expand_onto (r : Age (Fin g)) (hr : r ∈ s.rect x) : ∃ a, s.expand x a = r := by
  simp only [rect, Age.mem_rectangle,Band.oc,h.hull_lo,h.hull_hi,h.hull_h] at hr
  have xmem : (r.x - x) / s.step ∈ (xspan s.n).set :=
    ⟨(lt_div_iff₀' h.sp).mpr (lt_sub_iff_add_lt'.mpr hr.1.1),
      (div_le_iff₀' h.sp).mpr (sub_le_iff_le_add'.mpr hr.1.2)⟩
  let u : Axis g → ℝ := Fin.cons (r.u / s.step) (fun i => r.y i / s.R)
  have umem (i) : u i ∈ (uspan s.n i).set := by
    cases i using Fin.cases with
    | zero =>
      rw [span_zero]
      rw [show u 0 = _ from Fin.cons_zero ..]
      exact ⟨div_pos hr.2.1.1 h.sp, (div_le_iff₀' h.sp).mpr hr.2.1.2⟩
    | succ i =>
      rw [span_succ, show u _ = _ from Fin.cons_succ ..]
      exact ⟨div_pos (hr.2.2 i).1 h.Rp, (div_le_one h.Rp).mpr (hr.2.2 i).2⟩
  refine ⟨⟨_,u,xmem,umem⟩,?_⟩
  simp only [expand,u,Fin.cons_zero,Fin.cons_succ, mul_div_cancel₀ _ h.sp.ne',
    add_sub_cancel, mul_div_cancel₀ _ h.Rp.ne']

private lemma ae_expand {P : Age (Fin g) → Prop}
    (all : ∀ a, P (s.expand x a)) : ∀ᵐ r ∂s.law x, P r :=
  (Age.ae_rectangle ..).mono (fun r hr => by obtain ⟨_,rfl⟩ := h.expand_onto x r hr; apply all)

private lemma read_event {L : Type*} [RankLat L] {x}
    {D : EventChart L (s.law x)} {e : Set (Age (Fin g))} {U}
    (has : D.Has e U) {f : Set (Coord g s.n)}
    (match' : ∀ a, s.expand x a ∈ e ↔ a ∈ f) :
    D.Has (s.expand x '' f) U :=
  has.congr (h.ae_expand x (fun a => (match' a).trans
    (h.expand_inj x).mem_set_image.symm))

private lemma rect_vol (r : Rect g) (ok : r.Ok s.n) :
    (s.W * s.deg)⁻¹ * (s.law x).real (s.expand x '' r.event) = r.vol := by
  have rz := ok.2 0
  rw [span_zero] at rz
  have rs (i : Fin g) : (r.u i.succ).Inside ⟨0,1⟩ := by
    rw [← span_succ s.n i]; exact ok.2 i.succ
  have ae : (s.expand x '' r.event) =ᵐ[s.law x]
      {a | a.x ∈ Set.Ioc (x+s.step*r.x.lo) (x+s.step*r.x.hi) ∧
        a.u ∈ Set.Ioc (s.step*(r.u 0).lo) (s.step*(r.u 0).hi) ∧
        ∀ i : Fin g, a.y i ∈ Set.Ioc (s.R*(r.u i.succ).lo) (s.R*(r.u i.succ).hi)} := by
    rw [Filter.eventuallyEqSet_iff]
    refine h.ae_expand x fun a => ?_
    rw [(h.expand_inj x).mem_set_image]
    simp [Rect.event,Seg.set,Fin.forall_fin_succ, expand,Age.x,Age.u,Age.y,
      mul_le_mul_iff_right₀ h.sp, mul_lt_mul_iff_right₀ h.sp,
      mul_le_mul_iff_right₀ h.Rp, mul_lt_mul_iff_right₀ h.Rp]
  rw [measureReal_congr ae]
  unfold law
  rw [Age.law_real_Ioc]
  · rw [add_sub_add_left_eq_sub, Rect.vol, Fin.prod_univ_succ, ← h.sq]
    simp only [← mul_sub, mul_div_cancel_left₀ _ h.Rp.ne', Seg.width]
    rw [inv_mul_eq_iff_eq_mul₀ (mul_pos h.sp h.sp).ne']
    ring
  · exact fun _ => h.Rp.le
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ok.1.2.1 h.sp.le)
  · rw [Band.oc,h.hull_lo,h.hull_hi]
    exact Set.Ioc_subset_Ioc
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left ok.1.1 h.sp.le))
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left ok.1.2.2 h.sp.le))
  · exact mul_le_mul_of_nonneg_left rz.2.1 h.sp.le
  · rw [h.hull_h]
    exact Set.Ioc_subset_Ioc (mul_nonneg h.sp.le rz.1)
      (mul_le_mul_of_nonneg_left rz.2.2 h.sp.le)
  · exact fun i => mul_le_mul_of_nonneg_left (rs i).2.1 h.Rp.le
  · exact fun i => Set.Ioc_subset_Ioc (mul_nonneg h.Rp.le (rs i).1)
      (mul_le_of_le_one_right h.Rp.le (rs i).2.2)

private lemma rect_gap {x} {D : EventChart s.A.L (s.law x)}
    (scale : D.scale = (s.W * s.deg)⁻¹)
    {e f U V} (he : D.Has (s.expand x '' e) U) (hf : D.Has (s.expand x '' f) V)
    (r : Rect g) (ok : r.Ok s.n) (eq : e \ f = r.event) :
    gap U V = r.vol := by
  rw [gap_eq, (he.inter hf).len_eq, he.len_eq, scale,
      ← h.rect_vol x r ok, ← eq, Set.image_sdiff (h.expand_inj x)]
  simp only [Measure.real]
  rw [← measure_inter_add_sdiff₀ (s.expand x '' e) hf.nullMeasurable,
      ENNReal.toReal_add (by finiteness) (by finiteness)]
  ring

end Basic

/-! ## West strips -/

private def strip (x : ℝ) (I : Seg) (t : ℝ) : Box :=
  if I.lo < I.hi then region (x + s.step * I.lo) (s.step * I.width) (s.step * t)
  else (s.hull x).band.box 0

private lemma Basic.strip_spec {s : Stage E g} (h : s.Basic) (x : ℝ) {I : Seg}
    (hi : I.Inside (xspan s.n)) {t} (ht : t ∈ Set.Icc (0:ℝ) (1 / s.n)) :
    s.strip x I t ≤ s.hull x ∧
    (s.strip x I t).mass / (s.W * s.deg) = I.width * t ∧
    ∀ a, s.expand x a ∈ Age.rectangle (s.strip x I t) (fun _ => s.R) ↔
      a.x ∈ I.set ∧ a.u 0 ≤ t := by
  simp only [Seg.Inside,xspan] at hi
  unfold strip
  split
  next lt =>
    have width : s.step * I.width ∈ Set.Ioc 0 0.54 := by
      refine ⟨mul_pos h.sp (sub_pos.mpr lt),le_trans ?_ h.wid.2⟩
      rw [mul_left_comm 2, Seg.width]
      exact mul_le_mul_of_nonneg_left (by linarith only [hi.1,hi.2.2]) h.sp.le
    have d := dimensions_region (x + s.step * I.lo) width (mul_nonneg h.sp.le ht.1)
    have eq : x + s.step * I.lo + s.step * I.width = x + s.step * I.hi := by
      unfold Seg.width; ring
    refine ⟨?_,?_,?_⟩
    · rw [Box.le_def,Band.le_def,d.lo,d.hi,eq,d.height,h.hull_lo,h.hull_hi,h.hull_h]
      simp only [add_le_add_iff_left,mul_le_mul_iff_right₀ h.sp]
      exact ⟨⟨hi.1,hi.2.2⟩,ht.2⟩
    · rw [d.mass,← h.sq, div_eq_iff (mul_pos h.sp h.sp).ne']
      ring
    · intro a
      rw [Age.mem_rectangle, Band.oc, d.lo, d.hi, eq, d.height,
          and_iff_left (h.exp_mem x a).2.2]
      simp [expand,Age.x,Age.u,Seg.set,mul_le_mul_iff_right₀ h.sp,mul_lt_mul_iff_right₀ h.sp,
        mul_pos h.sp (u_zero a).1]
  next ge =>
    have e := le_antisymm hi.2.1 (not_lt.mp ge)
    simp [Box.le_def,Box.mass,Seg.width,Seg.set,e,Age.mem_rectangle,
      (s.hull x).h_nonneg]

/-! ## Installing the atlas -/

private abbrev Z := Lab s.n (0 : Axis g)

private def label (i : Fin g) (a : Lab s.n i.succ) : E.Point KB :=
  s.torEquiv i a

private def labels (l : Labs g s.n) (i : Fin g) :=
  s.label i (l i.succ)

private lemma label_tor (i : Fin g) (a) : s.label i a ∈ s.tor :=
  (s.torEquiv i a).2

private lemma label_rat (i : Fin g) (a) : s.label i a ∈ s.rational :=
  s.tor_rational (s.label_tor i a)

private lemma label_inj (i : Fin g) : Function.Injective (s.label i) :=
  Subtype.val_injective.comp (s.torEquiv i).injective

private lemma label_seed (i : Fin g) (a) : E.seed ≠ s.label i a :=
  fun eq => s.seed_out (eq ▸ s.label_tor i a)

private structure Book where
  x : s.Z → ℝ
  disj : Pairwise (fun i j => (s.hull (x i)).Disj (s.hull (x j)).band)
  U : Controls E g s.A.L
  charts : Charts s.S U s.R s.W s.k
  page (l : Labs g s.n) : EventChart s.A.L (s.law (x (l 0)))
  spec (l) : ChartSpec s.S U s.R s.W s.k (s.hull (x (l 0)))
    s.color (s.labels l) (fun _ => E.seed) (page l)

variable {s}

private lemma Basic.book (h : s.Basic) (y : ℝ) :
    ∃ b : s.Book, ∀ i, b.x i ≤ y := by
  let x (i : s.Z) := y - i.val
  have side {i j : s.Z} (lt : j < i) : (s.hull (x i)).hi ≤ (s.hull (x j)).lo := by
    rw [h.hull_hi, h.hull_lo]
    unfold x
    have : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast lt
    linarith only [this,h.wid.2]
  obtain ⟨U,c⟩ := h.charts
  have get (l : Labs g s.n) :=
    c.chart _ (h.hull_mass (x (l 0))) (h.hull_pos _) s.color h.depth_le
      (s.labels l) _ (fun _ => s.label_rat ..) (fun _ => h.seed)
  choose d hd using get
  refine ⟨⟨x, ?_, U, c, d, hd⟩, fun i => sub_le_self _ (Nat.cast_nonneg _)⟩
  intro i j ne
  exact (lt_or_gt_of_ne ne).elim (fun lt => Or.inr (side lt)) (fun lt => Or.inl (side lt))

namespace Book
variable (b : s.Book)

private def atlas : Atlas g s.n s.A.L where
  Has l e := (b.page l).Has (s.expand (b.x (l 0)) '' e)
  west z I t := b.U.frame s.color (s.strip (b.x z) I t)
  front z := Fin.cases (fun _ _ => ⊥) (fun i a t =>
    b.U.front s.color (s.hull (b.x z)) i (s.label i a) (s.R*t))
  rear z := Fin.cases (fun _ => ⊥) (fun i t =>
    b.U.front s.color (s.hull (b.x z)) i E.seed (s.R*(1-t)))

private lemma atlas_ok (h : s.Basic) : b.atlas.Ok where
  bot l := by
    simp only [atlas,Set.image_empty]
    rw [← (b.spec l).lo]
    exact (b.page l).empty
  inf {l e f U V} := by
    simp only [atlas,Set.image_inter (h.expand_inj _)]
    exact fun a b => a.inter b
  sup {l e f U V} := by
    simp only [atlas,Set.image_union]
    exact fun a b => a.union b
  mono := by
    simp only [atlas]; exact fun a d sub => a.le d (Filter.Eventually.of_forall
      (fun _ he => Set.image_mono sub he))
  rect {l} := h.rect_gap (D := b.page l) (b.spec l).scale
  west l I hi t ht := by
    obtain ⟨le,_,eq⟩ := h.strip_spec (b.x (l 0)) hi ht
    exact h.read_event ((b.spec l).frame _ le) eq
  front l i hi t ht := by
    cases i using Fin.cases with
    | zero => contradiction
    | succ i =>
      simp only [atlas,Fin.cases_succ]
      exact h.read_event ((b.spec l).front i _ (by money only [ht,h.Rp]))
        (fun _ => mul_le_mul_iff_right₀ h.Rp)
  rear l i hi t ht := by
    cases i using Fin.cases with
    | zero => contradiction
    | succ i =>
      simp only [atlas,Fin.cases_succ]
      apply h.read_event ((b.spec l).rear i (s.label_seed _ _) _ (by money only [ht,h.Rp]))
      rw [show s.R-s.R*(1-t) = s.R*t by ring]
      exact fun _ => mul_lt_mul_iff_right₀ h.Rp
  west_free I t hi ht small := by
    have spec z := h.strip_spec (b.x z) (hi z) (ht z)
    refine b.charts.frame_free _ _ (fun z => (Box.mass_le_mass (spec z).1).trans
      (h.hull_mass _)) (fun _ => h.depth_le) (fun _ _ ne =>
        (b.disj ne).mono (spec _).1.1 (spec _).1.1) ?_
    exact (Finset.sum_congr rfl (fun z _ => (spec z).2.1)).trans_le small
  front_free z i hi t ht full := by
    cases i using Fin.cases with
    | zero => contradiction
    | succ i =>
      simp only [atlas,Fin.cases_succ]
      apply b.charts.front_free _ (h.hull_mass _) (h.hull_pos _) s.color h.depth_le i _
        (s.label_rat i) (s.label_inj i) _ (fun a => by money only [ht a,h.Rp])
      rw [← Finset.mul_sum, full,mul_one]

/-- Initial clusters and deck at given scales. -/
private def seedGroup (j : Scale g) (l : Labs g s.n) : Cluster E g :=
  ⟨centerBase s.n (b.x (l 0)) (s.play j).radius, s.labels l⟩

private def deck (j : Scale g) : Finset (Cluster E g) := by
  classical
  exact Finset.univ.image (b.seedGroup j)

private def plan : Plan s := ⟨b.atlas,b.deck⟩

private lemma deck_mem {j c} : c ∈ b.deck j ↔ ∃ l, b.seedGroup j l = c := by
  simp [deck]

private lemma group_legal (j) (l) : (s.play j).Legal (b.seedGroup j l) :=
  fun _ => s.label_rat ..

private lemma tor (j) : ∀ c ∈ b.deck j, s.Tor c := by
  intro c hc
  obtain ⟨_,rfl⟩ := b.deck_mem.mp hc
  exact fun _ => s.label_tor ..

private lemma usable (j) : (s.play j).Usable Finset.univ (b.deck j) := by
  classical
  refine ⟨fun c hc i => s.tor_rational (b.tor j c hc i), Finset.card_image_le.trans ?_⟩
  simp [Labs,Lab,Fintype.card_pi]

end Book
end Stage

private lemma score_level {f : Sim E g} {W R : ℝ} {k : ℕ}
    (hf : f.Valid W k) (pos : 0 < R)
    {B : Box} {r} (hr : r ∈ Age.rectangle B (fun _ : Fin g => R))
    {t : ℝ} (pt : 0 < t) :
    t ≤ f.score R r ↔ r.x ∈ f.box.oc ∧
      t ≤ 1 - r.u / f.box.h - ∑ i, f.c i * (r.y i / R) := by
  constructor
  · intro s
    have in_f := f.score_pos (pt.trans_le s)
    rw [Sim.score, Set.indicator_of_mem in_f, Age.normScore, le_max_iff] at s
    exact ⟨in_f.1, s.resolve_right pt.not_ge⟩
  · rintro ⟨hx,h⟩
    have le := h.trans (sub_le_self _ (Finset.sum_nonneg
      (fun i _ => mul_nonneg (hf.coeff i) (div_nonneg (hr.2.2 i).1.le pos.le))))
    have u := (div_lt_one hf.pos).mp (sub_pos.mp (pt.trans_le le))
    rw [Sim.score, Set.indicator_of_mem (Age.mem_rectangle.mpr
      ⟨hx,⟨hr.2.1.1,u.le⟩,hr.2.2⟩)]
    exact le_max_of_le_left h

/-! ## Reading the simplex levels -/
namespace Play
variable {s : Play E g}

private lemma radius_width (s : Play E g) :
    s.radius = s.step * width s.n s.j 0 := by
  rw [width,widthOne,ite_eq_left rfl]
  rfl

private lemma width_pos (i : Fin g) :
    width s.n s.j i.succ = v s.n s.j i.succ := by
  rw [width,widthOne,ite_eq_right (Fin.succ_ne_zero _)]
  rfl

private lemma x_iff (h : s.Ready) {x} {c : Cluster E g}
    (hx : c.x = centerBase s.n x s.radius) (b t : ℕ) (a : Coord g s.n) :
    (s.expand x a).x ∈ (s.shape c (off g s.n b t)).box.oc ↔
      a.x ∈ (band s.n s.j b t).set := by
  have eq : c.x + off g s.n b t * s.radius =
      x + s.step * (band s.n s.j b t).lo := by
    rw [hx,radius_width]; dsimp [band,centerBase]; ring
  rw [Band.oc, (h.shape _ _).lo, (h.shape _ _).hi,eq,radius_width,
    add_assoc x, ← mul_add]
  simp only [Stage.expand,Age.x,Set.mem_Ioc,add_lt_add_iff_left,add_le_add_iff_left,
    mul_lt_mul_iff_right₀ h.sp,mul_le_mul_iff_right₀ h.sp]
  rfl

private lemma coord_score (h : s.Ready) {x} {c : Cluster E g} (hc : s.Legal c)
    (hx : c.x = centerBase s.n x s.radius) (b t : ℕ) {u : ℝ} (pu : 0 < u)
    (a : Coord g s.n) :
    u ≤ (s.shape c (off g s.n b t)).score s.R (s.expand x a) ↔
      a ∈ simplex s.j b t u := by
  rw [score_level (h.valid hc _) h.Rp (h.exp_mem x a) pu, x_iff h hx,
      (h.shape c _).height, simplex, Set.mem_ofPred, Fin.sum_univ_succ, radius_width]
  simp only [Stage.expand,Age.u,Age.y,mul_div_mul_left _ _ h.sp.ne',
    shape,width_pos, mul_div_cancel_left₀ _ h.Rp.ne', ← div_eq_inv_mul, sub_sub]

private lemma center_le (h : s.Ready) (x) :
    centerBase s.n x s.radius ≤ x := by
  unfold centerBase
  exact sub_le_self _ (by pmoney h only)

private lemma in_hull (h : s.Ready) (x) :
    s.span (centerBase s.n x s.radius) ≤ s.hull x := by
  have lo : 1 ≤ s.step := by unfold Stage.step; pmoney h only
  rw [Box.le_def, Band.le_def, (h.span _).lo, (h.span _).hi, (h.span _).height,
    h.hull_lo, h.hull_hi, h.hull_h]
  unfold centerBase
  pmoney h only [lo]

private def initial (s : Play E g) (b : s.Book) : Search.Target g s.n s.A.L :=
  fun l p t => canonical (s.card (b.seedGroup s.j l) p t)

private lemma high_eq (s : Play E g) (b : s.Book) (l p t z) :
    cut (canonLift s.G (initial s b l p t)) (high s.n s.j z) =
      s.hit z (s.card (b.seedGroup s.j l) p t) := by
  rw [initial, canonLift_canonical, cut_canonical]; rfl

private lemma input [Bins] (h : s.Ready) (b : s.Book) {z} (hz : Window s.n z) :
    Search.Input s.j b.atlas (canonLift s.G) z (s.price z)
      (s.peak (b.deck s.j) z) (initial s b) where
  atlas := b.atlas_ok h.toBasic
  gauss := h.link.gauss
  cap l p t := by
    simp only [initial,InCap,← canonical_anchor (X := s.A.X), canonical_le_canonical]
    exact h.small_cap (b.group_legal _ _) _
  level l p t u pu := by
    rw [initial,cut_canonical]
    have leg : s.Legal (b.seedGroup s.j l) := b.group_legal _ _
    have in_box : (s.shape (b.seedGroup s.j l) (off g s.n p t)).box ≤ s.hull (b.x (l 0)) :=
      (h.le_span _ (Set.Ioo_subset_Icc_self (h.off_unit p t))).trans (in_hull h _)
    have spec := (b.spec l).score _ (h.valid leg _) rfl in_box (fun _ _ => rfl)
    exact h.read_event (spec.has_cut pu) (coord_score h leg rfl _ _ pu)
  avg l p t := by
    rw [initial,len_canonical]
    exact h.small_len (b.group_legal _ _) _
  norm l p t := by
    rw [initial,← dist_origin, ← canonical_zero (X := s.A.X), isometry_canonical.dist_eq, dist_origin]
    exact h.small_size (b.group_legal _ _) _
  high_le l p t := by
    rw [high_eq]
    exact hit_le_peak (card_mem (b.deck_mem.mpr ⟨_,rfl⟩) p t) z
  bin l p := by
    simp_rw [high_eq]
    exact h.bins.bin (b.group_legal _ _) p z
  compat l p := by
    obtain ⟨t,flat,mem⟩ := h.flat (b.group_legal s.j l)
    exact ⟨t,flat,fun _ => mem _ (Set.Ioo_subset_Icc_self (h.off_unit _ _))⟩
  lower := h.bins.lower hz

end Play

public theorem launch [AngleAPI.{1,0}] [Bins] : Launch where
  prepare s h ε he := by
    obtain ⟨x,hx⟩ := s.start ε he
    obtain ⟨b,hb⟩ := h.book x
    refine ⟨b.plan,fun j ready =>
      ⟨b.usable j,b.tor j,fun hz => ⟨_,Play.input ready b hz⟩,?_⟩⟩
    apply hx j ready (b.usable j) (b.tor j)
    intro c hc
    obtain ⟨_,rfl⟩ := b.deck_mem.mp hc
    exact (Play.center_le ready _).trans (hb _)

end OAI.NumberTheory.BSD.RADCOM.Find
