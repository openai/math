module
public import OAI.NumberTheory.BSD.RADCOM.C05.Couple.Ledger
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Sections
import OAI.NumberTheory.BSD.RADCOM.C05.Couple.Pencil

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05.Couple

open OAI.NumberTheory.HeckeWeil.AR Sheet
open scoped Classical

variable {k : Kinds} {a b z w : AtomPair k} {s t d : ℚ} {T : Tower} {C : Sheet}
  {P : Grid T C → Slot k → Prop} {r : Round} {h : ℚ → ℝ}
  {W : Grid T C} {m : ℝ} {D J Z : Duo T}

namespace Turn

def Bright (a : AtomPair k) : Prop := ∀ {d : ℚ}, 0 < d → (a.grade d).Step

variable [AtomAPI]

theorem bright {p} (hp : (a.slot 1).shape.Fits (k.coord p))
    {col} (hc : ∀ i ∈ p, k i = true → color i = col) : Bright a := by
  have on : a.y.Cols p := QMat.rowLE_diagId.mp (a.y_rowLE.trans hp)
  have ray : a.y.Ray col := by
    refine ⟨fun i j nz => (hc j (on nz) (a.y_graded.color nz).symm).symm, fun i j => ?_⟩
    exact qRat_le _ (a.y_graded.mem ..)
  exact fun {d} hd => ⟨_,_,_,ray,hd,rfl⟩

theorem inc (a : AtomPair k) (hs : 0 < s) (ht : 0 < t) (e : s + d = t) :
    (a.slot s).width + a.grade d = (a.slot t).width := by
  rw [a.slot_width hs, a.slot_width ht, ← a.width_add, e]

/-- Pencil parameters in first slot. -/
structure Chooses (a : AtomPair k) (s d : ℚ) (D : Duo T) : Prop
    extends D.Sharp (a.slot s).shape where
  eq : D.grade = a.grade d
  step_pos : 0 < d
  room : 2 * d < s

theorem Bright.choose (ha : Bright a) (T : Tower) [T.Laws]
    (hd : 0 < d) (hs : 2*d < s) : ∃ D : Duo T, Chooses a s d D := by
  obtain ⟨D,p,e⟩ := Duo.exists_sharp T (a.grade_allows s d) (ha hd)
  exact ⟨D,p,e,hd,hs⟩

namespace Chooses

variable (c : Chooses a s d D)
include c

omit [AtomAPI] in
theorem pos : 0 < s := by linarith only [c.step_pos, c.room]
omit [AtomAPI] in
theorem pos_one : 0 < s-d := by linarith only [c.step_pos, c.room]
omit [AtomAPI] in
theorem pos_two : 0 < s-2*d := sub_pos.mpr c.room

theorem one : (a.slot s).width - D.grade = (a.slot (s-d)).width := by
  rw [c.eq, sub_eq_iff_eq_add, inc a c.pos_one c.pos (sub_add_cancel ..)]

theorem two : (a.slot (s-d)).width - D.grade = (a.slot (s-2*d)).width := by
  rw [c.eq, sub_eq_iff_eq_add, inc a c.pos_two c.pos_one (by ring)]

theorem fits [HMat.RegionTheory] : D.Fits (a.slot s) := by
  refine ⟨c.valid,?_⟩
  rw [c.one, (a.same s (s-d)).shape.cap_pos (Shape.face_empty _)]
  exact (Shape.face_empty _).cap_self_pos

end Chooses

abbrev total (a b : AtomPair k) (s t : ℚ) := a.slot s + b.slot t

theorem twin (rot : Rotation a b z w) (s t u v) :
    (total a b s t).Same (total z w u v) :=
  ((a.same ..).add (b.same ..)).trans (rot.same.trans ((z.same ..).add (w.same ..)))

theorem turn (rot : Rotation a b z w) (hs : 0 < s) :
    (total a b s s).width = (total z w s s).width := by
  simp only [total, Slot.width_add, AtomPair.slot_width _ hs, rot.width]

section
variable [C.Length]

def V (W : Grid T C) (a b : AtomPair k) (s t : ℚ) : ℝ :=
  W.vol (total a b s t).shape ∅ (total a b s t).width

end

def B (W : Grid T C) (a b : AtomPair k) (s t : ℚ) (D : Duo T) : C.Cut :=
  W.piece (a.slot s) (b.slot t).shape (b.slot t).width (b.slot t).anchor D

def R (W : Grid T C) (a b : AtomPair k) (s t : ℚ) (D : Duo T) : C.Cut :=
  W.marked (total a b s t).shape (total a b s t).width D

def combo (h : ℚ → ℝ) (s d : ℚ) : ℝ :=
  2 * height h (s-d) - height h (s-2*d)

variable [Ambient C] [HMat.RegionTheory]

/-- Two-atom healthy example, with specified reference mass. -/
structure Frame (P : Grid T C → Slot k → Prop) (r : Round) (h : ℚ → ℝ) (m : ℝ)
    (W : Grid T C) (a b : AtomPair k) : Prop where
  healthy : Healthy P r h
  start : P W (total a b 1 1)
  mass : W.massAt (total a b 1 1) = m

namespace Frame

variable (f : Frame P r h m W a b)
include f

omit [AtomAPI] [HMat.RegionTheory] in
theorem pos : 0 < m := f.mass ▸ (f.healthy.runs f.start).pos

omit [HMat.RegionTheory] in
theorem test (s t) : P W (total a b s t) :=
  f.healthy.change f.start ((a.same ..).add (b.same ..))

omit [HMat.RegionTheory] in
theorem runs (s t) : W.Runs (a.slot s + b.slot t) :=
  f.healthy.runs (f.test ..)

theorem massAt (hs : 0 < s) (ht : 0 < t) :
    W.massAt (a.slot s + b.slot t) = m * ((s : ℝ) * t) := by
  have i := (f.runs 1 1).ind
  rw [(f.runs 1 1).mass_change ((a.same ..).add (b.same ..)), f.mass,
    (a.same ..).relDelta_add (b.same ..) i, a.area i.left hs, b.area i.right ht]

theorem rotate (rot : Rotation a b z w) : Frame P r h m W z w := by
  refine ⟨f.healthy, f.healthy.change f.start rot.same, ?_⟩
  rw [(f.runs 1 1).mass_change rot.same, ← turn rot zero_lt_one,
    HMat.relDelta_self (Slot.nonneg _), mul_one, f.mass]

omit [HMat.RegionTheory] in
theorem frozen (s t) : P (W.after (b.slot t)) (a.slot s) :=
  f.healthy.after (by rw [add_comm]; exact f.test s t)

omit f [AtomAPI] [HMat.RegionTheory] in
private theorem scale {x y M e : ℝ} (pos : 0 < M) (ineq : |x/M - y| ≤ e) :
    |x-M*y| ≤ M*e := by
  rw [show x-M*y = M*(x/M-y) by rw [mul_sub, mul_div_cancel₀ _ pos.ne'], abs_mul, abs_of_pos pos]
  exact mul_le_mul_of_nonneg_left ineq pos.le

theorem estimate (hs : 0 < s) (ht : t ∈ r.tests) :
    |V W a b s t - m * height h s * height h t| ≤ m * ((s : ℝ) * t) * r.err := by
  have est := f.healthy.prod b ht (f.test s t)
  rw [Grid.response, f.healthy.atom a hs (f.frozen s t), Grid.dens] at est
  have i := scale (f.runs s t).pos est
  rw [f.massAt hs (r.pos ht)] at i
  unfold V total height
  convert i using 3
  ring

theorem vol {u} (hu : 0 < u) (ht : 0 < t) (s) :
    (W.after (b.slot t)).vol (a.slot s).shape ∅ (a.slot u).width =
      (m * (t:ℝ)) * height h u := by
  rw [(a.same s u).shape.vol]
  have p := f.frozen u t
  have e := (div_eq_iff (f.healthy.runs p).pos.ne').mp (f.healthy.atom a hu p)
  rw [e, Grid.massAt_after, add_comm (b.slot t), f.massAt hu ht, height]
  ring

variable [T.Laws] [Grid.SectionsTheory]

theorem piece_len (c : Chooses a s d D) (ht : t ∈ r.tests) :
    |len (B W a b s t D) - m * combo h s d * height h t| ≤ m * ((s : ℝ) * t) * r.err := by
  have est := scale (f.runs s t).pos (f.healthy.piece b ht (f.test s t) c.fits)
  have g := f.healthy.runs (f.frozen s t)
  rw [Grid.fraction, Grid.massAt_after, add_comm (b.slot t), ← mul_assoc,
    mul_div_cancel₀ _ (f.runs s t).pos.ne', g.len_markedCut g.ind c.valid,
    g.len_marked (Slot.valid_width _) c.toSharp,
    c.one, c.two, f.vol c.pos_one (r.pos ht), f.vol c.pos_two (r.pos ht),
    f.massAt c.pos (r.pos ht)] at est
  unfold B combo
  convert est using 3
  rw [show height h t = t * h t by rfl]
  ring

omit [HMat.RegionTheory] in
theorem marked_len (c : Chooses a s d D) (t : ℚ) :
    len (R W a b s t D) = 2 * V W a b (s-d) t - V W a b (s-2*d) t := by
  rw [R, total, (f.runs s t).len_marked (Slot.valid_width _) (c.mono (Shape.fits_add_left ..)),
    Slot.width_add, add_sub_right_comm, c.one, add_sub_right_comm, c.two, V, V]
  rw [((a.same s (s-d)).add_right _).shape.vol]
  rw [((a.same s (s-2*d)).add_right _).shape.vol]
  rfl

omit [T.Laws] [Grid.SectionsTheory] [AtomAPI] [HMat.RegionTheory] in
theorem error_mono {u} (hs : 0 < s) (ht : t ∈ r.tests) (hsu : s ≤ u) (htu : t ≤ u) :
    m * ((s : ℝ) * t) * r.err ≤ m * (u : ℝ)^2 * r.err := by
  have ht' := r.pos ht
  have hu : 0 < u := hs.trans_le hsu
  rw [sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul
    (by exact_mod_cast hsu) (by exact_mod_cast htu) (by positivity) (by positivity))
    f.pos.le) r.err_pos.le

theorem upper (c : Chooses a s d D) (hs : s ∈ r.tests) :
    len (B W a b s s D) - len (R W a b s s D) ≤ 4 * m * (s : ℝ)^2 * r.err := by
  rw [f.marked_len c]
  have p := (abs_le.mp (f.piece_len c hs)).2
  rw [combo] at p
  have est {u} (hu : 0 < u) (le : u ≤ s) :=
    abs_le.mp ((f.estimate hu hs).trans (f.error_mono hu hs le le_rfl))
  linear_combination p + 2 * (est c.pos_one (sub_le_self _ c.step_pos.le)).1 +
    (est c.pos_two (sub_le_self _ (mul_nonneg (by decide) c.step_pos.le))).2

theorem compare (rot : Rotation a b z w)
    (hb : Bright b) (hw : Bright w)
    (c : Chooses a s d D) (cz : Chooses z s (5*d) Z)
    (ht : 0 < t) (e : t + 40*d = s) :
    V W a b s t - len (B W a b s t D) ≤
      2 * (len (B W z w s s Z) - len (R W z w s s Z)) := by
  obtain ⟨J,j,je⟩ := Duo.exists_sharp T (b.grade_allows t (40*d))
    (hb (mul_pos (by decide) c.step_pos))
  have g := f.runs s t
  have gz := (f.rotate rot).runs s s
  have y := (twin rot s t s s).shape
  have target (I : Duo T) :
      W.marked (total a b s t).shape
      ((a.slot s).width + ((b.slot t).width + J.grade)) I = R W z w s s I := by
    rw [R, ← turn rot c.pos, Slot.width_add, je, inc b ht c.pos e, Grid.marked,
      y.sections]
    rfl
  refine g.two_pencil g.ind.right.point (Slot.valid_width _) c.fits j ?_ ?_ ?_
  · -- y ranges in z piece
    rw [target J]
    obtain ⟨q,hq,h⟩ := rot.high_y c.step_pos
    exact gz.piece_high gz.ind.right.point (Slot.valid_width _) cz.fits cz.toSharp
      ((j.mono (Shape.fits_add_right ..)).mono y.1).valid
      (w.grade_allows ..) (hw hq) (by rwa [cz.eq, je])
  · exact gz.marked_le_piece gz.ind.right.point (Slot.valid_width _) cz.valid
  · -- z ranges in x piece
    rw [← target Z]
    obtain ⟨q,hq,h⟩ := rot.high_z c.step_pos
    exact g.piece_high g.ind.right.point ((Slot.valid_width _).add_mark j.allows)
      c.fits c.toSharp ((cz.mono (Shape.fits_add_left ..)).mono y.2).valid
      (b.grade_allows ..) (hb hq) (by rwa [c.eq, cz.eq])

theorem flat (rot : Rotation a b z w)
    (ha : Bright a) (hb : Bright b) (hz : Bright z) (hw : Bright w) :
    r.Flat h := by
  intro s t d hd e hs ht
  have ht' := r.pos ht
  obtain ⟨D,c⟩ := ha.choose T hd (show 2*d < s by linarith only [hd, e, ht'])
  obtain ⟨Z,cz⟩ := hz.choose T (mul_pos (by decide) hd)
    (show 2*(5*d) < s by linarith only [hd, e, ht'])
  have margin := f.error_mono c.pos ht le_rfl (by linarith only [hd,e])
  have i := f.compare rot hb hw c cz ht' e
  have j := (f.rotate rot).upper cz hs
  have v := (abs_le.mp ((f.estimate c.pos ht).trans margin)).1
  have p := (abs_le.mp ((f.piece_len c ht).trans margin)).2
  change (height h s - combo h s d) * height h t ≤ _
  apply le_of_mul_le_mul_left _ f.pos
  linear_combination i + 2 * j + v + p

end Frame
end Turn

open Turn

public theorem flatness [AtomAPI] [HMat.RegionTheory]
    [Grid.SectionsTheory] : Flatness where
  flat _ healthy a b _ hw _ hp _ hc := by
    obtain ⟨z,w,rot⟩ := a.rotation b (healthy.runs hw).ind
    have pz := rot.same.shape.2.trans hp
    exact Frame.flat ⟨healthy,hw,rfl⟩ rot
      (bright ((Shape.fits_add_left ..).trans hp) hc)
      (bright ((Shape.fits_add_right ..).trans hp) hc)
      (bright ((Shape.fits_add_left ..).trans pz) hc)
      (bright ((Shape.fits_add_right ..).trans pz) hc)

end OAI.NumberTheory.BSD.RADCOM.C05.Couple
