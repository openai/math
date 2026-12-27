module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Cube.Localize
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Mass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Box.Volume
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Twist


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Cube
open P2 Set MeasureTheory

/-- Pair of directions. -/
structure Plane (p : Pole) where
  pos : Pole
  neg : Pole
  pos_gt : 0 < pos
  neg_gt : 0 < neg
  pos_width : pos.width = p.width
  neg_width : neg.width = p.width
  apart : apart pos neg

namespace Plane

variable {p : Pole} (s : Plane p)

/-- Subpole for input interval (a,b]. -/
def slice (a b : ℝ) : Pole :=
  p - (a • s.pos + (1-b) • s.neg)

@[simp] lemma slice_width (a b) : (s.slice a b).width = (b-a)*p.width := by
  simp [slice,s.pos_width,s.neg_width]
  ring

@[simp] lemma slice_full : s.slice 0 1 = p := by simp [slice]

variable {a b c d : ℝ}

lemma mono (e : c ≤ a) (f : b ≤ d) : s.slice a b ≤ s.slice c d :=
  sub_le_sub_left (add_le_add (smul_le_smul_of_nonneg_right e s.pos_gt.le)
    (smul_le_smul_of_nonneg_right (sub_le_sub_left f _) s.neg_gt.le)) _

lemma le (e : 0 ≤ a) (f : b ≤ 1) : s.slice a b ≤ p :=
  (s.mono e f).trans s.slice_full.le

lemma split (h : a ≤ b) (k : b ≤ c) :
    Box.UnarySplit (s.slice a c) (s.slice a b) (s.slice b c) := by
  refine Box.Geometry.split ?_ (by simp; ring)
  apply le_antisymm (sup_le (s.mono le_rfl k) (s.mono h le_rfl))
  intro x
  rcases Pole.apart_def.mp s.apart x with e|e
  · simp [slice,e]
  simp [slice,e]

lemma binary (t : ℝ) (h : t ∈ Icc (0:ℝ) 1) :
    Box.UnarySplit p (s.slice 0 t) (s.slice t 1) := by
  simpa using s.split h.1 h.2

include s in
lemma wide : 0 < p.width := s.pos_width ▸ Pole.width_pos s.pos_gt

/-- Reverse parameters. -/
def rev : Plane p :=
  ⟨s.neg,s.pos,s.neg_gt,s.pos_gt,s.neg_width,s.pos_width, Apart.symm s.apart⟩

lemma reverse (a b) : s.slice a b = s.rev.slice (1-b) (1-a) := by
  simp [slice,rev,add_comm]

variable [Box.Fresh Pole]

private lemma extend {x y : Pole} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (e : P2.apart x y) {w : ℝ} (hw : 0 < w) :
    ∃ z : Pole, 0 < z ∧ z.width = w ∧ (x.width/w) • z = x ∧ P2.apart z y := by
  rcases hx.eq_or_lt with rfl|p
  · obtain ⟨z,d,m⟩ := Box.Fresh.get hy hw.le
    rw [Pole.mass_eq_width] at m
    have n : 0 ≤ z := d ▸ inf_le_right
    exact ⟨z,lt_of_le_of_ne n (by rintro rfl; simp at m; exact hw.ne m),
      m,by simp, (Pole.apart_iff n hy).mpr ((inf_comm ..).trans d)⟩
  have a := Pole.width_pos p
  refine ⟨(w/x.width) • x, lt_of_le_of_ne (smul_nonneg (by positivity) hx)
    (smul_ne_zero (by positivity) p.ne').symm, ?_, ?_, ?_⟩
  · simp [a.ne']
  · rw [smul_smul, ← inv_div, inv_mul_cancel₀ (by positivity), one_smul]
  · exact Pole.apart_def.mpr fun t => (Pole.apart_def.mp e t).imp_left fun h => by simp [h]

private lemma both {x y : Pole} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (e : P2.apart x y) (hw : 0 < p.width) :
    ∃ s : Plane p, (x.width/p.width) • s.pos = x ∧ (y.width/p.width) • s.neg = y := by
  obtain ⟨u,a,b,h,f⟩ := extend hx hy e hw
  obtain ⟨v,c,d,g,t⟩ := extend hy a.le (Apart.symm f) hw
  exact ⟨⟨u,v,a,c,b,d,Apart.symm t⟩,h,g⟩

lemma exists_plane (hw : 0 < p.width) : Nonempty (Plane p) :=
  ⟨(both le_rfl le_rfl (Pole.apart_def.mpr fun _ => .inl rfl) hw).choose⟩

lemma of_split (hw : 0 < p.width) {l r : Pole} (e : Box.UnarySplit p l r) :
    ∃ s : Plane p, ∃ t ∈ Icc (0:ℝ) 1, s.slice 0 t = l ∧ s.slice t 1 = r := by
  have a := sub_nonneg.mpr e.right
  have b := sub_nonneg.mpr e.left
  have d := (Pole.apart_iff a b).mpr (by rw [← sub_sup,e.symm.sup_eq,sub_self])
  let t := (p-r).width/p.width
  obtain ⟨s,h,k⟩ := both a b d hw
  have f : 1-t = (p-l).width/p.width := by
    have n : (l ⊓ r).width = 0 := e.zero
    have u := congrArg Pole.width (inf_add_sup l r)
    simp only [e.sup_eq,Pole.width_add,n] at u
    simp only [t,Pole.width_sub]
    field_simp
    linarith

  have m {x : Pole} (hx : 0 ≤ x) : 0 ≤ x.width/p.width :=
    div_nonneg (Pole.width_zero ▸ Pole.strictMono_width.monotone hx) hw.le
  refine ⟨s,t,⟨m a,sub_nonneg.mp (f.symm ▸ m b)⟩,?_,?_⟩
  · rw [slice,zero_smul,zero_add,f,k]; abel
  · rw [slice,sub_self,zero_smul,add_zero,show t • s.pos = _ from h]; abel

end Plane

abbrev Window (ι : Type) := BoxIntegral.Box ι

/-- Rectangle with subdivision parameters. -/
structure Board {r : Pole} (D : Box ℝ r) (ι : Type) where
  k : ι ↪ ℝ
  live : D.live ⊆ range k
  s (i) : Plane (D (k i))

namespace Board
variable {ι : Type} {r : Pole} {D : Box ℝ r} (b : Board D ι)

/-- Pole vector in this window. -/
abbrev top (i : ι) := D (b.k i)

def cell (J : Window ι) (i : ι) := (b.s i).slice (J.lower i) (J.upper i)

lemma mono : Monotone b.cell :=
  fun _ _ h i => (b.s i).mono (BoxIntegral.Box.antitone_lower h i)
    (BoxIntegral.Box.monotone_upper h i)

lemma cell_unit : b.cell (unit ι) = b.top := funext fun i => (b.s i).slice_full

variable {J L R : Window ι}

lemma le (j : J ≤ unit ι) : b.cell J ≤ b.top :=
  (b.mono j).trans b.cell_unit.le

lemma cell_width (J : Window ι) (i) :
    (b.cell J i).width = side J i * (b.top i).width := Plane.slice_width ..

lemma cell_pos (J : Window ι) (i) : 0 < (b.cell J i).width :=
  (b.cell_width J i).symm ▸ mul_pos (side_pos ..) (b.s i).wide

variable {v : ι}

lemma cut (c : Cut v J L R) : Box.UnarySplit (b.cell J v) (b.cell L v) (b.cell R v) := by
  unfold cell
  rw [← c.lo, ← c.hi]
  rw [c.cut]
  exact (b.s _).split (c.cut ▸ L.lower_le_upper v) (R.lower_le_upper v)

lemma left (c : Cut v J L R) {i} (n : i ≠ v) : b.cell L i = b.cell J i := by
  unfold cell; rw [c.lo,c.left n]

lemma right (c : Cut v J L R) {i} (n : i ≠ v) : b.cell R i = b.cell J i := by
  unfold cell; rw [c.hi,c.right n]

variable [Fintype ι]

lemma restore : Box.window r b.k b.top = D := Box.window_self _ D b.live

/-- Rectangle for a sub-box. -/
def rect (J : Window ι) := Box.window r b.k (b.cell J)

lemma rect_hit (J : Window ι) (i) : b.rect J (b.k i) = b.cell J i :=
  Box.window_hit ..

lemma rect_mono : Monotone b.rect := fun _ _ h => (Box.window_le ..).mpr (b.mono h)

lemma rect_unit : b.rect (unit ι) = D := by rw [rect,b.cell_unit,b.restore]

lemma rect_le (j : J ≤ unit ι) : b.rect J ≤ D :=
  (b.rect_mono j).trans b.rect_unit.le

lemma rect_cut (c : Cut v J L R) :
    Box.Split (b.k v) (b.rect J) (b.rect L) (b.rect R) := by
  refine ⟨by simpa [rect] using b.cut c, ?_, ?_⟩
  · intro x n
    by_cases e : x ∈ range b.k
    · obtain ⟨i,rfl⟩ := e
      simpa [rect] using b.left c (mt (congrArg b.k) n)
    simp [rect,e]

  · intro x n
    by_cases e : x ∈ range b.k
    · obtain ⟨i,rfl⟩ := e
      simpa [rect] using b.right c (mt (congrArg b.k) n)
    simp [rect,e]

lemma volume [Box.Positive r] (J : Window ι) :
    (b.rect J).volume = D.volume * MeasureTheory.volume.real J.toSet := by
  let s := Finset.univ.map b.k
  have sub : range b.k ⊆ (s : Set ℝ) := by simp [s]
  have sub' : (b.rect J).live ⊆ (s : Set ℝ) := (Box.window_live ..).trans sub
  rw [Box.volume_eq _ s sub',Box.volume_eq D s (b.live.trans sub),
    volumeBox,Finset.prod_map,Finset.prod_map,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [b.rect_hit,Box.ratio,Box.ratio,Pole.mass_eq_width (b.cell ..),
    max_eq_left (b.cell_pos ..).le,b.cell_width,
    Pole.mass_eq_width (D (b.k i)), max_eq_left (b.s i).wide.le]
  unfold top
  ring

lemma win (j : J ≤ unit ι) (i : ι) {l u : ℝ} (a : l ≤ J.lower i) (c : J.upper i ≤ u)
    {E : Box ℝ r} (e : (b.s i).slice l u = E (b.k i))
    (off : ∀ x, x ≠ b.k i → E x = D x) :
    b.rect J ≤ E := by
  intro x
  rcases eq_or_ne x (b.k i) with rfl|n
  · rw [b.rect_hit,← e]
    exact (b.s i).mono a c
  rw [off _ n]; exact b.rect_le j x

end Board

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Cube
