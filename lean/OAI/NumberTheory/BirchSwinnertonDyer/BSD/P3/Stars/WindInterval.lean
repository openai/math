module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Snip
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Window.Plateau


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

open CategoryTheory Limits

universe v v' u u'
variable {ι G : Type} [Group G]
variable {p q : Aster ι G → Prop} {b b' : Base ι G} {C : Type u} [Category.{v} C]

omit [Group G] in
section

/-- Possible windows up to some ceiling. -/
abbrev Shade (π : Palette G) (w : G → Window) :=
  {v : G → Window // π.good v ∧ v ≤ w}

/-- Single-window cut axioms. -/
structure WindCut (w u v m : G → Window) : Prop where
  hi (g t) : w g t = max (u g t) (v g t)
  lo (g t) : m g t = min (u g t) (v g t)
  sep : Separated u v

namespace WindCut
variable {w u v m : G → Window}

lemma left (c : WindCut w u v m) : u ≤ w := fun _ _ => by rw [c.hi]; exact le_max_left ..
lemma right (c : WindCut w u v m) : v ≤ w := fun _ _ => by rw [c.hi]; exact le_max_right ..
lemma ml (c : WindCut w u v m) : m ≤ u := fun _ _ => by rw [c.lo]; exact min_le_left ..
lemma mr (c : WindCut w u v m) : m ≤ v := fun _ _ => by rw [c.lo]; exact min_le_right ..

/-- Cut at leaf i, with w substituted there. -/
def atLeaf (c : WindCut w u v m) {A : Aster ι G} {i} (hi : A.Leaf i) :
    BinaryCut ι G :=
  ⟨A.setWind i w,i,hi,u,v,m,by simpa using c.hi,c.lo,c.sep⟩


lemma veil (a : Veil) (h : u ≤ w) {d : ℝ} (pos : 0 < d)
    (k : ∀ g t, u g t < w g t → ∀ s, |t - s| < d → a.f s = 1) :
    WindCut w u (a.cast w) (a.cast u) where
  hi g t := by
    obtain e|e := (h g t).eq_or_lt
    · rw [e, max_eq_left (a.cast_le _ g t)]
    · rw [a.cast_apply,k g t e _ (by simpa),one_mul,max_eq_right e.le]
  lo g t := by
    obtain e|e := (h g t).eq_or_lt
    · rw [Veil.cast_apply,e,min_eq_right (a.cast_le _ g t)]
      rfl
    · rw [a.cast_apply,a.cast_apply,k g t e _ (by simpa),one_mul,one_mul,min_eq_left e.le]
  sep := by
    refine ⟨d,pos,?_⟩
    intro g t s x y
    refine le_of_not_gt (fun e => ?_)
    rw [a.cast_apply,k g t (x.trans_le (a.cast_le _ g t)) s e,one_mul] at y
    exact y.not_ge (h g s)

end WindCut

namespace Shade

variable {π : Palette G} {w : G → Window}

def veil (a : Veil) (u : Shade π w) : Shade π w :=
  ⟨_,a.good u.2.1,(a.cast_le _).trans u.2.2⟩

def Delta (u v : Shade π w) (x y : ℝ) : Prop :=
  ∀ g t, v.val g t < u.val g t → t ∈ Set.Icc x y

lemma excision {u v : Shade π w} (h : v ≤ u) {x y d}
    (s : Delta u v x y) (k : y - x < d) :
    ∃ a b : Shade π w, WindCut u.val v.val a.val b.val ∧ ShortWind d a.val := by
  let r := (d-(y-x))/5
  have pos : 0 < r := by unfold r; linarith
  let w := Window.plateau (x-r) (y+r) r
  let e : Veil := ⟨w,w.smooth,w.nonneg,Window.plateau_le_one _ _ _⟩
  refine ⟨veil e u,veil e v, WindCut.veil e h pos ?_,x-r-r,y+r+r,?_,?_⟩
  · intro g t ht z hz
    have a := abs_lt.mp hz
    obtain ⟨l,r⟩ := s g t ht
    exact Window.plateau_one pos ⟨by linarith,by linarith⟩
  · unfold r; linarith
  · intro g t ht
    exact Set.Ioo_subset_Icc_self ((Window.plateau_pos pos).mp
      (pos_of_mul_pos_left ht ((u.val g).nonneg _)))

def blend (a : Veil) (f g : Window) : Window where
  toFun t := a.f t * f t + (1-a.f t) * g t
  nonneg' _ := add_nonneg (mul_nonneg (a.nonneg _) (f.nonneg _))
    (mul_nonneg (sub_nonneg.mpr (a.le _)) (g.nonneg _))
  smooth' := (a.smooth.mul f.smooth).add ((contDiff_const.sub a.smooth).mul g.smooth)
  compact' := f.compact.mul_left.add g.compact.mul_left

open Snip

lemma bisect {u v : Shade π w} (h : v ≤ u)
    {x y d} (pos : 0 < d) {n : ℕ} (s : Delta u v x y) (k : y - x < rung d (n+1)) :
    ∃ a b, a - x < rung d n ∧ y - b < rung d n ∧
      ∃ m, v ≤ m ∧ m ≤ u ∧ Delta u m x a ∧ Delta m v b y := by
  obtain ⟨c,a,b,l,r,fl,fr⟩ := halve pos k
  let m g := blend c.l (v.val g) (u.val g)
  have f g t : m g t = _ * _ + _ * _ := rfl
  have low : v.val ≤ m := by
    intro g t
    rw [f]
    linarith [mul_le_mul_of_nonneg_left (h g t) (sub_nonneg.mpr (c.l.le t))]
  have high : m ≤ u.val := by
    intro g t
    rw [f]
    linarith [mul_le_mul_of_nonneg_left (h g t) (c.l.nonneg t)]
  refine ⟨a,b,l,r,⟨m,π.zip v.2.1 u.2.1 _,high.trans u.2.2⟩, low,high,?_,?_⟩
  · intro g t ht
    refine ⟨(s g t ((low g t).trans_lt ht)).1,le_of_not_gt (fun p => ?_)⟩
    change m g t < _ at ht
    simp [f,fl _ p.le] at ht
  · intro g t ht
    refine ⟨le_of_not_gt (fun p => ?_),(s g t (ht.trans_le (high g t))).2⟩
    change _ < m g t at ht
    have e := c.one t
    rw [fr t p.le] at e
    simp at e
    simp [f,e] at ht

lemma induction {d : ℝ} (pos : 0 < d)
    (P : ∀ u v : Shade π w, v ≤ u → Prop)
    (short : ∀ u v h, ShortWind d u.val → P u v h)
    (comp : ∀ u m v l r, P u m l → P m v r → P u v (r.trans l))
    (excise : ∀ u v a b, ∀ c : WindCut u.val v.val a.val b.val,
      P a b c.mr → P u v c.left) :
    ∀ u v h, P u v h := by
  suffices ∀ n u v h x y, Delta u v x y → y - x < rung d n → P u v h by
    intro u v h
    obtain ⟨r,x,y,l,k⟩ := π.exists_short u.2.1
    obtain ⟨n,s⟩ := exists_rung pos r
    exact this n u v h x y
      (fun g t p => k g t (((v.val g).nonneg _).trans_lt p))
      (l.trans_le s)
  intro n
  induction n with
  | zero =>
    intro u v h x y s k
    rw [rung_zero] at k
    obtain ⟨a,b,c,w⟩ := excision h s k
    exact excise u v a b c (short a b _ w)
  | succ n ih =>
    intro u v h x y s k
    obtain ⟨a,b,l,r,m,low,high,t,z⟩ := bisect h pos s k
    exact comp u m v high low (ih _ _ _ _ _ t l) (ih _ _ _ _ _ z r)

end Shade

def CutLike (A B C D : Aster ι G) : Prop :=
  ∃ e : BinaryCut ι G, e.parent = A ∧ e.left = B ∧ e.right = C ∧ e.meet = D

lemma WindCut.cutLike {w u v m : G → Window} (c : WindCut w u v m)
    {A : Aster ι G} {i} (hi : A.Leaf i) :
    CutLike (A.setWind i w) (A.setWind i u) (A.setWind i v) (A.setWind i m) := by
  classical
  refine ⟨c.atLeaf hi,rfl,?_,?_,?_⟩ <;>
    simp [BinaryCut.left,BinaryCut.right,BinaryCut.meet,atLeaf,Aster.setWind]

end

namespace CutLike
variable {A B C D : Aster ι G}

lemma left (h : CutLike A B C D) : A ≤ B := by
  obtain ⟨e,rfl,rfl,rfl,rfl⟩ := h
  exact e.toLeft

lemma right (h : CutLike A B C D) : A ≤ C := by
  obtain ⟨e,rfl,rfl,rfl,rfl⟩ := h
  exact e.toRight

lemma ml (h : CutLike A B C D) : B ≤ D := by
  obtain ⟨e,rfl,rfl,rfl,rfl⟩ := h
  exact e.leftMeet

lemma mr (h : CutLike A B C D) : C ≤ D := by
  obtain ⟨e,rfl,rfl,rfl,rfl⟩ := h
  exact e.rightMeet

end CutLike

lemma CutLike.pb {A B D E : Subtype p} (h : CutLike A.val B.val D.val E.val)
    {X : Subtype p ⥤ C} (hx : Subdivision X)
    (l : A ⟶ B) (r : A ⟶ D) (u : B ⟶ E) (v : D ⟶ E) :
    IsPullback (X.map l) (X.map r) (X.map u) (X.map v) := by
  obtain ⟨A,a⟩ := A; obtain ⟨B,b⟩ := B; obtain ⟨D,d⟩ := D; obtain ⟨E,e⟩ := E
  change CutLike A B D E at h
  obtain ⟨c,rfl,rfl,rfl,rfl⟩ := h
  exact hx.pullback c ⟨a,b,d,e⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
