import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Order.Fin.Basic

/-!
Horizontal disk placements and vertical interval placements form rectangular bars. Their incidences
compose along the two axes.
-/

namespace OAI.Geometry.Skein.CouponArray

noncomputable section

variable {l m n k : ℕ}

class Separation (M : Type) [Monoid M] where

  away : M → M → Prop
  away_after : ∀ z {x y}, away x y → away (z*x) (z*y)
  away_before : ∀ {x y} z w, away x y → away (x*z) (y*w)

export Separation (away)

variable {M : Type} [Monoid M] [Separation M]

structure PlacementHom (M N : Type) [Monoid M] [Separation M] [Monoid N] [Separation N] where
  act : M → N
  one : act 1 = 1
  mult (x y) : act (x*y) = act x * act y
  away' : ∀ {x y}, away x y → away (act x) (act y)

structure Incidence (M : Type) (m n : ℕ) where
  hit : Fin m → Fin n → Prop
  right_unique : ∀ {i j j'}, hit i j → hit i j' → j = j'
  put {i j} : hit i j → M

namespace Incidence
variable {A : Type}

@[ext] theorem ext {f g : Incidence A m n}
    (e : ∀ i j, f.hit i j ↔ g.hit i j)
    (p : ∀ i j (h : f.hit i j) (k : g.hit i j), f.put h = g.put k) :
    f = g := by
  rcases f with ⟨a, _, x⟩
  rcases g with ⟨b, _, y⟩
  have : a = b := by funext i j; exact propext (e i j)
  subst b
  have : @x = @y := by funext i j h; exact p i j h h
  subst y
  rfl

variable [Monoid A]

def id (A : Type) [Monoid A] (n : ℕ) : Incidence A n n where
  hit := Eq
  right_unique p q := p.symm.trans q
  put _ := 1

def seq (f : Incidence A m n) (g : Incidence A n k) : Incidence A m k where
  hit i p := ∃ j, f.hit i j ∧ g.hit j p
  right_unique := by
    rintro _ _ _ ⟨j, h, r⟩ ⟨j', h', r'⟩
    obtain rfl := f.right_unique h h'
    exact g.right_unique r r'
  put h := g.put h.choose_spec.2 * f.put h.choose_spec.1

theorem put_comp {f : Incidence A m n} {g : Incidence A n k} {i j p}
    (h : f.hit i j) (r : g.hit j p) :
    (f.seq g).put (i := i) (j := p) ⟨j, h, r⟩ = g.put r * f.put h := by
  unfold seq
  have t : ∃ j, f.hit i j ∧ g.hit j p := ⟨j, h, r⟩
  have := f.right_unique h t.choose_spec.1
  subst j
  rfl

theorem id_seq (f : Incidence A m n) : (id A m).seq f = f := by
  refine ext (by simp [seq, id]) ?_
  rintro i j _ h
  exact (put_comp rfl h).trans (mul_one _)

theorem seq_id (f : Incidence A m n) : f.seq (id A n) = f := by
  refine ext (by simp [seq, id]) ?_
  rintro i j _ h
  exact (put_comp h rfl).trans (one_mul _)

theorem assoc (f : Incidence A l m) (g : Incidence A m n) (h : Incidence A n k) :
    (f.seq g).seq h = f.seq (g.seq h) := by
  apply ext
  · intro i p
    constructor
    · rintro ⟨_, ⟨_, u, v⟩, w⟩
      exact ⟨_, u, _, v, w⟩
    · rintro ⟨_, u, _, v, w⟩
      exact ⟨_, ⟨_, u, v⟩, w⟩
  · rintro i p ⟨s, ⟨j, u, v⟩, w⟩ r
    rw [put_comp (f := f.seq g) ⟨_, u, v⟩ w, put_comp u v, put_comp (g := g.seq h) u ⟨_, v, w⟩,
        put_comp v w,
      mul_assoc]

def placementHom {N : Type} [Monoid N] [Separation N] (f : Incidence M m n) (s : PlacementHom M N) :
    Incidence N m n :=
  ⟨f.hit, f.right_unique, fun h => s.act (f.put h)⟩

end Incidence

@[ext (flat := false)] structure HorizontalBar (M : Type) [Monoid M] [Separation M]
    (m n : ℕ) extends Incidence M m n where
  separated {i i' j} (h : hit i j) (h' : hit i' j) : i ≠ i' → away (put h) (put h')

namespace HorizontalBar

def id (M : Type) [Monoid M] [Separation M] (n : ℕ) : HorizontalBar M n n where
  toIncidence := .id M n
  separated h r e := (e (h.trans r.symm)).elim

def seq (f : HorizontalBar M m n) (g : HorizontalBar M n k) : HorizontalBar M m k where
  toIncidence := f.toIncidence.seq g.toIncidence
  separated := by
    rintro _ _ _ ⟨j, u, v⟩ ⟨j', u', v'⟩ h
    rw [Incidence.put_comp u v, Incidence.put_comp u' v']
    by_cases e : j = j'
    · subst j'
      exact Separation.away_after _ (f.separated u u' h)
    · exact Separation.away_before _ _ (g.separated v v' e)

end HorizontalBar

abbrev Vertex (n : ℕ) := Fin (n+1)

def Over (v : Vertex n → Vertex m) (i : Fin m) (j : Fin n) : Prop :=
  v j.castSucc ≤ i.castSucc ∧ i.castSucc < v j.succ

namespace Over
variable {v : Vertex n → Vertex m} {w : Vertex k → Vertex n}

theorem at_id (i j : Fin m) : Over id i j ↔ i = j := by
  simp only [Over, id_eq, Fin.le_def, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
  omega

theorem mono (hv : Monotone v) {i i' j j'} (a : Over v i j) (b : Over v i' j')
    (h : i ≤ i') : j ≤ j' := by
  by_contra! e
  exact (a.1.trans (show i.castSucc ≤ i'.castSucc from h)).not_gt
    (b.2.trans_le (hv (show j'.succ ≤ j.castSucc from e)))

theorem right (hv : Monotone v) {i j j'} (a : Over v i j) (b : Over v i j') :
    j = j' :=
  le_antisymm (mono hv a b le_rfl) (mono hv b a le_rfl)

theorem find (i : Fin m) (a b : Vertex n) (hab : a ≤ b)
    (ha : v a ≤ i.castSucc) (hb : i.castSucc < v b) :
    ∃ j, Over v i j ∧ a ≤ j.castSucc ∧ j.castSucc < b := by
  induction b using Fin.induction with
  | zero =>
    have e : a = 0 := le_antisymm hab (Fin.zero_le _)
    exact (hb.not_ge (e ▸ ha)).elim
  | succ j ih =>
    have haj : a ≤ j.castSucc :=
      Nat.le_of_lt_succ (show a < j.succ from lt_of_le_of_ne hab (by rintro rfl; exact hb.not_ge ha))

    have h : j.castSucc < j.succ := by simp
    rcases le_or_gt (v j.castSucc) i.castSucc with e | e
    · exact ⟨j, ⟨e, hb⟩, haj, h⟩
    obtain ⟨p, f, u, t⟩ := ih haj e
    exact ⟨p, f, u, t.trans h⟩

theorem chain (hv : Monotone v) (hw : Monotone w) (i : Fin m) (p : Fin k) :
    Over (v ∘ w) i p ↔ ∃ j, Over v i j ∧ Over w j p := by
  constructor
  · exact fun ⟨ha, hb⟩ => find i _ _ (hw (Nat.le_succ _)) ha hb
  · rintro ⟨_, ⟨a, b⟩, c, d⟩
    exact ⟨(hv c).trans a, b.trans_le (hv d)⟩

end Over

@[ext (flat := false)] structure VerticalBar (M : Type) [Monoid M] [Separation M]
    (m n : ℕ) extends Incidence M m n where
  vertex : Vertex n → Vertex m
  mono : Monotone vertex
  span (i j) : hit i j ↔ Over vertex i j
  ordered_placements {i i' j} (h : hit i j) (h' : hit i' j) : i < i' → away (put h) (put h')

namespace VerticalBar

def id (M : Type) [Monoid M] [Separation M] (n : ℕ) : VerticalBar M n n where
  toIncidence := .id M n
  vertex j := j
  mono := monotone_id
  span i j := (Over.at_id i j).symm
  ordered_placements h r e := (e.ne (h.trans r.symm)).elim

def seq (f : VerticalBar M m n) (g : VerticalBar M n k) : VerticalBar M m k where
  toIncidence := f.toIncidence.seq g.toIncidence
  vertex := f.vertex ∘ g.vertex
  mono := f.mono.comp g.mono
  span := by
    intro i p
    rw [Over.chain f.mono g.mono]
    exact exists_congr fun _ => and_congr (f.span ..) (g.span ..)
  ordered_placements := by
    rintro _ _ _ ⟨j, u, v⟩ ⟨j', u', v'⟩ h
    rw [Incidence.put_comp u v, Incidence.put_comp u' v']
    by_cases e : j = j'
    · subst j'
      exact Separation.away_after _ (f.ordered_placements u u' h)
    have a := Over.mono f.mono ((f.span ..).mp u) ((f.span ..).mp u') h.le
    exact Separation.away_before _ _ (g.ordered_placements v v' (lt_of_le_of_ne a e))

end VerticalBar

variable {N : Type} [Monoid N] [Separation N]

def HorizontalBar.placementHom (f : HorizontalBar M m n) (s : PlacementHom M N) :
    HorizontalBar N m n where
  toIncidence := f.toIncidence.placementHom s
  separated h h' e := s.away' (f.separated h h' e)

def VerticalBar.placementHom (f : VerticalBar M m n) (s : PlacementHom M N) :
    VerticalBar N m n where
  toIncidence := f.toIncidence.placementHom s
  vertex := f.vertex
  mono := f.mono
  span := f.span
  ordered_placements h h' e := s.away' (f.ordered_placements h h' e)

namespace HorizontalBar

@[simp] theorem id_seq (f : HorizontalBar M m n) : (id M m).seq f = f :=
  HorizontalBar.ext (Incidence.id_seq _)

@[simp] theorem seq_id (f : HorizontalBar M m n) : f.seq (id M n) = f :=
  HorizontalBar.ext (Incidence.seq_id _)

theorem assoc (f : HorizontalBar M l m) (g : HorizontalBar M m n) (h : HorizontalBar M n k) :
    (f.seq g).seq h = f.seq (g.seq h) :=
  HorizontalBar.ext (Incidence.assoc ..)

end HorizontalBar

namespace VerticalBar

@[simp] theorem id_seq (f : VerticalBar M m n) : (id M m).seq f = f :=
  VerticalBar.ext (Incidence.id_seq _) rfl

@[simp] theorem seq_id (f : VerticalBar M m n) : f.seq (id M n) = f :=
  VerticalBar.ext (Incidence.seq_id _) rfl

theorem assoc (f : VerticalBar M l m) (g : VerticalBar M m n) (h : VerticalBar M n k) :
    (f.seq g).seq h = f.seq (g.seq h) :=
  VerticalBar.ext (Incidence.assoc ..) rfl

end VerticalBar

abbrev ArrayIdx := ℕ × ℕ

abbrev Cell (a : ArrayIdx) := Fin a.1 × Fin a.2

@[ext (flat := false)] structure Bar (H V : Type) [Monoid H] [Separation H] [Monoid V]
    [Separation V] (a b : ArrayIdx) where
  horizontal : HorizontalBar H a.1 b.1
  vertical : VerticalBar V a.2 b.2

namespace Bar
variable (H V : Type) [Monoid H] [Separation H] [Monoid V] [Separation V]

def id (a : ArrayIdx) : Bar H V a a :=
  ⟨.id .., .id ..⟩

variable {H V} {a b c d : ArrayIdx}

def hit (f : Bar H V a b) (i : Cell a) (j : Cell b) : Prop :=
  f.horizontal.hit i.1 j.1 ∧ f.vertical.hit i.2 j.2

theorem right (f : Bar H V a b) {i j j'} (p : f.hit i j) (q : f.hit i j') : j = j' :=
  Prod.ext (f.horizontal.right_unique p.1 q.1) (f.vertical.right_unique p.2 q.2)

def seq (f : Bar H V a b) (g : Bar H V b c) : Bar H V a c :=
  ⟨f.horizontal.seq g.horizontal, f.vertical.seq g.vertical⟩

@[simp] theorem id_hit (i j : Cell a) : (id H V a).hit i j ↔ i = j :=
  Prod.ext_iff.symm

theorem seq_hit (f : Bar H V a b) (g : Bar H V b c) (i : Cell a) (k : Cell c) :
    (f.seq g).hit i k ↔ ∃ j, f.hit i j ∧ g.hit j k := by
  constructor
  · rintro ⟨⟨x, h, r⟩, y, h', r'⟩
    exact ⟨(x, y), ⟨h, h'⟩, r, r'⟩
  · rintro ⟨_, ⟨h, h'⟩, r, r'⟩
    exact ⟨⟨_, h, r⟩, _, h', r'⟩

@[simp] theorem id_seq (f : Bar H V a b) : (id H V a).seq f = f :=
  Bar.ext (HorizontalBar.id_seq _) (VerticalBar.id_seq _)

@[simp] theorem seq_id (f : Bar H V a b) : f.seq (id H V b) = f :=
  Bar.ext (HorizontalBar.seq_id _) (VerticalBar.seq_id _)

theorem assoc (f : Bar H V a b) (g : Bar H V b c) (h : Bar H V c d) :
    (f.seq g).seq h = f.seq (g.seq h) :=
  Bar.ext (HorizontalBar.assoc ..) (VerticalBar.assoc ..)

def placementHom (f : Bar H V a b) (h : PlacementHom H M) (v : PlacementHom V N) : Bar M N a b :=
  ⟨f.horizontal.placementHom h, f.vertical.placementHom v⟩

end Bar

end

end OAI.Geometry.Skein.CouponArray

namespace OAI.Geometry.Skein.CouponArray

noncomputable section

variable {m n k : ℕ}

namespace HorizontalBar
variable (H : Type) [Monoid H] [Separation H]

def pick (e : Fin n ↪ Fin m) : HorizontalBar H m n where
  hit i j := i = e j
  right_unique u v := e.injective (u.symm.trans v)
  put _ := 1
  separated u v h := (h (u.trans v.symm)).elim

@[simp] theorem pick_hits (e : Fin n ↪ Fin m) (i j) :
    (pick H e).hit i j ↔ i = e j := Iff.rfl

def one (i : Fin m) : HorizontalBar H m 1 :=
  pick H ⟨fun _ => i, fun _ _ _ => Subsingleton.elim ..⟩

variable {H}

def Inert (f : HorizontalBar H m n) : Prop :=
  ∃ e, f = pick H e

end HorizontalBar

structure Offset (m n : ℕ) where
  x : ℕ
  le : x + n ≤ m

namespace Offset

def index (d : Offset m n) (j : Fin n) : Fin m :=
  ⟨d.x + j.val, (Nat.add_lt_add_left j.isLt d.x).trans_le d.le⟩

def vertex (d : Offset m n) (j : Vertex n) : Vertex m :=
  ⟨d.x + j.val, by have := d.le; omega⟩

theorem inj (d : Offset m n) : Function.Injective d.index :=
  fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

theorem over (d : Offset m n) (i : Fin m) (j : Fin n) :
    i = d.index j ↔ Over d.vertex i j := by
  simp only [index, Over, vertex, Fin.ext_iff, Fin.le_def, Fin.lt_def,
    Fin.val_castSucc, Fin.val_succ]
  omega

def zero (m : ℕ) : Offset m m := ⟨0, by simp⟩

def step (i : Fin m) : Offset m 1 := ⟨i.val, i.isLt⟩

def point (j : Vertex m) : Offset m 0 := ⟨j.val, Nat.lt_succ_iff.mp j.isLt⟩

end Offset

namespace VerticalBar
variable (V : Type) [Monoid V] [Separation V]

def slice (d : Offset m n) : VerticalBar V m n where
  vertex := d.vertex
  mono := fun _ _ h => Nat.add_le_add_left h _
  hit i j := i = d.index j
  right_unique u v := d.inj (u.symm.trans v)
  span := d.over
  put _ := 1
  ordered_placements u v h := (h.ne (u.trans v.symm)).elim

@[simp] theorem slice_hits (d : Offset m n) (i j) :
    (slice V d).hit i j ↔ i = d.index j := Iff.rfl

def one (i : Fin m) : VerticalBar V m 1 := slice V (.step i)

def zero (j : Vertex m) : VerticalBar V m 0 := slice V (.point j)

variable {V}

def Inert (f : VerticalBar V m n) : Prop :=
  ∃ d, f = slice V d

end VerticalBar

def Incidence.Full {M : Type} (f : Incidence M m n) : Prop :=
  ∀ i, ∃ j, f.hit i j

namespace Bar
variable {a b : ArrayIdx}
variable (H V : Type) [Monoid H] [Separation H] [Monoid V] [Separation V]

def vertexMap (a : ArrayIdx) (i : Fin a.1) (j : Vertex a.2) : Bar H V a (1, 0) :=
  ⟨.one H i, .zero V j⟩

def edge (a : ArrayIdx) (i : Fin a.1) (j : Fin a.2) : Bar H V a (1, 1) :=
  ⟨.one H i, .one V j⟩

def src (l : Bool) : Bar H V (1, 1) (1, 0) :=
  ⟨.id .., .zero V (if l then 1 else 0)⟩

theorem spine (a : ArrayIdx) (i : Fin a.1) (j : Fin a.2) (l : Bool) :
    (edge H V a i j).seq (src H V l) =
      vertexMap H V a i (if l then j.succ else j.castSucc) := by
  refine Bar.ext (HorizontalBar.seq_id _) (VerticalBar.ext ?_ ?_)
  · exact Incidence.ext (fun _ y => Fin.elim0 y) (fun _ y => Fin.elim0 y)
  funext x
  obtain rfl : (x : Fin 1) = 0 := show (x : Fin 1) = 0 from @Subsingleton.elim (Fin 1) _ _ _
  cases l <;> rfl

variable {H}

def columns (f : HorizontalBar H m n) (k : ℕ) : Bar H V (m, k) (n, k) :=
  ⟨f, .id ..⟩

variable (H) {V}

def rows (k : ℕ) (g : VerticalBar V m n) : Bar H V (k, m) (k, n) :=
  ⟨.id .., g⟩

variable {H}

def Inert (f : Bar H V a b) : Prop :=
  f.horizontal.Inert ∧ f.vertical.Inert

def Full (f : Bar H V a b) : Prop :=
  f.horizontal.Full ∧ f.vertical.Full

end Bar

end

end OAI.Geometry.Skein.CouponArray
