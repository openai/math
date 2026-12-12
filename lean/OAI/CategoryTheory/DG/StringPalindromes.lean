import OAI.CategoryTheory.DG.CenteredStrings

/-!
A string followed in the two orientations forms a palindrome. A cut separates the middle from the
two outer parts.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

namespace RepLift.CenteredString

variable {m : Bool} {V W : Type}

/-- `Split` along an internal vertex (ends allowed). -/
structure Split (x : CenteredString m V) (l : CenteredString false V) (r : CenteredString m V) :
    Prop where
  center : x.center = l.center
  plain : r.center = false
  size : x.size + 1 = l.size + r.size
  left (i : l.Pos) :
    x.color ⟨i.val, by have := pos plain; omega⟩ = l.color i
  right (i : r.Pos) :
    x.color ⟨l.size - 1 + i.val, by have := algebra_size_ne_zero l; omega⟩ = r.color i

variable {x y : CenteredString m V} {l l' : CenteredString false V} {r r' : CenteredString m V}

namespace Split

abbrev fst (p : Split x l r) (i : l.Pos) : x.Pos :=
  ⟨i, by have := pos p.plain; have := p.size; omega⟩

abbrev snd (p : Split x l r) (i : r.Pos) : x.Pos :=
  ⟨l.size - 1 + i.val, by have := algebra_size_ne_zero l; have := p.size; omega⟩

lemma size_left (p : Split x l r) : l.size ≤ x.size := by
  have := pos p.plain; have := p.size; omega

lemma eq_remainder_of_base (p : Split x l r) (h : (recursion false V).Base l) :
    x = r := by
  obtain ⟨cen, len⟩ := algebra_base_iff.mp h
  have sz := p.size
  have eq : x.size = r.size := by omega
  have cc := p.center.trans (cen.trans p.plain.symm)
  cases x
  cases r
  cases eq; cases cc
  congr 1
  funext i
  refine Eq.trans ?_ (p.right i)
  exact congrArg _ (Fin.ext (by simp [len]))

lemma relabel (j : V → W) (p : Split x l r) :
    Split ((CenteredString.relabel m j).obj x) ((CenteredString.relabel false j).obj l)
      ((CenteredString.relabel m j).obj r) :=
  ⟨p.center, p.plain, p.size, fun i => congrArg j (p.left i), fun i => congrArg j (p.right i)⟩

section
variable {c : Bool} {k a b : VertexString V}

lemma of_vertexString (m c : Bool) (p : VertexString.CutAt k a b) :
    Split (path m c k) (path false c a) (CenteredString.plain m b) :=
  ⟨rfl, rfl, by change k.n+1+1 = a.n+1+(b.n+1); rw [p.size]; omega, p.left, p.right⟩

end

lemma C (p : Split x l r) (h : CanPull l) : CanPull x := by
  refine ⟨p.center.trans h.1, fun k => ?_⟩
  have l1 : l.size = 1 := by
    have := algebra_size_ne_zero l; have := p.size_left; omega
  exact Bool.noConfusion (h.2 l1)

lemma E (p : Split x l r) (h : CanPush l) : CanPush x :=
  ⟨p.center.trans h.1, Nat.ne_zero_of_lt
    (lt_of_lt_of_le (Nat.pos_of_ne_zero (algebra_size_ne_zero l)) p.size_left)⟩

lemma tail (p : Split x l r) (h : CenteredString.CanPull l) :
    Split (x.tail (p.C h)) (l.tail h) r where
  center := rfl
  plain := p.plain
  size := by
    have := pos h.1
    have := p.size_left
    have := p.size
    change x.size - 1 + 1 = l.size - 1 + r.size
    omega
  left i := p.left (l.tailIndex i)
  right i := by
    have : 1 < l.size := by
      have := pos h.1
      have : l.size ≠ 1 := fun he => Bool.noConfusion (h.2 he)
      omega
    refine Eq.trans (congrArg x.color (Fin.ext ?_)) (p.right i)
    change l.size - 1 - 1 + i.val + 1 = l.size - 1 + i.val
    omega

lemma src (p : Split x l r) (h : CenteredString.CanPush l) :
    Split (x.src (p.E h)) (l.src h) r :=
  ⟨rfl, p.plain, p.size, p.left, p.right⟩

structure Fits (p : Split x l r) (q : Split y l' r')
    (f : x ⟶ y) (g : l ⟶ l') (h : r ⟶ r') : Prop where
  left (i : l'.Pos) : f.idx (q.fst i) = p.fst (g.idx i)
  right (i : r'.Pos) : f.idx (q.snd i) = p.snd (h.idx i)

lemma Fits.of_vertexString {b b' a₁ a₂ a₁' a₂' : VertexString V}
    {f : VertexString.ActiveMap m b b'} {g : VertexString.ActiveMap false a₁ a₁'}
      {h : VertexString.ActiveMap m a₂ a₂'}
    {p : VertexString.CutAt b a₁ a₂} {q : VertexString.CutAt b' a₁' a₂'}
    (e : p.Fits q f g h) :
    Fits (of_vertexString m false p) (of_vertexString m false q) (Path.plainHom f)
      (Path.plainHom g) (Path.plainHom h) :=
  ⟨fun i => congrArg (fun u => VertexString.Hom.atPos u i) e.left,
    fun i => congrArg (fun u => VertexString.Hom.atPos u i) e.right⟩

lemma fits_c (p : Split x l r) (h : CenteredString.CanPull l) :
    p.Fits (p.tail h) (pullStep (p.C h)) (pullStep h) (𝟙 _) :=
  ⟨fun _ => rfl, fun i => Fin.ext (by
    have := algebra_size_ne_zero (l.tail h)
    change l.size - 1 ≠ 0 at this
    change l.size - 1 - 1 + i.val + 1 = l.size - 1 + i.val
    omega)⟩

lemma fits_e (p : Split x l r) (h : CenteredString.CanPush l) :
    (p.src h).Fits p (pushStep (p.E h)) (pushStep h) (𝟙 _) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

lemma Fits.lead {p : Split x l r} {q : Split y l' r'}
    {f : x ⟶ y} {g : l ⟶ l'} {h : r ⟶ r'}
    (e : p.Fits q f g h) :
    (f.idx (q.fst ⟨0, Nat.pos_of_ne_zero (algebra_size_ne_zero l')⟩)).val =
    (g.idx ⟨0, Nat.pos_of_ne_zero (algebra_size_ne_zero l')⟩).val :=
  congrArg Fin.val (e.left _)

lemma Fits.base {p : Split x l x} {q : Split y l' y}
    {f : x ⟶ y} {g : l ⟶ l'} {h : x ⟶ y}
    (e : p.Fits q f g h) : f = h := by
  have sid {u v} (s : Split (m := m) (V := V) u v u) i : s.snd i = i :=
    Fin.ext (by have := s.size; change v.size - 1 + i.val = i.val; omega)
  exact hom_ext (fun i => by simpa only [sid] using e.right i)

lemma Fits.relabel (j : V → W) {p : Split x l r} {q : Split y l' r'}
    {f : x ⟶ y} {g : l ⟶ l'} {h : r ⟶ r'}
    (e : p.Fits q f g h) :
    (p.relabel j).Fits (q.relabel j) ((CenteredString.relabel m j).map f)
      ((CenteredString.relabel false j).map g) ((CenteredString.relabel m j).map h) :=
        ⟨e.left, e.right⟩

end Split

structure MarkedSplit (m : Bool) (V : Type) where
  x : CenteredString m V
  l : CenteredString false V
  r : CenteredString m V
  p : Split x l r

namespace MarkedSplit

structure Hom (a b : MarkedSplit m V) where
  x : a.x ⟶ b.x
  l : a.l ⟶ b.l
  r : a.r ⟶ b.r
  fits : a.p.Fits b.p x l r

instance : Category (MarkedSplit m V) where
  Hom := MarkedSplit.Hom
  id _ := ⟨𝟙 _, 𝟙 _, 𝟙 _, fun _ => rfl, fun _ => rfl⟩
  comp f g := ⟨f.x ≫ g.x, f.l ≫ g.l, f.r ≫ g.r,
    fun i => (congrArg f.x.idx (g.fits.left i)).trans (f.fits.left _),
    fun i => (congrArg f.x.idx (g.fits.right i)).trans (f.fits.right _)⟩

lemma hom_ext {a b : MarkedSplit m V} {f g : a ⟶ b} (e : f.x = g.x)
    (l : f.l = g.l) (r : f.r = g.r) : f = g := by
  cases f; cases g; cases e; cases l; cases r; rfl

def all : MarkedSplit m V ⥤ CenteredString m V where
  obj := MarkedSplit.x
  map := Hom.x
  map_id _ := rfl
  map_comp _ _ := rfl

variable {a b : MarkedSplit m V}

abbrev tail (h : CanPull a.l) : MarkedSplit m V :=
  ⟨_, _, _, a.p.tail h⟩

abbrev src (h : CanPush a.l) : MarkedSplit m V :=
  ⟨_, _, _, a.p.src h⟩

def recursion (m : Bool) (V : Type) : Recursion (MarkedSplit m V) where
  CanPull a := CanPull a.l
  CanPush a := CanPush a.l
  apart := (CenteredString.recursion false V).apart
  trg := MarkedSplit.tail
  src := MarkedSplit.src
  pullStep {a} h := ⟨_, _, _, a.p.fits_c h⟩
  pushStep {a} h := ⟨_, _, _, a.p.fits_e h⟩
  deg a := (CenteredString.recursion false V).deg a.l
  pull_decreases h := (CenteredString.recursion false V).pull_decreases h
  push_decreases h := (CenteredString.recursion false V).push_decreases h

lemma rules (m : Bool) (V : Type) : (MarkedSplit.recursion m V).HasRules := by
  intro a b f
  obtain ⟨s⟩ := CenteredString.rules false V f.l
  cases s with
  | source h => exact ⟨.source h⟩
  | target h => exact ⟨.target h⟩
  | base hx hy => exact ⟨.base hx hy⟩
  | post h g w =>
    change g ≫ pushStep h = f.l at w
    have cx := a.p.center.trans (g.use rfl)
    have hi : ∀ i : b.x.Pos, i.val = 0 → (f.x.idx i).val = 0 := by
      let j : b.l.Pos := ⟨0, Nat.pos_of_ne_zero (algebra_size_ne_zero b.l)⟩
      intro i hi
      rw [show i = b.p.fst j from Fin.ext hi, f.fits.lead, ← w]
      exact g.first rfl j rfl
    refine ⟨.post h ⟨liftPush (b.p.E h) f.x cx hi, g, f.r, ?_, f.fits.right⟩
        (MarkedSplit.hom_ext rfl w rfl)⟩
    intro i
    have t := f.fits.left i
    rw [← w] at t
    exact t
  | pre h g w =>
    change pullStep h ≫ g = f.l at w
    have cy : b.x.center = true := b.p.center.trans (by
      cases k : b.l.center
      · exact Bool.noConfusion (show true = false from g.use k)
      · rfl)
    have hi : ∀ i, 0 < (f.x.idx i).val := by
      intro i
      let j : b.l.Pos := ⟨0, Nat.pos_of_ne_zero (algebra_size_ne_zero b.l)⟩
      have k : (f.x.idx (b.p.fst j)).val ≤ (f.x.idx i).val :=
        f.x.mono (show (b.p.fst j).val ≤ i.val from Nat.zero_le _)
      refine lt_of_lt_of_le ?_ k
      unfold j
      rw [f.fits.lead, ← w]
      exact Nat.zero_lt_succ _
    let hx := a.p.C h
    let k := liftPull hx f.x cy hi
    have v : pullStep hx ≫ k = f.x := c_lift hx f.x cy hi
    have inj : Function.Injective (pullStep hx).idx :=
      fun _ _ e => Fin.ext (Nat.succ.inj (congrArg Fin.val e))
    refine ⟨.pre h ⟨k, g, f.r, ?_, ?_⟩ (MarkedSplit.hom_ext v w rfl)⟩
    · intro i
      apply inj
      rw [← comp_idx, v, (a.p.fits_c h).left, f.fits.left, ← w]
      rfl
    · intro i
      apply inj
      rw [← comp_idx, v, (a.p.fits_c h).right, f.fits.right]
      rfl

end MarkedSplit
end RepLift.CenteredString

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

namespace RepLift.CenteredString

variable {m : Bool} {V : Type} {x y : CenteredString m V}

namespace Palindrome

/-- Half-width, ignoring center. -/
def gapCount (x : CenteredString m V) : ℕ := x.size - 1

/-- Start of the positive sequence of vertices. -/
def offset (x : CenteredString m V) : ℕ := gapCount x + x.center.toNat

def width (x : CenteredString m V) : ℕ := offset x + gapCount x

theorem gapCount_eq (hx : x.size ≠ 0) : x.size = gapCount x + 1 := by
  unfold gapCount; omega

theorem gapCount_bound (i : x.Pos) : i.val ≤ gapCount x := by
  unfold gapCount; omega

theorem bounds (x : CenteredString m V) :
    gapCount x ≤ offset x ∧ offset x ≤ gapCount x + 1 ∧ width x = offset x + gapCount x := by
  unfold width offset
  cases x.center <;> simp

theorem closed_gap (h : x.center = false) : offset x = gapCount x := by
  rw [offset, h];rfl

def idx (hx : x.size ≠ 0) (k : Fin (width x + 1)) : x.Pos :=
  ⟨(gapCount x - k.val) + (k.val - offset x), by
    have := bounds x; have := gapCount_eq hx; omega⟩

abbrev neg (i : x.Pos) : Fin (width x + 1) :=
  ⟨gapCount x - i.val, by have := bounds x; omega⟩

abbrev pos (i : x.Pos) : Fin (width x + 1) :=
  ⟨offset x + i.val, by have := gapCount_bound i; have := bounds x; omega⟩

theorem neg_idx (hx : x.size ≠ 0) (i) : idx hx (neg i) = i := by
  have := gapCount_bound i; have := bounds x
  exact Fin.ext (by simp only [idx]; omega)

theorem pos_idx (hx : x.size ≠ 0) (i) : idx hx (Palindrome.pos i) = i := by
  have := bounds x
  exact Fin.ext (by simp only [idx]; omega)

theorem negative (hx : x.size ≠ 0) (k : Fin (width x + 1))
    (h : k.val ≤ gapCount x) :
    ∃ i, k = neg (x := x) i := by
  have := gapCount_eq hx
  refine ⟨⟨gapCount x - k.val, by omega⟩, Fin.ext ?_⟩
  change k.val = gapCount x - (gapCount x - k.val)
  omega

theorem positive (hx : x.size ≠ 0) (k : Fin (width x + 1))
    (h : offset x ≤ k.val) :
    ∃ i, k = Palindrome.pos (x := x) i := by
  have := gapCount_eq hx; have := bounds x
  exact ⟨⟨k.val - offset x, by omega⟩, Fin.ext (Nat.add_sub_of_le h).symm⟩

@[elab_as_elim]
theorem halves {motive : Fin (width x + 1) → Prop} (hx : x.size ≠ 0)
    (neg : ∀ i, motive (neg (x := x) i))
    (pos : ∀ i, motive (Palindrome.pos (x := x) i))
    (k : Fin (width x + 1)) :
    motive k := by
  by_cases h : k.val ≤ gapCount x
  · obtain ⟨i, rfl⟩ := negative hx k h; exact neg i
  · obtain ⟨i, rfl⟩ := positive hx k (by have := bounds x; omega); exact pos i

theorem neg_anti : StrictAnti (neg (x := x)) := by
  intro i j h
  have := gapCount_bound j
  change gapCount x - j.val < gapCount x - i.val
  change i.val < j.val at h
  omega

theorem pos_mono : StrictMono (Palindrome.pos (x := x)) :=
  fun _ _ h => Nat.add_lt_add_left h _

theorem neg_le_pos (i j : x.Pos) : neg i ≤ Palindrome.pos j :=
  (Nat.sub_le _ _).trans ((bounds x).1.trans (Nat.le_add_right ..))

/-- Last vertex. -/
abbrev tip (hx : x.size ≠ 0) : x.Pos :=
  ⟨gapCount x, by rw [gapCount_eq hx]; omega⟩

theorem neg_tip (hx : x.size ≠ 0) :
    neg (Palindrome.tip hx) = 0 := Fin.ext (Nat.sub_self _)

end Palindrome

def palindrome (x : CenteredString m V) (hx : x.size ≠ 0) : VertexString V :=
  ⟨Palindrome.width x, x.color ∘ Palindrome.idx hx⟩

namespace Palindrome

variable {hx : x.size ≠ 0} {hy : y.size ≠ 0}

theorem color_neg (hx : x.size ≠ 0) (i) :
    (x.palindrome hx).color (neg i) = x.color i :=
  congrArg x.color (neg_idx hx i)

theorem color_pos (hx : x.size ≠ 0) (i) :
    (x.palindrome hx).color (Palindrome.pos i) = x.color i :=
  congrArg x.color (pos_idx hx i)

private def moves (hy : y.size ≠ 0) (f : x ⟶ y)
    (k : Fin (width y + 1)) : Fin (width x + 1) :=
  if k.val ≤ gapCount y then neg (f.idx (idx hy k))
  else Palindrome.pos (f.idx (idx hy k))

private theorem moves_neg (hy : y.size ≠ 0) (f : x ⟶ y) (i) :
    moves hy f (neg i) = neg (f.idx i) := by
  rw [moves, neg_idx, ite_eq_left (Nat.sub_le ..)]

private theorem moves_pos (hy : y.size ≠ 0) (f : x ⟶ y) (i) :
    moves hy f (Palindrome.pos i) = Palindrome.pos (f.idx i) := by
  rw [moves, pos_idx]
  split
  next h =>
    change offset y + i.val ≤ gapCount y at h
    have hi : i.val = 0 := by have := bounds y; omega
    have cy : y.center = false := by
      cases e : y.center
      · rfl
      · rw [offset, e] at h
        simp at h; omega
    exact Fin.ext (by
      change _ - (f.idx i).val = offset x + (f.idx i).val
      rw [f.first cy i hi,closed_gap (f.use cy)]; rfl)
  rfl

def map (hx : x.size ≠ 0) (hy : y.size ≠ 0) (f : x ⟶ y) :
    x.palindrome hx ⟶ y.palindrome hy where
  atPos := moves hy f
  mono := by
    intro i j
    induction i using halves hy <;> induction j using halves hy <;> intro h
    · rw [moves_neg, moves_neg]
      exact neg_anti.antitone (f.mono (le_of_not_gt (fun hh => (neg_anti hh).not_ge h)))
    · rw [moves_neg, moves_pos]
      exact neg_le_pos ..
    · rw [le_antisymm h (neg_le_pos ..)]
    · rw [moves_pos, moves_pos]
      exact pos_mono.monotone (f.mono (pos_mono.le_iff_le.mp h))
  preservesColor i := by
    induction i using halves hy
    · rw [moves_neg, color_neg, color_neg, f.preservesColor]
    · rw [moves_pos, color_pos, color_pos, f.preservesColor]

theorem map_neg (hx : x.size ≠ 0) (hy : y.size ≠ 0) (f : x ⟶ y) (i) :
    map hx hy f (neg i) = neg (f.idx i) := moves_neg hy f i

theorem map_pos (hx : x.size ≠ 0) (hy : y.size ≠ 0) (f : x ⟶ y) (i) :
    map hx hy f (Palindrome.pos i) = Palindrome.pos (f.idx i) := moves_pos hy f i

theorem map_id (hx : x.size ≠ 0) :
    map hx hx (𝟙 x) = 𝟙 _ := VertexString.hom_ext fun i => by
  induction i using halves hx
  · rw [map_neg]; rfl
  · rw [map_pos]; rfl

theorem map_comp {z : CenteredString m V} (hx : x.size ≠ 0) (hy : y.size ≠ 0) (hz : z.size ≠ 0)
    (f : x ⟶ y) (g : y ⟶ z) :
    map hx hz (f ≫ g) = map hx hy f ≫ map hy hz g := VertexString.hom_ext fun i => by
  induction i using halves hz
  · rw [VertexString.comp_apply, map_neg, map_neg, map_neg]; rfl
  · rw [VertexString.comp_apply, map_pos, map_pos, map_pos]; rfl

theorem map_ends (hx : x.size ≠ 0) (hy : y.size ≠ 0) (f : x ⟶ y) (hm : m = false) :
    map hx hy f 0 = 0 ∧ map hx hy f (y.palindrome hy).top = (x.palindrome hx).top := by
  have e : f.idx (Palindrome.tip hy) = Palindrome.tip hx :=
    Fin.ext (Nat.succ.inj ((f.last hm _ (gapCount_eq hy).symm).trans (gapCount_eq hx)))

  constructor
  · erw [← neg_tip hy, map_neg, e, neg_tip]
  · change map hx hy f (Palindrome.pos (Palindrome.tip hy)) = _
    rw [map_pos, e];rfl

end Palindrome

namespace Split
open Palindrome hiding pos tip

variable {l l' : CenteredString false V} {r r' : CenteredString m V}
  (p : Split x l r)

theorem openSize (p : Split x l r) : x.size ≠ 0 := by
  have := algebra_size_ne_zero l; have := p.size_left; omega

theorem suffixSize (p : Split x l r) : r.size ≠ 0 :=
  (CenteredString.pos p.plain).ne'

include p in
theorem lengths :
    gapCount x = gapCount l + gapCount r ∧
    offset x = offset l + gapCount r ∧
    offset r = gapCount r ∧
    width x = width l + width r ∧
    width r = gapCount r + gapCount r := by
  have h := p.size
  rw [gapCount_eq p.openSize, gapCount_eq (algebra_size_ne_zero l), gapCount_eq p.suffixSize] at h
  unfold width offset
  rw [p.center, p.plain]
  simp only [Bool.toNat_false]
  omega

abbrev innerV (p : Split x l r) (j : Fin (width l + 1)) : Fin (width x + 1) :=
  ⟨j.val + gapCount r, by have := p.lengths; omega⟩

abbrev westV (p : Split x l r) (j : Fin (width r + 1)) : Fin (width x + 1) :=
  ⟨j.val, by have := p.lengths; omega⟩

abbrev eastV (p : Split x l r) (j : Fin (width r + 1)) : Fin (width x + 1) :=
  ⟨j.val + width l, by have := p.lengths; omega⟩

theorem innerV_neg (i : l.Pos) : p.innerV (neg i) = neg (p.fst i) :=
  Fin.ext (by
    change gapCount l - i.val + gapCount r = gapCount x - i.val
    have := gapCount_bound i; have := p.lengths; omega)

theorem innerV_pos (i : l.Pos) : p.innerV (Palindrome.pos i) = Palindrome.pos (p.fst i) :=
  Fin.ext (by
    change offset l + i.val + gapCount r = offset x + i.val
    have := p.lengths; omega)

theorem westV_neg (i : r.Pos) : p.westV (neg i) = neg (p.snd i) :=
  Fin.ext (by
    change gapCount r - i.val = gapCount x - (gapCount l + i.val)
    have := p.lengths; omega)

theorem eastV_pos (i : r.Pos) : p.eastV (Palindrome.pos i) = Palindrome.pos (p.snd i) :=
  Fin.ext (by
    change offset r + i.val + width l = offset x + (gapCount l + i.val)
    have := bounds l; have := p.lengths; omega)

theorem innerV_color (j) :
    (x.palindrome p.openSize).color (p.innerV j) = (l.palindrome (algebra_size_ne_zero l)).color
      j := by
  induction j using halves (algebra_size_ne_zero l)
  · rw [p.innerV_neg, color_neg, color_neg]; exact p.left _
  · rw [p.innerV_pos, color_pos, color_pos]; exact p.left _

theorem westV_color (j : Fin (width r + 1)) (h : j.val ≤ gapCount r) :
    (x.palindrome p.openSize).color (p.westV j) = (r.palindrome p.suffixSize).color j := by
  obtain ⟨i, rfl⟩ := negative p.suffixSize j h
  rw [p.westV_neg, color_neg, color_neg]
  exact p.right _

private theorem positive' (p : Split x l r) (j : Fin (width r + 1)) (h : gapCount r ≤ j.val) :
    ∃ i, j = Palindrome.pos i :=
  positive p.suffixSize j (by rw [closed_gap p.plain]; exact h)

theorem eastV_color (j : Fin (width r + 1)) (h : gapCount r ≤ j.val) :
    (x.palindrome p.openSize).color (p.eastV j) = (r.palindrome p.suffixSize).color j := by
  obtain ⟨i, rfl⟩ := positive' p j h
  rw [p.eastV_pos, color_pos, color_pos]
  exact p.right _

namespace Fits

variable {p} {q : Split y l' r'} {f : x ⟶ y} {g : l ⟶ l'} {h : r ⟶ r'}
    (e : p.Fits q f g h)

include e

theorem innerV (j) :
    map p.openSize q.openSize f (q.innerV j) =
      p.innerV (map (algebra_size_ne_zero l) (algebra_size_ne_zero l') g j) := by
  induction j using halves (algebra_size_ne_zero l')
  · rw [innerV_neg, map_neg, map_neg, e.left, innerV_neg]
  · rw [innerV_pos, map_pos, map_pos, e.left, innerV_pos]

theorem westV (j : Fin (width r' + 1)) (hj : j.val ≤ gapCount r') :
    map p.openSize q.openSize f (q.westV j) =
      p.westV (map p.suffixSize q.suffixSize h j) ∧
    (map p.suffixSize q.suffixSize h j).val ≤ gapCount r := by
  obtain ⟨i, rfl⟩ := negative q.suffixSize j hj
  rw [westV_neg, map_neg, map_neg, e.right, westV_neg]
  exact ⟨rfl, Nat.sub_le ..⟩

theorem eastV (j : Fin (width r' + 1)) (hj : gapCount r' ≤ j.val) :
    map p.openSize q.openSize f (q.eastV j) =
      p.eastV (map p.suffixSize q.suffixSize h j) ∧
    gapCount r ≤ (map p.suffixSize q.suffixSize h j).val := by
  obtain ⟨i, rfl⟩ := positive' q j hj
  rw [eastV_pos, map_pos, map_pos, e.right, eastV_pos]
  exact ⟨rfl, (bounds r).1.trans (Nat.le_add_right ..)⟩

end Fits
end Split
end RepLift.CenteredString

end

end OAI.CategoryTheory.DG
