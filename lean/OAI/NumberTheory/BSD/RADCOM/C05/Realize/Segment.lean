module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Realize

open Sheet OAI.NumberTheory.HeckeWeil.AR Arr

/-- A segment on one object. -/
@[ext] structure Seg (C : Sheet) where
  lo : C.Cut
  hi : C.Cut

namespace Seg

variable {C : Sheet} {p q r s : Seg C} {a b f g : C.Arr} {x y : C.Cut}

structure On (p : Seg C) (X : C.Ob) : Prop where
  le : p.lo ≤ p.hi
  high : p.hi ≤ X.full

structure Map (p : Seg C) (f : C.Arr) (q : Seg C) : Prop where
  src : p.On f.src
  tgt : q.On f.tgt
  low : f.map p.lo ≤ q.lo
  high : f.map p.hi ≤ q.hi

/-- Surjectivity condition. -/
def Onto (p : Seg C) (f : C.Arr) (q : Seg C) : Prop :=
  q.hi ≤ f.map p.hi ⊔ q.lo

def ker (p : Seg C) (f : C.Arr) (q : Seg C) : C.Cut :=
  p.hi ⊓ f.comap q.lo

/-- A map from segment-arrow `p → q` to segment-arrow `r → s`. -/
structure Square (p : Seg C) (a : C.Arr) (q : Seg C)
    (r : Seg C) (b : C.Arr) (s : Seg C) (f g : C.Arr) : Prop where
  a_map : p.Map a q
  b_map : r.Map b s
  f_map : p.Map f r
  g_map : q.Map g s
  comm : g ⊚ a = b ⊚ f

variable [C.Length]

/-- Width (length). -/
def w (p : Seg C) : ℝ := len p.hi - len p.lo

/-- H: kernel length. -/
def h (p : Seg C) (a : C.Arr) (q : Seg C) : ℝ :=
  len (p.ker a q) - len p.lo

/-- C: cokernel length. -/
def c (p : Seg C) (a : C.Arr) (q : Seg C) : ℝ :=
  len q.hi - len (a.map p.hi ⊔ q.lo)

/-- Initial segment up to x. -/
def upto (p : Seg C) (x : C.Cut) : Seg C := ⟨p.lo,x⟩

/-- Defect of attainment with competitor at x,y. -/
def miss (p : Seg C) (a : C.Arr) (q : Seg C) (x y : C.Cut) : ℝ :=
  p.h a q - ((p.upto x).w - (q.upto y).w)

namespace Map
variable (m : p.Map a q)
include m

omit [C.Length] in
lemma lo_le : p.lo ≤ p.ker a q := le_inf m.src.le
  ((map_le_iff_le_comap (m.src.le.trans m.src.high)).mp m.low)

lemma h_nonneg : 0 ≤ p.h a q := sub_nonneg.mpr (len_mono m.lo_le)

lemma c_nonneg : 0 ≤ p.c a q :=
  sub_nonneg.mpr (len_mono (sup_le m.high m.tgt.le))

lemma c_zero (e : p.Onto a q) : p.c a q = 0 := le_antisymm
  (sub_nonpos.mpr (len_mono e)) m.c_nonneg

lemma euler : p.h a q = p.w - q.w + p.c a q := by
  have k := a.gap_map m.src.high q.lo
  rw [gap_eq_sup, gap_eq] at k
  unfold h ker c w
  linarith

lemma rank (hx : x ≤ p.hi) :
    (p.upto x).w =
      gap (a.map x) q.lo + (p.upto (x ⊓ p.ker a q)).w := by
  unfold ker
  rw [← inf_assoc, inf_eq_left.mpr hx, a.gap_map (hx.trans m.src.high), gap_eq]
  dsimp [w, upto]
  ring

/-- Key principle: Euler of any initial subsegment is bounded by H. -/
lemma nonneg (hx : x ≤ p.hi) (hy : q.lo ≤ y) (e : a.map x ≤ y) :
    0 ≤ p.miss a q x y := by
  rw [miss, m.rank hx]
  have hle := gap_mono_left e q.lo
  rw [gap_of_ge hy] at hle
  dsimp [h, w, upto]
  linarith only [hle, len_mono (inf_le_right (a := x) (b := p.ker a q))]

lemma pre_lower (hy : y ≤ q.hi) :
    p.h a q + (q.upto y).w - p.c a q ≤ (p.upto (p.hi ⊓ a.comap y)).w := by
  have g := gap_mono_left m.high y
  rw [a.gap_map m.src.high, gap_of_ge hy, gap_eq] at g
  rw [m.euler]
  dsimp [w, upto]
  linarith only [g]

lemma le (hx : x ≤ p.hi) (hy : q.lo ≤ y) (e : a.map x ≤ y) :
    (p.upto x).w ≤ p.h a q + (q.upto y).w :=
  sub_le_iff_le_add.mp (sub_nonneg.mp (m.nonneg hx hy e))

lemma pre_upper (hy : q.lo ≤ y) :
    (p.upto (p.hi ⊓ a.comap y)).w ≤ p.h a q + (q.upto y).w :=
  m.le inf_le_left hy <|
    (map_le_iff_le_comap (inf_le_left.trans m.src.high)).mpr inf_le_right

end Map

lemma miss_eq (m : p.Map a q) :
    p.miss a q x y = p.c a q + (len p.hi - len x) - (len q.hi - len y) := by
  rw [miss, m.euler]
  dsimp [w, upto]
  ring

omit [C.Length] in
lemma map_ker : a.map (p.ker a q) ≤ q.lo :=
  (map_le_iff_le_comap (inf_le_right.trans (a.comap_le_full _))).mpr inf_le_right

namespace Square
variable (sq : Square p a q r b s f g)
include sq

omit [C.Length] in
lemma swap : Square p f r q g s a b :=
  ⟨sq.f_map,sq.g_map,sq.a_map,sq.b_map,sq.comm.symm⟩

omit [C.Length] in
lemma across : f.map (p.ker a q) ≤ r.ker b s := by
  have le := (f.map_mono (show p.ker a q ≤ p.hi from inf_le_left)).trans sq.f_map.high
  refine le_inf le ((map_le_iff_le_comap (le.trans sq.b_map.src.high)).mp ?_)
  rw [← b.map_comp, ← sq.comm, g.map_comp]
  exact (g.map_mono map_ker).trans sq.g_map.low

omit [C.Length] in
lemma ker_map : (p.upto (p.ker f r)).Map a (q.upto (q.ker g s)) :=
  ⟨⟨sq.f_map.lo_le, inf_le_left.trans sq.a_map.src.high⟩,
    ⟨sq.g_map.lo_le, inf_le_left.trans sq.a_map.tgt.high⟩, sq.a_map.low, sq.swap.across⟩

lemma h_le : p.h a q ≤ p.h f r + r.h b s :=
  sq.f_map.le (x := p.ker a q) inf_le_left sq.b_map.lo_le sq.across

lemma c_le : r.c b s ≤ p.c a q + q.c g s := by
  let I := a.map p.hi ⊔ q.lo
  let J := b.map r.hi ⊔ s.lo
  have le : g.map I ≤ J := by
    dsimp [I]
    rw [g.map_sup, ← g.map_comp, sq.comm, b.map_comp]
    exact sup_le_sup (b.map_mono sq.f_map.high) sq.g_map.low
  have w := sq.g_map.le (x := I) (sup_le sq.a_map.high sq.a_map.tgt.le)
    (show s.lo ≤ J from le_sup_right) le
  rw [sq.g_map.euler] at w
  dsimp [Seg.w, upto, c, I, J] at w
  unfold c
  linarith only [w]

/-- Pull attainment backwards at cost of cokernel on first slot,
kernel on second slot. -/
lemma pull (hx : x ≤ r.hi) (hy : s.lo ≤ y) :
    p.miss a q (p.hi ⊓ f.comap x) (q.hi ⊓ g.comap y) ≤
      r.miss b s x y + p.c f r + q.h g s := by
  unfold miss
  linarith only [sq.f_map.pre_lower hx, sq.g_map.pre_upper hy, sq.h_le]

lemma h_diff :
    r.h b s - p.h a q ≤ p.c f r - (p.h f r - q.h g s) := by
  rw [sq.f_map.euler, sq.g_map.euler, sq.a_map.euler, sq.b_map.euler]
  linarith only [sq.c_le]

/-- Push attainment forwards at cost of cokernel on first slot and
vertical H¹ on the horizontal kernel. -/
lemma push (hx : x ≤ p.hi) (hy : y ≤ q.hi) (low : q.lo ≤ y) (e : a.map x ≤ y) :
    r.miss b s (f.map x ⊔ r.lo) (g.map y ⊔ s.lo) ≤
      p.miss a q x y + p.c f r + (p.upto (p.ker f r)).c a (q.upto (q.ker g s)) := by
  have z := sq.ker_map.nonneg (x := x ⊓ p.ker f r) (y := y ⊓ q.ker g s)
    inf_le_right (le_inf low sq.g_map.lo_le)
    (le_inf ((a.map_mono inf_le_left).trans e) ((a.map_mono inf_le_right).trans sq.swap.across))
  rw [miss, sq.ker_map.euler] at z
  have t := sq.h_diff
  unfold miss
  rw [sq.f_map.rank hx, sq.g_map.rank hy, gap_eq_sup, gap_eq_sup]
  dsimp [w, upto, h] at *
  linarith only [t,z]

end Square
end Seg
end OAI.NumberTheory.BSD.RADCOM.C05.Realize
