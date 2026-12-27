module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Palette
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Axis


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Graph

open P2 Real

open Set

abbrev size (q : Nat.Primes) : ℝ := q.1

def weight (q : Nat.Primes) := log (size q) / size q

lemma one_lt_size (q) : 1 < size q := by unfold size; exact_mod_cast q.2.one_lt

lemma size_pos (q) : 0 < size q := zero_lt_one.trans (one_lt_size q)

lemma weight_pos (q) : 0 < weight q := div_pos (log_pos (one_lt_size q)) (size_pos q)

/-- Prime cutoff. -/
def primes (x : ℝ) : Finset Nat.Primes :=
  (Finset.Ioc 0 ⌊x⌋₊).preimage Subtype.val Subtype.val_injective.injOn

lemma mem_primes {q : Nat.Primes} {x : ℝ} : q ∈ primes x ↔ size q ≤ x := by
  rw [primes, Finset.mem_preimage, Finset.mem_Ioc, and_iff_right q.2.pos]
  exact Nat.le_floor_iff' q.2.pos.ne'

lemma card_primes {x : ℝ} (hx : 0 ≤ x) : ((primes x).card:ℝ) ≤ x := by
  rw [← Nat.le_floor_iff hx]
  have : (primes x).card ≤ (Finset.Ioc 0 ⌊x⌋₊).card :=
    Finset.card_le_card_of_injOn Subtype.val (fun _ h => Finset.mem_preimage.mp h)
      Subtype.val_injective.injOn
  simpa using this

/-- Time interval. -/
structure Slot where
  a : ℝ
  b : ℝ
  lt : a < b

namespace Slot

variable (y z : Slot)

def dur : ℝ := y.b - y.a
def mid : ℝ := (y.a + y.b)/2
def core : Set ℝ := Ioo y.a y.b
def box : Set ℝ := Icc y.a y.b

lemma dur_eq : y.dur = y.b - y.a := rfl

lemma mid_mem : y.mid ∈ y.core := by
  change (y.a + y.b)/2 ∈ Ioo y.a y.b
  constructor <;> linarith only [y.lt]

lemma sub : y.core ⊆ y.box := Ioo_subset_Icc_self
lemma mid_box : y.mid ∈ y.box := y.sub y.mid_mem

lemma abs_sub_le {s t} (hs : s ∈ y.box) (ht : t ∈ y.box) : |s-t| ≤ y.dur := by
  rw [abs_le, y.dur_eq]
  exact ⟨by linarith only [hs.1,ht.2], sub_le_sub hs.2 ht.1⟩

/-- Time displacement hits the whole source cell. -/
def Hit (d : ℝ) : Prop := ∀ t ∈ y.box, t+d ∈ z.core

/-- Time displacement possible for closed cells. -/
def Touch (d : ℝ) : Prop := ∃ t ∈ y.box, t+d ∈ z.box

lemma Hit.touch {y z : Slot} {d} (h : y.Hit z d) : y.Touch z d :=
  ⟨_, y.mid_box, z.sub (h _ y.mid_box)⟩

lemma touch_diff {d d'} (h : y.Touch z d) (h' : y.Touch z d') :
    |d-d'| ≤ y.dur + z.dur := by
  obtain ⟨t,ht,hz⟩ := h
  obtain ⟨t',ht',hz'⟩ := h'
  rw [show d-d' = (t'-t) + ((t+d) - (t'+d')) by ring]
  exact (abs_add_le ..).trans (add_le_add (y.abs_sub_le ht' ht) (z.abs_sub_le hz hz'))

end Slot

/-- Time interval with color. -/
structure Cell (F : Level) extends Slot where
  g : F.G

variable {F : Level}

instance : CoeOut (Cell F) Slot := ⟨Cell.toSlot⟩

namespace Cell
variable (y z : Cell F)

/-- For use with P2 profiles. -/
def tc : TimeCell := ⟨F, y.g, y.a, y.b, y.lt⟩
def vol : ℝ := y.tc.mass

lemma vol_eq : y.vol = y.dur / F.degree := rfl
lemma vol_pos : 0 < y.vol := y.tc.mass_pos

lemma vol_le : y.vol ≤ y.dur :=
  div_le_self y.tc.dur_pos.le (by exact_mod_cast F.degree_pos)

/-- Disjoint interiors as colored cells. -/
def Apart : Prop := y.g = z.g → Disjoint y.core z.core

end Cell

/-- A family of sides, each with positive densities integrating to one. -/
structure Sides (F : Level) (I Y : Type) [Fintype Y] where
  cell : I × Y → Cell F
  apart : ∀ i y y', y ≠ y' → (cell (i,y)).Apart (cell (i,y'))
  ρ : I × Y → ℝ
  pos : ∀ y, 0 < ρ y
  total : ∀ i, ∑ y, ρ (i,y) * (cell (i,y)).vol = 1

variable {I J Y Z : Type} [Fintype Y] [Fintype Z]

namespace Sides
variable (S : Sides F I Y)

def mass (y : I × Y) := S.ρ y * (S.cell y).vol

lemma mass_pos (y) : 0 < S.mass y :=
  mul_pos (S.pos _) (S.cell y).vol_pos

lemma mass_sum (i) : ∑ y, S.mass (i,y) = 1 := S.total i

def Fine (X C : ℝ) : Prop :=
  ∀ y, (S.cell y).dur ∈ Icc (1/X^C) (1/X^6)

/-- Distinct time intervals with disjoint interiors. -/
def Tiled (i : I) : Prop :=
  ∀ y y', (S.cell (i,y) : Slot) = (S.cell (i,y') : Slot) ∨
    Disjoint (S.cell (i,y)).core (S.cell (i,y')).core

def Separate : Prop := ∀ y y', y ≠ y' → (S.cell y).Apart (S.cell y')

def Colored {C} (col : Colors F I C) : Prop :=
  ∀ y, ∃ a, col.color y.1 a = (S.cell y).g

/-- Coverage to test all primes on one far sink side. -/
def Covers (i : I) (X T : ℝ) : Prop :=
  ∀ g : F.G, ∀ t, |t - log X| ≤ T →
    ∃ y : Y, (S.cell (i,y)).g = g ∧ t ∈ (S.cell (i,y)).box

end Sides

/-- Basic scalar hypotheses for one graph. -/
structure Band (R L X C : ℝ) : Prop where
  cr : 8 ≤ C
  rr : 4 ≤ R
  lower : C^3 < L
  upper : L ≤ X

variable {S : Sides F I Y} {T : Sides F J Z} {R L X C : ℝ}

namespace Band

variable (h : Band R L X C)
include h

lemma c1 : 1 ≤ C := (by norm_num : (1:ℝ) ≤ 8).trans h.cr
lemma r1 : 1 ≤ R := (by norm_num : (1:ℝ) ≤ 4).trans h.rr
lemma c0 : 0 < C := zero_lt_one.trans_le h.c1
lemma r0 : 0 < R := zero_lt_one.trans_le h.r1

lemma below : 2*C < L := by
  refine lt_of_le_of_lt ?_ h.lower
  rw [pow_succ]
  have : C ≤ C^2 := le_self_pow₀ h.c1 (by decide)
  exact mul_le_mul_of_nonneg_right (by linarith only [this,h.cr]) h.c0.le

lemma l1 : 1 ≤ L := by linarith only [h.cr,h.below]
lemma l0 : 0 < L := zero_lt_one.trans_le h.l1
lemma x0 : 0 < X := h.l0.trans_le h.upper
lemma x1 : 1 ≤ X := h.l1.trans h.upper
lemma lower_div : 2 < L/C := (lt_div_iff₀ h.c0).mpr h.below

lemma sqrt_lt : √(C*L) < L/C := by
  rw [sqrt_lt' (div_pos h.l0 h.c0), div_pow, lt_div_iff₀ (pow_pos h.c0 _),
    show C*L*C^2 = C^3*L by ring, sq]
  exact mul_lt_mul_of_pos_right h.lower h.l0

lemma fine_small : C*L * (1/X^6 + 1/X^6) < 1 := by
  rw [← add_div, ← mul_div_assoc, div_lt_one (pow_pos h.x0 _)]
  calc
    _ = 2*C*L := by ring
    _ < X * X := mul_lt_mul (h.below.trans_le h.upper) h.upper h.l0 h.x0.le
    _ ≤ X^6 := by rw [← sq]; exact pow_le_pow_right₀ h.x1 (by decide)

end Band

/-- Geometry for a graph at scale L (either near or far).
R is reciprocal translation scale, C a fixed constant for all bounds. -/
structure Geom (S : Sides F I Y) (T : Sides F J Z) (R L X C : ℝ) : Prop where
  band : Band R L X C
  src : ∀ y, ∀ t ∈ (S.cell y).box, exp (-t) ∈ Icc (1-1/R) (1+1/R)
  snk : ∀ z, ∀ t ∈ (T.cell z).box, exp t ∈ Icc (2*(L/C)) (C*L/2)
  fine_src : S.Fine X C
  fine_snk : T.Fine X C
  sep : T.Separate
  rho_src : ∀ y, S.ρ y ≤ C*R
  rho_snk : ∀ z, T.ρ z ≤ C*√R
  rho_sq : ∀ j, ∑ z, T.ρ (j,z)^2 * (T.cell (j,z)).vol ≤ C
  vol : ∀ j, ∑ z, (T.cell (j,z)).vol ≤ C
  align : ∀ y z (q : Nat.Primes),
    (S.cell y).Touch (T.cell z) (log (size q)) →
      (S.cell y).Hit (T.cell z) (log (size q))

lemma exp_gap {x y B d : ℝ} (hx : exp x ≤ B) (hy : exp y ≤ B) (h : |x-y| ≤ d) :
    |exp x - exp y| ≤ B*d := by
  have hd := (abs_nonneg _).trans h
  have aux (u v : ℝ) (hu : exp u ≤ B) (hv : u-v ≤ d) : exp u - exp v ≤ B*d := by
    have h := add_one_le_exp (v-u)
    rw [exp_sub, le_div_iff₀ (exp_pos _)] at h
    calc
      _ ≤ exp u*(u-v) := by linarith only [h]
      _ ≤ exp u*d := mul_le_mul_of_nonneg_left hv (exp_pos _).le
      _ ≤ B*d := mul_le_mul_of_nonneg_right hu hd
  rw [abs_le] at h ⊢
  exact ⟨by linarith only [aux y x hy (by linarith only [h.1])], aux x y hx h.2⟩

namespace Band
variable (h : Band R L X C) {t : ℝ}
include h

lemma src_simple (ht : exp (-t) ∈ Icc (1-1/R) (1+1/R)) :
    1/2 ≤ exp (-t) ∧ exp (-t) ≤ 2 ∧ exp t ≤ 2 ∧ |t| ≤ 1/2 := by
  have : 1/R ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) h.rr
  have hl : 3/4 ≤ exp (-t) := by linarith only [ht.1,this]
  have hu : exp t ≤ 4/3 := by
    rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos _)] at hl
    linarith only [hl]
  rw [abs_le]
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    linarith only [hl, hu, ht.2, this, add_one_le_exp t, add_one_le_exp (-t)]

lemma radius {d} (ht : exp (-t) ∈ Icc (1-1/R) (1+1/R))
    (hd : exp (t+d) ∈ Icc (2*(L/C)) (C*L/2)) :
    exp d ∈ Icc (L/C) (C*L) := by
  obtain ⟨hl,hu,_⟩ := h.src_simple ht
  rw [show d = -t+(t+d) by ring, exp_add]
  constructor
  · calc
      _ = 1/2 * (2*(L/C)) := by ring
      _ ≤ _ := mul_le_mul hl hd.1 (mul_nonneg (by norm_num) (div_pos h.l0 h.c0).le) (exp_pos _).le
  · exact (mul_le_mul hu hd.2 (exp_pos _).le (by norm_num)).trans (by apply le_of_eq; ring)

end Band

namespace Geom
variable (g : Geom S T R L X C)
include g

lemma src_exp {y t} (ht : t ∈ (S.cell y).box) : exp t ≤ 2 :=
  (g.band.src_simple (g.src y t ht)).2.2.1

lemma src_small {y t} (ht : t ∈ (S.cell y).box) : |t| ≤ 1/2 :=
  (g.band.src_simple (g.src y t ht)).2.2.2

lemma snk_exp {z t} (ht : t ∈ (T.cell z).box) : exp (-t) ≤ C/L := by
  rw [exp_neg, ← inv_div]
  exact inv_anti₀ (div_pos g.band.l0 g.band.c0)
    (by linarith only [g.band.lower_div,(g.snk z t ht).1])

lemma lt (y z) : (S.cell y).b < (T.cell z).a := by
  rw [← exp_lt_exp]
  exact (g.src_exp (right_mem_Icc.mpr (S.cell y).lt.le)).trans_lt
    (lt_of_lt_of_le (by linarith only [g.band.lower_div])
      (g.snk z _ (left_mem_Icc.mpr (T.cell z).lt.le)).1)

lemma touch_bounds {y z d} (hd : (S.cell y).Touch (T.cell z) d) :
    exp d ∈ Icc (L/C) (C*L) := by
  obtain ⟨_,ht,hd⟩ := hd
  exact g.band.radius (g.src y _ ht) (g.snk z _ hd)

lemma touch_close {y z d d'}
    (hd : (S.cell y).Touch (T.cell z) d)
    (hd' : (S.cell y).Touch (T.cell z) d') :
    |exp d - exp d'| ≤ C*L*(1/X^6 + 1/X^6) :=
  exp_gap (g.touch_bounds hd).2 (g.touch_bounds hd').2
    (((S.cell y).touch_diff _ hd hd').trans
      (add_le_add (g.fine_src y).2 (g.fine_snk z).2))

lemma touch_unique {y z d d'} {n m : ℕ}
    (hd : (S.cell y).Touch (T.cell z) d)
    (hd' : (S.cell y).Touch (T.cell z) d')
    (hn : exp d = n) (hm : exp d' = m) :
    n = m := by
  have hc := (g.touch_close hd hd').trans_lt g.band.fine_small
  rw [hn,hm,abs_lt] at hc
  have : -1 < (n:ℤ)-m ∧ (n:ℤ)-m < 1 := by exact_mod_cast hc
  omega

lemma hit_bounds {y z q} (hd : (S.cell y).Hit (T.cell z) (log (size q))) :
    size q ∈ Icc (L/C) (C*L) := by
  simpa only [exp_log (size_pos q)] using g.touch_bounds hd.touch

lemma hit_unique {y z q q'}
    (hq : (S.cell y).Hit (T.cell z) (log (size q)))
    (hq' : (S.cell y).Hit (T.cell z) (log (size q'))) :
    q = q' :=
  Subtype.ext (g.touch_unique hq.touch hq'.touch
    (exp_log (size_pos q)) (exp_log (size_pos q')))

lemma hit_shear {y z q} (hq : (S.cell y).Hit (T.cell z) (log (size q))) :
    |exp (T.cell z).mid * exp (-(S.cell y).mid) - size q| ≤
      C*L*(1/X^6 + 1/X^6) := by
  let d := (T.cell z).mid - (S.cell y).mid
  have : (S.cell y).Touch (T.cell z) d :=
    ⟨_, (S.cell y).mid_box, by simpa [d] using (T.cell z).mid_box⟩
  simpa only [d, sub_eq_add_neg, exp_add, exp_log (size_pos q)] using
    g.touch_close this hq.touch

lemma hit_single {y z z' d}
    (hd : (S.cell y).Hit (T.cell z) d)
    (hd' : (S.cell y).Hit (T.cell z') d)
    (he : (T.cell z).g = (T.cell z').g) : z = z' := by
  by_contra hn
  exact Set.disjoint_left.mp (g.sep z z' hn he)
    (hd _ (S.cell y).mid_box) (hd' _ (S.cell y).mid_box)

end Geom

def nearL (p : Plan) (n : ℕ) := p.R n * p.B n ^ 10

variable {p : Plan} {n : ℕ} {c : ℝ}

lemma chi_eq (pal : Palette p n c) {q} (hq : q ∉ pal.bad) {g}
    (he : IsConj (pal.F.res (ratPlace q).arithFrob) g) :
    (pal.chi g : p.W (p.M n)) = q.val := by
  obtain ⟨h,rfl⟩ := isConj_iff.mp he
  rw [map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul]
  exact pal.cyclo q hq

/-- A pair of graph geometries. Coverage of primes is not required. -/
structure Layout (pal : Palette p n c) (C : ℝ) where
  Y : Type
  Zn : Type
  Zf : Type
  [fy : Fintype Y]
  [fn' : Fintype Zn]
  [ff : Fintype Zf]
  s : Sides pal.F (Fin p.N) Y
  nside : Sides pal.F (Fin p.r) Zn
  fside : Sides pal.F (Fin 2) Zf
  gn : Geom s nside (p.R n) (nearL p n) (p.X n) C
  gf : Geom s fside (p.R n) (p.X n) (p.X n) C
  src : s.Colored pal.src
  snk : nside.Colored pal.snk
  tiled : fside.Tiled 0

attribute [instance] Layout.fy Layout.fn' Layout.ff

variable {pal : Palette p n c} (P : Layout pal C)

def Layout.coord (y : Fin p.N × P.Y) := (exp (-(P.s.cell y).mid) - 1) * p.R n

lemma Layout.coord_le (y) : |P.coord y| ≤ 1 := by
  obtain ⟨hl,hr⟩ := P.gn.src y _ (P.s.cell y).mid_box
  rw [coord, abs_mul, abs_of_pos (p.R_pos n), ← le_div_iff₀ (p.R_pos n), abs_le]
  constructor <;> linarith only [hl,hr]

lemma Layout.coord_eq (y) : 1 + P.coord y / p.R n = exp (-(P.s.cell y).mid) := by
  rw [coord, mul_div_cancel_right₀ _ (p.R_pos n).ne', add_sub_cancel]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Graph
