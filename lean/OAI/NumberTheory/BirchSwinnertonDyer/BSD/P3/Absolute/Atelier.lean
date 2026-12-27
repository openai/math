module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Geometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Mobile.Wallpaper
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Node
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Sections


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set CategoryTheory Limits

namespace BSD.P3.Absolute

open P2 SharedCat Stars Raw Mobile Phase
open scoped Classical

universe v u
variable {p : Nat.Primes} {W V : Coloring} {J : Finset ℝ} {s t : Faces J}
variable {a b : ℝ → Tile p W} {i j : ℝ}

def prong (s : Faces J) := s.property.2.choose
lemma prong_mem (s : Faces J) : prong s ∈ s.val := s.property.2.choose_spec

def Outer (s : Faces J) (i : ℝ) : Prop := i ∈ s.val ∧ i ≠ prong s

/-- Sector tuple. -/
def Tag (p : Nat.Primes) (W : Coloring) (s : Faces J) := s.val → Slice p W

instance : Finite (Tag p W s) := inferInstanceAs (Finite (_ → _))

def tag (s : Faces J) (a : ℝ → Tile p W) : Tag p W s := fun i => (a i).slice

namespace Tag

def label (α : Tag p W s) (i : ℝ) : Slice p W :=
  if hi : i ∈ s.val then α ⟨i,hi⟩ else default

lemma label_eq (α : Tag p W s) (hi : i ∈ s.val) : α.label i = α ⟨i,hi⟩ :=
  _root_.dite_eq_left hi

lemma ext {α β : Tag p W s} (h : ∀ i ∈ s.val, α.label i = β.label i) : α = β := by
  funext i
  simpa [label_eq _ i.2] using h i i.2

/-- Sector of the given tuple. -/
def Covers (α : Tag p W s) (a : ℝ → Tile p W) : Prop :=
  ∀ i ∈ s.val, α.label i = (a i).slice

lemma covers (s : Faces J) (a : ℝ → Tile p W) : (tag s a).Covers a :=
  fun _ hi => label_eq _ hi

abbrev loc (α : Tag p W s) (i) := (α.label i).tile

end Tag

structure Atelier (J : Finset ℝ) (p : Nat.Primes) where
  n : Node
  live : Set ℝ
  alive : (J : Set ℝ) ⊆ live
  stage : Stage (n.base live) (period p) (n.Ok live)
  seam : Subtype (n.Ok live) → ℝ → Seam
  ok (A i) : EdgeOK (seam A i)
  val (A i z) : seam A i z = A.val.wind i z.g z.t

abbrev form (s : Faces J) (w : ℝ → G → Window) : Spokes := ⟨s.val,prong s,prong_mem s,w⟩

namespace Atelier
variable (U : Atelier J p)

abbrev Wheel := Subtype (U.n.Ok U.live)

abbrev Allows (W : Coloring) := U.n.Hue W.paint

lemma alive_on (s : Faces J) : (s.val : Set ℝ) ⊆ U.live :=
  fun _ h => U.alive (s.property.1 h)

/-- Star with fixed face and root. -/
structure Key (s : Faces J) where
  wind : ℝ → G → Window
  ok : U.n.Ok U.live (form s wind)

namespace Key
variable {U} (A : U.Key s)

abbrev star := form s A.wind
abbrev wheel : U.Wheel := ⟨A.star,A.ok⟩
abbrev edge (i) := U.seam A.wheel i

lemma edge_ok (i) : EdgeOK (A.edge i) := U.ok ..
lemma edge_val (i z) : A.edge i z = A.wind i z.g z.t := U.val ..
lemma hue (i) : U.n.Hue (A.wind i) := A.ok.hue i

/-- All labels in a window are aimed at direct incidence, within
the given radius, using the given lift of tiles. -/
def Aim (r : ℝ) (a : ℝ → Tile p W) : Prop :=
  ∀ i, Outer s i → Function.support (A.edge i) ⊆ (a i).window (a (prong s)) r

abbrev Fit (a : ℝ → Tile p W) := A.Aim (64 * Tile.span p) a
abbrev Near (a : ℝ → Tile p W) := A.Aim (17 * Tile.span p) a
abbrev Center (a : ℝ → Tile p W) := A.Aim (2 * Tile.span p) a

structure Tiny (W : Coloring) : Prop where
  short (i : ℝ) : Outer s i → ShortWind (16 * Tile.span p) (A.wind i)
  hue {i : ℝ} (hi : Outer s i) {g g'} :
    A.wind i g ≠ 0 → A.wind i g' ≠ 0 → W.paint g = W.paint g'

variable {A} {g : G} {x : Box ℝ G} {z : TimeAxis} {r r' : ℝ}

lemma mem_of (h : 0 < A.wind i z.g z.t) :
    z ∈ Function.support (A.edge i) :=
  (A.edge_val i z).trans_ne h.ne'

lemma pos_of (h : z ∈ Function.support (A.edge i)) :
    0 < A.wind i z.g z.t :=
  ((A.wind i z.g).nonneg _).lt_of_ne' ((A.edge_val i z).symm.trans_ne h)

lemma ne_of (h : z ∈ Function.support (A.edge i)) :
    A.wind i z.g ≠ 0 := by
  intro e
  simpa [e] using pos_of h

def rel (x : Box ℝ G) (i j : ℝ) : TimeAxis :=
  ⟨x.t i - x.t j,x.g i * (x.g j)⁻¹⟩

lemma mask_mem (h : x ∈ A.star.mask) (hi : Outer s i) :
    rel x i (prong s) ∈ Function.support (A.edge i) :=
  mem_of <| (add_pos (h.1 i hi.1)
    (mul_pos (Real.exp_pos _) (h.1 _ (prong_mem s)))).trans (h.2 i hi)

lemma Aim.mono (h : A.Aim r a) (e : r ≤ r') : A.Aim r' a :=
  fun i hi => (h i hi).trans (Tile.window_mono e)

lemma Near.fit (h : A.Near a) : A.Fit a :=
  h.mono (by linarith [Tile.span_pos p])

lemma Center.fit (h : A.Center a) : A.Fit a :=
  h.mono (by linarith [Tile.span_pos p])

lemma Fit.thin (h : A.Fit a) (hi : Outer s i) :
    ∃ r, Thin (a i) (a (prong s)) univ r (A.edge i) :=
  thin_of_window (by rw [Tile.period_eq]; linarith [Tile.span_pos p]) (h i hi)

lemma Aim.wind (h : A.Aim r a) (hi : Outer s i)
    {u : ℝ} (hw : 0 < A.wind i g u) :
    (⟨u,g⟩ : TimeAxis) ∈ (a i).window (a (prong s)) r :=
  h i hi (mem_of hw)

lemma Aim.color (h : A.Aim r a) (hi : Outer s i) (hw : A.wind i g ≠ 0) :
    W.paint g = (a i).color / (a (prong s)).color := by
  have : ∃ u, 0 < A.wind i g u := by
    by_contra! hn
    exact hw (le_antisymm hn (Window.zero_le _))
  obtain ⟨u,hu⟩ := this
  exact (h.wind hi hu).2

lemma Aim.good (h : A.Aim r a) {x : Paint} (hx : Good A.star x)
    {c} (e : W.paint (x (prong s)) = (a (prong s)).color * c)
    (hi : i ∈ s.val) :
    W.paint (x i) = (a i).color * c := by
  obtain rfl|n := eq_or_ne i (prong s)
  · exact e
  have k : W.paint (x i * (x (prong s))⁻¹) = _ :=
    h.color ⟨hi,n⟩ (hx i ⟨hi,n⟩)
  rwa [map_mul,map_inv,e,mul_inv_eq_iff_eq_mul, ← mul_assoc,div_mul_cancel] at k

lemma wind_short {c l : ℝ} {w : G → Window} (hr : 2*r < l)
    (h : ∀ g u, 0 < w g u → |u - c| ≤ r) :
    ShortWind l w :=
  ⟨c-r,c+r,by linarith,fun g u k =>
    let ⟨l,u⟩ := abs_le.mp (h g u k)
    ⟨by linarith,by linarith⟩⟩

lemma Aim.tiny (h : A.Aim r a) (hr : 2*r < 16 * Tile.span p) : A.Tiny W where
  short _ hi := wind_short hr fun _ _ k => (h.wind hi k).1
  hue hi _ _ k k' := (h.color hi k).trans (h.color hi k').symm

lemma Center.tiny (h : A.Center a) : A.Tiny W :=
  Aim.tiny h (by linarith [Tile.span_pos p])

lemma Tiny.aim (h : A.Tiny W) (hi : Outer s i)
    (hz : z ∈ tsupport (A.edge i))
    {X Y : Tile p W} (hw : z ∈ X.window Y r)
    (hr : r + 16 * Tile.span p ≤ r') :
    Function.support (A.edge i) ⊆ X.window Y r' := by
  intro y hy
  obtain ⟨l,u,k,f⟩ := h.short i hi
  have g : Function.support (A.edge i) ⊆ {z | z.t ∈ Icc l u} :=
    fun _ hx => f _ _ (pos_of hx)
  have hz' : z.t ∈ Icc l u :=
    closure_minimal g (isClosed_Icc.preimage TimeType.continuous_t) hz
  have hy' : y.t ∈ Icc l u := g hy
  have c : Function.support (A.edge i) ⊆ {z | W.dye z = W.dye y} :=
    fun _ hx => h.hue hi (ne_of hx) (ne_of hy)
  have e : W.dye z = W.dye y :=
    closure_minimal c (W.lc.isClopen_fiber _).isClosed hz
  refine ⟨?_,e.symm.trans hw.2⟩
  obtain ⟨l',u'⟩ := abs_le.mp hw.1
  rw [abs_le]
  constructor <;> linarith [hz'.1,hz'.2,hy'.1,hy'.2]

/-- Given closed incidences, there is a fitting lift. -/
lemma Tiny.lift (h : A.Tiny W) (α : Tag p W s)
    (k : ∀ i, Outer s i →
      ¬Miss (α.loc i).hull (α.loc (prong s)).hull (A.edge i)) :
    ∃ a, α.Covers a ∧ A.Near a := by
  have pick (i) : ∃ w, (i = prong s → w = 1) ∧ (Outer s i →
      Function.support (A.edge i) ⊆
        ((α.loc i).shift w).window (α.loc (prong s)) (17 * Tile.span p)) := by
    by_cases hi : Outer s i
    · have hn := k i hi
      unfold Miss at hn
      push Not at hn
      obtain ⟨z,hz,_,⟨x,hx,rfl⟩,hy⟩ := hn
      obtain ⟨w,hw⟩ := Tile.align (x := z*x) hy
      refine ⟨w,fun e => (hi.2 e).elim, fun _ =>
        h.aim hi hz (r := Tile.span p) ?_ (by linarith)⟩
      simpa using Tile.direct_window hw hx
    · exact ⟨1,fun _ => rfl,fun hi' => (hi hi').elim⟩
  choose w e f using pick
  refine ⟨fun i => (α.loc i).shift (w i), fun i hi => ?_, fun i hi => ?_⟩
  · simp [Tag.loc]
  · simpa only [e _ rfl,Tile.shift_one] using f i hi

lemma Tiny.transfer (h : A.Tiny W) {B : U.Key s} (hb : B.Near a)
    (e : A.star ≤ B.star) (k : B.star.mask.Nonempty) :
    A.Fit a := by
  obtain ⟨x,hx⟩ := k
  exact fun i hi =>
    h.aim hi (subset_closure (mask_mem (e.2 hx) hi))
      (hb i hi (mask_mem hx hi)) (by linarith [Tile.span_pos p])

/-- A fitting lift is unique modulo deck transformation. -/
lemma Fit.orbit (h : A.Fit a) (g : A.Fit b) (k : A.star.mask.Nonempty)
    {α : Tag p W s} (ha : α.Covers a) (hb : α.Covers b) :
    ∃ w, Same s b (fun i => (a i).shift w) := by
  have same (i) (hi : i ∈ s.val) : (a i).slice = (b i).slice :=
    (ha i hi).symm.trans (hb i hi)
  obtain ⟨w,e⟩ := Tile.slice_inj.mp (same _ (prong_mem s))
  obtain ⟨x,hx⟩ := k
  refine ⟨w,fun i hi => ?_⟩
  obtain rfl|n := eq_or_ne i (prong s)
  · exact e.symm
  have m := mask_mem hx ⟨hi,n⟩
  refine Tile.window_rigid ?_ (g i ⟨hi,n⟩ m) (s := 64 * Tile.span p) ?_ ?_
  · rw [Tile.shift_sector]
    exact congrArg Slice.set (same i hi).symm
  · rw [← e,Tile.shift_window]
    exact h i ⟨hi,n⟩ m
  · rw [Tile.period_eq]; linarith [Tile.span_pos p]

end Key
end Atelier
end BSD.P3.Absolute

end OAI.NumberTheory.BirchSwinnertonDyer
