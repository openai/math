module

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Star masks (P9 TP CMP)

After Synthetic Arithmetic Cohomology II Def. "Stars and their masks".
A `Fan` is the data of one star (windows in leaf units). There are
infinitely many axes, named by natural numbers, but the active set of
each star is finite. Restriction goes *down* in the preorder.

`Area` (later) handles local unions and formal faces.
-/

@[expose] public section
noncomputable section
open scoped ContDiff
open MeasureTheory

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

/-- A possible window at a leaf (can be zero; support may be disconnected). -/
structure Win where
  f : ℝ → ℝ
  nonneg : ∀ t, 0 ≤ f t
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f

namespace Win
instance : CoeFun Win (fun _ => ℝ → ℝ) := ⟨f⟩

lemma inj : Function.Injective Win.f := by rintro ⟨f,_⟩ ⟨g,_⟩ h; cases h; rfl
@[ext] lemma ext {u v : Win} (h : ∀ t, u t = v t) : u = v := inj (funext h)
instance : PartialOrder Win := PartialOrder.lift _ inj

instance : Zero Win where
  zero := ⟨0, fun _ => le_rfl, contDiff_const, .zero⟩
instance : Add Win where
  add u v := ⟨u.f + v.f, fun t => add_nonneg (u.nonneg t) (v.nonneg t),
      u.smooth.add v.smooth, u.compact.add v.compact⟩
instance : AddCommMonoid Win where
  nsmul := nsmulRec
  add_assoc _ _ _ := ext fun _ => add_assoc ..
  zero_add _ := ext fun _ => zero_add _
  add_zero _ := ext fun _ => add_zero _
  add_comm _ _ := ext fun _ => add_comm ..

@[simp] lemma zero_apply (t : ℝ) : (0:Win) t = 0 := rfl
@[simp] lemma add_apply (u v : Win) (t : ℝ) : (u + v) t = u t + v t := rfl
@[simp] lemma sum_apply {ι} (s : Finset ι) (f : ι → Win) (t : ℝ) :
    (∑ i ∈ s, f i) t = ∑ i ∈ s, f i t :=
  map_sum (⟨⟨fun u : Win => u t, rfl⟩, fun _ _ => rfl⟩ : Win →+ ℝ) f s

lemma zero_le (u : Win) : 0 ≤ u := u.nonneg

def diff (u v : Win) (h : v ≤ u) : Win :=
  ⟨u.f - v.f, fun t => sub_nonneg.mpr (h t), u.smooth.sub v.smooth,
    u.compact.sub v.compact⟩
@[simp] lemma diff_apply (u v : Win) (h : v ≤ u) (t : ℝ) :
    u.diff v h t = u t - v t := rfl

def times (u : Win) (g : ℝ → ℝ) (gn : ∀ t, 0 ≤ g t) (gs : ContDiff ℝ ∞ g) : Win :=
  ⟨u.f * g, fun t => mul_nonneg (u.nonneg t) (gn t),
    u.smooth.mul gs, u.compact.mul_right⟩
@[simp] lemma times_apply (u : Win) (g : ℝ → ℝ) (gn gs) (t : ℝ) :
    u.times g gn gs t = u t * g t := rfl

def mass (u : Win) := ∫ t, u t

lemma integrable (u : Win) : Integrable u.f :=
  u.smooth.continuous.integrable_of_hasCompactSupport u.compact

lemma mass_nonneg (u : Win) : 0 ≤ u.mass := integral_nonneg u.nonneg

@[simp] lemma mass_zero : (0 : Win).mass = 0 := integral_zero ..
@[simp] lemma mass_add (u v : Win) : (u+v).mass = u.mass + v.mass :=
  integral_add u.integrable v.integrable
lemma mass_mono {u v : Win} (h : u ≤ v) : u.mass ≤ v.mass :=
  integral_mono u.integrable v.integrable h

/-- Short: nonzero set contained in a closed interval of length < ℓ. -/
def Short (w : Win) (ℓ : ℝ) :=
  ∃ a b : ℝ, b - a < ℓ ∧ ∀ t, 0 < w t → a ≤ t ∧ t ≤ b

lemma Short.of_le {u v : Win} {ℓ} (h : u ≤ v) : v.Short ℓ → u.Short ℓ
  | ⟨a,b,hℓ,hv⟩ => ⟨a,b,hℓ,fun t ht => hv t (ht.trans_le (h t))⟩

lemma Short.dist {w : Win} {ℓ} (h : w.Short ℓ) {s t : ℝ}
    (hs : 0 < w s) (ht : 0 < w t) : dist s t < ℓ := by
  obtain ⟨a,b,hℓ,hv⟩ := h
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hv s hs,hv t ht]

/-- Allowed subdivision (overlap window explicit). -/
structure Split (w l r m : Win) : Prop where
  top : ∀ t, w t = max (l t) (r t)
  meet : ∀ t, m t = min (l t) (r t)
  sep : ∃ ε > 0, ∀ s t, l s < r s → r t < l t → ε ≤ dist s t

namespace Split
variable {w l r m : Win} (h : w.Split l r m)
include h

lemma l_le : l ≤ w := fun t => (h.top t).symm ▸ le_max_left _ _
lemma r_le : r ≤ w := fun t => (h.top t).symm ▸ le_max_right _ _
lemma le_l : m ≤ l := fun t => (h.meet t).symm ▸ min_le_left _ _
lemma le_r : m ≤ r := fun t => (h.meet t).symm ▸ min_le_right _ _

end Split

end Win

structure Box where
  t : ℕ → ℝ
  a : ℕ → ℝ
  pos : ∀ i, 0 < a i

def Box.lag (x : Box) (i r : ℕ) : ℝ := x.t i - x.t r

structure Fan where
  face : Finset ℕ
  root : ℕ
  rooted : root ∈ face
  win : ℕ → Win

namespace Fan

def leaves (X : Fan) : Finset ℕ := X.face.erase X.root

def mask (X : Fan) : Set Box :=
  {x | ∀ i ∈ X.leaves,
    x.a i + Real.exp (-(x.lag i X.root)) * x.a X.root < X.win i (x.lag i X.root)}

instance : Preorder Fan where
  le X Y := Y.face ⊆ X.face ∧ X.mask ⊆ Y.mask
  le_refl _ := ⟨by rfl, by rfl⟩
  le_trans _ _ _ h k := ⟨k.1.trans h.1,h.2.trans k.2⟩

def Short (X : Fan) (ℓ : ℝ) := ∀ i ∈ X.leaves, (X.win i).Short ℓ

lemma pos {X : Fan} {x} (hx : x ∈ X.mask) {i} (hi : i ∈ X.leaves) :
    0 < X.win i (x.lag i X.root) :=
  lt_trans (add_pos (x.pos _) (mul_pos (Real.exp_pos _) (x.pos _))) (hx i hi)

lemma mk_le {s t : Finset ℕ} {r : ℕ} {hr hs w v} (hst : s ⊆ t)
    (h : ∀ i ∈ s.erase r, v i ≤ w i) :
    (⟨t,r,hr,v⟩:Fan) ≤ ⟨s,r,hs,w⟩ :=
  ⟨hst, fun _ hx i hi =>
    (hx i (Finset.erase_subset_erase _ hst hi)).trans_le (h i hi _)⟩

def vertex (r : ℕ) : Fan := ⟨{r}, r, by simp, fun _ => 0⟩

@[simp] lemma le_vertex (X : Fan) (r : ℕ) : X ≤ vertex r ↔ r ∈ X.face := by
  refine ⟨fun h => h.1 (vertex r).rooted, fun h => ⟨Finset.singleton_subset_iff.mpr h, ?_⟩⟩
  intro x _ i hi
  simp [vertex, leaves] at hi

lemma Short.lag {X : Fan} {ε} (h : X.Short ε) (he : 0 < ε) {x y}
    (hx : x ∈ X.mask) (hy : y ∈ X.mask) {i j} (hi : i ∈ X.face) (hj : j ∈ X.face) :
    dist (x.lag i j) (y.lag i j) < 2 * ε := by
  have sub k (hk : k ∈ X.face) : dist (x.lag k X.root) (y.lag k X.root) < ε := by
    obtain rfl | ne := eq_or_ne k X.root
    · simpa [Box.lag]
    have hk' : k ∈ X.leaves := Finset.mem_erase.mpr ⟨ne,hk⟩
    exact (h k hk').dist (pos hx hk') (pos hy hk')

  have a := sub i hi
  have b := sub j hj
  rw [Real.dist_eq, abs_lt] at a b ⊢
  unfold Box.lag at *
  constructor <;> linarith

/-- Set one window. -/
def atLeaf (X : Fan) (i : ℕ) (w : Win) : Fan := { X with win := Function.update X.win i w }

@[simp] lemma atLeaf_same (X : Fan) (i : ℕ) : X.atLeaf i (X.win i) = X := by
  simp [atLeaf]

@[simp] lemma atLeaf_twice (X : Fan) (i) (u v) :
    (X.atLeaf i u).atLeaf i v = X.atLeaf i v := by simp [atLeaf]

lemma atLeaf_mono (X : Fan) (i : ℕ) : Monotone (X.atLeaf i) := by
  intro u v h
  apply mk_le (by rfl)
  intro j _
  obtain rfl | ne := eq_or_ne j i
  · simpa
  simp [ne]

lemma atLeaf_le {X : Fan} {i u} (h : u ≤ X.win i) : X.atLeaf i u ≤ X := by
  simpa using X.atLeaf_mono i h

lemma Short.atLeaf {X : Fan} {i u ℓ} (h : X.Short ℓ) (hu : u ≤ X.win i) :
    (X.atLeaf i u).Short ℓ := by
  intro j hj
  apply (h j hj).of_le
  obtain rfl | ne := eq_or_ne j i
  · simpa [Fan.atLeaf]
  simp [Fan.atLeaf,ne]

lemma mem_atLeaf {X : Fan} {x} (hx : x ∈ X.mask) {i} (hi : i ∈ X.leaves) {w : Win} :
    x ∈ (X.atLeaf i w).mask ↔ x.a i + Real.exp (-(x.lag i X.root)) * x.a X.root <
      w (x.lag i X.root) := by
  refine ⟨fun h => by simpa [atLeaf] using h i hi, fun h j hj => ?_⟩
  obtain rfl | ne := eq_or_ne j i
  · simpa [atLeaf]
  simpa [atLeaf,ne] using hx j hj

/-- Subdivision of one window. -/
structure Cut (X : Fan) where
  i : ℕ
  hi : i ∈ X.leaves
  u : Win
  v : Win
  w : Win
  split : (X.win i).Split u v w

namespace Cut
variable {X : Fan} (c : X.Cut)
def l := X.atLeaf c.i c.u
def r := X.atLeaf c.i c.v
def m := X.atLeaf c.i c.w

lemma l_le : c.l ≤ X := atLeaf_le c.split.l_le
lemma r_le : c.r ≤ X := atLeaf_le c.split.r_le
lemma le_l : c.m ≤ c.l := X.atLeaf_mono _ c.split.le_l
lemma le_r : c.m ≤ c.r := X.atLeaf_mono _ c.split.le_r

lemma short_l {ℓ} (h : X.Short ℓ) : c.l.Short ℓ := h.atLeaf c.split.l_le
lemma short_r {ℓ} (h : X.Short ℓ) : c.r.Short ℓ := h.atLeaf c.split.r_le
lemma short_m {ℓ} (h : X.Short ℓ) : c.m.Short ℓ :=
  h.atLeaf (c.split.le_l.trans c.split.l_le)

lemma top {Y} (hl : c.l ≤ Y) (hr : c.r ≤ Y) : X ≤ Y := by
  refine ⟨hl.1, fun x hx => ?_⟩
  have hh := hx _ c.hi
  rw [c.split.top, lt_max_iff] at hh
  exact hh.elim (fun h => hl.2 ((mem_atLeaf hx c.hi).mpr h))
    (fun h => hr.2 ((mem_atLeaf hx c.hi).mpr h))

lemma meet {Y} (hl : Y ≤ c.l) (hr : Y ≤ c.r) : Y ≤ c.m := by
  refine ⟨hl.1, fun x hx => ?_⟩
  have h := (hl.trans c.l_le).2 hx
  rw [m, mem_atLeaf h c.hi, c.split.meet]

  exact lt_min ((mem_atLeaf h c.hi).mp (hl.2 hx)) ((mem_atLeaf h c.hi).mp (hr.2 hx))

lemma tiny : ∃ ε > (0:ℝ), ∀ Y : Fan, Y.Short ε → Y ≤ X → (Y ≤ c.l ∨ Y ≤ c.r) := by
  obtain ⟨δ,hδ,h⟩ := c.split.sep
  refine ⟨δ/2, half_pos hδ, fun Y hs hy => ?_⟩
  suffices Y.mask ⊆ c.l.mask ∨ Y.mask ⊆ c.r.mask from
    this.imp (fun p => ⟨hy.1,p⟩) (fun p => ⟨hy.1,p⟩)
  by_contra hn
  obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp (not_or.mp hn).1
  obtain ⟨y,hy',hy''⟩ := Set.not_subset.mp (not_or.mp hn).2
  have a := hy.2 hx _ c.hi
  have b := hy.2 hy' _ c.hi
  rw [c.split.top] at a b
  rw [l, mem_atLeaf (hy.2 hx) c.hi, not_lt] at hx'
  rw [r, mem_atLeaf (hy.2 hy') c.hi, not_lt] at hy''
  have lo := h _ _ (lt_max_iff.mp (hx'.trans_lt a) |>.resolve_left (lt_irrefl _))
    (lt_max_iff.mp (hy''.trans_lt b) |>.resolve_right (lt_irrefl _))
  have up := hs.lag (half_pos hδ) hx hy' (hy.1 (Finset.mem_of_mem_erase c.hi)) (hy.1 X.rooted)
  linarith

end Cut
end Fan

namespace Win

open Real in
lemma split_at (w : Win) (c : ℝ) {d : ℝ} (hd : 0 < d) :
    ∃ l r m : Win, w.Split l r m ∧ (∀ t, 0 < l t → t ≤ c + 2*d) ∧
        (∀ t, 0 < r t → c - 2*d ≤ t) := by
  let f t := smoothTransition ((c+2*d-t)/d)
  let g t := smoothTransition ((t-c+2*d)/d)
  have ff (t) : t ≤ c+d → f t = 1 := fun h =>
    smoothTransition.one_of_one_le ((le_div_iff₀ hd).mpr (by linarith))
  have gg (t) : c-d ≤ t → g t = 1 := fun h =>
    smoothTransition.one_of_one_le ((le_div_iff₀ hd).mpr (by linarith))
  have tor (t) : f t = 1 ∨ g t = 1 :=
    (le_total t c).imp (fun _ => ff t (by linarith)) (fun _ => gg t (by linarith))
  let l := w.times f (fun _ => smoothTransition.nonneg _) (by
    apply smoothTransition.contDiff.comp
    fun_prop)
  have gl (t) : 0 ≤ g t := smoothTransition.nonneg _
  have gs : ContDiff ℝ ∞ g := by
    apply smoothTransition.contDiff.comp
    fun_prop
  have le1 (t) : w t * f t ≤ w t :=
    mul_le_of_le_one_right (w.nonneg t) (smoothTransition.le_one _)
  have le2 (t) : w t * g t ≤ w t :=
    mul_le_of_le_one_right (w.nonneg t) (smoothTransition.le_one _)

  refine ⟨l, w.times g gl gs, l.times g gl gs,
    ⟨?_,?_,d,hd,?_⟩,?_,?_⟩
  · intro t
    rcases tor t with e|e
    · simp [l,e,le2]
    · simp [l,e,le1]
  · intro t
    rcases tor t with e|e
    · simp [l,e,le2]
    · simp [l,e,le1]
  · intro s t h k
    simp only [l,times_apply] at h k
    have hs : c+d < s := by
      by_contra! h'
      rw [ff s h',mul_one] at h
      exact h.not_ge (le2 s)
    have ht : t < c-d := by
      by_contra! k'
      rw [gg t k',mul_one] at k
      exact k.not_ge (le1 t)
    rw [Real.dist_eq]
    exact (le_abs_self _).trans' (by linarith)
  · intro t h
    by_contra! hh
    have e : f t = 0 :=
      smoothTransition.zero_iff_nonpos.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le)
    simp [l,e] at h
  · intro t h
    by_contra! hh
    have e : g t = 0 :=
      smoothTransition.zero_iff_nonpos.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le)
    simp [e] at h

lemma split_induction {ε : ℝ} (he : 0 < ε) (w : Win) (P : Win → Prop)
    (endp : ∀ v : Win, v ≤ w → v.Short ε → P v)
    (step : ∀ v l r m : Win, v ≤ w → v.Split l r m → P l → P r → P m → P v) :
    P w := by
  suffices aux : ∀ (n : ℕ) (v : Win) (a b : ℝ), b-a ≤ n * (ε/8) →
      (∀ t, 0 < v t → a ≤ t ∧ t ≤ b) → v ≤ w → P v by
    obtain ⟨a,ha⟩ := IsCompact.bddBelow w.compact
    obtain ⟨b,hb⟩ := IsCompact.bddAbove w.compact
    obtain ⟨n,hn⟩ := exists_nat_gt ((b-a)/(ε/8))
    refine aux n w a b ((div_le_iff₀ (by positivity)).mp hn.le) (fun t ht => ?_) le_rfl
    have mem := subset_tsupport w.f (a := t) ht.ne'
    exact ⟨ha mem,hb mem⟩
  intro n
  induction n with
  | zero =>
    intro v a b hb B h
    exact endp _ h ⟨a,b,by simp at hb; linarith,B⟩
  | succ n ih =>
    intro v a b hb B h
    push_cast at hb
    obtain ⟨l,r,m,s,L,R⟩ := v.split_at (a+3*(ε/8)) (show 0 < ε/8 by positivity)
    have sl : l.Short ε :=
      ⟨a,a+3*(ε/8)+2*(ε/8),by linarith,fun t ht => ⟨(B t (ht.trans_le (s.l_le t))).1,L t ht⟩⟩

    refine step _ _ _ _ h s (endp _ (s.l_le.trans h) sl) ?_
      (endp _ (s.le_l.trans (s.l_le.trans h)) (sl.of_le s.le_l))
    exact ih r (a+3*(ε/8)-2*(ε/8)) b (by linarith)
      (fun t ht => ⟨R t ht,(B t (ht.trans_le (s.r_le t))).2⟩) (s.r_le.trans h)

lemma Short.mono {ε δ : ℝ} {w : Win} (h : w.Short ε) (hle : ε ≤ δ) : w.Short δ :=
  let ⟨a,b,hab,h⟩ := h
  ⟨a,b,hab.trans_le hle,h⟩

end Win

namespace Fan

lemma Short.mono {ε δ : ℝ} {X : Fan} (h : X.Short ε) (hle : ε ≤ δ) : X.Short δ :=
  fun _ hi => (h _ hi).mono hle

/-- Same-face fixed-root shrink. -/
structure Shrink (X Y : Fan) : Prop where
  face : X.face = Y.face
  root : X.root = Y.root
  le_win : ∀ i ∈ X.leaves, X.win i ≤ Y.win i

namespace Shrink
variable {X Y Z : Fan}

lemma leaves (h : X.Shrink Y) : X.leaves = Y.leaves := by simp [Fan.leaves,h.face,h.root]
lemma le (h : X.Shrink Y) : X ≤ Y :=
  ⟨by rw [h.face], fun _ hx i hi => by
    rw [←h.leaves] at hi
    rw [←h.root]
    exact (hx i hi).trans_le (h.le_win i hi _)⟩

lemma refl (X : Fan) : X.Shrink X := ⟨rfl,rfl,fun _ _ => le_rfl⟩
lemma trans (h : X.Shrink Y) (k : Y.Shrink Z) : X.Shrink Z :=
  ⟨h.face.trans k.face, h.root.trans k.root, fun i hi =>
    (h.le_win i hi).trans (k.le_win i (by rwa [← h.leaves]))⟩

lemma short {ε} (h : X.Shrink Y) (s : Y.Short ε) : X.Short ε :=
  fun i hi => (s i (by rwa [← h.leaves])).of_le (h.le_win i hi)

lemma atLeaf {i u} (h : u ≤ X.win i) : (X.atLeaf i u).Shrink X := by
  refine ⟨rfl,rfl,fun j _ => ?_⟩
  obtain rfl | ne := eq_or_ne j i
  · simpa [Fan.atLeaf]
  · simp [Fan.atLeaf,ne]

end Shrink

lemma cut_induction {ε : ℝ} (he : 0 < ε) (X : Fan) (P : Fan → Prop)
    (endp : ∀ Y, Y.Shrink X → Y.Short ε → P Y)
    (step : ∀ Y (c : Cut Y), Y.Shrink X → P c.l → P c.r → P c.m → P Y) : P X := by
  suffices aux : ∀ (s : Finset ℕ) (Y : Fan), Y.Shrink X → s ⊆ Y.leaves →
      (∀ j ∈ Y.leaves, j ∉ s → (Y.win j).Short ε) → P Y from
    aux X.leaves X (.refl X) (by rfl) (fun _ h k => (k h).elim)
  intro s
  induction s using Finset.induction with
  | empty => exact fun Y h _ hs => endp Y h (fun _ j => hs _ j (by simp))
  | @insert i s hi ih =>
    intro Y h hsub hs
    suffices P (Y.atLeaf i (Y.win i)) by simpa
    apply Win.split_induction he (Y.win i) (fun w => P (Y.atLeaf i w))
    · intro w hw hs'
      refine ih _ ((Shrink.atLeaf hw).trans h)
        (fun _ hj => hsub (Finset.mem_insert_of_mem hj)) (fun j hj hj' => ?_)
      obtain rfl | ne := eq_or_ne j i
      · simpa [atLeaf]
      · simpa [atLeaf,ne] using hs j hj (by simp [ne,hj'])
    · intro w l r m hw hs' pl pr pm
      let c : Cut (Y.atLeaf i w) :=
        ⟨i,hsub (Finset.mem_insert_self ..), l,r,m,by simpa [atLeaf]⟩
      apply step _ c ((Shrink.atLeaf hw).trans h)
      all_goals simpa [Cut.l,Cut.r,Cut.m,c]

end Fan

/--
An area is a closed sieve on the fan preorder. Closure asks that if
two children of a subdivision belong then so does the parent.
This lets us treat ordinary stars, local unions and formal faces on
exactly the same footing.
-/
structure Area where
  set : Set Fan
  downward : ∀ ⦃X Y⦄, X ≤ Y → Y ∈ set → X ∈ set
  union : ∀ {X : Fan} (c : X.Cut), c.l ∈ set → c.r ∈ set → X ∈ set

namespace Area
instance : Membership Fan Area := ⟨fun U X => X ∈ U.set⟩
instance : PartialOrder Area := PartialOrder.lift set (by
  rintro ⟨x,_⟩ ⟨y,_⟩ h; cases h; rfl)

variable {X : Fan} {A B : Area}
lemma tiny (A : Area) {ε : ℝ} (he : 0 < ε)
    (h : ∀ Y : Fan, Y.Shrink X → Y.Short ε → Y ∈ A) : X ∈ A :=
  X.cut_induction he (· ∈ A) h (fun _ c _ l r _ => A.union c l r)

def close (s : Set Fan) : Area where
  set := {X | ∃ ε > 0, ∀ Y : Fan, Y ≤ X → Y.Short ε → Y ∈ s}
  downward := by
    rintro _ _ h ⟨ε,he,hs⟩
    exact ⟨ε,he,fun _ k => hs _ (k.trans h)⟩
  union := by
    rintro X c ⟨ε,he,h⟩ ⟨δ,hd,k⟩
    obtain ⟨w,hw,T⟩ := c.tiny
    refine ⟨min w (min ε δ),lt_min hw (lt_min he hd),fun Y hy sy => ?_⟩
    rcases T Y (sy.mono (min_le_left ..)) hy with l|r

    · exact h Y l (sy.mono ((min_le_right ..).trans (min_le_left ..)))
    · exact k Y r (sy.mono ((min_le_right ..).trans (min_le_right ..)))

lemma close_le {s : Set Fan} (h : s ⊆ A.set) : close s ≤ A := by
  rintro X ⟨ε,he,T⟩
  exact A.tiny he (fun Y hy sy => h (T Y hy.le sy))

lemma le_close {s : Set Fan} (h : A.set ⊆ s) : A ≤ close s :=
  fun _ hx => ⟨1,zero_lt_one,fun _ hy _ => h (A.downward hy hx)⟩

instance : CompleteLattice Area where
  top := ⟨Set.univ, fun _ _ _ h => h, fun _ h _ => h⟩
  le_top _ _ _ := trivial
  bot := ⟨∅, fun _ _ _ h => h, fun _ h _ => h⟩
  bot_le _ _ h := h.elim
  inf A B := ⟨A.set ∩ B.set, fun _ _ h k => ⟨A.downward h k.1,B.downward h k.2⟩,
    fun c h k => ⟨A.union c h.1 k.1, B.union c h.2 k.2⟩⟩
  inf_le_left _ _ _ h := h.1
  inf_le_right _ _ _ h := h.2
  le_inf _ _ _ h k _ hx := ⟨h hx,k hx⟩
  sup A B := close (A.set ∪ B.set)
  le_sup_left _ _ := le_close Set.subset_union_left
  le_sup_right _ _ := le_close Set.subset_union_right
  sup_le _ _ _ h k := close_le (Set.union_subset h k)
  sSup t := close {X | ∃ A ∈ t, X ∈ A}

  isLUB_sSup t := ⟨fun A h => le_close fun _ hx => ⟨A,h,hx⟩, fun _ h =>
    close_le (by rintro X ⟨A,k,hx⟩; exact h k hx)⟩
  sInf t := ⟨{X | ∀ A ∈ t, X ∈ A}, fun _ _ h k A ha => A.downward h (k A ha),
    fun c h k A ha => A.union c (h A ha) (k A ha)⟩
  isGLB_sInf t := ⟨fun A h _ hx => hx A h, fun _ h _ hx _ k => h k hx⟩

@[simp] lemma mem_inf : X ∈ A ⊓ B ↔ X ∈ A ∧ X ∈ B := .rfl
lemma mem_sup : X ∈ A ⊔ B ↔
    ∃ ε > 0, ∀ Y : Fan, Y ≤ X → Y.Short ε → Y ∈ A ∨ Y ∈ B := .rfl
lemma mem_iSup {ι : Sort*} (f : ι → Area) : X ∈ iSup f ↔
    ∃ ε > 0, ∀ Y : Fan, Y ≤ X → Y.Short ε → ∃ i, Y ∈ f i := by
  change (∃ ε > 0, ∀ Y : Fan, Y ≤ X → Y.Short ε → ∃ A ∈ Set.range f, Y ∈ A) ↔ _
  simp

instance : DistribLattice Area where
  le_sup_inf A B C X hx := by
    obtain ⟨ε,he,h⟩ := mem_sup.mp hx.1
    obtain ⟨δ,hd,k⟩ := mem_sup.mp hx.2
    refine mem_sup.mpr ⟨min ε δ, lt_min he hd, fun Y hy sy => ?_⟩
    by_cases z : Y ∈ A
    · exact .inl z
    · exact .inr ⟨(h Y hy (sy.mono (min_le_left ..))).resolve_left z,
        (k Y hy (sy.mono (min_le_right ..))).resolve_left z⟩

/-- Formal area: tests including the given face. -/
def full (s : Finset ℕ) : Area where
  set := {X | s ⊆ X.face}
  downward _ _ h hx := Finset.Subset.trans hx h.1
  union _ h _ := h

lemma full_anti : Antitone full := fun _ _ h _ hx => Finset.Subset.trans h hx

@[simp] lemma mem_full {s} : X ∈ full s ↔ s ⊆ X.face := .rfl

end Area

namespace Fan

/-- Area of a fan. -/
def area (X : Fan) : Area where
  set := Set.Iic X
  downward _ _ h k := le_trans h k
  union c := c.top

variable {X Y : Fan}

@[simp] lemma mem_area : Y ∈ X.area ↔ Y ≤ X := .rfl

lemma area_le {A : Area} : X.area ≤ A ↔ X ∈ A :=
  ⟨fun h => h (le_refl X), fun h _ k => A.downward k h⟩

@[simp] lemma area_le_area : X.area ≤ Y.area ↔ X ≤ Y := area_le
lemma area_mono : Monotone area := fun _ _ => area_le_area.mpr

@[simp] lemma area_le_full {s} : X.area ≤ Area.full s ↔ s ⊆ X.face := area_le

@[simp] lemma vertex_area (r) : (vertex r).area = Area.full {r} := by
  refine le_antisymm (area_le_full.mpr (by rfl)) ?_
  intro X h
  exact (le_vertex ..).mpr (Finset.singleton_subset_iff.mp h)

lemma Cut.sup (c : X.Cut) : c.l.area ⊔ c.r.area = X.area :=
  le_antisymm (sup_le (area_mono c.l_le) (area_mono c.r_le))
    (area_le.mpr ((c.l.area ⊔ c.r.area).union c (area_le.mp le_sup_left)
     (area_le.mp le_sup_right)))

lemma Cut.inf (c : X.Cut) : c.l.area ⊓ c.r.area = c.m.area :=
  le_antisymm (fun _ h => c.meet h.1 h.2) (le_inf (area_mono c.le_l) (area_mono c.le_r))

end Fan

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP

