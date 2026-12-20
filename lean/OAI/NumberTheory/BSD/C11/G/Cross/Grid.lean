module
public import OAI.NumberTheory.BSD.C11.G.Cross.Mat
public import OAI.NumberTheory.BSD.AG.Rel.Shape
import Mathlib.Tactic.Module

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C11.G.Cross
open AuxGeom Function
open scoped Classical

/-- Multiplication fibers on the auxiliary curve at k-points. -/
class MulFib : Prop where
  exists_eq (d : ℤ) (hne : d ≠ 0) (y : M.K) :
    ∃ s : Finset M.K, (∀ x, x ∈ s ↔ d • x = y) ∧ (s.card : ℤ) = d ^ 2

abbrev Primitive (p : Vec) := IsCoprime (p 0) (p 1)

variable {p q : Vec} {m n : ℕ}

lemma primitive_ne (hp : Primitive p) : p ≠ 0 := by
  rintro rfl; obtain ⟨_,_,h⟩ := hp; simp at h

lemma partner (hp : Primitive p) : ∃ q : Vec, area p q = 1 := by
  obtain ⟨a,b,h⟩ := hp
  refine ⟨![-b,a], ?_⟩
  simpa [area, mul_comm] using h

/-- Transverse coordinate. -/
def bar (p : Vec) : Map surf M := Map.row (ortho p)

lemma bar_col (p q : Vec) (t : surf.K) (x : M.K) :
    bar p (Map.col t q x) = bar p t + area p q • x := by
  simp [bar, Fin.sum_univ_two, ortho, area]
  module

lemma bar_add (p : Vec) (s t : surf.K) :
    bar p (s + t) = bar p s + bar p t := by
  rw [bar, Map.row_apply, Map.row_apply, Map.row_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.add_apply, smul_add]

lemma bar_zero (p : Vec) : bar p (0 : surf.K) = 0 :=
  add_left_cancel (a := bar p (0 : surf.K)) (by rw [← bar_add, add_zero, add_zero])

lemma bar_sub (p : Vec) (s t : surf.K) :
    bar p (s - t) = bar p s - bar p t := by
  rw [eq_sub_iff_add_eq, ← bar_add, sub_add_cancel]

lemma bar_surj (hp : Primitive p) : Surjective (bar p) := by
  obtain ⟨q,hq⟩ := partner hp
  intro y
  exact ⟨Map.col 0 q y, by rw [bar_col, bar_zero, hq, one_smul, zero_add]⟩

private lemma bar_cramer (p q : Vec) (s : surf.K) (i : Fin 2) :
    q i • bar p s - p i • bar q s = area p q • s i := by
  obtain rfl|rfl : i = 0 ∨ i = 1 := by omega
  all_goals
    simp [bar, Fin.sum_univ_two, ortho, area]
    module

lemma col_injective (hp : Primitive p) (t : surf.K) : Injective (Map.col t p) := by
  obtain ⟨q,hq⟩ := partner hp
  intro x y h
  simpa [bar_col, area_swap q p, hq] using congrArg (bar q) h

lemma on_col (hp : Primitive p) {t s : surf.K} (h : bar p s = bar p t) :
    ∃ x : M.K, Map.col t p x = s := by
  obtain ⟨q,hq⟩ := partner hp
  refine ⟨-bar q (s - t), ?_⟩
  funext i
  have hi := bar_cramer p q (s - t) i
  rw [hq, one_smul, bar_sub p, h, sub_self, smul_zero, zero_sub] at hi
  rw [Map.col_apply, smul_neg, hi, Pi.sub_apply, add_sub_cancel]

/-- An ordered set of parametrized curves with common direction p,
    determined by the m offsets. -/
structure Grid (p : Vec) (m : ℕ) where
  t : Fin m → surf.K

namespace Grid

def path (G : Grid p m) (i : Fin m) := Map.col (G.t i) p

def level (G : Grid p m) (i : Fin m) := bar p (G.t i)

def On (G : Grid p m) (s : surf.K) := ∃ i, bar p s = G.level i

lemma bar_path (G : Grid p m) (i : Fin m) (x : M.K) :
    bar p (G.path i x) = G.level i := by
  rw [path, level, bar_col, area_self, zero_smul, add_zero]

lemma on_path (G : Grid p m) (i : Fin m) (x : M.K) : G.On (G.path i x) :=
  ⟨i, G.bar_path i x⟩

structure Good (G : Grid p m) : Prop where
  prim : Primitive p
  inj : Injective G.level

variable {G : Grid p m}

lemma Good.unique (hg : G.Good) {i j : Fin m} {x y : M.K}
    (h : G.path i x = G.path j y) : i = j ∧ x = y := by
  have he : i = j := hg.inj (by rw [← bar_path G i x, h, bar_path])
  subst j
  exact ⟨rfl, col_injective hg.prim _ h⟩

lemma Good.exists_path (hg : G.Good) {s : surf.K} (h : G.On s) :
    ∃ i x, G.path i x = s :=
  h.elim fun i hi => ⟨i, on_col hg.prim hi⟩

/-- All crossing parameters on any nonparallel curve. -/
lemma Good.cuts [MulFib] (hg : G.Good) (ha : area p q ≠ 0) (t : surf.K) :
    ∃ C : Finset M.K, (∀ x, x ∈ C ↔ G.On (Map.col t q x)) ∧
      (C.card : ℤ) = m * area p q ^ 2 := by
  choose s hm hc using fun i => MulFib.exists_eq _ ha (G.level i - bar p t)
  have he (i) (x) : x ∈ s i ↔ bar p (Map.col t q x) = G.level i := by
    rw [hm, eq_sub_iff_add_eq, add_comm, bar_col]
  refine ⟨Finset.univ.biUnion s, fun x => by simp [he, On], ?_⟩
  rw [Finset.card_biUnion]
  · simp [hc]
  intro i _ j _ h
  exact Finset.disjoint_left.mpr fun {x} hi hj =>
    h (hg.inj (((he _ _).mp hi).symm.trans ((he _ _).mp hj)))

/-- Translate curves backwards. -/
def shift (G : Grid p m) (r : surf.K) : Grid p m := ⟨fun i => G.t i - r⟩

lemma level_shift (G : Grid p m) (r : surf.K) (i : Fin m) :
    (G.shift r).level i = G.level i - bar p r :=
  bar_sub ..

lemma path_shift (G : Grid p m) (r : surf.K) (i : Fin m) (x : M.K) :
    (G.shift r).path i x = G.path i x - r := by
  funext i'
  rw [Pi.sub_apply, path, path, Map.col_apply, Map.col_apply]
  exact sub_add_eq_add_sub ..

lemma Good.shift (hg : G.Good) (r : surf.K) : (G.shift r).Good := by
  refine ⟨hg.prim, ?_⟩
  intro i j h
  rw [level_shift, level_shift] at h
  exact hg.inj (sub_left_inj.mp h)

end Grid
end OAI.NumberTheory.BSD.C11.G.Cross

/-!
# Racks: torsion grids; marking at crossings
-/
namespace OAI.NumberTheory.BSD.C11.G.Cross
open AuxGeom Function
open scoped Classical

variable {p q : Vec} {m n : ℕ}

structure Rack (p : Vec) (m : ℕ) where
  t : Fin m → surf.T

def Rack.grid (R : Rack p m) : Grid p m := ⟨fun i => surf.pt (R.t i)⟩

lemma swap_ne (h : area p q ≠ 0) : area q p ≠ 0 := by
  rw [area_swap, neg_ne_zero]
  exact h

/-- Intersection locus is finite. -/
lemma Grid.Good.finite_inter [MulFib] {G : Grid p m} {H : Grid q n}
    (hg : G.Good) (hh : H.Good) (ha : area p q ≠ 0) :
    {s | G.On s ∧ H.On s}.Finite := by
  choose C hm hc using fun j => hg.cuts ha (H.t j)
  apply (Set.finite_iUnion (fun j => (C j).finite_toSet.image (H.path j))).subset
  rintro s ⟨h, h'⟩
  obtain ⟨j, x, rfl⟩ := hh.exists_path h'
  exact Set.mem_iUnion.mpr ⟨j, x, (hm _ _).mpr h, rfl⟩

namespace Rack

/-- Choose a torsion grid avoiding any given finite collection of points. -/
lemma exists_avoiding [Tors.PtAPI] (hp : Primitive p) (m : ℕ) {S : Set surf.K}
    (hS : S.Finite) :
    ∃ R : Rack p m, R.grid.Good ∧ ∀ s ∈ S, ¬ R.grid.On s := by
  obtain ⟨q, hq⟩ := partner hp
  let f (x : surf.T) := bar p (surf.pt x)
  have hinf : (Set.range f).Infinite := by
    apply (Set.infinite_range_of_injective Tors.pt_injective).mono
    rintro _ ⟨x, rfl⟩
    refine ⟨(fun i => (0 : surf.T) i + q i • x), ?_⟩
    change bar p _ = _
    rw [← Map.Acts.col 0 q x, bar_col, hq, one_smul]
    change bar p (surf.pt 0) + x.pt = _
    rw [map_zero, bar_zero, zero_add]
  let e := (hinf.sdiff (hS.image (bar p))).natEmbedding _
  choose t ht using fun i : Fin m => (e i).property.1
  refine ⟨⟨t⟩, ⟨hp, ?_⟩, ?_⟩
  · intro i j h
    change f (t i) = f (t j) at h
    rw [ht, ht] at h
    exact Fin.ext (e.injective (Subtype.ext h))
  · rintro s hs ⟨i,hi⟩
    exact (e i).property.2 ⟨s, hs, hi.trans (ht i)⟩

variable {R : Rack p m}

lemma crossing_tors [Tors.PtAPI] (ha : area p q ≠ 0) {t : surf.T} {x : M.K}
    (h : R.grid.On (Map.col (surf.pt t) q x)) :
    ∃ z : Tors, z.pt = x := by
  have hf (s : surf.T) : bar p (surf.pt s) ∈ Tors.pt.range :=
    ⟨_, (Map.Acts.row _ s).symm⟩
  obtain ⟨i, hi⟩ := h
  have hm : area p q • x ∈ Tors.pt.range := by
    rw [bar_col, add_comm, ← eq_sub_iff_add_eq] at hi
    rw [hi]
    exact Tors.pt.range.sub_mem (hf (R.t i)) (hf t)
  change x ∈ Tors.pt.range
  rw [Tors.mem_range_pt, isOfFinAddOrder_iff_zsmul_eq_zero] at hm ⊢
  obtain ⟨n, hn, he⟩ := hm
  exact ⟨_, mul_ne_zero hn ha, by rw [mul_smul, he]⟩

/-- Mark at crossings of R with curve j of S. Dummy fallback when there is
    no finite set with the right count. -/
def marks (R : Rack p m) (S : Rack q n) (j : Fin n) : Finset Tors :=
  Classical.epsilon fun C =>
    (∀ x, x ∈ C ↔ R.grid.On (S.grid.path j x.pt)) ∧
      (C.card : ℤ) = m * area p q ^ 2

section
variable [Tors.PtAPI] [MulFib]

lemma marks_spec (hg : R.grid.Good) (ha : area p q ≠ 0) (S : Rack q n) (j : Fin n) :
    (∀ x, x ∈ R.marks S j ↔ R.grid.On (S.grid.path j x.pt)) ∧
      ((R.marks S j).card : ℤ) = m * area p q ^ 2 := by
  suffices ∃ C : Finset Tors, (∀ x, x ∈ C ↔ R.grid.On (S.grid.path j x.pt)) ∧
      (C.card : ℤ) = m * area p q ^ 2 from Classical.epsilon_spec this
  obtain ⟨C,hm,hc⟩ := hg.cuts ha (surf.pt (S.t j))
  refine ⟨C.preimage Tors.pt Tors.pt_injective.injOn, fun x =>
    Finset.mem_preimage.trans (hm _), ?_⟩
  rw [Finset.card_preimage, Finset.filter_true_of_mem, hc]
  intro x hx
  exact crossing_tors ha ((hm x).mp hx)

lemma marked_of (hg : R.grid.Good) (ha : area p q ≠ 0)
    {S : Rack q n} {j : Fin n} {x : M.K} (h : R.grid.On (S.grid.path j x)) :
    ∃ z ∈ R.marks S j, z.pt = x := by
  obtain ⟨z,rfl⟩ := crossing_tors ha h
  exact ⟨_, ((marks_spec hg ha S j).1 z).mpr h, rfl⟩

end
end Rack
end OAI.NumberTheory.BSD.C11.G.Cross

/-!
# Numerical conditions for grid presentations
-/
namespace OAI.NumberTheory.BSD.C11.G.Cross

def toll (p : Vec) (m : ℕ) : Mat := m • transv p

lemma form_toll (p : Vec) (m : ℕ) (q : Vec) :
    form (toll p m) q = m * area p q ^ 2 := by
  rw [toll, form_nsmul, form_transv]

lemma form_toll_self (A : Mat) (p : Vec) (m : ℕ) :
    form (A + toll p m) p = form A p := by
  rw [form_add, form_toll, area_self, zero_pow (by decide), mul_zero, add_zero]

lemma det_toll (A : Mat) (p : Vec) (m : ℕ) :
    (A + toll p m).det = A.det + m * form A p :=
  det_add_transv ..

variable {A : Mat} {p q : Vec} {m : ℕ}

lemma toll_min (ha : area p q ≠ 0) (m : ℕ) : (m : ℤ) ≤ form (toll p m) q := by
  rw [form_toll]
  simpa only [zero_add, mul_one] using
    mul_le_mul_of_nonneg_left (Int.add_one_le_iff.mpr (sq_pos_of_ne_zero ha)) (Int.natCast_nonneg m)

lemma toll_PD (h : A.PosDef) (p : Vec) (m : ℕ) : (A + toll p m).PosDef :=
  pd_shear h ..

lemma form_PD (h : A.PosDef) (hp : Primitive p) : 0 < form A p := by
  have := (Matrix.posDef_iff_dotProduct_mulVec.mp h).2 (primitive_ne hp)
  rw [star_trivial] at this
  exact this

/-- Numerical conditions for a positive presentation.
    A grid in direction p must separately be good. -/
structure Rise (A : Mat) (p : Vec) (m : ℕ) : Prop where
  sym : A.IsSymm
  pos : 0 < form A p
  neg : ∃ q : Vec, form A q < 0
  pd : (A + toll p m).PosDef

namespace Rise

lemma det_neg (h : Rise A p m) : A.det < 0 :=
  h.neg.elim fun _ hq => (signs h.sym h.pos hq).1

lemma trans (h : Rise A p m) (hq : form A q < 0) : area p q ≠ 0 :=
  (signs h.sym h.pos hq).2

end Rise
end OAI.NumberTheory.BSD.C11.G.Cross

namespace OAI.NumberTheory.BSD.C11.G.Cross
open AuxGeom
open scoped Classical

structure Net (p q : Bool → Vec) where
  m : ℕ
  n : ℕ
  P (a : Bool) : Rack (p a) m
  N (b : Bool) : Rack (q b) n

variable {p q : Bool → Vec}

namespace Net

structure Fits (R : Net p q) (A : Mat) : Prop where
  /-- Each grid is primitive with disjoint curves. -/
  gp (a) : (R.P a).grid.Good
  gn (b) : (R.N b).grid.Good
  /-- The two positive grids are transverse. -/
  cross : area (p false) (p true) ≠ 0
  /-- No negative grid meets the intersection locus of the positive grids. -/
  no_tri (b) {s} (h : (R.N b).grid.On s) :
    (R.P false).grid.On s → ¬ (R.P true).grid.On s
  m_pos : 0 < R.m
  /-- Positive presentation numerical conditions. -/
  rise (a) : Rise A (p a) R.m
  neg (b) : form A (q b) < 0
  /-- Each negative grid has many curves (for interpolation). -/
  many (a) : (R.m : ℤ) * form A (p a) < R.n

/-- Positive samples. -/
def sp (R : Net p q) (a : Bool) (i : Fin R.m) : Finset Tors :=
  (R.N false).marks (R.P a) i ∪ (R.N true).marks (R.P a) i

/-- Negative samples. -/
def sn (R : Net p q) (b : Bool) (j : Fin R.n) : Finset Tors :=
  (R.P false).marks (R.N b) j ∪ (R.P true).marks (R.N b) j

/-- Negative degree after both augmentations. -/
def dn (R : Net p q) (A : Mat) (b : Bool) : ℤ :=
  form (A + toll (p false) R.m + toll (p true) R.m) (q b)

lemma dn_add (R : Net p q) (A T : Mat) (b : Bool) :
    R.dn (A + T) b = R.dn A b + form T (q b) := by
  unfold dn
  rw [add_right_comm A T, add_right_comm _ T, form_add]

namespace Fits

variable {R : Net p q} {A : Mat}

lemma trans (h : R.Fits A) (a b) : area (p a) (q b) ≠ 0 :=
  (h.rise a).trans (h.neg b)

lemma dn_lb (h : R.Fits A) (b) : (R.m : ℤ) < R.dn A b := by
  rw [dn, form_add]
  exact lt_of_le_of_lt (toll_min (h.trans true b) _)
    (lt_add_of_pos_left _ (form_PD (h.rise false).pd (h.gn b).prim))

lemma dn_pos (h : R.Fits A) (b) : 0 < R.dn A b :=
  lt_of_le_of_lt (Int.natCast_nonneg _) (h.dn_lb b)

variable [Tors.PtAPI] [MulFib]

lemma sp_marked (h : R.Fits A) {a b i} {x : M.K}
    (hx : (R.N b).grid.On ((R.P a).grid.path i x)) :
    ∃ z ∈ R.sp a i, z.pt = x := by
  obtain ⟨z, hz, rfl⟩ := Rack.marked_of (h.gn b) (swap_ne (h.trans a b)) hx
  exact ⟨z, Finset.mem_union.mpr (by cases b; exact .inl hz; exact .inr hz), rfl⟩

lemma sn_marked (h : R.Fits A) {a b j} {x : M.K}
    (hx : (R.P a).grid.On ((R.N b).grid.path j x)) :
    ∃ z ∈ R.sn b j, z.pt = x := by
  obtain ⟨z, hz, rfl⟩ := Rack.marked_of (h.gp a) (h.trans a b) hx
  exact ⟨z, Finset.mem_union.mpr (by cases a; exact .inl hz; exact .inr hz), rfl⟩

lemma sn_cross (h : R.Fits A) {b j z} (hz : z ∈ R.sn b j) :
    (R.P false).grid.On ((R.N b).grid.path j z.pt) ∨
    (R.P true).grid.On ((R.N b).grid.path j z.pt) := by
  have hm (a) := (Rack.marks_spec (h.gp a) (h.trans a b) (R.N b) j).1 z
  rw [sn, Finset.mem_union, hm, hm] at hz
  exact hz

lemma sp_large (h : R.Fits A) (a i) : form A (p a) < (R.sp a i).card := by
  have ha := swap_ne (h.trans a false)
  calc
    _ ≤ (R.m : ℤ) * form A (p a) := le_mul_of_one_le_left (h.rise a).pos.le (by
      have := h.m_pos; omega)
    _ < R.n := h.many a
    _ ≤ ((R.N false).marks (R.P a) i).card := by
      rw [(Rack.marks_spec (h.gn false) ha (R.P a) i).2, ← form_toll]
      exact toll_min ha R.n
    _ ≤ _ := Int.ofNat_le.mpr (Finset.card_le_card Finset.subset_union_left)

lemma sn_large (h : R.Fits A) (b j) : R.dn A b < (R.sn b j).card := by
  have hm (a) := Rack.marks_spec (h.gp a) (h.trans a b) (R.N b) j
  rw [sn, Finset.card_union_of_disjoint]
  · rw [Int.natCast_add, (hm false).2, (hm true).2, ← form_toll, ← form_toll]
    rw [dn, form_add, form_add, add_assoc]
    exact add_lt_of_neg_left _ (h.neg b)
  refine Finset.disjoint_left.mpr fun {z} hz hz' => ?_
  exact h.no_tri b (Grid.on_path (R.N b).grid j z.pt)
    (((hm false).1 z).mp hz) (((hm true).1 z).mp hz')

end Fits

open Filter

/-- Choose a single net to use for all labels. -/
lemma simultaneous [Tors.PtAPI] [MulFib] (hp : ∀ a, Primitive (p a)) (hq : ∀ b, Primitive (q b))
    (hc : area (p false) (p true) ≠ 0)
    {Λ : Type*} [Finite Λ] (A : Λ → Mat) (hs : ∀ l, (A l).IsSymm)
    (hpos : ∀ l a, 0 < form (A l) (p a)) (hneg : ∀ l b, form (A l) (q b) < 0)
    (z : ℤ) :
    ∃ R : Net p q, z ≤ (R.m : ℤ) ∧ ∀ l, R.Fits (A l) := by
  have : ∀ᶠ m in atTop, ∀ l a, Rise (A l) (p a) m := by
    refine eventually_all.mpr fun l => eventually_all.mpr fun a => ?_
    filter_upwards [eventually_pd (hs l) (hpos l a)] with m hm
    exact ⟨hs l, hpos l a, ⟨_, hneg l false⟩, hm⟩
  obtain ⟨m, hr, hm⟩ := (this.and (eventually_gt_atTop z.toNat)).exists
  have : ∀ᶠ n : ℕ in atTop, ∀ l a, (m : ℤ) * form (A l) (p a) < n := by
    refine eventually_all.mpr fun l => eventually_all.mpr fun a => ?_
    filter_upwards [eventually_gt_atTop ((m : ℤ) * form (A l) (p a)).toNat] with n hn
    omega
  obtain ⟨n, hn⟩ := this.exists
  choose P hP _ using fun a => Rack.exists_avoiding (hp a) m Set.finite_empty
  choose N hN hav using fun b => Rack.exists_avoiding (hq b) n
    ((hP false).finite_inter (hP true) hc)
  refine ⟨⟨m, n, P, N⟩, show z ≤ (m : ℤ) by omega, fun l =>
    ⟨hP, hN, hc, ?_, show 0 < m by omega, hr l, hneg l, hn l⟩⟩
  intro b s hs h₁ h₂
  exact hav b s ⟨h₁,h₂⟩ hs

end Net
end OAI.NumberTheory.BSD.C11.G.Cross
