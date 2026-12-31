module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Theory
import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Shuffle
import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Gauge.Extend

/-!
# Integer sums
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Grid

open Function Filter Studio
open scoped ENNReal


section

variable {I P : Type} {g : I → Finset P}

open Classical in
def select (q : I → ℤ) (m : P) (j : Spot g) : ℤ :=
  if j.m = m then q j.i else 0

theorem select_ne {q : I → ℤ} {m : P} {j : Spot g}
    (h : select q m j ≠ 0) : j.m = m ∧ q j.i ≠ 0 := by simpa [select] using h

theorem sum_select [Finite I] {q : I → ℤ} {m : P}
    (h : ∀ i, q i ≠ 0 → m ∈ g i)
    {V : Type} [AddCommMonoid V] (f : I → ℤ → V) (hf : ∀ i, f i 0 = 0) :
    (∑ᶠ j : Spot g, f j.i (select q m j)) = ∑ᶠ i, f i (q i) := by
  classical
  rw [Spot.finsum]
  apply finsum_congr
  intro i
  by_cases hi : q i = 0
  · simp [select,hi,hf]
  rw [Finset.sum_eq_single (⟨m,h i hi⟩ : g i)]
  · simp [select]
  · intro p _ hp
    have hp' : p.1 ≠ m := fun e ↦ hp (Subtype.ext e)
    simp [select,hp',hf]
  · simp

end

variable {P S : Type} [AddCommGroup P] [AddCommGroup S]

namespace Model

variable {I : Type} [Finite I]
variable {s : Space P S} {E : Point} {M : Model s E}

theorem sum_in {d : I → Twist P S} {z : I → M.V} {e : Twist P S} {q : I → ℤ}
    (hq : ∀ i, q i ≠ 0 → d i = e) (hz : ∀ i, z i ∈ M.W (d i)) :
    (∑ᶠ i, q i • z i) ∈ M.W e := by
  let := Fintype.ofFinite I
  rw [finsum_eq_sum_of_fintype]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  by_cases h : q i = 0
  · simp [h]
  rw [← hq i h]
  exact zsmul_mem (hz i) _

variable [Lattice P] [PartialOrder S] [Turn S] [IsOrderedAddMonoid P] [IsOrderedAddMonoid S]
variable {g : I → Finset P} {x : ℕ} {z : I → M.V} {a : Spot g → M.V}
variable {w b : M.V} {c : Spot g → Twist P S} {e : Twist P S}

theorem OK.select_sum (ok : M.OK) {q : I → ℤ} {m : P}
    (hm : ∀ i, q i ≠ 0 → m ∈ g i)
    (hc : ∀ j : Spot g, select q m j ≠ 0 → c j = e)
    (ht : s.Thin x m e) (eq : w = ∑ᶠ i, q i • z i)
    (ha : ∀ j, a j ∈ M.W (c j)) (hb : b ∈ M.W e)
    (ga : M.Beam x z a) (gb : b - w ∈ M.ker x m 0) :
    b = ∑ᶠ j : Spot g, select q m j • a j := by
  refine sub_eq_zero.mp (ok.thin_detect ht
    (Submodule.sub_mem _ hb (sum_in hc ha)) ?_)
  have h : (∑ᶠ j : Spot g, select q m j • a j) - w ∈ M.ker x m 0 := by
    let := Fintype.ofFinite (Spot g)
    rw [eq, ← sum_select hm (fun i n ↦ n • z i) (fun _ ↦ zero_smul ..),
      finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [← smul_sub]
    by_cases hq : select q m j = 0
    · simp [hq]
    exact zsmul_mem ((select_ne hq).1 ▸ ga j) _
  simpa only [sub_sub_sub_cancel_right] using Submodule.sub_mem _ gb h

end Model

variable [Lattice P] [PartialOrder S] [Turn S]
variable {X : World P S} {A : System X}
variable {I J : ℕ → Type}

namespace System

/-- Shape condition on a single matrix at the batch level. -/
def Pattern (k : ℕ → ℤ) (d : Plan P S I) (e : Plan P S J)
    (q : ∀ n, J n → I n → ℤ) : Prop :=
  ∀ᶠ n in Scale.uf.f, ∀ j,
    (∑ᶠ i, |q n j i|) ≤ k n ∧ ∀ i, q n j i ≠ 0 → d n i = e n j

def MatrixEq (A : System X) (q : ∀ n, J n → I n → ℤ)
    (z : A.ambient I) (w : A.ambient J) : Prop :=
  ∀ᶠ ω in X.T.env, ∀ j, X.T.rep w ω j = ∑ᶠ i, q _ j i • X.T.rep z ω i

variable {k : ℕ → ℤ} {d : Plan P S I} {e : Plan P S J}
variable {q : ∀ n, J n → I n → ℤ} {z : A.ambient I} {w : A.ambient J}

omit [Lattice P] [PartialOrder S] [Turn S] in
theorem Pattern.sum_in (hq : Pattern k d e q) (hI : ∀ n, Finite (I n))
    (hz : z ∈ A.w d) (hw : A.MatrixEq q z w) : w ∈ A.w e := by
  rw [mem_w]
  filter_upwards [X.pull hq, mem_w.mp hz, hw] with ω hq hz hw j
  rw [hw]
  exact Model.sum_in (hq j).2 hz

variable {x y : ℕ} {r : Air P S}

theorem Pattern.convert (hq : Pattern k d e q) (hI : ∀ n, Finite (I n)) (s : Space P S) :
    Pattern k (s.cv x y d r) (s.cv x y e r)
      (fun n l ↦ select (q n l.i) l.m) := by
  refine Eventually.mono hq fun n h l ↦ ⟨?_, ?_⟩
  · have hm (i) (hi : q n l.i i ≠ 0) : l.m ∈ s.net x d r n i := by
      rw [Space.net, Space.mesh, Space.widths, (h _).2 i hi]
      exact l.mem
    rw [sum_select hm (fun _ n ↦ |n|) (by simp)]
    exact (h _).1
  · intro j hj
    obtain ⟨eq,hq⟩ := select_ne hj
    rw [Space.cv, Space.cv, Space.spin, Space.spin, eq, (h _).2 _ hq]

theorem OK.convert_sum [IsOrderedAddMonoid P] [IsOrderedAddMonoid S] (ok : A.OK)
    (h : A.Screen x e (X.s.cv x y e r)) (hI : ∀ n, Finite (I n))
    (hq : Pattern k d e q) (hw : A.MatrixEq q z w)
    {a : A.ambient (Expand (X.s.net x d r))}
    {b : A.ambient (Expand (X.s.net x e r))}
    (ha : a ∈ A.w (X.s.cv x y d r)) (hb : b ∈ A.w (X.s.cv x y e r))
    (ga : A.Beam x z a) (gb : A.Beam x w b) :
    A.MatrixEq (fun n l ↦ select (q n l.i) l.m) a b := by
  have h' := hq.convert (x := x) (y := y) (r := r) hI X.s
  filter_upwards [mem_w.mp ha, mem_w.mp hb, ga, gb, X.pull h.view.thin,
    X.pull hq, X.pull h', hw] with ω ha hb ga gb thin hq h' hw l
  refine (ok.stage _).select_sum ?_ (h' l).2 (thin l) (hw _) ha (hb l) ga (gb l)
  intro i hi
  rw [Space.net, Space.mesh, Space.widths, (hq _).2 i hi]
  exact l.mem

end System

namespace Gauge

variable [IsOrderedAddMonoid P] [IsOrderedAddMonoid S]
variable (ok : A.OK)
include ok

public theorem lift_sums {u v : Gauge A} {k : ℕ → ℤ}
    (hu : u.RectRule) (hv : v.RectRule) (hs : u.Sums v X.s.rectDomain k) :
    u.lift.Sums v.lift X.s.fullDomain k := by
  have H := lift_closed ok hu
  have K := lift_closed ok hv
  have aux (D : Finset Pair) : u.lift.Sums v.lift (X.s.zone D) k := by
    refine zone_induction (fun D ↦ u.lift.Sums v.lift (X.s.zone D) k) ?_ ?_ D
    · rw [Space.zone_empty]
      intro I J d e hd he q hq z w
      rw [H.2 hd.1 hd.2, K.2 he.1 he.2]
      exact hs hd he q hq
    · intro x y D D' h ih I J d e hd he q hq z w hz hw
      change System.Pattern k d e q at hq
      have hz' := H.1.le hd.1 hz
      have hw' := hq.sum_in hd.1.finite hz' hw
      obtain ⟨r,s,t⟩ := ((ok.cv h.ne hd.1).and (ok.cv h.ne he.1)).exists
      obtain ⟨a,ha,ga⟩ := ok.beam s hz'
      obtain ⟨b,hb,gb⟩ := ok.beam t hw'
      have dc := s.view.cv_zone ok.space h hd
      have ec := t.view.cv_zone ok.space h he
      apply (ClosedOn.beam (K.1.reads x y) he.1 ec.1 t.view Space.spin_local
        (t.view.cv_exact ok.space) hw' hb gb).mpr
      exact ih dc ec _ (hq.convert hd.1.finite X.s)
        ((ClosedOn.beam (H.1.reads x y) hd.1 dc.1 s.view Space.spin_local
          (s.view.cv_exact ok.space) hz' ha ga).mp hz)
        (ok.convert_sum t hd.1.finite hq hw ha hb ga gb)
  intro I J d e hd he
  change X.s.Good d at hd
  change X.s.Good e at he
  obtain ⟨D,dD,eD⟩ := (hd.eventually_zone.and he.eventually_zone).exists
  exact aux D dD eD

end Gauge

end OAI.NumberTheory.Langlands.BlochKato.TP.Grid
