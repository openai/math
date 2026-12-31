module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDom
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.RawSpace.SobIntRawMore
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Raw space bounds on sequences

Ordinary uniform estimates via `Cur`. The
predicate `RDom` combines membership and ordinary domination. It
allows the raw space to vary (on a fixed raw type).
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open scoped Accelerate FastAdditive

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- Membership and norm bound modulo a constant, along the ultrafilter. -/
structure RDom (S : ℋ (RawSpace E)) (x : ℋ E) (a : ℋ ℝ) : Prop where
  has : Ev (S.Has x)
  dom : ordinary.Dom (S.size x) a

namespace RDom

variable {S : ℋ (RawSpace E)} {T : ℋ (RawSpace F)}
  {x y : ℋ E} {a b : ℋ ℝ}

open Gauge

theorem self (h : Ev (S.Has x)) : RDom S x (S.size x) :=
  ⟨h, Dom.refl⟩

theorem const {S : RawSpace E} {x : E} (h : S.Has x) : RDom S x 1 :=
  ⟨Ev.all h, Dom.const _⟩

theorem trans (h : RDom S x a) (h' : ordinary.Dom a b) : RDom S x b :=
  ⟨h.has, h.dom.trans h'⟩

theorem congr (h : RDom S x a) (h' : Ev (x = y)) : RDom S y a := by
  refine ⟨?_, h.dom.congr ?_⟩
  · evt [h.has, h'] with hx e
    rwa [← e]
  · exact h'.mono (congrArg S.size)

theorem congr_right (h : RDom S x a) (h' : Ev (a = b)) : RDom S x b :=
  ⟨h.has, h.dom.congr_right h'⟩

theorem of_bd (h : Ev (S.Bd a x)) : RDom S x a :=
  ⟨h.mono (·.has), Dom.of_le (h.mono fun hx => by
    rw [Real.norm_of_nonneg (S.nonneg hx.has)]
    exact hx.le.trans (le_abs_self _))⟩

theorem of_const {C : ℝ} (h : Ev (S.Bd (C * |a|) x)) : RDom S x a :=
  (of_bd h).trans (Dom.refl.abs_left.const_mul C)

theorem exists_const (h : RDom S x a) : ∃ C : ℝ, 0 < C ∧ Ev (S.Bd (C * |a|) x) := by
  obtain ⟨c, hc⟩ := h.dom
  refine ⟨max 1 c, lt_of_lt_of_le zero_lt_one (le_max_left ..), ?_⟩
  evt [h.has, hc] with hx hc
  refine ⟨hx, ?_⟩
  rw [Real.norm_of_nonneg (S.nonneg hx)] at hc
  exact hc.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (abs_nonneg _))

theorem zero : RDom S 0 a :=
  of_const (C := 0) (Ev.all (by intro; rw [zero_mul]; exact S.bd_zero))

theorem add (hx : RDom S x a) (hy : RDom S y a) : RDom S (x + y) a :=
  (of_bd (a := S.size x + S.size y) (by
    evt [hx.has, hy.has] with xh yh
    exact (S.bd_size xh).add (S.bd_size yh))).trans (hx.dom.add hy.dom)

theorem smul {c : ℋ ℝ} (h : RDom S x a) (hc : ordinary.Dom c b) : RDom S (c • x) (b * a) :=
  (of_bd (a := |c| * S.size x) (h.has.mono fun hx => (S.bd_size hx).smul c)).trans
    (hc.abs_left.mul_real h.dom)

theorem smul_one {c : ℋ ℝ} (h : RDom S x a) (hc : ordinary.Dom c 1) : RDom S (c • x) a :=
  (h.smul hc).congr_right (Ev.all (one_mul _))

theorem const_smul (h : RDom S x a) (c : ℝ) : RDom S (c • x) a :=
  h.smul_one (Dom.const c)

theorem neg (h : RDom S x a) : RDom S (-x) a :=
  (h.const_smul (-1)).congr (Ev.all (neg_one_smul ..))

theorem sub (hx : RDom S x a) (hy : RDom S y a) : RDom S (x - y) a :=
  (hx.add hy.neg).congr (Ev.all (sub_eq_add_neg ..).symm)

/-- Transfer an internal homogeneous estimate. -/
theorem map_const {C : ℝ} {y : ℋ F} (h : RDom S x a)
    (he : Ev (S.Has x → T.Bd (C * S.size x) y)) : RDom T y a :=
  (of_bd (h.has.mp he)).trans (h.dom.const_mul C)

theorem map_le {y : ℋ F} (h : RDom S x a)
    (he : Ev (S.Has x → T.Bd (S.size x) y)) : RDom T y a :=
  (of_bd (h.has.mp he)).trans h.dom

theorem sum {ι : Type*} (s : Finset ι) {f : ℋ (ι → E)}
    (h : ∀ i ∈ s, RDom S (f i) a) : RDom S (∑ i ∈ s, f i) a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact zero.congr (Ev.all Finset.sum_empty.symm)
  | insert i s hi ih =>
    have hs := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    exact ((h i (Finset.mem_insert_self ..)).add hs).congr
      (Ev.all (Finset.sum_insert hi).symm)

theorem prod {y : ℋ F} (hx : RDom S x a) (hy : RDom T y a) :
    RDom (S.prod T) (x, y) a :=
  ⟨hx.has.and hy.has, hx.dom.add hy.dom⟩

theorem fst {z : ℋ (E × F)} (h : RDom (S.prod T) z a) : RDom S z.1 a :=
  h.map_le (Ev.all fun hz => ((S.prod T).bd_size hz).fst)

theorem snd {z : ℋ (E × F)} (h : RDom (S.prod T) z a) : RDom T z.2 a :=
  h.map_le (Ev.all fun hz => ((S.prod T).bd_size hz).snd)

variable {ι : Type} [Fintype ι] {f : ℋ (ι → E)}

theorem pi (h : ∀ i, RDom S (f i) a) : RDom (S.pi ι) f a :=
  ⟨Filter.eventually_all.mpr (fun i => (h i).has),
    Dom.sum (f := fun i => S.size (f i)) _ (fun i _ => (h i).dom)⟩

theorem app (h : RDom (S.pi ι) f a) (i : ℋ ι) : RDom S (f i) a :=
  h.map_le (Ev.all fun hf => ((S.pi ι).bd_size hf).apply i)

/-- Uniform internal bounds from tests on sequences. -/
theorem uniform {I : Type*} (S : ℋ (I → RawSpace E)) (f : ℋ (I → E))
    (a : ℋ (I → ℝ)) (p : ℋ (I → Prop))
    (h : ∀ i : ℋ I, Ev (p i) → RDom (S i) (f i) (a i)) :
    ∃ C : ℝ, 0 < C ∧ Ev (∀ i, p i → (S i).Bd (C * |a i|) (f i)) := by
  cases isEmpty_or_nonempty I
  · exact ⟨1, zero_lt_one, Ev.all fun i => isEmptyElim i⟩
  obtain ⟨c, ⟨b, hb⟩, hc⟩ := Dom.uniform
    (x := fun i => (S i).size (f i)) (a := a) (p := p) (G := ordinary)
    (fun i hi => (h i hi).dom)
  refine ⟨max 1 b, lt_of_lt_of_le zero_lt_one (le_max_left ..), Ev.forall_iff.mpr fun i =>
    Ev.imp_iff.mpr fun hi => ?_⟩
  evt [hb, hc, hi, (h i hi).has] with hb hc hi hf
  rw [abs_one, mul_one] at hb
  exact ⟨hf, (le_abs_self _).trans ((hc.2 i hi).trans (mul_le_mul_of_nonneg_right
    (((le_abs_self _).trans hb).trans (le_max_right ..)) (abs_nonneg _)))⟩

theorem uniform_std {I : Type*} (S : I → RawSpace E) (f : I → E)
    (a : I → ℝ) (p : I → Prop) (ha : ∀ i, p i → 0 ≤ a i)
    (h : ∀ i : ℋ I, Ev (p i) → RDom (S i) (f i) (a i)) :
    ∃ C : ℝ, 0 < C ∧ ∀ i, p i → (S i).Bd (C * a i) (f i) := by
  obtain ⟨c, hc, h⟩ := uniform S f a p h
  refine ⟨c, hc, fun i hi => ?_⟩
  simpa only [abs_of_nonneg (ha i hi)] using Ev.const_iff.mp h i hi

theorem has_std {S : RawSpace E} {x : E} (h : RDom S x a) : S.Has x :=
  Ev.const_iff.mp h.has

theorem el_iff (S : RawSpace E) (x : ℋ S.El) :
    RDom S x.val a ↔ ordinary.Dom x a :=
  ⟨fun h => Dom.of_norm h.dom, fun h => ⟨Ev.all x.has, h.norm⟩⟩

end RDom

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
