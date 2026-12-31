module

public import OAI.NumberTheory.Langlands.BlochKato.Price.UltraAPI
import OAI.NumberTheory.Langlands.BlochKato.Price.BaseOps

/-!
# Working with ultralimit representatives
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

namespace Ultra

open Filter Topology
open scoped Classical

variable {k I J : Type} [NormedField k] [IsUltrametricDist k]
  {s : Set I} {U : Ultrafilter J} {C : J → Room k s}
  {x y : ∀ j, (C j).V}

namespace Sketch

variable {D : Base (o k) k s} (L : Sketch U C D) {v w : D.V}

theorem sum {A : Type} (p : Finset A) {x : A → ∀ j, (C j).V} {v : A → D.V}
    (h : ∀ i ∈ p, L.rep (x i) (v i)) :
    L.rep (fun j => ∑ i ∈ p, x i j) (∑ i ∈ p, v i) := by
  induction p using Finset.induction_on with
  | empty => simp; exact L.zero
  | @insert i p hi ih =>
    simp only [Finset.sum_insert hi]
    exact L.add (h i (by simp)) (ih fun t ht => h t (by simp [ht]))

theorem unique (h : L.rep x v) (g : L.rep x w) : v = w :=
  (L.eq h g).mpr (Eventually.of_forall fun _ => rfl)

theorem op (h : L.rep x v) (p : Finset s) (a : ∀ j, (C j).toBase.Maps)
    {b : D.Maps} (ha : ∀ i, L.site i (fun j => a j i) = b i) :
    L.rep (fun j => (C j).toBase.op p (a j) (x j)) (D.op p b v) := by
  induction p using Finset.induction_on with
  | empty => simpa
  | @insert i p hi ih =>
    simp only [Base.op_insert _ hi, Module.End.mul_apply]
    rw [← ha]
    exact L.act ih _ _

end Sketch

namespace Outline

variable {D : Pre (o k) k s} (L : Outline U C D) {v w : D.V}

theorem mark (m : Mark I) : L.rep (fun j => (C j).toPre.mark m) (D.mark m) :=
  L.op L.unit _ _ (fun i => L.frame i _)

theorem label (m : Mark I) (hx : L.rep x v) :
    L.rep (fun j => (C j).toPre.label m (x j)) (D.label m v) :=
  L.tensor (L.mark m) hx

theorem pair (p : Finset I) (hx : L.rep x v) (hy : L.rep y w) :
    L.rep (fun j => (C j).toPre.pair p (x j) (y j)) (D.pair p v w) :=
  L.add (L.label _ hx) (L.label _ hy)

end Outline

end Ultra

end OAI.NumberTheory.Langlands.BlochKato.Price

/-!
# Coherence in the limit
-/

namespace OAI.NumberTheory.Langlands.BlochKato.Price

namespace Ultra

open Filter Topology
open scoped Classical

variable {k I J : Type} [NormedField k] [IsUltrametricDist k]
  {s : Set I} {U : Ultrafilter J} {C : J → Room k s}
  {x y : ∀ j, (C j).V}

namespace Sketch

variable {D : Base (o k) k s} (L : Sketch U C D) {v : D.V}

/-- Representatives have a fixed finite support. -/
def Local : Prop :=
  ∀ ⦃x v⦄, L.rep x v → ∃ q : Finset s, ∀ᶠ j in U, (C j).toBase.On q (x j)

variable (fin : L.Local)
include fin

theorem on (hx : L.rep x v) (p : Set s) : D.On p v ↔ ∀ᶠ j in U, (C j).toBase.On p (x j) := by
  have each (i : s) :
      D.act i (D.S i).e v = v ↔ ∀ᶠ j in U, (C j).act i ((C j).S i).e (x j) = x j := by
    rw [← L.e]
    exact L.eq (L.act hx _ _) hx
  refine ⟨?_, fun h i hi => (each i).mpr (h.mono fun _ a => a i hi)⟩
  intro h
  obtain ⟨q, hq⟩ := fin hx
  let r : Finset s := q.filter (· ∉ p)
  have hr : ∀ᶠ j in U, ∀ i : r, (C j).act i ((C j).S i).e (x j) = x j :=
    eventually_all.mpr fun i => (each _).mp (h _ (Finset.mem_filter.mp i.property).2)
  filter_upwards [hq, hr] with j hq hr i hi
  by_cases e : i ∈ q
  · exact hr ⟨i, Finset.mem_filter.mpr ⟨e, hi⟩⟩
  exact hq i e

omit fin in
private theorem maps (a : D.Maps) :
    ∃ b : ∀ j, (C j).toBase.Maps, a = fun i => L.site i (fun j => b j i) := by
  choose b hb using fun i => L.site_surj i (a i)
  exact ⟨fun j i => b i j, funext (fun i => (hb i).symm)⟩

theorem valid : D.Valid where
  localize v := by
    obtain ⟨_, h⟩ := L.repr v
    obtain ⟨p, hp⟩ := fin h
    exact ⟨p, (L.on fin h p).mpr hp⟩
  support i v := by
    obtain ⟨x, h⟩ := L.repr v
    choose e he he' using fun j => (C j).valid.support i (x j)
    exact ⟨L.site i e, (L.obj _ _).mpr (Eventually.of_forall he),
      (L.eq (L.act h i e) h).mpr (Eventually.of_forall he')⟩
  eu i := by
    rw [← L.e]
    exact (L.eq (L.act L.unit _ _) L.unit).mpr (Eventually.of_forall fun j => (C j).valid.eu i)
  nat i a b v w := by
    obtain ⟨a, rfl⟩ := L.site_surj i a
    obtain ⟨b, rfl⟩ := L.site_surj i b
    obtain ⟨_, x⟩ := L.repr v
    obtain ⟨_, y⟩ := L.repr w
    rw [← L.t]
    exact (L.eq (L.act (L.tensor x y) _ _) (L.tensor (L.act x _ _) (L.act y _ _))).mpr
      (Eventually.of_forall fun j => (C j).valid.nat ..)
  left p a {v} h := by
    obtain ⟨a, rfl⟩ := L.maps a
    obtain ⟨_, x⟩ := L.repr v
    refine (L.eq
      (L.op (L.tensor L.unit x) p (fun j i => ((C j).S i).L (a j i)) (fun i => L.L i _))
      (L.op x p a (fun _ => rfl))).mpr ?_
    filter_upwards [(L.on fin x p).mp h] using fun j => (C j).valid.left _ _
  right p a {v} h := by
    obtain ⟨a, rfl⟩ := L.maps a
    obtain ⟨_, x⟩ := L.repr v
    refine (L.eq
      (L.op (L.tensor x L.unit) p (fun j i => ((C j).S i).Rho (a j i)) (fun i => L.Rho i _))
      (L.op x p a (fun _ => rfl))).mpr ?_
    filter_upwards [(L.on fin x p).mp h] using fun j => (C j).valid.right _ _
  braid p a b {v w} hv hw := by
    obtain ⟨a, rfl⟩ := L.maps a
    obtain ⟨b, rfl⟩ := L.maps b
    obtain ⟨_, x⟩ := L.repr v
    obtain ⟨_, y⟩ := L.repr w
    refine (L.eq
      (L.op (L.tensor x y) p (fun j i => ((C j).S i).B (a j i) (b j i)) (fun i => L.B i _ _))
      (L.tensor (L.op y p b (fun _ => rfl)) (L.op x p a (fun _ => rfl)))).mpr ?_
    filter_upwards [(L.on fin x p).mp hv, (L.on fin y p).mp hw]
      using fun j => (C j).valid.braid _ _ _
  assoc p a b c {u v w} hu hv hw := by
    obtain ⟨a, rfl⟩ := L.maps a
    obtain ⟨b, rfl⟩ := L.maps b
    obtain ⟨c, rfl⟩ := L.maps c
    obtain ⟨_, x⟩ := L.repr u
    obtain ⟨_, y⟩ := L.repr v
    obtain ⟨_, z⟩ := L.repr w
    refine (L.eq
      (L.op (L.tensor (L.tensor x y) z) p (fun j i => ((C j).S i).A (a j i) (b j i) (c j i))
        (fun i => L.A i _ _ _))
      (L.tensor (L.op x p a (fun _ => rfl))
        (L.tensor (L.op y p b (fun _ => rfl)) (L.op z p c (fun _ => rfl))))).mpr ?_
    filter_upwards [(L.on fin x p).mp hu, (L.on fin y p).mp hv, (L.on fin z p).mp hw]
      using fun j => (C j).valid.assoc _ _ _ _

end Sketch
end Ultra

end OAI.NumberTheory.Langlands.BlochKato.Price
