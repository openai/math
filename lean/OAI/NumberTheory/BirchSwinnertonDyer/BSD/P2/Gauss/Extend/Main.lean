module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.Extend.Histogram


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.Extend

open CategoryTheory Limits MonoidalCategory SharedCat Format
open scoped Classical

universe u v

-- Uniform blocks of assumptions in this proof.

variable {d : Type} {C : Type u} [Category.{v} C] [Abelian C] [Linear ℚ C]
    [Length C] [MonoidalCategory C] [SymmetricCategory C] [TensorExact C]
    [Length.Multiplicative C]
variable {p : SVal d} {I J : Type} {F : Format (Point d) I} {G : Format (Point d) J}
  {Y Z U V : C} {s t : Finset (Point d)}
  {x y z : Term d C} {q : Term d C → ℝ} {a b c r k : ℝ}

open Filter Topology

def both (s : Finset (Point d)) := ({e,0} : Finset (Point d)) ∪ s

lemma both_ok (s : Finset (Point d)) : OK (both s) := by simp [both,OK]

theorem all_points (hp : Regular p) (safe : ∀ X : C, Safe p X) :
    ∃ q : Term d C → ℝ, Core p q ∧ (∀ x y, q (x*y) = q x * q y) ∧
      ∀ t, OK t → Quasi q t (toll p t Bool) := by
  have ex (s : Finset (Point d)) :
      ∃ k, ∃ g : Term d C → ℝ, 0 ≤ k ∧ g ≤ cost p ∧ Minimal (Good p (both s) k) g := by
    obtain ⟨k,hk,h⟩ := hp.bound (both s)
    have pos := zero_le_one.trans hk
    obtain ⟨g,m⟩ := minimal_good (good_cost hp.toScalar safe (both_ok s) h pos)
    exact ⟨_,g,by positivity,m⟩
  choose k g pos bound m using ex
  let l : Ultrafilter (Finset (Point d)) := .of atTop
  have sub (t : Finset (Point d)) : ∀ᶠ s in l, t ⊆ both s :=
    Ultrafilter.of_le _ ((eventually_ge_atTop t).mono fun _ le =>
      Finset.Subset.trans le Finset.subset_union_right)
  have ev (x : Term d C) : ∀ᶠ s in l, Here (both s) x := by
    obtain ⟨t,h⟩ := here_somewhere x
    exact (sub t).mono fun _ => h.mono
  have bx (x) : ∃ a ∈ Set.Icc 0 (cost p x), Tendsto (g · x) l (𝓝 a) :=
    isCompact_Icc.ultrafilter_le_nhds (l.map (g · x))
      (le_principal_iff.mpr (show ∀ᶠ s in l, g s x ∈ Set.Icc 0 (cost p x)
        from Eventually.of_forall fun s => ⟨(m s).1.nonneg _,bound s x⟩))
  choose q hq lim using bx
  have mul (x y) : q (x*y) = q x * q y :=
    tendsto_nhds_unique_of_eventuallyEq (lim _) ((lim x).mul (lim y))
      ((ev y).mono fun s e => multiplicative hp.toScalar (m s) (pos s) e x)
  refine ⟨q,⟨fun x => (hq x).1,
    fun h => le_of_tendsto_of_tendsto' (lim _) (lim _) (fun s => (m s).1.yields h),
    fun {x} _ h => tendsto_nhds_unique_of_eventuallyEq (lim x) tendsto_const_nhds
      ((ev x).mono fun s e => (m s).1.price e h),
    fun x y => (mul x y).le⟩,mul,?_⟩
  intro t ht x y z e
  exact le_of_tendsto_of_tendsto (lim z) (((lim x).max (lim y)).const_mul _)
    ((sub t).mono fun s le => sharp hp.toScalar (m s).1 ht le
      (homogeneous hp.toScalar (m s) (pos s)) (pos s) e)

/-- Rank criterion in the factorization form of `Safe`. For the form
via subobjects, see also `Safe.criterion`, `Safe.of_criterion` in
[the subobject criterion](../Criterion.lean). -/
theorem criterion (hp : Regular p) :
    (∃ w : AVal d C, Extension p w) ↔ ∀ X : C, Safe p X := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨_,w⟩; exact w.safe
  obtain ⟨q,c,mul,add⟩ := all_points hp h
  refine ⟨fun _ F _ _ A => q (term F A), ⟨fun _ _ _ _ _ => c.price (.mk ..),
    fun h => c.yields (.gets h), fun s => ?_, fun F G _ _ _ _ A B =>
      mul (term F A) (term G B)⟩⟩
  exact ⟨_,toll_one hp.toScalar (both_ok s), fun _ hf _ _ _ _ => add _ (both_ok s)
    (.mk (fun _ i => Finset.mem_union_right _ (hf i)) ..)⟩

theorem extension [Fintype d] (hp : Geometric p) (safe : ∀ X : C, Safe p X) :
    ∃ T : TensorFun d C, T.p = p := by
  obtain ⟨w,h⟩ := (criterion hp.regular).mpr safe
  exact ⟨{
    p := p
    geom := hp
    climate := hp.climate
    size := fun f => rk f
    size_eq := fun _ => rfl
    val := w
    scalar := h.scalar
    restrict := h.restrict
    mul := h.mul
    add := h.add }, rfl⟩

theorem exists_tensorFun (h : Gaussian C) (d : Type) [Fintype d] [Nonempty d] :
    Nonempty (TensorFun d C) := by
  obtain ⟨_,hp,_,safe⟩ := h d
  obtain ⟨T,_⟩ := extension hp safe
  exact ⟨T⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.Extend
