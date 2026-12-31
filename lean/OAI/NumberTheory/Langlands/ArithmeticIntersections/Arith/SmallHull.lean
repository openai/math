module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HullAPI
public import OAI.NumberTheory.Langlands.ExtensionRowFun
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TokenSize
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TokenRange
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Faithful
import OAI.NumberTheory.Langlands.TFun.StrictLift

/-!
# Filtering over small hulls

A strong small sub-arithmetic picked by `HullAPI`, eventually containing
any given token, with simultaneous requirements up to the given cardinality.

Also, a row functor defined over a small category eventually lifts on the nose.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open Set Cardinal Filter Function

structure SmallHull (R : Arith) (κ : Cardinal.{0}) where
  S : Arith
  full : Full S
  trimmed : Trimmed S
  size : S.SizeLE κ
  m : Map S R
  strong : m.Strong
  inj : Injective m.token
  lifts {T} (f : Map T R) (hf : f.Strong) (hs : range f.token ⊆ range m.token) :
    ∃ g : Map T S, g.Strong ∧ ∀ t, m.token (g.token t) = f.token t

attribute [instance] SmallHull.full SmallHull.trimmed

def hullFilter (R : Arith) (κ : Cardinal.{0}) : Filter (R.SmallHull κ) where
  sets := {p | ∃ s : Set R.Token, #s ≤ max κ ℵ₀ ∧
    ∀ h : R.SmallHull κ, s ⊆ range h.m.token → h ∈ p}
  univ_sets := ⟨∅, by simp, fun _ _ => trivial⟩
  sets_of_superset := fun ⟨s, hs, e⟩ hab => ⟨s, hs, fun h a => hab (e h a)⟩
  inter_sets := fun ⟨s, hs, e⟩ ⟨t, ht, f⟩ => ⟨s ∪ t,
    (mk_union_le _ _).trans (add_le_of_le (le_max_right ..) hs ht),
    fun h a => ⟨e h (subset_union_left.trans a), f h (subset_union_right.trans a)⟩⟩

namespace SmallHull

theorem neBot' (R : Arith) [Full R] [Trimmed R] [HullAPI] {κ}
    (hk : 𝔠 ≤ κ) (hp : κ ^ ℵ₀ = κ) : (R.hullFilter κ).NeBot := by
  refine Filter.neBot_iff.mpr fun w => ?_
  obtain hw : ∅ ∈ R.hullFilter κ := by rw [w]; trivial
  revert hw
  rintro ⟨s, hs, e⟩
  rw [max_eq_left (aleph0_lt_continuum.le.trans hk)] at hs
  obtain ⟨S, f, t, w, m, v, i, ss, l⟩ := HullAPI.hull R κ hk hp s hs
  exact e ⟨S, f, t, w, m, v, i, l⟩ ss

theorem neBot (R : Arith) [Full R] [Trimmed R] [HullAPI] {κ}
    (hk : LargeCard κ) : (R.hullFilter κ).NeBot :=
  neBot' R hk.continuum_lt.le hk.power_aleph0

variable {R : Arith} {κ : Cardinal.{0}}

theorem eventually_token (κ) (t : R.Token) :
    ∀ᶠ h in R.hullFilter κ, t ∈ range h.m.token :=
  ⟨{t}, by simp, fun _ e => e rfl⟩

theorem eventually_forall' {ι : Type} (hi : #ι ≤ max κ ℵ₀)
    {p : R.SmallHull κ → ι → Prop}
    (hp : ∀ i, ∀ᶠ h in R.hullFilter κ, p h i) :
    ∀ᶠ h in R.hullFilter κ, ∀ i, p h i := by
  change ∀ i, ∃ s : Set R.Token, #s ≤ max κ ℵ₀ ∧
    ∀ h, s ⊆ range (m h).token → p h i at hp
  choose s b e using hp
  exact ⟨⋃ i, s i, (mk_iUnion_le s).trans
    (mul_le_of_le (le_max_right ..) hi (ciSup_le' b)),
    fun h a i => e i h ((subset_iUnion s i).trans a)⟩

theorem eventually_forall {ι : Type} (hi : #ι ≤ κ)
    {p : R.SmallHull κ → ι → Prop}
    (hp : ∀ i, ∀ᶠ h in R.hullFilter κ, p h i) :
    ∀ᶠ h in R.hullFilter κ, ∀ i, p h i :=
  eventually_forall' (le_max_of_le_left hi) hp

theorem eventually_bundle (κ) (A : R.Bundle) :
    ∀ᶠ h in R.hullFilter κ, A ∈ range h.m.bundle :=
  (eventually_token κ A.token).mono fun h => (h.m.bundle_mem_range_iff A).mpr

theorem eventually_lift_tokens {T : Arith} (ht : T.SizeLE κ)
    (f : Map T R) (hf : f.Strong) :
    ∀ᶠ h in R.hullFilter κ, ∃ g : Map T h.S,
      g.Strong ∧ ∀ t, h.m.token (g.token t) = f.token t := by
  have ht' : T.SizeLE (max κ ℵ₀) :=
    ⟨⟨le_max_of_le_left ht.c.obj, fun _ _ => le_max_of_le_left (ht.c.mor ..)⟩,
      ⟨le_max_of_le_left ht.g.obj, fun _ _ => le_max_of_le_left (ht.g.mor ..)⟩⟩
  have hm : ∀ᶠ h in R.hullFilter κ, ∀ t, f.token t ∈ range h.m.token :=
    eventually_forall' (ht'.token (le_max_right ..)) fun _ => eventually_token ..
  filter_upwards [hm] with h e
  exact h.lifts f hf (range_subset_iff.mpr e)

variable (h : R.SmallHull κ)
open scoped Ac

theorem faithful : h.m.bundleT.Faithful :=
  fun {X Y f g} => @Map.faithfulC _ _ h.m (h.S.obj X) (h.S.obj Y) f g

theorem lift_arr {X Y : h.S.B} (f : Mor (h.m.bundleT X) (h.m.bundleT Y))
    (hf : Token.arr .c (R.obj.map f) ∈ range h.m.token) :
    ∃ g : Mor X Y, h.m.bundleT.map g = f :=
  (h.m.arr_mem_range_iff h.inj .c (R.obj.map f)).mp hf

private theorem lift_mul {X Y Z : h.S.B}
    (i : IsoA (h.m.bundleT X ⊗ₒ h.m.bundleT Y) (h.m.bundleT Z))
    (hi : Token.mul .c (R.obj.iso i) ∈ range h.m.token) :
    ∃ j : IsoA (X ⊗ₒ Y) Z, (h.m.bundleT.mul X Y).trans (h.m.bundleT.iso j) = i := by
  obtain ⟨j, e⟩ := (h.m.mul_mem_range_iff h.inj .c (R.obj.iso i)).mp hi
  have e' := congrArg IsoA.hom e
  exact ⟨isoObj j, IsoA.ext e'⟩

private theorem lift_unit {X : h.S.B}
    (i : IsoA (tUnit _) (h.m.bundleT X))
    (hi : Token.unit .c (R.obj.iso i) ∈ range h.m.token) :
    ∃ j : IsoA (tUnit _) X, h.m.bundleT.unit.trans (h.m.bundleT.iso j) = i := by
  obtain ⟨j, e⟩ := (h.m.unit_mem_range_iff h.inj .c (R.obj.iso i)).mp hi
  have e' := congrArg IsoA.hom e
  exact ⟨isoObj j, IsoA.ext e'⟩

theorem lift_iso {X Y : h.S.B} (i : IsoA (h.m.bundleT X) (h.m.bundleT Y))
    (hi : Token.arr .c (R.obj.map i.hom) ∈ range h.m.token)
    (hj : Token.arr .c (R.obj.map i.inv) ∈ range h.m.token) :
    ∃ j : IsoA X Y, h.m.bundleT.iso j = i := by
  obtain ⟨f, e⟩ := h.lift_arr i.hom hi
  obtain ⟨g, d⟩ := h.lift_arr i.inv hj
  exact ⟨⟨f, g, h.faithful (by simp [e, d]), h.faithful (by simp [d, e])⟩, IsoA.ext e⟩

variable {C : Ac.{0}} [Tensor C]

theorem eventually_tFun (hc : C.SizeLE κ) (F : TFun C R.B) :
    ∀ᶠ h in R.hullFilter κ, ∃ K, TFun.seq K h.m.bundleT = F := by
  have ho : ∀ᶠ h in R.hullFilter κ, ∀ X, F X ∈ range h.m.bundle :=
    eventually_forall hc.obj fun _ => eventually_bundle ..
  have ha : ∀ᶠ h in R.hullFilter κ, ∀ X Y (f : Mor X Y),
      Token.arr .c (R.obj.map (F.map f)) ∈ range h.m.token :=
    eventually_forall hc.obj fun X => eventually_forall hc.obj fun Y =>
      eventually_forall (hc.mor X Y) fun _ => eventually_token ..
  have hm : ∀ᶠ h in R.hullFilter κ, ∀ X Y,
      Token.mul .c (R.obj.iso (F.mul X Y)) ∈ range h.m.token :=
    eventually_forall hc.obj fun _ => eventually_forall hc.obj fun _ => eventually_token ..
  filter_upwards [ho, ha, hm, eventually_token κ (.unit .c (R.obj.iso F.unit))]
    with h ho ha hm hu
  exact TFun.strict_lift h.faithful F
    (fun f => Token.arr .c (R.obj.map f) ∈ range h.m.token)
    (fun i => Token.mul .c (R.obj.iso i) ∈ range h.m.token)
    (fun i => Token.unit .c (R.obj.iso i) ∈ range h.m.token)
    ho (fun f => h.lift_arr f) (fun i => h.lift_mul i) (fun i => h.lift_unit i)
    (fun f => ha _ _ f) hm hu

variable [Rows C]

private theorem ext {F G : RowFun C R.B} (e : F.toTFun = G.toTFun) : F = G := by
  have k := F.grade_unique_bdl G
  cases F; cases G
  cases e; cases k
  rfl

theorem eventually_rowFun (hc : C.SizeLE κ) (F : RowFun C R.B) :
    ∀ᶠ h in R.hullFilter κ, ∃ K, RowFun.seq K h.m.bundleR = F := by
  filter_upwards [eventually_tFun hc F.toTFun] with h e
  obtain ⟨K, hK⟩ := e
  refine ⟨K.toBundleR ?_, ext hK⟩
  intro A
  rw [← h.m.rank_eq]
  change R.rank (R.gen ((K.seq h.m.bundleT) A.obj)) = _
  rw [hK]
  exact F.row_dim A

end SmallHull
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
