module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Tests.Cells

/-!
# K-projectivity of semifree complexes

Hom from such a complex takes pointwise quasi-isomorphisms to quasi-isomorphisms.
We use the elementwise criterion "the cone is acyclic".
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Layers.Tests
open BSDSpec.Laurent.Layers.Unwire
open HomologicalComplex Function

universe u v
variable {J : Type u} [Category.{0} J] {R : Type} [CommRing R]

section Criterion

variable {K L : CochainComplex (ModuleCat.{v} R) ℤ} (f : K ⟶ L)

lemma quasi_iff : QuasiIso f ↔ ∀ i, Bijective (homologyMap f i) := by
  simp only [quasiIso_iff, quasiIsoAt_iff_isIso_homologyMap,
    ConcreteCategory.isIso_iff_bijective]

lemma cone_criterion : QuasiIso f ↔
    ∀ (n m i j : ℤ), n+1=m → m+1=i → i+1=j →
    ∀ (b : K.X i) (c : L.X m), K.d i j b = 0 → L.d m i c = f.f i b →
    ∃ (x : K.X m) (y : L.X n), K.d m i x = b ∧ f.f m x - L.d n m y = c := by
  rw [quasi_iff]
  constructor
  · rintro hf n m _ _ hm rfl rfl b c hb hc
    have z : K.cls _ b hb = 0 := by
      apply (hf _).1
      rw [CochainComplex.homologyMap_cls, map_zero]
      exact (L.cls_eq_zero_iff' _ m rfl ..).2 ⟨c, hc⟩
    obtain ⟨x, hx⟩ := (K.cls_eq_zero_iff' _ m rfl ..).1 z
    have hr : L.d m (m+1) (c - f.f m x) = 0 := by
      rw [map_sub, hc, CochainComplex.d_f_apply, hx, sub_self]
    obtain ⟨w, hw⟩ := (hf m).2 (L.cls m _ hr)
    obtain ⟨v, hv, rfl⟩ := K.exists_cls m w
    rw [CochainComplex.homologyMap_cls] at hw
    obtain ⟨y, hy⟩ := (L.cls_eq_iff' _ _ _ _ hm).1 hw
    refine ⟨x + v, y, by rw [map_add, hx, hv, add_zero], ?_⟩
    rw [map_add, hy]
    abel
  · intro lift i
    constructor
    · rw [injective_iff_map_eq_zero]
      intro w hw
      obtain ⟨b, hb, rfl⟩ := K.exists_cls i w
      rw [CochainComplex.homologyMap_cls, L.cls_eq_zero_iff] at hw
      obtain ⟨c, hc⟩ := hw
      obtain ⟨x, _, hx, -⟩ := lift _ _ _ _ (sub_add_cancel ..) (sub_add_cancel ..) rfl b c hb hc
      exact (K.cls_eq_zero_iff i b hb).2 ⟨x, hx⟩
    · intro w
      obtain ⟨c, hc, rfl⟩ := L.exists_cls i w
      obtain ⟨x, y, hx, hxy⟩ := lift _ i _ _ (sub_add_cancel ..) rfl rfl 0 c
        (map_zero _) (by rw [hc, map_zero])
      refine ⟨K.cls i x hx, ?_⟩
      rw [CochainComplex.homologyMap_cls, L.cls_eq_iff]
      exact ⟨y, by rw [← hxy, sub_sub_cancel]⟩

end Criterion

namespace Cells
variable
  {P Q : Chain J R} {X Y : Big.{u,v} J R}
  {i j n m : ℤ} {a b c : J}

/-- (Shifted) cone differential. -/
def both (f : X ⟶ Y) (i : ℤ) :
    C P X m × C P Y n →+ C P X i × C P Y m where
  toFun z := (C.d i z.1, C.post f z.1 - C.d m z.2)
  map_zero' := by simp
  map_add' _ _ := by simp [add_sub_add_comm]

lemma both_eq (f : X ⟶ Y) (i : ℤ) (z : C P X m × C P Y n) :
    both f i z = (C.d i z.1, C.post f z.1 - C.d m z.2) := rfl

lemma both_both (f : X ⟶ Y) (i j : ℤ) (z : C P X m × C P Y n) :
    both f j (both f i z) = 0 := by
  simp [both_eq, C.d_post, C.dd]

variable (B : Cells P) (free : B.Semifree)

def fil (k : ℕ) : Submodule R (C P X m × C P Y n) :=
  (B.N (B.low k)).prod (B.N (B.low k))

lemma ev_post (f : X ⟶ Y) (s : B.Slots) (x : C P X n) :
    B.ev s (C.post f x) = ap f _ (B.ev s x) := rfl

include free
lemma both_fil (f : X ⟶ Y) (i : ℤ) (k : ℕ)
    {z : C P X m × C P Y n} (hz : z ∈ B.fil k) : both f i z ∈ B.fil k := by
  rw [both_eq]
  have hi := B.ideal_low free k
  refine ⟨B.d_N hi _ hz.1, (B.N _).sub_mem ?_ (B.d_N hi _ hz.2)⟩
  intro s hs; rw [ev_post, hz.1 s hs, map_zero]

/-- A cone cocycle vanishing below rank k. Modulo the next filtration step,
it is a boundary. Indeed apply the cone criterion pointwise in rank k. -/
lemma lift_fil {f : X ⟶ Y} (hf : QE f)
    (hm : n+1=m) (hi : m+1=i) (hj : i+1=j)
    (k : ℕ) (z : C P X i × C P Y m) (hz : z ∈ B.fil k) (hd : both f j z = 0) :
    ∃ w : C P X m × C P Y n, w ∈ B.fil k ∧ z - both f i w ∈ B.fil (k+1) := by
  have hb : C.d j z.1 = 0 := congrArg Prod.fst hd
  have hc : C.d i z.2 = C.post f z.1 := (sub_eq_zero.mp (congrArg Prod.snd hd)).symm
  have step (s : B.Slots) (hs : s ∈ B.low (k+1)) :
      ∃ (x : T X (s.i+m) s.a) (y : T Y (s.i+n) s.a),
        δ X _ _ x = B.ev s z.1 ∧
        ap f _ x - δ Y _ _ y = B.ev s z.2 ∧
        (s ∈ B.low k → x = 0 ∧ y = 0) := by
    by_cases h : s ∈ B.low k
    · refine ⟨0, 0, ?_, ?_, fun _ => ⟨rfl,rfl⟩⟩
      · rw [hz.1 s h, map_zero]
      · rw [hz.2 s h, map_zero, map_zero, sub_zero]
    have hl := B.lower_low free (Nat.lt_succ_iff.mp hs)
    have h₁ := B.ev_d hj s (B.N_anti hl hz.1)
    have h₂ := B.ev_d hi s (B.N_anti hl hz.2)
    rw [hb, map_zero] at h₁
    rw [hc, ev_post] at h₂
    obtain ⟨x,y,hx,hy⟩ := (cone_criterion _).mp (hf s.a)
      (s.i+n) (s.i+m) (s.i+i) (s.i+j) (by omega) (by omega) (by omega)
      _ _ h₁.symm h₂.symm
    exact ⟨x,y,hx,hy,fun g => (h g).elim⟩
  choose! x y hx hy hxy using step
  have hx' : B.assign x ∈ B.N (B.low k) := by
    intro s hs; rw [ev_assign]; exact (hxy s (Nat.lt_succ_of_lt hs) hs).1
  have hy' : B.assign y ∈ B.N (B.low k) := by
    intro s hs; rw [ev_assign]; exact (hxy s (Nat.lt_succ_of_lt hs) hs).2
  refine ⟨(B.assign x, B.assign y), ⟨hx',hy'⟩,
    B.sub_N.mpr (fun s hs => ?_), B.sub_N.mpr (fun s hs => ?_)⟩
  · have hl := B.lower_low free (Nat.lt_succ_iff.mp hs)
    simp only [both_eq]
    rw [B.ev_d hi s (B.N_anti hl hx'), ev_assign, hx s hs]
  · have hl := B.lower_low free (Nat.lt_succ_iff.mp hs)
    simp only [both_eq]
    rw [map_sub, ev_post, B.ev_d hm s (B.N_anti hl hy'), ev_assign, ev_assign, hy s hs]

omit free in
lemma series {A : Type*} (p : ℕ → A → Prop) (step : ℕ → A → A → Prop)
    (zero : ∃ x, p 0 x) (succ : ∀ k x, p k x → ∃ y, p (k+1) y ∧ step k x y) :
    ∃ f : ℕ → A, (∀ k, p k (f k)) ∧ ∀ k, step k (f k) (f (k+1)) := by
  obtain ⟨x, hx⟩ := zero
  choose g hg hg' using succ
  let f (k : ℕ) : {x // p k x} :=
    Nat.rec (motive := fun k => {x // p k x}) ⟨x,hx⟩
      (fun l y => ⟨g l y y.2, hg l y y.2⟩) k
  exact ⟨fun k => f k, fun k => (f k).2, fun k => hg' k (f k) (f k).2⟩

/-- Iterate the correction. -/
lemma lift_both {f : X ⟶ Y} (hf : QE f)
    (hm : n+1=m) (hi : m+1=i) (hj : i+1=j)
    (z : C P X i × C P Y m) (hd : both f j z = 0) :
    ∃ w : C P X m × C P Y n, both f i w = z := by
  obtain ⟨w, hw, hs⟩ := series
    (fun k (w : C P X m × C P Y n) => z - both f i w ∈ B.fil k)
    (fun k u v => v - u ∈ B.fil k)
    ⟨0, fun s h => (Nat.not_lt_zero _ h).elim, fun s h => (Nat.not_lt_zero _ h).elim⟩ (by
      intro k w hw
      obtain ⟨t,ht,ht'⟩ := B.lift_fil free hf hm hi hj k _ hw
        (by rw [map_sub, hd, both_both, sub_self])
      exact ⟨w+t, by rwa [map_add, ← sub_sub], by simpa using ht⟩)
  obtain ⟨x,hx⟩ := B.limit (fun k => (w k).1) (fun k => (hs k).1)
  obtain ⟨y,hy⟩ := B.limit (fun k => (w k).2) (fun k => (hs k).2)
  have hall (k) : z - both f i (x,y) ∈ B.fil k := by
    have h : (x,y) - w k ∈ B.fil k := ⟨hx k, hy k⟩
    simpa using sub_mem (hw k) (B.both_fil free f i k h)
  refine ⟨(x,y), Eq.symm (Prod.ext (B.ext fun s => ?_) (B.ext fun s => ?_))⟩
  · exact B.sub_N.mp (hall (B.rank s + 1)).1 s (Nat.lt_succ_self _)
  · exact B.sub_N.mp (hall (B.rank s + 1)).2 s (Nat.lt_succ_self _)

/-- K-projectivity. -/
theorem kproj {f : X ⟶ Y} (hf : QE f) : QuasiIso (mapsPost P f) := by
  rw [cone_criterion]
  intro n m i j hm hi hj b c hb hc
  obtain ⟨w,hw⟩ := B.lift_both free hf hm hi hj (b,c) (Prod.ext hb (sub_eq_zero.mpr hc.symm))
  exact ⟨w.1, w.2, congrArg Prod.fst hw, congrArg Prod.snd hw⟩

lemma bij_post {U V : Chain J R} {f : U ⟶ V} (hf : QE f) :
    Bijective (post (P := P) f) :=
  (quasi_iff _).mp (B.kproj free hf) 0

end Cells

end BSD.P3.Layers.Tests

end OAI.NumberTheory.BirchSwinnertonDyer
