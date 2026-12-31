module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Away
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.Order.Filter.Basic

/-!
# Accessibility via the filter of views

A view only sees an injective subalgebra. "Eventually": whenever it sees
a particular set of parameters of size at most continuum.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms
open CategoryTheory Sites Cardinal Filter

variable {k : Type} [Field k] {R S : CommAlgCat.{0} k}


structure Oculus (R : CommAlgCat.{0} k) where
  A : CommAlgCat.{0} k
  f : A ⟶ R
  inj : Function.Injective f

def views (R : CommAlgCat.{0} k) : Filter (Oculus R) where
  sets := {s | ∃ t : Set R, #t ≤ 𝔠 ∧ ∀ v : Oculus R, t ⊆ Set.range v.f → v ∈ s}
  univ_sets := ⟨∅, by simp, by simp⟩
  sets_of_superset := by
    rintro _ _ ⟨_,ht,H⟩ i
    exact ⟨_,ht,fun v h => i (H v h)⟩
  inter_sets := by
    rintro _ _ ⟨x,hx,H⟩ ⟨y,hy,J⟩
    exact ⟨x ∪ y, (mk_union_le _ _).trans ((add_le_add hx hy).trans (by simp)),
      fun v h => ⟨H v (Set.union_subset_iff.mp h).1, J v (Set.union_subset_iff.mp h).2⟩⟩

namespace Oculus

lemma event_iff {P : Oculus R → Prop} :
    (∀ᶠ v in views R, P v) ↔ ∃ t : Set R, #t ≤ 𝔠 ∧ ∀ v, t ⊆ Set.range v.f → P v := Iff.rfl

variable {ι : Type}

lemma many {P : ι → Oculus R → Prop} (hi : #ι ≤ 𝔠) (h : ∀ i, ∀ᶠ v in views R, P i v) :
    ∀ᶠ v in views R, ∀ i, P i v := by
  simp only [event_iff] at h ⊢
  choose t ht H using h
  exact ⟨⋃ i, t i, (mk_iUnion_le t).trans
    ((mul_le_mul' hi (ciSup_le' ht)).trans (by simp)),
    fun v hv i => H i v ((Set.subset_iUnion _ i).trans hv)⟩

lemma countably [Countable ι] {P : ι → Oculus R → Prop}
    (h : ∀ i, ∀ᶠ v in views R, P i v) : ∀ᶠ v in views R, ∀ i, P i v :=
  many (mk_le_aleph0.trans aleph0_le_continuum) h

lemma reflect_subset (t : Set R) (ht : #t ≤ 𝔠) :
    ∀ᶠ v in views R, t ⊆ Set.range v.f := event_iff.mpr ⟨_,ht,fun _ => id⟩

lemma sees (x : R) : ∀ᶠ v in views R, ∃ y, v.f y = x := by
  simpa only [Set.singleton_subset_iff, Set.mem_range] using reflect_subset {x} (mk_le_aleph0.trans aleph0_le_continuum)

lemma sees_family (hi : #ι ≤ 𝔠) (x : ι → R) :
    ∀ᶠ v in views R, ∃ y : ι → v.A, ∀ i, v.f (y i) = x i := by
  filter_upwards [many hi (fun i => sees (x i))] with v h
  exact Classical.skolem.mp h

lemma sees_count [Countable ι] (x : ι → R) :
    ∀ᶠ v in views R, ∃ y : ι → v.A, ∀ i, v.f (y i) = x i :=
  sees_family (mk_le_aleph0.trans aleph0_le_continuum) _

lemma sees_unit {x : R} (hx : IsUnit x) :
    ∀ᶠ v in views R, ∀ y, v.f y = x → IsUnit y := by
  obtain ⟨z,hz⟩ := isUnit_iff_exists_inv.mp hx
  filter_upwards [sees z]
  rintro v ⟨t,rfl⟩ y rfl
  exact isUnit_iff_exists_inv.mpr ⟨t,v.inj <| by simpa using hz⟩

lemma sees_span [Finite ι] (x : ι → R) (hx : Ideal.span (Set.range x) = ⊤) :
    ∀ᶠ v in views R, ∀ y : ι → v.A, (∀ i, v.f (y i) = x i) →
      Ideal.span (Set.range y) = ⊤ := by
  let := Fintype.ofFinite ι
  rw [Ideal.eq_top_iff_one, Ideal.mem_span_range_iff_exists_fun] at hx
  obtain ⟨a,ha⟩ := hx
  filter_upwards [sees_count a]
  rintro v ⟨b,hb⟩ y h
  rw [Ideal.eq_top_iff_one, Ideal.mem_span_range_iff_exists_fun]
  exact ⟨b,v.inj <| by simpa [hb, h] using ha⟩


/-- Equivariant certificate for a localization. Test denominators arise on the same
index type on both sides. -/
structure Fractions {I : Type} (g : R ⟶ S) (d : I → R) : Prop where
  unit (i) : IsUnit (g (d i))
  cover (z : S) : ∃ x i, z * g (d i) = g x
  zero (x) : g x = 0 → ∃ i, d i * x = 0

variable {I : Type} {g : R ⟶ S} {d : I → R}

lemma Fractions.injective (h : Fractions g d)
    (v : Oculus R) {T : CommAlgCat.{0} k} {g' : v.A ⟶ T} {d'} (h' : Fractions g' d')
    (f : T ⟶ S) (comm : g' ≫ f = v.f ≫ g) (e : ∀ i, v.f (d' i) = d i) :
    Function.Injective f := by
  apply (injective_iff_map_eq_zero f.hom).mpr
  intro z hz
  obtain ⟨x,i,ex⟩ := h'.cover z
  have e0 : g (v.f x) = 0 :=
    (ConcreteCategory.congr_hom comm.symm x).trans <| by
      change f (g' x) = _
      rw [← ex, map_mul, show f z = 0 from hz, zero_mul]
  obtain ⟨j,ej⟩ := h.zero _ e0
  have e1 : d' j * x = 0 := v.inj (by rw [map_mul, e, ej, map_zero])
  apply (h'.unit i).mul_right_cancel
  rw [zero_mul, ex]
  apply (h'.unit j).mul_left_cancel
  rw [mul_zero, ← map_mul, e1, map_zero]

lemma localize (h : Fractions g d) {P : Oculus S → Prop} (hp : ∀ᶠ w in views S, P w) :
    ∀ᶠ v in views R, ∀ (w : Oculus S) (g' : v.A ⟶ w.A) (d'), Fractions g' d' →
      g' ≫ w.f = v.f ≫ g → (∀ i, v.f (d' i) = d i) → P w := by
  obtain ⟨X,hX,H⟩ := event_iff.mp hp
  choose x i e using h.cover
  filter_upwards [many hX (fun z : X => sees (x z.val))] with v hv w g' d' h' comm ed
  apply H
  intro z hz
  obtain ⟨b,hb⟩ := hv ⟨z,hz⟩
  obtain ⟨c,hc⟩ := (h'.unit (i z)).dvd (a := g' b)
  have e' a : w.f (g' a) = g (v.f a) := ConcreteCategory.congr_hom comm a
  refine ⟨c,(h.unit (i z)).mul_left_cancel ?_⟩
  rw [mul_comm _ z, e, ← ed, ← e', ← map_mul, ← hc, e', hb]

lemma away_fractions (x : R) : Fractions (toAway R x) (x ^ · : ℕ → R) where
  unit i := by rw [map_pow]; exact (toAway_unit R x).pow i
  cover z := by
    obtain ⟨i,a,e⟩ := IsLocalization.Away.surj x (S := Localization.Away x) z
    exact ⟨a,i,by rw [map_pow]; exact e⟩
  zero a h := by
    obtain ⟨⟨_,⟨n,rfl⟩⟩,e⟩ :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers x) (Localization.Away x) _).mp h
    exact ⟨n,e⟩

@[implicit_reducible] def localView (v : Oculus R) (a : v.A) {x} (h : v.f a = x) : Oculus (away R x) where
  A := away _ a
  f := (principal_toAway _ a).lift (v.f ≫ toAway R x)
    (show IsUnit (toAway R x (v.f a)) by rw [h]; exact toAway_unit ..)
  inj := (away_fractions x).injective v (away_fractions a) _
    ((principal_toAway _ a).comp_lift ..) (fun _ => by rw [map_pow,h])

lemma localView_comm (v : Oculus R) (a : v.A) {x} (h : v.f a = x) :
    toAway _ a ≫ (v.localView a h).f = v.f ≫ toAway R x :=
  (principal_toAway _ a).comp_lift _
    (show IsUnit (toAway R x (v.f a)) by rw [h]; exact toAway_unit ..)

lemma localizing {x : R} {P : Oculus (away R x) → Prop} (hp : ∀ᶠ w in views _, P w) :
    ∀ᶠ v in views R, ∀ (a : v.A) (h : v.f a = x), P (v.localView a h) := by
  filter_upwards [localize (away_fractions x) hp] with v hv a h
  exact hv _ (toAway v.A a) _ (away_fractions a) (localView_comm ..)
    (fun _ => by rw [map_pow,h])

end Oculus
end OAI.NumberTheory.Langlands.FundamentalCurve.Forms
