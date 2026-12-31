module

public import OAI.NumberTheory.Langlands.AG.PerfectionScheme
public import OAI.NumberTheory.Langlands.AG.FlatDefs
import OAI.NumberTheory.Langlands.AG.Locally
import Mathlib.RingTheory.Flat.EquationalCriterion

/-!
# Flatness after perfection

Lift linear relations through perfection of a ring by possibly
taking p-power. Trivialize upstairs using flatness, descend.
-/

public section

namespace OAI.NumberTheory.Langlands.AG

open Langlands
open _root_.CategoryTheory Space Filter

variable {k : Type} [CommRing k] (p : ℕ) [Fact p.Prime] [ZeroCast k p]
  {A B A' B' : CommAlgCat.{0} k}

private def F (A : CommAlgCat.{0} k) (n : ℕ) : A →+* A := (pfrob A p) ^ n

private lemma F_app (n : ℕ) (a : A) : F p A n a = a ^ p ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_one]; rfl
  | succ n ih =>
    unfold F
    rw [pow_succ', RingHom.coe_mul, Function.comp_apply, ← F, ih, pfrob_apply, ← pow_mul, pow_succ]

variable {p}

lemma PerfectEquiv.lift_power {f : A ⟶ B} (h : PerfectEquiv p (Spec.map f))
    [PerfectRing B p] (b : B) : ∀ᶠ n : ℕ in atTop, b ^ (p ^ n) ∈ f.hom.range := by

  let P (x : B) := ∀ᶠ n in atTop, F p B n x ∈ f.hom.range
  have hf (x : A) : P (f.hom x) :=
    Eventually.of_forall (fun n => by rw [F_app, ← map_pow]; exact ⟨_, rfl⟩)
  let S : Subalgebra k B :=
    { carrier := {x | P x}
      add_mem' := fun hx hy => (hx.and hy).mono (fun n ⟨h₁,h₂⟩ => map_add (F p B n) _ _ ▸
        f.hom.range.add_mem h₁ h₂)
      mul_mem' := fun hx hy => (hx.and hy).mono (fun n ⟨h₁,h₂⟩ => map_mul (F p B n) _ _ ▸
        f.hom.range.mul_mem h₁ h₂)
      algebraMap_mem' := fun x => f.hom.commutes x ▸ hf _ }
  let C := CommAlgCat.of k S
  have : PerfectRing C p := by
    refine ⟨fun x y e => Subtype.ext ((pfrobEquiv B p).injective (congrArg Subtype.val e)),
      fun x => ?_⟩
    obtain ⟨y, hy⟩ := (pfrobEquiv B p).surjective x.val
    refine ⟨⟨y, eventually_atTop.mpr ?_⟩, Subtype.ext hy⟩
    obtain ⟨n, hn⟩ := eventually_atTop.mp x.property
    refine ⟨n+1, ?_⟩
    rintro (_|m) hm
    · omega
    · unfold F; rw [pow_succ, RingHom.coe_mul, Function.comp_apply]
      rw [show pfrob B p y = _ from hy]
      exact hn m (by omega)

  let g : A ⟶ C := CommAlgCat.ofHom (f.hom.codRestrict S hf)
  let i : C ⟶ B := CommAlgCat.ofHom S.val
  obtain ⟨r, hr⟩ := (h C).surjective g
  have e : r ≫ i = 𝟙 _ := (h B).injective (by
    change f ≫ r ≫ i = f ≫ 𝟙 _
    erw [← Category.assoc, show f ≫ r = _ from hr]; rfl)
  have pb : P b := by
    rw [show b = (r ≫ i).hom b from by rw [e]; rfl]
    exact (r.hom b).property
  simpa only [P, F_app] using pb

private lemma killed {f : A ⟶ B} (h : PerfectEquiv p (Spec.map f))
    {x : A} (e : f.hom x = 0) : ∃ n, F p A n x = 0 := by
  have hm (P : PrimeSpectrum A) : x ∈ P.asIdeal := by
    obtain ⟨z, rfl⟩ := (ptSpec A).surjective P
    obtain ⟨y, rfl⟩ := h.isHomeomorph.surjective z
    rw [ptSpec_ptMap]
    exact show f.hom x ∈ _ from e.symm ▸ Ideal.zero_mem _
  have hx : IsNilpotent x := by
    rw [← mem_nilradical, nilradical_eq_sInf, Ideal.mem_sInf]
    exact fun I h => hm ⟨I,h⟩
  obtain ⟨n, hn⟩ := hx
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt n (Fact.out : p.Prime).one_lt
  exact ⟨m, by rw [F_app]; exact pow_eq_zero_of_le hm.le hn⟩

private lemma Fmap (p : ℕ) [Fact p.Prime] [ZeroCast k p]
    (a : A ⟶ A') (n) (x) :
    F p A' n (a.hom x) = a.hom (F p A n x) := by rw [F_app, F_app, map_pow]

variable [PerfectRing A' p] [PerfectRing B' p] {f : A ⟶ B} {g : A' ⟶ B'}
  {a : A ⟶ A'} {b : B ⟶ B'}

private lemma lift_relation
    (ha : PerfectEquiv p (Spec.map a)) (hb : PerfectEquiv p (Spec.map b))
    (w : ∀ x, b.hom (f.hom x) = g.hom (a.hom x))
    {l : ℕ} {r : Fin l → A'} {s : Fin l → B'} (h : ∑ i, g.hom (r i) * s i = 0) :
    ∃ (n : ℕ) (r' : Fin l → A) (s' : Fin l → B),
      (∀ i, F p A' n (r i) = a.hom (r' i)) ∧
      (∀ i, F p B' n (s i) = b.hom (s' i)) ∧
      ∑ i, f.hom (r' i) * s' i = 0 := by
  obtain ⟨n, hr, hs⟩ := ((eventually_all.mpr (fun i => ha.lift_power (r i))).and
    (eventually_all.mpr (fun i => hb.lift_power (s i)))).exists
  simp only [← F_app, AlgHom.mem_range] at hr hs
  choose u hu using hr
  choose v hv using hs
  have rel : b.hom (∑ i, f.hom (u i) * v i) = 0 := by
    simpa only [map_sum, map_mul, w, hu, hv, Fmap, map_zero] using congrArg (F p B' n) h

  obtain ⟨m, hm⟩ := killed hb rel
  refine ⟨n + m, fun i => F p A m (u i), fun i => F p B m (v i), fun i => ?_, fun i => ?_, ?_⟩
  · rw [← Fmap, hu, F_app, F_app, F_app, pow_add, pow_mul]
  · rw [← Fmap, hv, F_app, F_app, F_app, pow_add, pow_mul]
  · simpa only [map_sum, map_mul, Fmap] using hm

private lemma Fbij (p : ℕ) [Fact p.Prime] [ZeroCast k p]
    (A : CommAlgCat.{0} k) [PerfectRing A p] (n) :
    Function.Bijective (F p A n) := by
  rw [F, RingHom.coe_pow]
  exact (pfrobEquiv A p).bijective.iterate n

private lemma flat_ring (ha : PerfectEquiv p (Spec.map a)) (hb : PerfectEquiv p (Spec.map b))
    (w : f ≫ b = a ≫ g) (hf : RingHom.Flat f.hom.toRingHom) :
    RingHom.Flat g.hom.toRingHom := by
  have w' (x) : b.hom (f.hom x) = g.hom (a.hom x) := congrArg (fun z => z.hom x) w
  let := f.hom.toRingHom.toAlgebra
  let := g.hom.toRingHom.toAlgebra
  refine Module.Flat.of_forall_isTrivialRelation (fun {l r s} h => ?_)
  obtain ⟨n, r', s', hr, hs, h'⟩ := lift_relation (r := r) (s := s) ha hb w' h
  obtain ⟨m, t', y', e, e'⟩ :=
    Module.Flat.iff_forall_isTrivialRelation.mp (show Module.Flat A B from hf)
      (f := r') (x := s') h'

  choose t ht using fun i j => (Fbij p A' n).surjective (a.hom (t' i j))
  choose y hy using fun j => (Fbij p B' n).surjective (b.hom (y' j))
  refine ⟨m, t, y, fun i => (Fbij p B' n).injective ?_, fun j => (Fbij p A' n).injective ?_⟩
  · change _ = F p B' n (∑ j, g.hom (t i j) * y j)
    rw [hs, show s' i = ∑ j, f.hom (t' i j) * y' j from e i]
    simp only [map_sum, map_mul, Fmap, ht, hy, w']
  · simpa only [map_sum, map_mul, hr, ht, map_zero] using congrArg a.hom (e' j)

variable (p) [PerfectRing k p]

private lemma perf_affine (hf : RingHom.Flat f.hom.toRingHom) :
    Flat ((Spec.map f).perfection p) := by
  obtain ⟨A', ⟨i⟩⟩ := (IsAffine.spec A).perfection p
  obtain ⟨B', ⟨j⟩⟩ := (IsAffine.spec B).perfection p
  have := (isPerfect_spec p _).mp ((OpenImm.of_isIso i.hom).isPerfect p)
  have := (isPerfect_spec p _).mp ((OpenImm.of_isIso j.hom).isPerfect p)
  obtain ⟨a, ea⟩ := Spec.map_surjective (i.hom ≫ perfection.proj p (Spec A))
  obtain ⟨b, eb⟩ := Spec.map_surjective (j.hom ≫ perfection.proj p (Spec B))
  have ha : PerfectEquiv p (Spec.map a) := by
    rw [ea]; exact (PerfectEquiv.of_isIso _ _).comp (.proj _ _)
  have hb : PerfectEquiv p (Spec.map b) := by
    rw [eb]; exact (PerfectEquiv.of_isIso _ _).comp (.proj _ _)
  obtain ⟨g, eg⟩ := Spec.map_surjective (j.hom ≫ (Spec.map f).perfection p ≫ i.inv)
  have e : Spec.map (f ≫ b) = Spec.map (a ≫ g) := by
    rw [Spec.map_comp, Spec.map_comp, ea, eb, eg, Category.assoc, Category.assoc,
      Category.assoc, Iso.inv_hom_id_assoc, Hom.perfection_proj]
  have w : f ≫ b = a ≫ g := (pointEquiv _ _).injective e
  have hg : Flat (Spec.map g) := locally_spec.mpr (flat_ring ha hb w hf)

  have := ((OpenImm.of_isIso j.inv).locally _).comp
    (hg.comp ((OpenImm.of_isIso i.hom).locally _))
  rwa [eg, Category.assoc, Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id] at this

lemma Flat.perfection {X Y : Space k} [IsScheme Y] {f : X ⟶ Y} (hf : Flat f) :
    Flat (f.perfection p) := by
  have := hf.representable.scheme
  refine Locally.of_local (representable _) fun x => ?_
  obtain ⟨A, s, hs, hx⟩ := IsScheme.exists_chart (ptMap f (ptMap (Space.perfection.proj p X) x))
  have hr : ptMap (Space.perfection.proj p X) x ∈ Set.range (ptMap (pb.fst f (ofPoint s))) := by
    rw [(pb.isPullback ..).range_ptMap, range_ptMap_ofPoint]
    exact hx
  obtain ⟨z, hz⟩ := hr
  obtain ⟨B, w, hw, h⟩ := IsScheme.exists_chart z
  have hi := hw.comp (hs.pb_fst f)
  refine ⟨_, _, hi.perfection p, ?_, ?_⟩
  · rw [(hi.cartesian p).range_ptMap, ptMap_comp', Set.range_comp, range_ptMap_ofPoint]
    exact ⟨z, h, hz⟩
  · rw [← Hom.perfection_comp, Category.assoc, pb.condition, ← Category.assoc,
      ofPoint_comp, Hom.perfection_comp]
    exact (perf_affine p ((hf.pb_snd _).onCharts w hw)).comp ((hs.perfection p).locally _)

end OAI.NumberTheory.Langlands.AG
