module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerFiltrations.Matches
public import Mathlib.Algebra.QuadraticAlgebra.Basic

/-!
# The first-order symbol detects congruences
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence DualNumber IsLocalRing

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Depth

variable {R D : Type} [CommRing R] [CommRing D] {w : R}

lemma Pair.start_surj (w : R) : Function.Surjective (Pair.start w) :=
  fun r => ⟨⟨r, 0⟩,rfl⟩

lemma Pair.stop_surj (w : R) : Function.Surjective (Pair.stop w) :=
  fun r => ⟨⟨r, 0⟩, by simp⟩

lemma Pair.tangent_surj {f : R →+* D} (h : Function.Surjective f) (hf : f w = 0) :
    Function.Surjective (Pair.tangent f hf) := by
  rintro ⟨r,s⟩
  obtain ⟨r,rfl⟩ := h r; obtain ⟨s,rfl⟩ := h s
  exact ⟨⟨r,s⟩,rfl⟩

variable [IsLocalRing R] {S : Scheme.{0}} {G : AGp S}

lemma Pair.isLocalRing (hw : ¬ IsUnit w) : IsLocalRing (Pair w) := by
  have unit (x : Pair w) (h : IsUnit (start w x)) : IsUnit x := by
    rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, QuadraticAlgebra.norm_def,
        zero_mul,zero_mul,sub_zero]
    by_contra hn
    apply notMem_maximalIdeal.mpr (h.mul h)
    rw [start_apply, ← add_sub_cancel_right (x.re * x.re) (w * x.re * x.im)]
    apply Ideal.sub_mem _ hn
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ hw)
  apply of_isUnit_or_isUnit_one_sub_self
  intro x
  exact (isUnit_or_isUnit_one_sub_self (start w x)).imp (unit x)
    (fun h => unit _ (by rwa [map_sub,map_one]))

/-- Equality after mapping, in terms of all function values. -/
lemma map_eq_iff [IsLocalRing D]
    (f : R →+* D) [IsLocalHom f] {s : S.pt R} {t : S.pt D} (e : s.map f = t)
    {x y : G.pt s} :
    G.map f e x = G.map f e y ↔
      x.val.support = y.val.support ∧ ∀ z, f (x.val.eval z) = f (y.val.eval z) := by
  simp_rw [← Scheme.pt.eval_map]
  constructor
  · intro hx
    have hval : x.val.map f = y.val.map f := congrArg AGp.pt.val hx
    rw [← x.val.support_map f, ← y.val.support_map f,hval]; exact ⟨rfl,fun _ => rfl⟩
  · rintro ⟨h, hx⟩
    apply AGp.pt.ext
    change x.val.map f = y.val.map f
    exact Scheme.pt.eq_of_eval _ _
      (by rw [Scheme.pt.support_map, Scheme.pt.support_map,h]) hx

lemma cut_local (hw : ¬ IsUnit w) : IsLocalRing (R ⧸ ideal w) := by
  have := cut_nontrivial hw
  have := (cut_surj w).isLocalHom
  exact of_surjective _ (cut_surj w)

lemma map_zero_iff [IsLocalRing D]
    (f : R →+* D) [IsLocalHom f] {s : S.pt R} {t : S.pt D} (e : s.map f = t)
    (x : G.pt s) :
    G.map f e x = 0 ↔
      x.val.support = (0 : G.pt s).val.support ∧
      ∀ z, f (x.val.eval z - (0 : G.pt s).val.eval z) = 0 := by
  simp only [map_sub, sub_eq_zero, ← map_eq_iff f e, map_zero]

omit [IsLocalRing R] in
private lemma endpoints_iff [IsDomain R] {a : R} (hw : w ≠ 0) (ha : cut a w = 0)
    (x : Pair w) (hx : Pair.start w x = 0) :
    ((cut (w*a)).comp (Pair.stop w)) x = 0 ↔ Pair.tangent _ ha x = 0 := by
  rw [Pair.start_apply] at hx
  rw [RingHom.comp_apply, Pair.stop_apply, cut_eq_zero]
  have hzero : Pair.tangent (cut a) ha x = 0 ↔ cut a x.re = 0 ∧ cut a x.im = 0 :=
    TrivSqZeroExt.ext_iff
  rw [hzero]
  simp [hx, cut_eq_zero, mul_dvd_mul_iff_left hw]

lemma Matches.finer [IsDomain R] {s : S.pt R} {x : G.pt s} {v}
    (m : Matches w x v) (hw : w ≠ 0) {a : R} (ha : ¬ IsUnit a) (hd : a ∣ w) :
    x ∈ U G s (w*a) ↔ G.tanMap (cut a) rfl v = 0 := by
  obtain ⟨y,e,d⟩ := m
  have : IsLocalRing (Pair w) := Pair.isLocalRing fun h => ha (isUnit_of_dvd_unit hd h)
  have := cut_local ha
  have := cut_local (w := w*a) (fun h => ha (isUnit_of_dvd_unit (dvd_mul_left _ _) h))
  have h : cut a w = 0 := cut_eq_zero.mpr hd
  have := (Pair.start_surj w).isLocalHom
  have : IsLocalHom ((cut (w*a)).comp (Pair.stop w)) :=
    ((cut_surj (w*a)).comp (Pair.stop_surj w)).isLocalHom
  have := (Pair.tangent_surj (cut_surj a) h).isLocalHom
  rw [AGp.Tan.ext_iff, AGp.Tan.pt_zero, ← d _ h rfl, mem_U,
    ← e.stop, AGp.map_map, map_zero_iff, map_zero_iff]
  refine and_congr_right fun _ => forall_congr' fun z => endpoints_iff hw h _ ?_
  exact ((map_zero_iff ..).mp e.start).2 z

lemma mem_U_iff (hw : ¬ IsUnit w) {s : S.pt R} (x : G.pt s) :
    x ∈ U G s w ↔ x.val.support = (0 : G.pt s).val.support ∧
      ∀ z, w ∣ (x.val.eval z - (0 : G.pt s).val.eval z) := by
  have := cut_local hw
  have := (cut_surj w).isLocalHom
  rw [mem_U,map_zero_iff]; simp_rw [cut_eq_zero]

lemma exists_interval [S.IsSeparated] [IsDomain R]
    {s : S.pt R} {x : G.pt s} (hw : ¬ IsUnit w) (hn : w ≠ 0) (hx : x ∈ U G s w) :
    ∃ y : G.pt (interval s w), Ends y x := by
  rw [mem_U_iff hw] at hx
  let f : Bool → Pair w →+* R := fun
    | false => Pair.start w
    | true => Pair.stop w
  have j : Joint f := by
    intro a b e
    have e0 : a.re = b.re := e false
    have e1 : a.re + w * a.im = b.re + w * b.im := e true
    rw [e0, add_right_inj] at e1
    ext
    · exact e0
    exact mul_left_cancel₀ hn e1
  have c (i) : (interval s w).map (f i) = s :=
    match i with
    | false => interval_start ..
    | true => interval_stop ..
  let ys : Bool → G.pt s := fun
    | false => 0
    | true => x
  have hs (i) : (ys i).val.support = (0 : G.pt s).val.support := by
    cases i
    · rfl
    · exact hx.1
  obtain ⟨y,h⟩ := j.glue_agp c ys hs (by
    intro z
    obtain ⟨a,ea⟩ := hx.2 z
    refine ⟨⟨(0 : G.pt s).val.eval z,a⟩, ?_⟩
    rintro (_ | _)
    · rfl
    · change (0 : G.pt s).val.eval z + w * a = x.val.eval z
      rw [← ea, add_sub_cancel])
  exact ⟨y, h false, h true⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Depth
