module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.OnePole.Water
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Reroute.Reroute

/-!
# The pilot algebra: rerouting a family over the line
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open Common CategoryTheory AlgebraicGeometry




namespace Reroute

open Polynomial OnePole IsLocalRing
variable {K R S : Type} [Field K] [CommRing R] [CommRing S]

structure Pilot (d : R[X]) (n : ℕ) where
  A : Type
  [ring : CommRing A]
  b : R[X] →+* A
  finite : b.Finite
  flat : b.Flat
  s : A
  tame : Tame d n
  root : (test (d.map (b.comp C)) n (b X)).eval s = 0
  lift {T : Type} [CommRing T] (i : R[X] →+* T) (s' : T) :
    (test (d.map (i.comp C)) n (i X)).eval s' = 0 →
    ∃ j : A →+* T, j.comp b = i ∧ j s = s'
  ext {T : Type} [CommRing T] {i j : A →+* T} :
    i.comp b = j.comp b → i s = j s → i = j

attribute [instance] Pilot.ring

variable {d : R[X]} {n : ℕ}


lemma Tame.pilot [Nontrivial R] (h : Tame d n) : Nonempty (Pilot d n) := by
  let p := test (d.map C) n X
  let B := (AdjoinRoot.powerBasis' (show p.Monic from (h.map C).monic X)).basis
  have := Module.Free.of_basis B
  refine ⟨⟨AdjoinRoot p, AdjoinRoot.of p, ?_, ?_, AdjoinRoot.root p, h, ?_, ?_,
    fun h₁ h₂ => AdjoinRoot.ringHom_ext h₁ h₂⟩⟩
  · exact RingHom.finite_algebraMap.mpr (Module.Finite.of_basis B)
  · exact RingHom.flat_algebraMap_iff.mpr (by infer_instance)
  · rw [← map_map, ← test_map, eval_map]
    exact AdjoinRoot.eval₂_root p
  · intro T _ i s hs
    rw [← map_map, ← test_map, eval_map] at hs
    exact ⟨AdjoinRoot.lift i s hs, RingHom.ext fun _ => AdjoinRoot.lift_of hs, AdjoinRoot.lift_root hs⟩

namespace Pilot
variable (P : Pilot d n)

abbrev a := P.b.comp C
abbrev v := P.b X
abbrev r := P.v * P.s

lemma unit : IsUnit (d.eval₂ P.a P.r) := by
  rw [← eval_map, ← (test_eval ..).mp P.root]
  exact ((P.tame.map P.a).unit P.root).pow _

def deriv := (derivative (test (d.map P.a) n P.v)).eval P.s


lemma map_root (i : P.A →+* S) {a : R →+* S} (ha : i.comp P.a = a)
    {v : S} (hv : i P.v = v) :
    (test (d.map a) n v).eval (i P.s) = 0 := by
  subst a v
  rw [← map_map, ← test_map, eval_map_apply, P.root, map_zero]

lemma map_deriv (i : P.A →+* S) {a : R →+* S} (ha : i.comp P.a = a)
    {v : S} (hv : i P.v = v) :
    i P.deriv = (derivative (test (d.map a) n v)).eval (i P.s) := by
  subst a v
  rw [← map_map, ← test_map, derivative_map, eval_map_apply]; rfl

lemma certificate : ∃ Δ : R[X], Δ.eval 0 = 1 ∧ P.deriv ∣ P.b Δ := by
  let I := Ideal.span {P.deriv}
  let := P.b.toAlgebra
  have : Module.Finite R[X] P.A := P.finite
  have h : I.comap P.b ⊔ Ideal.span {X} = ⊤ := by
    by_contra hn
    obtain ⟨m, hm, hI⟩ := Ideal.exists_le_maximal _ hn
    obtain ⟨q, hle, hq, rfl⟩ := Ideal.exists_ideal_over_prime_of_isIntegral m I
      (le_sup_left.trans hI)
    let i := Ideal.Quotient.mk q
    have hv : i P.v = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      ((le_sup_right.trans hI) (Ideal.mem_span_singleton_self _))
    have hz : i P.deriv = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (hle (Ideal.mem_span_singleton_self _))
    rw [P.map_deriv i rfl hv] at hz
    exact ((P.tame.map _).start_derivative (P.map_root i rfl hv)).ne_zero hz

  obtain ⟨Δ, hΔ, p, hp, e⟩ := Submodule.mem_sup.mp ((show 1 ∈ I.comap P.b ⊔ Ideal.span {X} by rw [h]; trivial))
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
  exact ⟨Δ, by simpa using congrArg (eval 0) e, Ideal.mem_span_singleton.mp hΔ⟩

lemma extend (f : R →+* K) (w : Witness K) :
    ∃ j : P.A →+* w.V, j.comp P.a = w.v.comp f ∧ j P.r = w.r ∧ j P.v ∈ maximalIdeal w.V := by
  let a := w.v.comp f
  obtain ⟨s, hs⟩ := root_val w.V ((d.map a).eval w.r) P.tame.pos
  have hu : IsUnit s := by
    refine isUnit_of_dvd_unit (dvd_pow_self _ P.tame.pos.ne') ?_
    rw [hs]
    apply isUnit_of_map_unit (residue _)
    rw [← eval_map_apply, (residue_eq_zero_iff _).mpr w.small, eval_zero_map]
    exact (P.tame.map a).start.map _
  let v := w.r * ↑(hu.unit⁻¹)
  have e : v * s = w.r := by dsimp [v]; rw [mul_assoc, hu.val_inv_mul, mul_one]
  let i := eval₂RingHom a v
  have hc : i.comp C = a := RingHom.ext fun _ => eval₂_C _ _
  have hv : i X = v := eval₂_X _ _
  obtain ⟨j, hj, h⟩ := P.lift i s (by rw [hc, hv, test_eval, e, hs])
  have hjv : j P.v = v := (RingHom.congr_fun hj X).trans hv
  refine ⟨j, ?_, by rw [r, map_mul, hjv, h, e], ?_⟩
  · rw [Pilot.a, ← RingHom.comp_assoc, hj, hc]
  · rw [hjv]; exact Ideal.mul_mem_right _ _ w.small


variable {B : Type} [CommRing B]

private lemma eq_ring [IsLocalRing S] {k : R →+* B} (hk : Etale (spMap k))
    {x y : B →+* S} (h : x.comp k = y.comp k)
    (e : (residue S).comp x = (residue S).comp y) : x = y := by
  let u : Sch.spec k ⟶ Sch.trivial R := ⟨fun _ _ => ⟨⟩, by intros; rfl⟩
  have : Etale u.scheme.left := (Spreadable.trivial_iff _).mp
    ((Sch.prop_model_iff (@Etale) (Sch.specModel k) _).mp hk)
  exact congrArg Subtype.val (u.ext_residue (x := ⟨x, h⟩) (y := ⟨y, rfl⟩) (Subtype.ext e) rfl)

variable (k : P.A →+* B)

abbrev total := Sch.spec (k.comp P.a)

abbrev param : P.total k ⟶ Line R := (Line R).ofPt (k P.v)

variable {a : R →+* S}

lemma poly_eq (x : (P.total k).pt a) {v : S} (h : (P.param k).app a x = v) :
    (x.val.comp k).comp P.b = eval₂RingHom a v :=
  Polynomial.ringHom_ext'
    (x.property.trans (RingHom.ext fun _ => eval₂_C _ _).symm)
    (h.trans (eval₂_X _ _).symm)


variable {P k}

private lemma eq_total [IsLocalRing S] (hk : Etale (spMap k))
    {x y : (P.total k).pt a}
    (h : (P.param k).app a x = (P.param k).app a y)
    (e : (P.total k).reduce x = (P.total k).reduce y)
    (s : (x.val.comp k) P.s = (y.val.comp k) P.s) : x = y :=
  Subtype.ext (eq_ring hk
    (P.ext ((P.poly_eq k x h).trans (P.poly_eq k y rfl).symm) s)
    (congrArg Subtype.val e))

variable (P k)

private lemma prop_param (Q : MorphismProperty Scheme) [Q.RespectsIso]
    (h : Q (spMap (k.comp P.b))) : Q (P.param k).scheme.left := by
  rw [param, ← Sch.prop_probe_iff Q, Line.prop Q,
    ← P.poly_eq k (v := k P.v) (Sch.specId _) rfl]
  exact h


@[instance_reducible]
private def water (hk : Etale (spMap k)) (hf : IsFinite (spMap k))
    (Δ : R[X]) (hΔ : Δ.eval 0 = 1) (hd : P.deriv ∣ P.b Δ) : Water R where
  E := P.total k
  p := P.param k
  finite := P.prop_param k (@IsFinite) (by
    have : IsFinite (spMap P.b) := (IsFinite.SpecMap_iff _).mpr P.finite
    rw [spMap_comp]
    infer_instance)
  flat := P.prop_param k (@Flat) (by
    have : Flat (spMap P.b) := Flat.SpecMap_iff.mpr P.flat
    rw [spMap_comp]
    infer_instance)
  good := Line.basic Δ
  start a := by
    change IsUnit (Δ.eval₂ a 0)
    rw [← eval_map, eval_zero_map, hΔ, map_one]; exact isUnit_one
  ext {S} _ _ {a x y} hu h e := by
    apply eq_total hk h e
    let i := x.val.comp k
    let j := y.val.comp k
    have hi : IsUnit (i (P.b Δ)) := by
      rw [← RingHom.comp_apply, P.poly_eq k x rfl]
      exact hu
    refine (Reroute.unique _ (residue S)
      (P.map_root i x.property rfl) (P.map_root j y.property h.symm)
      (congrArg (fun t => t.val (k P.s)) e.symm) ?_).symm
    rw [← P.map_deriv i x.property rfl]
    exact isUnit_of_dvd_unit (map_dvd i hd) hi

  pair {S} _ _ _ {a x y z} h g e f := by
    rcases (P.tame.map a).pair (residue S) _
      (P.map_root (x.val.comp k) x.property rfl)
      (P.map_root (y.val.comp k) y.property h.symm)
      (P.map_root (z.val.comp k) z.property g.symm)
      (congrArg (fun t => t.val (k P.s)) e.symm)
      (congrArg (fun t => t.val (k P.s)) f.symm)
      with hy | hz | he
    · exact .inl (eq_total hk h e hy.symm)
    · exact .inr (.inl (eq_total hk g f hz.symm))
    · exact .inr (.inr (eq_total hk (h.symm.trans g) (e.symm.trans f) he.symm))


end Pilot

variable {f : R →+* K} {Y : Sch R} {G : GS R} {u : Y ⟶ G.space} {w : Witness K}

private lemma dead_iff {A B : Type} [CommRing A] [CommRing B]
    {E : Sch A} {a : R →+* A} (y : E ⟶ Y.bc a) {k : A →+* B} (z : E.pt k)
    (i : B →+* S) {j : A →+* S} (h : i.comp k = j)
    {b : R →+* S} (e : i.comp (k.comp a) = b) :
    Dead u (Y.map i e (y.app k z)) ↔ Dead u (y.app j (E.map i h z)) := by
  subst j b
  rw [y.naturality]
  rfl

theorem exists_water [Nontrivial R] (h : Returns f u w d) (t : Tame d n) :
    ∃ (W : Water R) (y : W.E ⟶ Y), W.Flow f (y ≫ u) := by
  obtain ⟨P⟩ := t.pilot
  obtain ⟨j, hj, hr, hv⟩ := P.extend f w
  obtain ⟨E, y, fin, et, h0, z, m⟩ := h _ _ P.unit j hj hr
  have : E.Aff := ⟨isAffine_of_isAffineHom E.scheme.hom⟩
  let k := algebraMap P.A E.Func
  obtain ⟨Δ, hΔ, hd⟩ := P.certificate
  let W := P.water k ((E.prop_func (@Etale)).mp et)
    ((E.prop_func (@IsFinite)).mp fin) Δ hΔ hd
  refine ⟨W, Y.ofPt (y.app _ E.gpt), ?_, w, ?_⟩

  · rintro B _ i ⟨l, e⟩ h
    have he : (l.comp k) P.r = 0 := by
      change (l.comp k) P.v = 0 at h
      rw [Pilot.r, map_mul, h, zero_mul]
    exact (dead_iff y _ _ rfl e).mpr (h0 _ i e he _)
  · have el : (E.eval z).comp (k.comp P.a) = w.v.comp f := by
      rw [← RingHom.comp_assoc, Sch.eval_over z, hj]
    refine ⟨⟨_, el⟩, ?_, fun hd => ?_⟩
    · change ((E.eval z).comp k) P.v ∈ _
      rwa [Sch.eval_over z]
    · have := (dead_iff (u := u) y E.gpt _ (Sch.eval_over z) el).mp hd
      rw [Sch.map_eval_gpt] at this
      exact m this

end Reroute
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
