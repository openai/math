module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.OnePole.Return
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AffineFunc

/-!
# A finite-flat stream of points
We call it `Water`. A family E, finite flat over the parameter line,
with a pair property (over a local domain, at most two points with given
residue point and parameter), and a safe open in the line where
local uniqueness holds. We postpone the map E→group to `Water.Flow`.
The eventual `Pool` takes its answers from E.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open Common CategoryTheory AlgebraicGeometry




namespace OnePole

open Polynomial IsLocalRing
variable {K R S T : Type} [Field K] [CommRing R] [CommRing S] [CommRing T]

abbrev Line (R : Type) [CommRing R] := (GS.Ga R).space

namespace Line

variable {a : R →+* S}

abbrev generic (R : Type) [CommRing R] : (Line R).pt C := X

instance : IsIso ((Line R).probe (generic R)) := by
  rw [Sch.prop_probe_iff (@IsIso _ _), Sch.isIso_scheme_iff, Sch.isIso_iff_app]
  exact fun f => (GS.Vector.ptEquiv f).symm.bijective

lemma probe_eq (x : (Line R).pt a) :
    (Line R).probe x = spMap (eval₂RingHom a x) ≫ (Line R).probe (generic R) := by
  rw [← Sch.probe_map _ (show (eval₂RingHom a x).comp C = a from RingHom.ext fun _ => eval₂_C _ _)]
  exact congrArg _ (eval₂_X _ _).symm


lemma prop (P : MorphismProperty Scheme) [P.RespectsIso] (x : (Line R).pt a) :
    P ((Line R).probe x) ↔ P (spMap (eval₂RingHom a x)) := by
  rw [probe_eq, P.cancel_right_of_respectsIso]

instance : LocallyOfFiniteType (Line R).scheme.hom := by
  rw [← MorphismProperty.cancel_left_of_respectsIso (@LocallyOfFiniteType)
    ((Line R).probe (generic R)), Sch.probe_over]
  apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
  exact RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType R R[X])

set_option backward.isDefEq.respectTransparency false in
@[instance_reducible]
def basic (d : R[X]) : (Line R).OpenSub where
  contains {_} _ {a} x := IsUnit (eval₂RingHom a x d)
  definesOpen := by
    refine ⟨inv ((Line R).probe (generic R)) ⁻¹ᵁ PrimeSpectrum.basicOpen d, ?_⟩
    intro S _ a x
    have h0 (p : PrimeSpectrum S) :
        inv ((Line R).probe (generic R)) ((Line R).probe x p) =
          spMap (eval₂RingHom a x) p := by
      rw [probe_eq x, ← Scheme.Hom.comp_apply, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    have h (p : PrimeSpectrum S) : _ := congrArg (fun z : Spec (.of R[X]) => d ∉ z.asIdeal) (h0 p)
    constructor
    · rintro hu _ ⟨p, rfl⟩
      apply (h p).mpr; intro hn
      exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hn hu)
    · intro e
      by_contra hn
      obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ (mt Ideal.span_singleton_eq_top.mp hn)
      have := e ⟨⟨m, inferInstance⟩, rfl⟩
      exact (h _).mp this (hle (Ideal.mem_span_singleton_self _))

end Line


structure Water (R : Type) [CommRing R] where
  E : Sch R
  p : E ⟶ Line R
  finite : IsFinite p.scheme.left
  flat : Flat p.scheme.left
  good : (Line R).OpenSub
  start {S : Type} [CommRing S] (a : R →+* S) : good.contains (a := a) (0:S)
  ext {S : Type} [CommRing S] [IsLocalRing S] {a : R →+* S} {x y : E.pt a} :
    good.contains (p.app a x) → p.app a x = p.app a y → E.reduce x = E.reduce y → x = y
  pair {S : Type} [CommRing S] [IsLocalRing S] [IsDomain S] {a : R →+* S} {x y z : E.pt a} :
    p.app a x = p.app a y → p.app a x = p.app a z →
    E.reduce x = E.reduce y → E.reduce x = E.reduce z →
    x = y ∨ x = z ∨ y = z

attribute [instance] Water.finite Water.flat

namespace Water

variable (P : Water R) {a : R →+* S}

@[instance_reducible]
def bc (a : R →+* S) : Water S where
  E := P.E.bc a
  p := P.p.bc a
  finite := Sch.prop_bc _ _ P.finite _
  flat := Sch.prop_bc _ _ P.flat _
  good := P.good.bc a
  start _ := P.start _
  ext := P.ext
  pair := P.pair

abbrev val (x : P.E.pt a) : S := P.p.app a x

lemma val_map (x : P.E.pt a) {b : R →+* T} (i : S →+* T) (h : i.comp a = b) :
    P.val (P.E.map i h x) = i (P.val x) :=
  P.p.naturality _ h x

abbrev Safe (a : R →+* S) (v : S) : Prop := P.good.contains (a := a) v


lemma safe_residue [IsLocalRing S] (v : S) :
    P.Safe ((residue S).comp a) (residue S v) ↔ P.Safe a v :=
  P.good.contains_map_local_iff (a := a) v (residue S) rfl

lemma safe_congr [IsLocalRing S] {v w : S} (h : residue S v = residue S w) :
    P.Safe a v → P.Safe a w := by rw [← safe_residue, ← safe_residue P w, h]; exact id

abbrev patch := P.good.pull P.p

abbrev clear := P.patch.obj

attribute [local instance] Sch.Aff.scheme

instance : P.E.Aff := ⟨isAffine_of_isAffineHom P.p.scheme.left⟩

instance : LocallyOfFiniteType P.E.scheme.hom := by
  rw [← Over.w P.p.scheme]
  infer_instance

instance [IsNoetherianRing R] : LocallyOfFinitePresentation P.p.scheme.left := by
  have fp := Sch.fp_of_ft P.E
  exact (fp.map_fp (Sch.fp_of_ft _) P.p).1


lemma fp_clear [IsNoetherianRing R] : P.clear.FP := by
  have := LocallyOfFiniteType.isLocallyNoetherian P.E.scheme.hom
  have : QuasiCompact P.clear.scheme.hom := by
    rw [← Over.w P.patch.ι.scheme]; infer_instance
  have : LocallyOfFiniteType P.clear.scheme.hom := by
    rw [← Over.w P.patch.ι.scheme]; infer_instance
  exact Sch.fp_of_ft _


variable {G : GS R}

abbrev Arrival (x : P.E ⟶ G.space) := P.patch.ι ≫ x

structure Flow (f : R →+* K) (x : P.E ⟶ G.space) : Prop where
  zero {B : Type} [CommRing B] (i : K →+* B) (z : P.E.pt (i.comp f)) :
    P.val z = 0 → Dead x z
  moving : ∃ (w : Witness K) (z : P.E.pt (w.v.comp f)),
    P.val z ∈ maximalIdeal w.V ∧ ¬Dead x z

variable {P} {f : R →+* K} {x : P.E ⟶ G.space}

lemma Flow.bc (h : P.Flow f x) (a : R →+* S) {b : S →+* K} (e : b.comp a = f) :
    (P.bc a).Flow (G := G.bc a) b (x.bc a) := by subst f; exact ⟨h.zero, h.moving⟩

lemma Flow.surjective [IsDomain R] [IsNoetherianRing R] (h : P.Flow f x) :
    Surjective P.p.scheme.left := by
  have : ConnectedSpace (Line R).scheme.left := by
    let g := (Line R).probe (Line.generic R)
    exact g.surjective.connectedSpace g.continuous
  obtain ⟨w, z, _⟩ := h.moving
  constructor
  apply Set.range_eq_univ.mp
  exact IsClopen.eq_univ ⟨P.p.scheme.left.isClosedMap.isClosed_range,
    P.p.scheme.left.isOpenMap.isOpen_range⟩ (Set.range_nonempty_iff_nonempty.mpr ⟨P.E.support z⟩)


variable (P)

def poly : R[X] →+* P.E.Func := eval₂RingHom (algebraMap _ _) (P.val P.E.gpt)

lemma poly_finite : P.poly.Finite := by
  have : IsIso (P.E.probe P.E.gpt) := by
    suffices P.E.probe P.E.gpt = inv P.E.funcProbe by rw [this]; infer_instance
    rw [← cancel_mono P.E.funcProbe, IsIso.inv_hom_id]
    exact (Sch.spMap_eval _).symm.trans (by rw [Sch.eval_gpt, spMap_id])
  apply (IsFinite.SpecMap_iff (CommRingCat.ofHom P.poly)).mp
  apply (Line.prop (@IsFinite) (P.p.app _ P.E.gpt)).mp
  rw [Sch.probe_app]
  infer_instance

lemma poly_eval (x : P.E.pt a) :
    (P.E.eval x).comp P.poly = eval₂RingHom a (P.val x) := by
  unfold poly
  refine Polynomial.ringHom_ext (fun r => ?_) ?_
  · simp
  · simpa using (P.val_map P.E.gpt _ (Sch.eval_over x)).symm

end Water
end OnePole
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
