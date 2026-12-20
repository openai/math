module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.PassRings
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.StrictFiber
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Gerb
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators

/-!
# Raw rings along closed immersions

Surjective on rings and on units; nil thickening of exponent d
induces nil kernel of the same exponent.
-/

noncomputable section

open CategoryTheory Function OAI.NumberTheory.Transcendence

namespace CategoryTheory.IsPushout

variable {A B C D : CommRingCat} {p : A ⟶ B} {q : A ⟶ C} {g : C ⟶ D} {j : B ⟶ D}

public theorem ker_map_of_surjective (sq : IsPushout p q j g) (h : Surjective p.hom) :
    RingHom.ker g.hom = (RingHom.ker p.hom).map q.hom := by
  let I := (RingHom.ker p.hom).map q.hom
  let k := Ideal.Quotient.mk I
  have e : RingHom.ker p.hom ≤ RingHom.ker (k.comp q.hom) :=
    fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha)
  obtain ⟨d,_,hd⟩ := sq.exists_desc
    (CommRingCat.ofHom (p.hom.liftOfSurjective h ⟨_,e⟩)) (CommRingCat.ofHom k)
    (by ext; exact DFunLike.congr_fun (p.hom.liftOfSurjective_comp h ⟨_,e⟩) _)
  refine le_antisymm (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mp ?_) ?_
  · have ha : g.hom a = 0 := ha
    exact (ConcreteCategory.congr_hom hd.symm a).trans
      (show d.hom (g.hom a) = 0 by rw [ha,map_zero])
  · refine Ideal.map_le_iff_le_comap.mpr fun a (ha : p.hom a = 0) => ?_
    exact (ConcreteCategory.congr_hom sq.w.symm a).trans
      (show j.hom (p.hom a) = 0 by rw [ha,map_zero])

public theorem surjective_of_surjective (sq : IsPushout p q j g) (h : Surjective p.hom) :
    Surjective g.hom := by
  rw [← sq.flip.inl_isoPushout_inv]
  exact (ConcreteCategory.bijective_of_isIso sq.flip.isoPushout.inv).surjective.comp
    (RingHom.surjective_isStableUnderBaseChange.pushout_inl RingHom.surjective_respectsIso q p h)

end CategoryTheory.IsPushout

namespace OAI.NumberTheory.Transcendence

open scoped Pointwise in
public theorem EtSite.Pass.nil_iff {d : ℕ} {A B : Type*} [CommRing A] [CommRing B]
    {f : A →+* B} :
    (nil d).holds f ↔ RingHom.ker f ^ d = ⊥ := by
  have e : RingHom.ker f ^ d =
      Submodule.span A ((RingHom.ker f : Set A) ^ d) := by
    rw [← Submodule.span_pow, Submodule.span_eq]
  rw [e, eq_bot_iff, Submodule.span_le]
  exact ⟨fun h _ ha => by obtain ⟨a,h',rfl⟩ := Set.mem_pow_iff_prod.mp ha; exact h a h',
    fun h a ha => h (Set.mem_pow_iff_prod.mpr ⟨a,ha,rfl⟩)⟩

namespace OverPoint

open _root_.AlgebraicGeometry

variable [EtIntegralBC.{0}] {X Y : Scheme.{0}} (x : X.GeomPt)
    (f : X ⟶ Y) [IsClosedImmersion f]

public theorem surjective_mapO : Function.Surjective (x.mapO f) := by
  obtain ⟨U,hU,hy,-⟩ := exists_isAffineOpen_mem_and_subset
    (show (x.push f).center ∈ (⊤ : Y.Opens) from trivial)
  have s : Function.Surjective ((x.push f).diagFiber f) :=
    ((x.push f).pushout_fiber f hU hy).surjective_of_surjective (f.app_surjective U hU)
  let : Unique ((x.push f).Lift f) := ⟨⟨x.taut f⟩,fun _ => Subsingleton.elim ..⟩
  exact (Equiv.piUnique (fun t : (x.push f).Lift f => t.up.O)).surjective.comp s

public theorem ker_mapO_le :
    RingHom.ker (x.mapO f) ≤ (RingHom.ker (f.mapOs x.center)).map (x.push f).ofOs := by
  obtain ⟨U,hU,hy,-⟩ := exists_isAffineOpen_mem_and_subset
    (show (x.push f).center ∈ (⊤ : Y.Opens) from trivial)
  have h : RingHom.ker (x.mapO f) ≤ RingHom.ker ((x.push f).diagFiber f) := by
    intro a ha
    apply RingHom.mem_ker.mpr
    funext t
    rw [Subsingleton.elim t (x.taut f)]
    exact ha
  have e : RingHom.ker ((x.push f).diagFiber f) =
      (RingHom.ker (f.app U).hom).map ((x.push f).germU U hy) :=
    ((x.push f).pushout_fiber f hU hy).ker_map_of_surjective (f.app_surjective U hU)
  rw [e,germU,← Ideal.map_map] at h
  refine h.trans (Ideal.map_mono (Ideal.map_le_iff_le_comap.mpr ?_))
  intro a (ha : f.app U a = 0)
  change f.mapOs x.center (Y.germOs U (f x.center) hy a) = 0
  exact (f.mapOs_germOs U x.center hy a).trans (by rw [ha, map_zero])

public theorem ker_mapO :
    RingHom.ker (x.mapO f) = (RingHom.ker (f.mapOs x.center)).map (x.push f).ofOs := by
  refine le_antisymm (x.ker_mapO_le f) (Ideal.map_le_iff_le_comap.mpr ?_)
  intro a (ha : f.mapOs x.center a = 0)
  change ((x.mapO f).comp (x.push f).ofOs) a = 0
  have h := DFunLike.congr_fun (x.ofOs_naturality f) (show Y.Os (x.push f).center from a)
  exact h.trans (show x.ofOs (f.mapOs x.center a) = 0 by rw [ha, map_zero])

end OverPoint
end OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.Scheme.Hom

open EtSite (Pass)

variable [EtIntegralBC.{0}] [EtIntegralBC.{1}] {X Y : Scheme.{0}}
    (f : X ⟶ Y) [IsClosedImmersion f] {d : ℕ}

private theorem pass_surj : Pass.surj.Rings f :=
  Pass.rings _ f trivial fun x => x.surjective_mapO f

private theorem pass_units : (Pass.lift 0).Rings f := by
  refine Pass.rings _ f trivial ?_
  intro x b u _
  obtain ⟨a,rfl⟩ := x.surjective_mapO f b
  exact ⟨a, IsUnit.of_map _ _ u,pow_zero _,rfl⟩

public theorem r0_surjective : Function.Surjective f.r0 := (pass_surj f).r0

public theorem r0_units_surjective : Function.Surjective (Units.map f.r0.toMonoidHom) :=
  (pass_units f).r0.units_surjective

public theorem r1_surjective : Function.Surjective f.r1 := (pass_surj f).r1

public theorem r1_units_surjective : Function.Surjective (Units.map f.r1.toMonoidHom) :=
  (pass_units f).r1.units_surjective

public theorem r2_surjective : Function.Surjective f.r2 := (pass_surj f).r2

public theorem r2_units_surjective : Function.Surjective (Units.map f.r2.toMonoidHom) :=
  (pass_units f).r2.units_surjective

public theorem tlMap_surjective : Function.Surjective f.tlMap :=
  f.r1_units_surjective

variable [AlgebraicGeometry.Surjective f]

private theorem pass_nil (h : ∀ x, RingHom.ker (f.mapOs x) ^ d = ⊥) :
    (Pass.nil d).Rings f := by
  refine Pass.rings _ f (inferInstanceAs (AlgebraicGeometry.Surjective f)) fun x => ?_
  rw [Pass.nil_iff, x.ker_mapO f]
  let m : Y.Os (f x.center) →+* (x.push f).O := (x.push f).ofOs
  exact (Ideal.map_pow (f := m) (I := RingHom.ker (f.mapOs x.center)) d).symm.trans
    ((congrArg (Ideal.map m) (h x.center)).trans (Ideal.map_bot (f := m)))

public theorem r0_nil (h : ∀ x, RingHom.ker (f.mapOs x) ^ d = ⊥) :
    RingHom.ker f.r0 ^ d = ⊥ :=
  Pass.nil_iff.mp (pass_nil f h).r0

public theorem r1_nil (h : ∀ x, RingHom.ker (f.mapOs x) ^ d = ⊥) :
    RingHom.ker f.r1 ^ d = ⊥ :=
  Pass.nil_iff.mp (pass_nil f h).r1

public theorem r2_nil (h : ∀ x, RingHom.ker (f.mapOs x) ^ d = ⊥) :
    RingHom.ker f.r2 ^ d = ⊥ :=
  Pass.nil_iff.mp (pass_nil f h).r2

variable {p n : ℕ} [Fact p.Prime] (hp : (p : Γ(Y, ⊤)) = 0)
    (h : ∀ x, RingHom.ker (f.mapOs x) ^ d = ⊥) (hn : d ≤ p ^ n)

omit [EtIntegralBC.{0}] [EtIntegralBC.{1}] in
private theorem pow_eq_of_nil {R S : Type*} [CommRing R] [CommRing S] (v : Γ(Y, ⊤) →+* R)
    (g : R →+* S) (hp : (p : Γ(Y, ⊤)) = 0) (h : RingHom.ker g ^ d = ⊥)
    (hn : d ≤ p ^ n) {a b : R} (e : g a = g b) :
    a ^ p ^ n = b ^ p ^ n := by
  nontriviality R
  have : CharP R p :=
    (CharP.charP_iff_prime_eq_zero Fact.out).mpr (by rw [← map_natCast v, hp,map_zero])
  rw [← sub_eq_zero, ← sub_pow_char_pow]
  have ha : a - b ∈ RingHom.ker g := by rw [RingHom.mem_ker,map_sub,e,sub_self]
  exact ((Ideal.pow_le_pow_right hn).trans h.le) (Ideal.pow_mem_pow ha _)

include hp h hn

public theorem r0_pow_eq {a b} (e : f.r0 a = f.r0 b) : a ^ p ^ n = b ^ p ^ n :=
  pow_eq_of_nil Y.gammaR0 _ hp (f.r0_nil h) hn e

public theorem r1_pow_eq {a b} (e : f.r1 a = f.r1 b) : a ^ p ^ n = b ^ p ^ n :=
  pow_eq_of_nil (Y.v0.comp Y.gammaR0) _ hp (f.r1_nil h) hn e

public theorem r2_pow_eq {a b} (e : f.r2 a = f.r2 b) : a ^ p ^ n = b ^ p ^ n :=
  pow_eq_of_nil (Y.e01.comp (Y.v0.comp Y.gammaR0)) _ hp (f.r2_nil h) hn e

public theorem tlMap_pow_eq {L M} (e : f.tlMap L = f.tlMap M) : L ^ p ^ n = M ^ p ^ n :=
  TL.ext (by
    rw [map_pow,map_pow]
    exact f.r1_pow_eq hp h hn (congrArg TL.mat e))

public theorem gerbMap_pow_eq {g g'} (e : f.gerbMap g = f.gerbMap g') :
    g ^ p ^ n = g' ^ p ^ n :=
  Gerb.ext (by
    rw [map_pow,map_pow]
    exact f.r2_pow_eq hp h hn (congrArg Gerb.mat e))

public theorem lift_curv_pow (g : Y.Gerb) {T : X.TL} (e : T.curv = f.gerbMap g) :
    ∃ S : Y.TL, S.curv = g ^ p ^ n ∧ f.tlMap S = T ^ p ^ n := by
  obtain ⟨L,rfl⟩ := f.tlMap_surjective T
  rw [curv_tlMap] at e
  exact ⟨L ^ p ^ n, by rw [map_pow, f.gerbMap_pow_eq hp h hn e], map_pow _ _ _⟩

end AlgebraicGeometry.Scheme.Hom
