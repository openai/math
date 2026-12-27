module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SampleWeb
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GalQP

/-!
# Absolute Galois comparison on paths
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open CategoryTheory

open Common TruncPath ExtQ Mesh
open scoped Common.Analytic TensorProduct

/-! ### Evaluation on the unit -/

section

open Sing QP Bar Reader

variable (A : Type) [CommRing A] [GalTag A]
variable (g : GalAbs ℚ)

/-- Galois preserves a reading on a point. -/
private lemma gact_at {X : QP ℚ} [Nonempty (X.pt incQ)] {D : Dia (QP ℚ)}
    (u : Dia.of X ⟶ᵈ D)
    (z : (D.pt incQ).B A → A)
    (h : ∀ c, (u.pt incQ).B A c = bCnst (X.pt incQ) A (z c))
    (c) :
    z (D.gact (placeQ ()) A g c) = z c := by
  have e := (eventually_seat.mp (Dia.eventually_gact_naturality (placeQ ()) u)).2 g
    (Dia.fixQ g) A c
  apply bCnst_injective (X.pt incQ) A
  rw [← h]
  refine e.symm.trans ?_
  erw [h]
  have close : X.Close (placeQ ()) (BSD.Plate.drift g (placeQ ())) := by
    rw [Subsingleton.elim (BSD.Plate.drift ..) (placeQ ())]
    exact .refl ..
  exact X.gact_bCnst _ A close _

variable {T : Type} [TopologicalSpace T]

omit [GalTag A] in
private lemma ev_pair {B Y : TopCat.{0}} (S : Reader B Y) {u v : Y}
    (h : S.Ends u v) (e : S.a = S.z) (d : ℕ)
    (f : C(T,Y)) (x : T) (hu : f x = u) (hv : f x = v) (c) :
    (S.ev e d).B A c = bCnst (S.read.obj Ar.empty) A
      (h.pair d A c (mapTo f hu hv 1)) := by
  subst u v
  rw [mapTo_one, h.pair_one]
  exact h.ev_mark c

private lemma gact_trace {Y : QP ℚ} (S : Reader (trivial ℚ) Y)
    (e : S.a = S.z) (d : ℕ)
    (f : C(T,Y.pt incQ)) (x : T)
    (hu : f x = S.a.tip incQ) (hv : f x = S.z.tip incQ) (c) :
    S.trace incQ d A ((S.W d).gact (placeQ ()) A g c) (mapTo f hu hv 1) =
      S.trace incQ d A c (mapTo f hu hv 1) := by
  have : Nonempty ((S.read.obj Ar.empty).pt incQ) := (S.ends incQ).rootDot.exists_pt
  refine gact_at A g (X := S.read.obj Ar.empty) (S.ev e d)
    (fun z => S.trace incQ d A z (mapTo f hu hv 1)) (fun z => ?_) c
  exact ev_pair A (S.pt incQ) (S.ends incQ) (congrArg (·.pt incQ) e) d f x hu hv z

/-- Galois invariance of evaluation at one, packaged to simplify
kernel conversions through reader base change. -/
private structure UnitLaw {R : Type} [CommRing R] (D : Dia (QP R)) (i : R →+* ℚ)
    (x : T) (d : ℕ) (t : (D.pt (incQ.comp i)).B A →ₗ[A] P A d x x →ₗ[A] A) : Prop where
  eq (c) : t (D.ratAct i A g c) 1 = t c 1

private lemma ratAct_trace {R : Type} [CommRing R] {Y : QP R}
    (S : Reader (trivial R) Y) (i : R →+* ℚ)
    (e : S.a.bc i = S.z.bc i) (d : ℕ)
    (f : C(T,Y.pt (incQ.comp i))) (x : T)
    (hu : f x = S.a.tip _) (hv : f x = S.z.tip _) :
    UnitLaw A g (S.W d) i x d
      ((S.trace (incQ.comp i) d A).compl₂ (mapTo f hu hv)) := by
  constructor
  intro c
  rw [LinearMap.compl₂_apply, LinearMap.compl₂_apply]
  exact gact_trace A g (S.bc i) e d f x hu hv c

end

namespace Sail
open QP

variable {R : Type} [CommRing R]
variable (a : ℚ →+* R) (ha : a.Smooth)
variable (d : ℕ) (x y : (Sch.spec a).pt (.id ℚ))

private lemma unit_raw (A : Type) [CommRing A] [GalTag A] (g : GalAbs ℚ) :
    UnitLaw A g (boat a ha x d) x.1 (Tip a x incQ) d (test a ha x x incQ d A) :=
  ratAct_trace A g (reader a ha x) x.1 (bases a ha x) d
    ((atPt a ha x).hom.pt incQ).hom (Tip a x incQ)
    ((atPt a ha x).hom.tip_eq (atPt_a a ha x x) _)
    ((atPt a ha x).hom.tip_eq (atPt_z a ha x x) _)

private lemma unit_test (A : Type) [CommRing A] [GalTag A] (g : GalAbs ℚ) (c) :
    test a ha x x incQ d A ((boat a ha x d).ratAct x.1 A g c) 1 =
      test a ha x x incQ d A c 1 :=
  (unit_raw a ha d x A g).eq c

lemma woven : (boat a ha x d).Woven :=
  fun i => (woven_iff_threaded_spec a).mpr (fun c => thread a ha x c d i)

variable [(spec a ha).AffCurve]

/-- The paired transports at finite coefficients respect Galois. -/
lemma finite_test (m : ℕ) [NeZero m] (g : GalAbs ℚ) (c)
    (p : RatArc (Sch.spec a) x y) :
    test a ha x y incQ d (ZMod m) ((boat a ha x d).ratAct y.1 _ g c)
      (RatFinite.move (Sch.spec a) d m x y baseEmb (TruncPath.emb g) (cls _ _ p)) =
        test a ha x y incQ d (ZMod m) c (cls _ _ p) := by
  have t := (woven a ha d x).threaded (.spec a incQ)
  obtain ⟨z,rfl⟩ := (t.motionQ_bijective (ZMod m) p).2 c
  have eval (q : RatArc (Sch.spec a) x y) (u) :
      test a ha x y incQ d (ZMod m) (t.motionQ (ZMod m) q u) (cls _ _ q) =
        test a ha x x incQ d (ZMod m) u 1 := by
    have e : append q (1 : RatP (Sch.spec a) (ZMod m) d x x) = cls _ _ q := by
      rw [← cls_refl, append_cls, Path.Homotopic.Quotient.refl_trans]
    rw [← e]
    exact test_motion a ha x x incQ d y (ZMod m) q u 1
  obtain ⟨q,hq,hg⟩ := Dia.ratAct_motion a x y g _ (woven a ha d x) (ZMod m) ha d m p z
  rw [hg, hq, eval, eval, unit_test]

variable (ℓ : ℕ) [Fact ℓ.Prime] (g : GalAbs ℚ)

lemma integral_test (c) (p : RatArc (Sch.spec a) x y) :
    test a ha x y incQ d ℤ_[ℓ] ((boat a ha x d).ratAct y.1 _ g c)
      (RatIntegral.move (Sch.spec a) d x y ℓ baseEmb (TruncPath.emb g) (cls _ _ p)) =
        test a ha x y incQ d ℤ_[ℓ] c (cls _ _ p) := by
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  let := Spool.alg (ℓ := ℓ) n
  change algebraMap ℤ_[ℓ] (ZMod (ℓ^n)) _ = algebraMap ℤ_[ℓ] (ZMod (ℓ^n)) _
  rw [← test_extend, ← test_extend, Dia.ratAct_extB,
    RatIntegral.mod_eq _ _ n, extend_cls]
  exact finite_test ..

lemma extended_test (c) (p : RatArc (Sch.spec a) x y) :
    let u := ((boat a ha x d).pt (incQ.comp y.1)).rational ℓ c
    test a ha x y incQ d ℚ_[ℓ] ((boat a ha x d).ratAct y.1 _ g u)
      (galQ (Sch.spec a) d x y ℓ g (cls _ _ p)) =
        test a ha x y incQ d ℚ_[ℓ] u (cls _ _ p) := by
  dsimp only [Dia.rational]
  rw [← Dia.ratAct_extB, ← extend_cls (R := ℤ_[ℓ]),
    RatIntegral.gal_ext, test_extend, test_extend, integral_test]

lemma rational_test (u p) :
    test a ha x y incQ d ℚ_[ℓ] ((boat a ha x d).ratAct y.1 _ g u)
      (galQ (Sch.spec a) d x y ℓ g p) =
        test a ha x y incQ d ℚ_[ℓ] u p := by
  induction p using P.inductionOn with
  | cls p =>
    obtain ⟨n,c,hc⟩ := ((Et.ft (boat a ha x d) (incQ.comp y.1)).adic ℓ).rat_span u
    rw [← Nat.cast_smul_eq_nsmul ℚ_[ℓ]] at hc
    have t := extended_test a ha d x y ℓ g c p
    dsimp only at t
    rw [hc, Dia.ratAct_smul, map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply] at t
    have ne : ((ℓ ^ n : ℕ) : ℚ_[ℓ]) ≠ 0 :=
      Nat.cast_ne_zero.mpr (pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero)
    exact smul_right_inj ne |>.mp t
  | _ => simp_all

end Sail

namespace QP

theorem impl_pathRat_gal (X : QP ℚ) [X.AffCurve] (d : ℕ) (a b : X.space.pts ℚ)
    (ℓ : Nat.Primes) (g : GalAbs ℚ) (p) :
    (X.scalePath d a b ℚ_[ℓ.val]).symm (galQ X.space d a b ℓ g p) =
      (X.cp d a b).gal ℓ g ((X.scalePath d a b ℚ_[ℓ.val]).symm p) :=
  gal_via_spec X d a b (fun _ _ f hf _ x y =>
    Sail.via_boat f hf d x y (fun l => Sail.rational_test f hf d x y l.val)) ℓ g p

end QP
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
