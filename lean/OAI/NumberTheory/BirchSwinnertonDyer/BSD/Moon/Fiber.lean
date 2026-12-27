module
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Base

/-!
Fiber finiteness on geometric points.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory

namespace BSD.Moon

open Land

variable {P X Y Z : Land}

variable {c : Color}

/-- Fiber identification for geometric points. -/
theorem PB.bijOn {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : PB a b f g) (y : Y.Pt) :
    Set.BijOn a {p | b p = y} {x | f x = g y} := by
  refine ⟨fun p hp => (h.apply p).trans (congrArg g hp), ?_, ?_⟩
  · intro p (hp : b p = y) q (hq : b q = y) ha
    exact h.pt_ext ha (hp.trans hq.symm)
  · intro x e
    obtain ⟨p,hp,k⟩ := h.exists_pt x y e
    exact ⟨_, k, hp⟩

theorem Ft.inj_center {f : X ⟶ spec (Ω c)} (hf : Ft f) :
    Set.InjOn Pt.top {x | f x = center c} := by
  rintro ⟨d,x⟩ (hx : Pt.mk d (x ≫ f) = center c) ⟨d',y⟩
    (hy : Pt.mk d' (y ≫ f) = center c) h
  obtain rfl : c = d := congrArg Pt.color hx.symm
  obtain rfl : c = d' := congrArg Pt.color hy.symm
  have aux (z : spec (Ω c) ⟶ X) (hz : Pt.mk c (z ≫ f) = center c) :
      z.scm ≫ f.scm = 𝟙 _ := by
    have : z ≫ f = 𝟙 _ := by unfold center at hz; injection hz
    rw [← comp_scm, this, id_scm]
  exact congrArg _ (arrow_ext
    (ext_of_apply_closedPoint_eq f.scm (aux x hx) (aux y hy) h))

private theorem finite_center {f : X ⟶ spec (Ω c)} (hf : Ft f) :
    {x | f x = center c}.Finite ↔ (Set.univ : Set X.scm).Finite := by
  constructor
  · intro h
    have hfin : (closedPoints X.scm).Finite := (h.image Pt.top).subset (by
      intro x hx
      obtain ⟨z,hz,k⟩ := hf.exists_over_center x hx
      exact ⟨_,hz,k⟩)
    have hclosed : IsClosed (closedPoints X.scm) := by
      simpa only [Set.biUnion_of_singleton] using hfin.isClosed_biUnion
        (show ∀ x ∈ closedPoints X.scm, IsClosed {x} from fun _ hx => hx)
    have : JacobsonSpace (spec (Ω c)).scm :=
      inferInstanceAs (JacobsonSpace (Spec (.of (Ω c))))
    have := LocallyOfFiniteType.jacobsonSpace f.scm
    have e := JacobsonSpace.closure_inter_closedPoints_eq_closure
      (X := X.scm) isClosed_univ.isLocallyClosed
    rw [Set.univ_inter, closure_univ, hclosed.closure_eq] at e
    rwa [← e]
  · exact fun h => Set.Finite.of_finite_image (h.subset (Set.subset_univ _)) hf.inj_center

private theorem bij_fin {α β : Type} {s : Set α} {t : Set β} {f : α → β}
    (h : Set.BijOn f s t) : t.Finite ↔ s.Finite := by
  rw [← h.image_eq]
  exact ⟨fun e => e.of_finite_image h.injOn, fun e => e.image _⟩

variable {f : X ⟶ Y}

theorem Ft.qf_iff (hf : Ft f) : LQF f ↔ ∀ y : Y.Pt, {x | f x = y}.Finite := by
  constructor
  · intro h y
    obtain ⟨P,a,b,k⟩ := hf.pb y.asArrow
    apply (bij_fin (k.bijOn (center _))).mpr
    apply (finite_center (hf.bc k)).mpr
    have := h.bc k
    let c : (spec (Ω y.color)).scm := IsLocalRing.closedPoint _
    have : Subsingleton (spec (Ω y.color)).scm :=
      inferInstanceAs (Subsingleton (Spec (.of (Ω y.color))))
    exact (b.scm.finite_preimage_singleton c).subset (fun _ _ => Subsingleton.elim _ _)
  · intro h
    apply LocallyQuasiFinite.of_finite_preimage_singleton
    intro y
    obtain ⟨y,rfl⟩ := Y.top_surjective y
    obtain ⟨P,a,b,k⟩ := hf.pb y.asArrow
    have ha := (bij_fin (k.bijOn (center _))).mp (h y)
    have hb := (finite_center (hf.bc k)).mp ha
    refine (hb.image a.scm).subset ?_
    intro x hx
    obtain ⟨p,hp,_⟩ := Scheme.exists_preimage_of_isPullback k.scm x
      (IsLocalRing.closedPoint _) hx
    exact ⟨p,trivial,hp⟩

theorem FinMap.ofProper (hf : Proper f) (h : ∀ y : Y.Pt, {x | f x = y}.Finite) :
    FinMap f := by
  have := hf.ft.qf_iff.mpr h
  exact IsFinite.of_isProper_of_locallyQuasiFinite _

theorem Et.fiber_finite (hf : Et f) (y : Y.Pt) : {x | f x = y}.Finite :=
  hf.ft.qf_iff.mp hf.lqf y

theorem FinMap.fiber_finite (hf : FinMap f) (y : Y.Pt) : {x | f x = y}.Finite :=
  hf.ft.qf_iff.mp hf.lqf y

end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
