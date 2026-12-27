module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Bubble.Lateral
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Woven.Tread
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.AdicSing
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GalAlt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.QPFinite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Invariant
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.WebRep
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Fields
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bouquet

/-!
# Dyadic compact specialization

For a model with woven punctured family, the compact specialization
commutes with tangential Galois. We first prove the result on
cohomology with finite ring coefficients, using marking and rewinding.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set Metric Filter
open _root_.Topology Topology

namespace BSD.P6.PoGeo.Bubble

open CategoryTheory
open BSD.Common BSD.Plate BSD.Ad.Door
open scoped BSD.Common.Analytic
open Sing

/-! ## Galois extension -/

section Extend
variable {K : Type} [CommRing K]
  (X : QP K) (b : K →+* Qbar)
  (R : Type) [CommRing R] [GalTag R] (s : ℂ ≃+* ℂ)

private lemma fly_restrict {a : K →+* ℂ} {τ : Qbar →+* ℂ}
    (ha : s.toRingHom.comp (arch b) = a)
    (hs : s.toRingHom.comp qbarComplex.toRingHom = τ)
    (e : τ.comp b = a) :
    fly X R s ha = X.galAt R b qbarComplex.toRingHom τ rfl e := by
  subst τ
  subst a
  exact X.gal_extend b R qbarComplex.toRingHom (.id _) s.toRingHom

lemma fly_gact {g : GalAbs ℚ} (hg : g ∈ fixer b)
    (hs : ∀ z, s (qbarComplex z) = qbarComplex (g z))
    (h : s.toRingHom.comp (arch b) = arch b) :
    fly X R s h = X.gact b R g :=
  (fly_restrict X b R s (τ := arch g.toAlgHom.toRingHom) h (RingHom.ext hs)
    (congrArg arch ((mem_fixer b g).mp hg))).trans (X.galAt_eq_gact R b hg)

end Extend

variable {L : Latch} {Y : QP L.R} {A : QP L.K}

abbrev foot (L : Latch) := L.K.val.toRingHom

lemma foot_fixed (g : L.G) : g.val ∈ fixer (foot L) :=
  (mem_fixer ..).mpr (RingHom.ext (fun x ↦ g.2 x))

lemma extend (g : L.G) :
    ∃ s : ℂ ≃+* ℂ, (∀ z, s (qbarComplex z) = qbarComplex (g.val z)) ∧
      s.toRingHom.comp L.σ = L.σ := by
  have := countable_Qbar
  obtain ⟨s, hs⟩ := complex_conjugate_embeddings qbarComplex.toRingHom
    (arch g.val.toAlgHom.toRingHom) (RingHom.injective _) (RingHom.injective _)
  refine ⟨s, hs, RingHom.ext (fun x ↦ (hs x).trans ?_)⟩
  exact congrArg qbarComplex (g.2 x)

/-! ## Finite coefficients -/

section Finite
variable (m : Model L Y A) (t : Tip L.U) (w : Y.Woven)
    (R : Type) [CommRing R] [Finite R]

abbrev web := (Dia.of Y).web (.of w) R

lemma rep : (web w R).Representable :=
  Dia.web_rep _ _ R L.minus.C (RingHom.smooth_algebraMap.mpr inferInstance)

lemma cast {a b : L.R →+* ℂ} (h : a = b) (x : Y.B a R) :
    (web w R).cast h x = (show Y.B b R from h ▸ x) := by
  subst b
  exact (web w R).cast_refl (b := a) x

namespace Ink
variable {w R}
  {r : Ram L} (i : Ink r (web w R))

abbrev marks : r.Marks Y R := i.mark

lemma marks_flat :
    ((w.threaded r.param).transport R).Flat (r.sectionOf i.marks) := by
  intro a b p
  induction p using Path.Homotopic.Quotient.ind with
  | mk p =>
    have e := i.flat p
    erw [Dia.web_tr_map] at e
    exact e

private lemma bouquet {L : Latch} (d : Fill L) : IsBouquet d.P :=
  have h : PlaneLike L.U := ⟨_, L.minus.finite_compl, by
    rw [compl_compl]
    exact ⟨.refl _⟩⟩
  h.isBouquet.of_cover d.cover_loc

lemma marks_prelim :
    ∃ x, ∀ e, Y.toFiber r.param R e x = r.sectionOf i.marks e := by
  have := r.w.cover_loc.metrizableSpace
  exact (w.threaded r.param).single.exists_toFiber (bouquet r.w) i.marks_flat

lemma represents_some : ∃ n b, r.Represents m n i.marks b := by
  obtain ⟨x, hx⟩ := i.marks_prelim
  let := Fintype.ofFinite R
  exact ⟨⟨Fintype.card R, Fintype.card_pos⟩,
    r.represents_of_prelim m _ (Nat.cast_card_eq_zero R) i.marks x hx⟩

variable {m} {n : ℕ+} {b : Betti (r.Last m n) R} (hb : r.Represents m n i.marks b)

include hb

lemma spill_centralValue (c) (hc : r.Center n c) :
    m.spill t (w.threaded _) R (i.centralValue n t c hc) =
      bPull (r.continuous_restrictC m n c hc) R b := by
  obtain ⟨d, ⟨B⟩⟩ := r.exists_bridge n t c hc
  rw [i.via_bridge n t B, cast]
  exact hb.spill _ B hc _ (r.over_tip n t B) (L.probe_power t r.k)

lemma represents_fly (s : ℂ ≃+* ℂ) (h : s.toRingHom.comp L.σ = L.σ) :
    r.Represents m n i.marks (fly (r.family m n i.et) R s h b) := by
  refine r.represents_fly m n i.et s h i.marks ?_ hb
  intro c q hc
  exact i.gal s.toRingHom (r.w.ev_π_map n _ h c).symm q hc
    ((r.move_over n s h c q).mpr hc)

end Ink

lemma Model.spill_gact_finite (g : L.G) (x : Y.B (L.probe t) R) :
    A.gact (foot L) R g.val (m.spill t (w.threaded _) R x) =
      m.spill t (w.threaded _) R ((L.tangent t g).act _ (rep w R) x) := by
  obtain ⟨s, hs, h⟩ := extend g
  obtain ⟨r, ⟨i⟩⟩ := Ink.exists_of_rep t (rep w R)
  obtain ⟨n, b, hb⟩ := i.represents_some m
  obtain ⟨c, hc, rfl⟩ := i.onto n t x
  rw [← fly_gact A (foot L) R s (foot_fixed g) hs h,
      i.tangent n t _ g s.toRingHom hs h,
      i.spill_centralValue t hb,
      i.spill_centralValue t (i.represents_fly hb s h)]
  exact r.fly_center m n i.et s h c hc b

end Finite

namespace Model

variable (m : Model L Y A) (t : Tip L.U) (w : Y.Woven)
  (g : L.G)

-- For `arch (foot L)` vs `L.σ`.
attribute [local instance_reducible] Strip.emb AlgHom.comp RingHomClass.toRingHom
  MonoidHomClass.toMonoidHom MulHomClass.toMulHom in
lemma spill_gact :
    ∀ (R : Type) [CommRing R] [GalTag R] (x : Y.B (L.probe t) R),
      A.gact (foot L) R g.val (m.spill t (w.threaded _) R x) =
        m.spill t (w.threaded _) R (w.tread L.webBase R (L.tangent t g) x) := by
  refine Sing.adic_eq₁ (Y.finiteType_pt (L.probe t)) (A.finiteType_pt (arch (foot L))) ?_ ?_ ?_
  · intro R _ _ x
    rw [w.tread_fin]
    exact spill_gact_finite m t w R g x
  · intro p _ R _ _ u x
    rw (transparency := .instances) [A.bCoeff_gact, ← m.spill_coeff t (w.threaded _),
      ← m.spill_coeff t (w.threaded _), w.bCoeff_tread]
  · simp only [map_nsmul, implies_true]

end Model

end BSD.P6.PoGeo.Bubble

end OAI.NumberTheory.BirchSwinnertonDyer
