module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Actor.CrossZip
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GraphGeometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.InflateSing
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.Ops

/-!
# Crossings on varieties; trace

Trace compatibility for all actors (extends the cord trace proof in
Whole.Tone).
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP

open Sing Mesh Cord
open scoped Common.Analytic

variable {R V : Type} [CommRing R] (X : QP R) (b : V → R →+* Qbar)

theorem inflate_fly {v w} (e : Arrow b v w) (x) :
    inflate (X.pt (arch (b w))) ℂ ((X.cord b).fly e x) =
      (e.act.zip e.h.eq).abs X () (inflate (X.pt (arch (b v))) ℂ x) := by
  have h := (Dia.of X).fly_cord b e x
  rw [Actor.cross_eq] at h
  exact h

private theorem inflated (p : X.Proj) (s : R →+* ℂ) (x) :
    ExtQ.aug ℂ ((X.trace p s ℚ).baseChange ℂ x) =
      X.trace p s ℂ (inflate _ _ x) := by
  induction x using ExtQ.induction_emb with
  | emb => rw [ExtQ.baseChange_emb, ExtQ.aug_emb, inflate_emb, X.trace_coeff]; simp
  | add _ _ hx hy => simp only [map_add,hx,hy]
  | smul _ _ hx => simp only [map_smul,hx]

theorem cord_trace (p : X.Proj) {d : ℕ} (hd : X.Dim d) :
    (X.cord b).Hom (tate (geo b) (-d)) (fun v => X.trace p (arch (b v)) ℚ) := by
  refine ⟨fun {v w} (e : Arrow b v w) x => ?_⟩
  have he (y) : (tate (geo b) (-d)).fly e y = (e.wave : ℂ)^(-(d:ℤ)) • y :=
    twist_fly ..
  apply (ExtQ.aug ℂ).injective
  erw [he, map_smul, inflated, inflated, inflate_fly,
    Filter.eventually_pure.mp ((e.act.zip_good e.h.eq).trace p hd), Actor.zip_auto]
  rw [zpow_neg, zpow_natCast, inv_pow]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP
