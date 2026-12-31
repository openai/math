module

public import OAI.NumberTheory.Langlands.IntegerDb
public import OAI.NumberTheory.Langlands.DG.DMap.DMap
public import OAI.NumberTheory.Langlands.Cuts.TExact
import OAI.NumberTheory.Langlands.PriceCuts
import OAI.NumberTheory.Langlands.Price.IntegralBasic
import OAI.NumberTheory.Langlands.Cuts.HeartGeneration
import OAI.NumberTheory.Langlands.DG.Exact

/-!
# Db: t-exactness and displays

Criteria by checking just `up`. For displays it suffices to check
phase-zero and charge. No hypotheses on other prices.
-/

public section

namespace OAI.NumberTheory.Langlands.DG.Db

open CategoryTheory

variable [Law] {A : Ac.{0}} [QLinear A] [Abel A] [Measured A]

lemma lifts_unit (X : (price A).heart (-1/2)) :
    ∃ Y, Nonempty ((up A).obj Y ≅ X.1) := by
  obtain ⟨Y,⟨i⟩⟩ := (unit_equiv A).essSurj X
  exact ⟨Y,⟨i.unheart⟩⟩

section

variable {C : TriCat.{0}} {Q : Cuts C} {q : ℝ} {F : (Db A).Obj ⥤ C}

lemma tExact (h : TriCat.Exact (C := (Db A).triCat) F)
    (b : ∀ X, Q.Ioc q (q+1) (F.obj ((up A).obj X))) :
    (price A).TExact (-1/2) Q q F := by
  refine ⟨h, ?_⟩
  intro X x
  obtain ⟨Y,⟨i⟩⟩ := lifts_unit (A := A) ⟨X,x⟩
  exact ⟨Q.high_iso (b Y).1 (F.mapIso i),Q.low_iso (b Y).2 (F.mapIso i)⟩

/-- Phase-zero on the heart implies preservation of cuts at every price. -/
lemma high_low (h : TriCat.Exact (C := (Db A).triCat) F)
    (b : ∀ X, Q.Icc 0 0 (F.obj ((up A).obj X))) (p : ℝ) (Y : (Db A).Obj) :
    ((price A).High p Y → Q.High p (F.obj Y)) ∧
    ((price A).Low p Y → Q.Low p (F.obj Y)) := by
  let k := ⌊p⌋
  have h₁ : (k:ℝ) ≤ p := Int.floor_le _
  have h₂ : p < k + 1 := Int.lt_floor_add_one _
  let q := p - ((k:ℝ) + 1)
  have t : (price A).TExact (-1/2) Q q F :=
    tExact h fun X =>
      ⟨(b X).1 (by dsimp [q]; linarith), Q.low_mono (b X).2 (by dsimp [q]; linarith)⟩
  have s : q + ((k+1:ℤ):ℝ) = p := by simp [q]
  constructor
  · intro x
    rw [← s]
    apply t.high_n
    exact ((integral A).high_iff (k := k) (by push_cast; linarith) (by push_cast; linarith)).mpr
      ((integral A).high_floor.mp x)
  · intro x
    rw [← s]
    apply t.low_n
    exact ((integral A).low_iff (k := k) (by push_cast; linarith) (by push_cast; linarith)).mpr
      ((integral A).low_floor.mp x)

lemma charge (P : Price C) {r : ℝ} (h : TriCat.Exact (C := (Db A).triCat) F)
    (b : ∀ X, P.Z (F.obj ((up A).obj X)) = (r : ℂ) * len A X) (Y : (Db A).Obj) :
    P.Z (F.obj Y) = (r : ℂ) * (price A).Z Y := by
  have l : IsCharge (C := (Db A).triCat) (fun X => P.Z (F.obj X)) :=
    fun _ _ _ e => P.isCharge (e.map h)
  have m : IsCharge (C := (Db A).triCat) (fun X => (r : ℂ) * (price A).Z X) :=
    fun _ _ _ e => (congrArg ((r : ℂ) * ·) ((price A).isCharge e)).trans (mul_add ..)
  refine congrFun ((price A).charge_ext_heart (-1/2) l m ?_) Y
  intro X
  obtain ⟨Z,⟨i⟩⟩ := lifts_unit X
  rw [← l.iso i, ← m.iso i, up_Z, b]

end

variable {D : DGCat.{0}} [Stable D]

theorem shows {P : Price D.triCat} {r : ℝ} (F : Db A ⟶ D) (r0 : 0 < r)
    (b : ∀ X, P.Icc 0 0 (F.obj ((up A).obj X)))
    (z : ∀ X, P.Z (F.obj ((up A).obj X)) = (r : ℂ) * len A X) :
    F.Shows (price A) P r :=
  ⟨r0, charge (F := F.h) P F.rep.exact z,
    fun p Y => (high_low (Q := P.toCuts) (F := F.h) F.rep.exact b p Y).1,
    fun p Y => (high_low (Q := P.toCuts) (F := F.h) F.rep.exact b p Y).2⟩

theorem tExact_realize {P : Cuts D.triCat} {p} {f : AF A (P.heart p)} {F : Enh (Db A) D}
    (e : up A ⋙ F.h = Cuts.into f) :
    (price A).TExact (-1/2) P p F.h :=
  tExact F.exact fun X => by
    change P.Ioc _ _ ((up A ⋙ F.h).obj X)
    rw [e]
    exact (f X).2

/-- Enhanced realization in the heart of an integer price,
scaling lengths by a positive factor, necessarily shows. -/
theorem shows_realize {P : Price D.triCat} (i : P.IsIntegral)
    {f : AF A (P.heart (-1/2))} {r : ℝ}
    (h : letI := i.iMeasured; f.Scales r) (r0 : 0 < r)
    {F : Enh (Db A) D} (e : up A ⋙ F.h = Cuts.into f) :
    (DMap.mk F).Shows (price A) P r := by
  let := i.iMeasured
  have j (X) : (DMap.mk F).obj ((up A).obj X) ≅ (f X).1 :=
    DMap.objMk F _ ≪≫ (eqToIso e).app X
  refine shows _ r0 (fun X => ?_) fun X => ?_
  · have k := i.pure_iHeart (f X)
    exact ⟨fun _ a => P.high_iso (k.1 a) (j X).symm, P.low_iso k.2 (j X).symm⟩
  · rw [P.Z_iso (j X), i.Z_iHeart, ← i.iMeasured_length, h.len_mul, Complex.ofReal_mul]

end OAI.NumberTheory.Langlands.DG.Db
