module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Box
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.BeadHdr
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Activate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade.Tuned

/-!
# Activating arithmetic Tate coordinates
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Wind
open _root_.CategoryTheory CategoryTheory Module Common P4 Log
open scoped _root_.Matrix ComplexConjugate

attribute [local instance] HighOn.enabled

open Lie.Grade P6 SampleFrames SampleSeed Knot Proj.Hom

variable {C : Context} (B : Bead C) (P : Pool C) (hd : Disjoint B.support P.supp)

local notation "U" => Raw.unit C.R.A
local notation "K" => P.hdr (B.native double 2)
local notation "F" => panel P tate 1
local notation "ζ" => (2 * Real.pi * Complex.I : ℂ) ^ 2

variable (v : Voice (panel P tate 1).frame)
local instance : Subsingleton tate.coeff.ι := inferInstanceAs (Subsingleton Unit)

def key (v : Voice (F).frame) : (U).rational ≅ (P.D double).rational := v.mono ()

local notation "e" => key P v

lemma key_hom_over : (e).hom.over (C.R.paletteAQ.live P.supp) :=
  Voice.col_over (F) v ()

lemma key_inv_over : (e).inv.over (C.R.paletteAQ.live P.supp) :=
  Voice.row_over (F) v ()

def c (hd : Disjoint B.support P.supp) (v : Voice (F).frame) :
    (B.D double 2).rational ≅ (B.S 2).rational where
  hom := (K).map (waist _ _) (𝟙 _) (key P v).inv
  inv := (waist _ _).map K (𝟙 _) (key P v).hom
  hom_inv_id := by
    have g := B.hdrLaw P double hd 2
    rw [((simple_unit.push _).tight _).map_comp _ _ (C.R.paletteAQ.live.crossUnion hd)
      g.src g.src.id (key_hom_over P v), Iso.inv_hom_id, Category.id_comp, g.tight.map_id]
  inv_hom_id := by
    have g := B.hdrLaw P double hd 2
    rw [g.tight.map_comp _ _ (C.R.paletteAQ.live.crossUnion hd) g.src g.src.id
      (key_inv_over P v), Iso.hom_inv_id, Category.id_comp]
    exact ((simple_unit.push _).tight _).map_id

lemma key_arch :
    (e).hom.toReal = P.cCol double ((tate.bc 1).col ()) :=
  v.arch ()

open Hodge

lemma key_fin (p) : (e).hom.toFinite p = (P.jetD double p).col (doubleCol p) := by
  have h : doubleCol p = tate.bp 1 p () := by
    apply D.ext
    apply Periods.col_injective
    funext ⟨⟩
    exact (doubleCol_per p).trans (cp_tate 1 p).symm
  rw [h]
  exact v.fin p ()

lemma lead :
    (c B P hd v).inv.toReal = B.cCol double ((tate.bc 1).col ()) 2 := by
  change (Raw.baseChange _).map (map ..) = _
  rw [push_map, push_waist, CategoryTheory.Functor.map_id, ←toReal, key_arch]
  exact P.activate_cCol B hd double _ (tate.bc_real 1 ()) (.inr rfl)

lemma bc : (tate.bc 1).col () () * ζ = 1 := by
  rw [bc_tate]
  rw [show ζ = framePeriod ^ (1 + 1) from (neg_sq _).symm]
  exact inv_mul_cancel₀ (pow_ne_zero 2 framePeriod_ne)

lemma ok : Coiled B (c B P hd v) where
  arch := by
    let a := (Raw.baseChange C.R.W.archAQ).mapIso (c B P hd v)
    refine (cancel_epi a.inv).mp (a.inv_hom_id.trans ?_)
    change 𝟙 _ = (c B P hd v).inv.toReal ≫ _
    rw [lead, B.cCol_psi_assoc, B.cMass_mul, bc, B.cMass_one (.inr rfl)]
  fin p := by
    change (Raw.baseChange _).map (map ..) = _
    rw [push_map, push_waist, CategoryTheory.Functor.map_id, ←toFinite, key_fin]
    exact (B.hdrLaw P double hd 2).write p _ _ (fun _ => (B.jetD _ _ _).col_row ..)

public lemma exists_c : ∃ w, Coiled B w := by
  obtain ⟨Q,h⟩ := Pool.exists_disjoint C (s := B.support) (C.model.countable_pool _)
  obtain ⟨v⟩ := tate_tuned Q 1
  exact ⟨_, ok B Q h.symm v⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Wind
