module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.BeadHdr
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Replete

/-!
# Wide bead embedding

Scalar: restriction has a retraction on a wide bead at the head of a pool.
Also here (without width condition): horizontal knot compatible
with primary columns. See Aft/Dock for dual.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open Log _root_.CategoryTheory CategoryTheory

structure HeadBead (C : Context) where
  bead : Bead C
  reserve : Pool C
  loc : bead.x = reserve.head

variable {C : Context}

abbrev Pool.chosen (P : Pool C) : HeadBead C :=
  ⟨C.wide.on C P.head,P,rfl⟩

lemma Pool.chosen_wide (P : Pool C) : C.R.b < P.chosen.bead.leg.charge :=
  C.lt_wide_charge

local notation "Λ" => C.R.paletteAQ.live

lemma Pool.overD_rat (P : Pool C) (X : Primary) :
    (P.D X).rational.over (Λ P.supp) :=
  fun i j => C.R.aAQ_mem_aqSupport.mpr (P.overD X i j)

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Proj.Hom.over.toFinitePlus {R : P2.Realization} [R.World]
    {X Y : Raw R.W.AQ} {f : X ⟶ Y} {s} (hf : f.over (R.paletteAQ.live s)) (p : Nat.Primes) :
    (f.toFinite p).over ((R.paletteFPlus p).live s) :=
  fun i j => R.le_paletteFPlus_live p _ ((R.af_mem_paletteF p _).mpr (hf i j))

namespace HeadBead

variable (B : HeadBead C)

abbrev supp := B.reserve.supp
abbrev S := B.bead.S.rational

local notation "U" => Proj.rational (Raw.unit C.R.A)

abbrev ι : U ⟶ B.S := B.bead.restriction.rational

lemma subset : B.bead.support ⊆ B.supp := by
  rw [Bead.support,B.loc]
  exact B.reserve.head_subset

lemma ι_over : B.ι.over (Λ B.supp) :=
  fun i j => (Λ).mono B.subset (C.R.aAQ_mem_aqSupport.mpr (B.bead.restriction_over 1 i j))

lemma retract (w : C.R.b < B.bead.leg.charge) : ∃ r : B.S ⟶ U, B.ι ≫ r = 𝟙 _ ∧ r.over (Λ B.supp) := by
  obtain ⟨⟨s,x⟩,P,h⟩ := B
  change x = _ at h
  subst x
  obtain ⟨r,e,f⟩ := P.retract_head s w
  exact ⟨r.rational, (Raw.baseChange _).map_comp .. |>.symm.trans
    ((congrArg (Raw.baseChange _).map e).trans ((Raw.baseChange _).map_id _)),
    fun i j => C.R.aAQ_mem_aqSupport.mpr (f i j)⟩

variable (P : Pool C) (X : Primary) (h : Disjoint B.supp P.supp)

abbrev knot := P.hdr (B.bead.native X)

include h

lemma law : P.HdrLaw (B.bead.native X) B.bead.support :=
  B.bead.hdrLaw P X (h.mono_left B.subset)

omit h in
lemma S_over : B.S.over (Λ B.supp) :=
  fun i j => (Λ).mono B.subset (C.R.aAQ_mem_aqSupport.mpr (B.bead.S_over 1 i j))

variable (p : Nat.Primes)

lemma col (v : X.dR p) :
    (Knot.waist _ _).map ((B.knot P X).push (C.R.af p)) (𝟙 _) ((P.jetD X p).col v) =
      (B.bead.jetD X p).col v :=
  (B.law P X h).write p v _ ((B.bead.jetD X p).col_row v)

end HeadBead
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
