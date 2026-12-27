module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent.Positive
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent.Insert.Insert
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Facet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Real
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Moving
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Aft.Lanyard
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Fraction

/-!
# The negative step
First recover movement on the dual step: full leg, then step via
horizontal passage and split inclusion-projection.
Then insert inverse columns (`Insert`) into the disjoint pairing.
This gives return (= rational action) for the Lie row matrix.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent
open _root_.CategoryTheory CategoryTheory Probe RAb P3.Vol P2 SharedCat Real Filter
open scoped ENNReal
open P4 Bead P3 Log Common

variable {C : Context} (P : Pool C) (V : Primary) (p : Nat.Primes)

abbrev negN : Lug P where
  X := (P.N V).rational
  over _ _ := C.R.aAQ_mem_aqSupport.mpr (P.overN ..)
  V p := Module.Dual ℚ_[p] (V.dR p)
  jet := P.jetN V
  lit := P.jetN_over V

abbrev negJN : Lug P where
  X := (P.JN V).rational
  over _ _ := C.R.aAQ_mem_aqSupport.mpr ((Pool.showsJN C V).over P _ _)
  V p := Module.Dual ℚ_[p] (V.tangent p)
  jet := P.jetJN V
  lit p := (Pool.shows_jetJN C V p).over P

lemma carriable_negN : (negN P V).Carriable := by
  intro _ _ t Q d hx s s' m
  let B := Lug.post Q
  choose k hk he using fun z => Aft.boarding (B z) P V d
  let A z : (negN P V).Camp (B z) := ⟨_, _, hk z, d⟩
  have e z p : (A z).jet p = (B z).bead.jetN V p := Columns.ext (he z p)
  obtain ⟨f, g, h, tr⟩ := movesN V t Q.head hx m
  refine Lug.of_rows (A s) (A s') h (.play g) (fun p u => ?_)
  rw [e, e]
  exact perform_square p (tr p u)

lemma carriable_negJN : (negJN P V).Carriable :=
  (carriable_negN P V).sub (L := negJN P V) (a := (P.incJN V).rational)
    (rat_lit ((Pool.shows_incJN C V).over P))
    (rat_lit ((Pool.shows_projJN C V).over P))
    (fun p => (V.tan p).dualMap) (P.jetJN_inc V) (ration_split (P.incJN_projJN V))

open Module

variable {d : Type} [Fintype d] [DecidableEq d]

def dualCols (e : Basis d ℚ_[p] (V.tangent p)) :=
  (P.jetJN V p).embed e.dualBasis ()

theorem negative_motion (e : Basis d ℚ_[p] (V.tangent p)) :
    Mobile (domain (dualCols P V p e)) :=
  (carriable_negJN P V).mobile p e.dualBasis _ (fun _ _ => rfl)

theorem returns_J (e : Basis d ℚ_[p] (V.tangent p))
    (f : Matrix (P.J V).shape d C.R.AQ)
    (hf : f.map (C.R.af p) = (P.jetJ V p).embed e ())
    (fs : ∀ a k, f a k ∈ C.R.paletteAQ.live P.supp) :
    Returns ((P.jetJ V p).coord e ()) := by
  obtain ⟨Q, h⟩ := Pool.exists_disjoint C P.countable_supp
  obtain ⟨E, hE⟩ := Aft.exists_pairing V P Q h.symm
  have cross x (hx : x ∈ C.R.paletteAQ.live P.supp) b k :
      Commute (C.R.af p x) (dualCols Q V p e b k) :=
    (C.R.paletteFPlus p).live.commute h.symm _
      (C.R.le_paletteFPlus_live p _ ((C.R.af_mem_paletteF p _).mpr hx)) _
      (((Pool.shows_jetJN C V p).col _).over Q b ())
  have pa : E.map (C.R.af p) * dualCols Q V p e = ((P.jetJ V p).coord e ()).transpose := by
    ext a k
    rw [Matrix.transpose_apply, Columns.coord_apply]
    have ek : e.coord k = e.dualBasis k := by simp
    rw [ek]
    exact congrArg (· a ()) (hE p (e.dualBasis k))
  let : Subsingleton (((Raw.unit C.R.A).finite p).shape) := inferInstanceAs (Subsingleton Unit)
  refine Insert.returns_rows f (P.J V).rational.proj (Q.JN V).rational.proj E _ pa
    (Columns.coord_proj ..) ?_ ((Q.jetJN V p).proj_embed e.dualBasis ())
    ⟨_, (Q.jetJN V p).embed_coord e.dualBasis ()⟩ (fun a k => cross _ (fs a k))
    (fun a x => cross _ (C.R.aAQ_mem_aqSupport.mpr (P.overJ ..)))
    (negative_motion Q V p e)
  rw [hf]
  exact Columns.coord_embed _ _ _ (Pool.cp_unit_diag p)

theorem negative (Y : GS ℚ) [Y.IsSplitSemiAV] (b : Basis d ℚ Y.Lie)
    (f : Matrix (P.J Y.primary).shape d C.R.AQ)
    (hf : f.map (C.R.af p) = P.cpInv Y p b)
    (ha : f.map C.R.W.archAQ = P.crInv Y b) :
    Returns (P.cp Y p b) := by
  refine returns_J P _ p _ f hf (fun a k => Pool.reserve_support _ p _ ?_ ?_)
  · change Pool.RealPin _ (f.map C.R.W.archAQ a k)
    rw [ha]
    exact Pool.real_pin (P.archLie_col_over _ _ a ())
  · change f.map (C.R.af p) a k ∈ _
    rw [hf]
    exact (P.jetJ_over _ p).col _ a ()

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent
