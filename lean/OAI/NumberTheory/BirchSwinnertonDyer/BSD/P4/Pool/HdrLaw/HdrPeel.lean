module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.HdrLaw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Knot.KnotShunt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.JetPack

/-!
# Horizontal knots through spectator change

If row systems are compatible at some finite prime under extending
by a right spectator, the canonical knot on the extension is given
explicitly from the knot on the small system.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
open _root_.CategoryTheory CategoryTheory Log Knot

variable {C : Context} {V : Primary} {P : Pool C} {X Y X' Y' U : Raw C.R.W.AQ}
    {j : Native C V X Y} {j' : Native C V X' Y'}
    {S : Knot X U X'} {M : Knot Y U Y'}
    {s t a : Set ℝ}

/-- Here s is the core support, t is spectator support and a covers both. -/
theorem HdrLaw.hdr_eq_shunt
    (h' : P.HdrLaw j' a) (h : P.HdrLaw j s)
    (hs : S.Tight) (hm : M.Tight)
    (hu : U.over (C.R.paletteAQ.live t))
    (bs : S.Over (C.R.paletteAQ.live a))
    (ta : t ⊆ a) (st : Disjoint s t)
    (p : Nat.Primes)
    (e : ∀ u, j' p u = (M.push (C.R.af p)).map (S.push (C.R.af p)) (j p u) (𝟙 _)) :
    P.hdr j' = (P.hdr j).shunt S M := by
  have d : Disjoint (s ∪ P.supp) t :=
    Set.disjoint_union_left.mpr ⟨st,h'.disjoint.symm.mono_right ta⟩
  have over : (P.D V).rational.over (C.R.paletteAQ.live P.supp) :=
    fun _ _ => C.R.aAQ_mem_aqSupport.mpr (P.overD ..)
  have ua : U.over (C.R.paletteAQ.live a) :=
    fun _ _ => C.R.paletteAQ.live.mono ta (hu ..)
  refine h'.tight.ext (tight_shunt h.tight hs hm
    (C.R.paletteAQ.live.crossUnion h'.disjoint) (C.R.paletteAQ.live.crossUnion d)
    over hu ua h.over bs) ?_
  suffices m : ((P.hdr j').push (C.R.af p)).hom =
      (((P.hdr j).shunt S M).push (C.R.af p)).hom from
    Proj.Hom.ext_matrix (Matrix.ext fun i r =>
      C.R.af_injective p (Matrix.ext_iff.mpr (congrArg Proj.Hom.matrix m) i r))
  rw [push_shunt]
  refine (h'.columns p).row_ext fun u => ?_
  rw [HdrLaw.columns_row, h'.hom_row, e]
  have push {A B Z : Raw C.R.W.AQ} {K : Knot A B Z} {r : Set ℝ}
      (b : K.Over (C.R.paletteAQ.live r)) :
      (K.push (C.R.af p)).Over ((C.R.paletteFPlus p).live r) :=
    ⟨fun _ _ => C.R.le_paletteFPlus_live p _ ((C.R.af_mem_paletteF p _).mpr (b.hom ..)),
     fun _ _ => C.R.le_paletteFPlus_live p _ ((C.R.af_mem_paletteF p _).mpr (b.inv ..))⟩
  exact (hom_shunt (hs.push _) (hm.push _)
    ((C.R.paletteFPlus p).live.crossUnion h'.disjoint)
    ((C.R.paletteFPlus p).live.crossUnion d)
    (hu.toFinitePlus p) (ua.toFinitePlus p)
    (fun _ _ => (C.R.paletteFPlus p).live.mono Set.subset_union_left (h.tgt.toFinitePlus p ..))
    (push h.over) (push bs)
    (simple_unit_finite C p) ((P.jetD_over V p).row u) (h.hom_row p u)).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
