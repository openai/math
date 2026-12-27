module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent.Lug.Carrier
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Finite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.JetPack
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Moving

/-!

# Moving on positive legs

Moving full, then on leg quotient; close up & access digit transport.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent
open _root_.CategoryTheory CategoryTheory Probe RAb P3.Vol P2 SharedCat P4 Bead P3 Log Common
open scoped ENNReal

variable {C : Context} (P : Pool C) (V : Primary) (p : Nat.Primes)

abbrev posD : Lug P where
  X := (P.D V).rational
  over := P.overD_rat V
  V := V.dR
  jet := P.jetD V
  lit := P.jetD_over V

abbrev posJ : Lug P where
  X := (P.J V).rational
  over _ _ := C.R.aAQ_mem_aqSupport.mpr (P.overJ ..)
  V := V.tangent
  jet := P.jetJ V
  lit := P.jetJ_over V

lemma carriable_posD : (posD P V).Carriable := by
  intro _ _ t Q d hx s s' m
  let B := Lug.post Q
  let A z : (posD P V).Camp (B z) := ⟨_, _, ((B z).law P V d).tight, d⟩
  have e z p : (A z).jet p = (B z).bead.jetD V p :=
    Columns.ext (fun v => (B z).col P V d p v)
  obtain ⟨f, g, h, tr⟩ := movesD V t Q.head hx m
  refine Lug.of_rows (A s) (A s') h (.play g) (fun p u => ?_)
  rw [e, e]
  exact perform_square p (tr p u)

lemma ration_split {X Y : Raw C.R.A} {i : X ⟶ Y} {r : Y ⟶ X}
    (e : i ≫ r = 𝟙 X) : i.rational ≫ r.rational = 𝟙 _ := by
  rw [Proj.Hom.rational, Proj.Hom.rational, ← Functor.map_comp, e, (Raw.baseChange _).map_id]

lemma rat_lit {X Y : Raw C.R.A} {a : X ⟶ Y} {s}
    (h : a.over (C.R.palette.live s)) : a.rational.over (C.R.paletteAQ.live s) :=
  fun _ _ => C.R.aAQ_mem_aqSupport.mpr (h _ _)

lemma carriable_posJ : (posJ P V).Carriable :=
  (carriable_posD P V).quot (M := posJ P V) (a := (P.projJ V).rational) (g := (P.incJ V).rational)
    (rat_lit ((Pool.shows_projJ C V).over P))
    V.tan (P.jetD_projJ V) (ration_split (P.incJ_projJ V))

theorem positive_motion (Y : GS ℚ) [Y.IsSplitSemiAV]
    {j : Type} [Finite j] (b : Module.Basis j ℚ Y.Lie) :
    Mobile (domain (P.cpInv Y p b)) :=
  (carriable_posJ P Y.primary).mobile p (Y.emptyMotive.tangentBasis p b) _ (fun _ _ => rfl)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent
