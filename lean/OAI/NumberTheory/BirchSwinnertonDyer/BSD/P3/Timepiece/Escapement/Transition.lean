module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Sky
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Pay
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Canopy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.MatrixRebase

/-!
# Comparing precisions

Reduction-compatible dramas give sky comparisons over the canonical
transition on wire objects.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement

open _root_.CategoryTheory CategoryTheory P2 Refinement Log

variable {R : Realization} {n m : ℕ}

namespace Bridge

variable (d : m ∣ n) {S : Subring (End (R.Wmod n))} {V : Subring (End (R.Wmod m))}
    (h : ∀ x ∈ S, R.red d x ∈ V)

abbrev F := RawOver.baseChange (R.red d) h

abbrev enter (R : Realization) (n : ℕ) :=
  (Raw.evaluateFrame (Raw.unit (End (R.Wmod n)))).unitIso.inv

abbrev U (S : Subring (End (R.Wmod n))) := vunit (RawOver S)
abbrev U' := ((F d h).obj (U S)).raw
abbrev link := (Vec.pushIso (F d h)).inv

theorem pre :
    (enter R n) ≫ (R.readTrans d h).app (U S) =
      R.trans d ≫ (Raw.evaluateFrame (U' d h)).incl () :=
  (Raw.evaluateFrame (U S).raw).incl_transport (R.redFrame d _) _ (R.compatible_redFrame d _) ()

theorem post :
    (Raw.evaluateFrame (U' d h)).incl () ≫ (R.read m V).map (link d h) =
      enter R m := by
  let X := Raw.evaluateFrame (U' d h)
  let Y := Raw.evaluateFrame (Raw.unit (End (R.Wmod m)))
  change X.incl () ≫ X.map Y (link d h).raw = Y.incl ()
  apply Y.proj_ext
  rintro ⟨⟩
  rw [Category.assoc, Raw.Frame.incl_map_proj, Raw.Frame.incl_proj]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem thru :
    (R.applyReps n S).inv.app (U S) ≫
        sendCash (R.applyTrans d h)
          (Vec.pushIso (Obj.change (F d h))).inv =
      (R.readTrans d h).app (U S) ≫
        (R.read m V).map (link d h) ≫ (R.applyReps m V).inv.app (U V) := by
  change _ ≫ (R.applyTrans d h).app ((reps _).obj (U S)) ≫
    (reps _ ⋙ R.apply m V).map (link d h) = _
  rw [R.applyTrans_reps_inv_assoc]
  exact congrArg ((R.readTrans d h).app (U S) ≫ ·)
    ((R.applyReps m V).inv.naturality (link d h)).symm

set_option backward.isDefEq.respectTransparency false in
theorem meter :
    (meterUnit S).inv ≫
        sendCash (R.applyTrans d h)
          (Vec.pushIso (Obj.change (F d h))).inv =
      R.trans d ≫ (meterUnit V).inv := by
  change ((enter R n) ≫ (R.applyReps n S).inv.app (U S)) ≫ _ =
    R.trans d ≫ enter R m ≫ (R.applyReps m V).inv.app (U V)
  rw [Category.assoc, thru, ← Category.assoc, pre, Category.assoc,
    ← Category.assoc (Raw.Frame.incl _ _), post]

end Bridge

@[expose] public def redWire (R : Realization) (c : Nat.Primes) (h : m ≤ n) :
    W R c n ⟶ W R c m :=
  ⟨R.trans (pow_dvd_pow _ h)⟩

variable [R.World] {z : ℝ} {c p : Nat.Primes}
variable {I : Type} [Fintype I] [LinearOrder I]

namespace Drama

variable {A : Drama R z c p n} {A' : Drama R z c p m} (B : Block z I)
variable (h : m ≤ n)

public theorem skyRed
    (step : A.program.baseChange ((R.refining z c p).plusRedHom h)
      ((R.refining z c p).plusRedHom_supported h) = A'.program)
    (u : Ultrafilter ℕ) :
    Nonempty (Sky u (fun _ => A) (fun _ => A') B 0
      ((reel R u).rawArrow _ _ (fun _ => redWire R c h))) := by
  let g : A.program.Rebase A'.program :=
    ⟨_, _, step⟩
  let t := R.applyTrans (pow_dvd_pow _ h)
    (fun _ hx => (R.refining z c p).red_mem h (s := B.s) hx)
  refine canopy_const _ A A' B 0 (redWire R c h)
    (fun k => payMap t (g.txn B) ((twistRot_zero _).symm.trans k)) ?_ ?_
  · exact fun _ _ hd he => payMap_naturality _ _ _ _ hd he
  · exact meter_payMap t (g.txn B) _ (Bridge.meter ..) (g.unit B) _

end Drama

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement
