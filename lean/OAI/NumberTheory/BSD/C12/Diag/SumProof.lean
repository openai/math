module

public import OAI.NumberTheory.BSD.C12.Diag.Sum
public import OAI.NumberTheory.BSD.C03.LimitComplete.Gap
public import OAI.NumberTheory.BSD.C03.Transport.LimitGap
import OAI.NumberTheory.BSD.C03.Slope.Law
import OAI.NumberTheory.BSD.Central.Arith.Scalable
import OAI.NumberTheory.BSD.C03.Transport.PlaceLift

/-!
# Existence of screens and sum screens

Assemble ScreenAPI using arithmetic limit, completeness,
place lifting and flattening APIs.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.Deck
open AC Filter

section

variable {G : PhaseGroup} (D : Deck G) {I : Type} {u : Ultrafilter I}

private theorem liftPlace {B : AC} [B.Tensor]
    (tr : Transport u (fun _ => D.A) B) [tr.IsLimit] :
    ∃ v : B.BarePlace, v.n = 1 ∧ v.IsMonoidal ∧ tr.BarePlaceLink (fun _ => D.v.toBarePlace) v :=
  tr.exists_barePlace _ zero_lt_one (by simp)

variable [_root_.OAI.NumberTheory.BSD.AC.LimitCompleteAPI]
  [_root_.OAI.NumberTheory.BSD.AC.Transport.LimitAPI]

private def screenOfLimit {B : AC} [B.Tensor]
    (tr : Transport u (fun _ => D.A) B) [tr.IsLimit] : D.ScreenAt u :=
  letI : B.TorsionComplete := (LimitCompleteAPI.get tr).1
  letI : B.Tilted := tr.tilted
  letI : B.Ambient := {}
  letI : B.Scalable := tr.scalable
  { B
    tr
    k := tr.pushKLin (fun _ => D.k)
    linear := tr.linear_pushKLin _
    v := (liftPlace D tr).choose
    v_n := (liftPlace D tr).choose_spec.1
    monoidal := (liftPlace D tr).choose_spec.2.1
    v_link := (liftPlace D tr).choose_spec.2.2 }

end

private theorem outer_linear {G : PhaseGroup} {D : Deck G}
    {I : Type} {J : I → Type} {u : Ultrafilter I}
    (s : ∀ i, D.Screen (J i))
    (F : D.ScreenAt (uSum u fun i => (s i).u))
    (P : Transport u (fun i => (s i).B) F.B)
    (w : P.Flatten (fun i => (s i).tr) F.tr) :
    P.Linear (fun i => (s i).k) F.k := by
  refine .of_G_unit fun r => ?_
  apply (w.G.relHom_iff (f := fun _ => D.k.G.map D.A.G.unit r)
    (fun i => (s i).linear.G.rel_scalar (s i).tr.G.unitLink r)).mp
  rw [w.monoidal.link_unit]
  exact F.linear.G.rel_scalar _ r

variable [_root_.OAI.NumberTheory.BSD.AC.LimitCompleteAPI]
  [_root_.OAI.NumberTheory.BSD.AC.Transport.LimitAPI]
  [_root_.OAI.NumberTheory.BSD.AC.Transport.FlattenAPI]

public theorem screenAPI : ScreenAPI where
  at_u {G} D {I} u _ := by
    obtain ⟨B, t, P, hp⟩ := Transport.exists_limit u (fun _ => D.A)
    exact ⟨screenOfLimit D P⟩
  sum {G D I J} u s _ := by
    obtain ⟨B, t, P, hp⟩ := Transport.exists_limit u (fun i => (s i).B)
    obtain ⟨R, hr, ⟨w⟩⟩ := P.exists_flatten (fun _ => D.A) (fun i => (s i).tr)
    exact ⟨@Screen.Sum.mk _ _ _ _ _ _ (screenOfLimit D R) P hp (outer_linear s (screenOfLimit D R) P w) w⟩

end OAI.NumberTheory.BSD.Deck
