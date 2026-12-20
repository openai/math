module

public import OAI.NumberTheory.BSD.Central.Arith.Build
public import OAI.NumberTheory.BSD.Central.Arith.Extend
public import OAI.NumberTheory.BSD.C04.LocalEval.Defs
public import OAI.NumberTheory.BSD.C03.Transport.LimitGap
public import OAI.NumberTheory.BSD.C03.LimitComplete.Gap
import OAI.NumberTheory.BSD.Central.Arith.Constructor
import OAI.NumberTheory.BSD.Central.Arith.Arithmetic
import OAI.NumberTheory.BSD.Central.Arith.Scalable
import OAI.NumberTheory.BSD.Central.Arith.Charts
import OAI.NumberTheory.BSD.Central.Arith.TransportSector
import OAI.NumberTheory.BSD.Central.Arith.Dense
import OAI.NumberTheory.BSD.C03.Transport.PlaceSpec
import OAI.NumberTheory.BSD.C03.Transport.PlaceLift
import OAI.NumberTheory.BSD.C03.Place.Dense
import OAI.NumberTheory.BSD.C03.Coord.Place
import OAI.NumberTheory.BSD.C03.Slope.Law

/-!
# Formation of arithmetic systems

The literal coordinates constructed via transport in `Charts` (including with varying
fields) intertwine regions, since they preserve line forms. Hence the extended specialization
operations at rational places can also be transported to a limit. Compatibility at spots
then follows by projecting. See also `Constructor`.

For strong extensions, the same construction works given specialization extensions.
-/

noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Filter

namespace OAI.NumberTheory.BSD
open Lit

attribute [local instance] AC.Coord.hasPlaces

namespace AC.Transport.Charts

variable {ι : Type*} {u : Ultrafilter ι} {A : ι → AC} {B : AC}
    [∀ i, (A i).Tensor] [B.Tensor] {P : Transport u A B} (S : P.Charts)

private theorem bare_match (r : Region ⊤) (w : ∀ i, (A i).BarePlace)
    [∀ i, (w i).IsMonoidal]
    (h : ∀ᶠ i in (u : Filter ι), ∃ s : Region (S.fields i),
      s.extend le_top = r ∧ w i = (S.c i).here s) :
    P.BarePlaceLink w (S.coord.here r) := by
  apply barePlaceLink_of_line
  intro t
  obtain ⟨d,hd⟩ := S.exists_budget (t • r.budget)
  rw [Coord.line_here]
  apply (S.rel_line hd).of_eq_eventually
  refine (hd.and h).mono ?_
  rintro i ⟨hi, s, rfl, hs⟩
  have : d i = t • s.budget := by
    ext x
    exact congrArg (fun b => b x) hi
  rw [this, hs, Coord.line_here]

theorem bare_match_rat (p) (w : ∀ i, (A i).Place)
    (h : ∀ᶠ i in (u : Filter ι), (w i).toBarePlace = (S.c i).place p) :
    P.BarePlaceLink (fun i => w i) (S.coord.place p) :=
  S.bare_match (.rat p) _ (h.mono fun _ hi => ⟨.rat p, rfl, hi⟩)

open BarePlace

variable [EvalGap] [B.Ambient] [B.Ntensor] [B.Scalable]

theorem build_vary [P.IsOnto] [∀ i, (A i).Dense] [∀ i, (A i).Ambient] :
    ∃ d : B.Arithmetic, ArithSys.Meets S.c d.sys P := by
  let v p i := ((S.c i).place p).toPlace
  choose σ hσ using fun p => (S.bare_match_rat p (v p) (.of_forall fun _ => rfl)).exists_spec
  let T := (S.coord.arithmetic σ).sys
  refine ⟨T.data, ?_, ?_⟩
  · intro p w hw
    refine (hσ p).of_projects ?_ (.refl _) (S.bare_match_rat p w hw)
    exact hw.mono fun _ hi => Place.projects _ _ (by rw [hi]; exact .refl _)
  · intro K _ p x w hw
    refine (hσ p).of_projects ?_ (T.projects x) ?_
    · refine ((S.exhausts K).and hw).mono fun i hi => Place.projects _ _ ?_
      rw [hi.2 hi.1]
      exact (((S.c i).splits hi.1 p).branch x).each
    · exact S.bare_match (x.region _) _ (((S.exhausts K).and hw).mono
        fun i hi => ⟨x.region hi.1, rfl, hi.2 hi.1⟩)

end AC.Transport.Charts

namespace ArithSys

variable {B : AC} [B.Tensor]

section

variable {ι : Type*} {u : Ultrafilter ι} (S : ι → ArithSys)
    (P : AC.Transport u (fun i => (S i).A) B)

private def charts : P.Charts where
  fields _ := ⊤
  c i := (S i).coord
  exhausts _ _ := .of_forall fun _ => le_top

private theorem bare (p) :
    P.BarePlaceLink (fun i => (S i).rat p) ((charts S P).coord.place p) :=
  (charts S P).bare_match_rat p _ (.of_forall fun _ => rfl)

variable [AC.BarePlace.EvalGap] [B.Ambient] [B.Ntensor] [B.Scalable]

private theorem form_transport (σ : ∀ p, ((charts S P).coord.place p).Spec)
    (h : ∀ p, P.PlaceLink (fun i => (S i).rat p) ⟨_, σ p⟩) :
    Nonempty (TransportData S ((charts S P).coord.arithmetic σ).sys P) := by
  let Q := charts S P
  obtain ⟨d,_⟩ := TransportData.exists_of_coordinates
    (S := S) (T := (Q.coord.arithmetic σ).sys) (F := P)
    rfl Q.link (fun _ => Q.rel_map _) Q.rel_unit Q.rel_tens
    (fun d => Q.rel_line (.of_forall fun _ => rfl)) (fun p _ => h p)
  exact ⟨d⟩

public theorem build_transport [P.IsOnto] :
    ∃ d : B.Arithmetic, Nonempty (TransportData S d.sys P) := by
  choose σ h using fun p => (bare S P p).exists_spec
  exact ⟨_, form_transport S P σ h⟩

end

public theorem builds [AC.Transport.LimitAPI] [AC.LimitCompleteAPI] [AC.BarePlace.EvalGap] :
    Build where
  exists_limit u _ S := by
    obtain ⟨B,_,P,hP⟩ := AC.Transport.exists_limit u fun i => (S i).A
    let : B.Ambient := {
      toTorsionComplete := (AC.LimitCompleteAPI.get P).1
      toTilted := P.tilted
    }
    let : B.Scalable := P.scalable
    obtain ⟨d,⟨D⟩⟩ := build_transport S P
    exact ⟨d.sys, ⟨P,D⟩, hP⟩
  exists_transport S _ _ _ _ _ P _ := build_transport S P
  exists_vary P _ _ c _ exhausts := AC.Transport.Charts.build_vary (P := P) ⟨_, c, exhausts⟩

private theorem spec_induced {w : B.BarePlace} {v : B.Place} (h : w = v.toBarePlace) :
    ∃ σ : w.Spec, AC.Place.mk _ σ = v := by
  subst w
  exact ⟨_, rfl⟩

private theorem extend_rat [AC.BarePlace.EvalGap] [B.Ambient] [B.Ntensor] [B.Scalable]
    (S : ArithSys) (F : S.A.Strong B)
    (v : Option Nat.Primes → B.Place) (hv : ∀ p, F.PlaceLink (S.rat p) (v p)) :
    ∃ d : B.Arithmetic, (∀ p, d.sys.rat p = v p) ∧ Nonempty (ExtData S d.sys F) := by
  choose σ e using fun p => spec_induced
    ((bare (fun _ => S) F.transport p).unique_monoidal (hv p).single.bare)
  obtain ⟨D⟩ := form_transport _ F.transport σ (fun p => e p ▸ (hv p).single)
  refine ⟨_, ?_, ⟨D.extData⟩⟩
  exact e

public theorem extend_of_eval [AC.BarePlace.EvalGap] : Extend := by
  constructor
  · exact fun S _ _ _ _ _ F v hv => extend_rat S F v hv
  intro S _ B _ _ _ _ _ F
  let v p := ((charts (fun _ => S) F.transport).coord.place p).toPlace
  have hv p : F.PlaceLink (S.rat p) (v p) :=
    F.placeLink_of_dense (F.presDegree_iff.mp F.presDegree)
      ((F.transport_barePlaceLink _ _).mp (bare _ F.transport p))
  obtain ⟨d,_,h⟩ := extend_rat S F v hv
  exact ⟨d,h⟩

end ArithSys
end OAI.NumberTheory.BSD
