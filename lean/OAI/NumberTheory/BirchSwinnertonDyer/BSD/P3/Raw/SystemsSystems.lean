module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Formal.Venue
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.SystemsY
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.API

/-!
# Tagged venues for all stations

From the flag on scalar sections we obtain child venues,
flows, and station systems. Also for principal systems.

Notations parallel Station with suffix C and extra child argument.
The three cases are:

* b : bounded
* k : kernel at infinitesimal depth
* f : formal; b/k.

The remaining case would be a (actual), the original variant
in Station. The systems for b and k have natural monos
into the actual version (in IP).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw

open _root_.CategoryTheory CategoryTheory Limits Formal SharedCat

open Common
variable {C : P4.Context}
    {n m k : Node} {S : Finset Nat.Primes}

namespace Sheet
variable (D : Sheet C)

/-- Compatibility of principal-section action with tags,
tested on the incoming row of local sections. -/
theorem actY_maps (a : Wheel C (.glob S)) {M N : FAb} {f : Paint → (M ⟶ N)}
    (hf : (Node.glob S).Label a.val.face f) :
    (D.tagY a M).Maps (D.tagY a N) ((incl C).map (D.actY a f)) := by
  refine .of_test (fun v => D.quot_maps a v M)
    (fun c _ _ _ e => (D.principalSES_child a M c).hom_ext e) ?_
  intro v
  rw [← Functor.map_comp, D.quot_actY a v hf, Functor.map_comp]
  exact (D.act_maps _ (hf.mono (Node.toLaur S v.val) le_rfl)).comp (D.quot_maps a v N)

abbrev venueTag (n : Node) : VenueTag (incl C) (D.venue n) where
  value := D.tag
  coeff a := D.coeff_maps a
  res h := D.res_maps (homOfLE h)
  act := D.act_maps

abbrev venueYTag (S) : VenueTag (incl C) (D.venueY S) where
  value := D.tagY
  coeff a := D.coeffY_maps a
  res h := D.resY_maps (homOfLE h)
  act := D.actY_maps

abbrev venueC (c : Child) (n) : Venue C.model.axes (Formal.IP C) n :=
  (D.venueTag n).child c

abbrev venueYC (c : Child) (S) : Venue C.model.axes (Formal.IP C) (.glob S) :=
  (D.venueYTag S).child c

theorem venueC_plain (c n M) : (D.venueC c n).plain M = D.systemVC n M c := rfl
theorem venueYC_plain (c S M) : (D.venueYC c S).plain M = D.systemYC S M c := rfl

theorem flow_maps (h : n ≤ m) :
    (D.venueTag n).Maps (D.venueTag m) (flow (le_refl D) h) :=
  fun a M => move_maps (a := a) (b := Wheel.up a h) (le_refl D) h le_rfl M

abbrev flowC (c : Child) (h : n ≤ m) : (D.venueC c n).Flow (D.venueC c m) :=
  (D.flow_maps h).child c

theorem flow_relates (h : n ≤ m) :
    (D.venueTag n).Relates (D.venueTag m) (flow (le_refl D) h) (fun c => D.flowC c h) :=
  (D.flow_maps h).relates

theorem flow_reflC (c n) : D.flowC c (le_refl n) = .refl _ :=
  (D.flow_relates le_rfl).unique (.refl _) (D.flow_refl _) c

theorem flow_transC (c) (h : n ≤ m) (i : m ≤ k) :
    (D.flowC c h).trans (D.flowC c i) = D.flowC c (h.trans i) :=
  ((D.flow_relates h).trans (D.flow_relates i)).unique (D.flow_relates (h.trans i))
    (flow_trans _ h _ i) c

abbrev flowYC (c S) : (D.venueYC c S).Flow (D.venueYC c S) := .refl _

theorem flowY_relates (S) :
    (D.venueYTag S).Relates (D.venueYTag S) (flowY (le_refl D) S) (fun c => D.flowYC c S) := by
  rw [flowY_refl]; exact .refl _

theorem flowY_reflC (c S) : D.flowYC c S = .refl _ := rfl

theorem flowY_transC (c S) : (D.flowYC c S).trans (D.flowYC c S) = D.flowYC c S :=
  Venue.Flow.ext fun _ _ => Category.id_comp _

end Sheet

/-! ### Station systems -/

section

abbrev Station.systemC (X : Station n) (c : Child) (D : Sheet C) : Wheel C n ⥤ Formal.IP C :=
  X.transport.system (D.venueC c n)

namespace Route

variable {X : Station n} {Y : Station m} {Z : Station k}
    (r : Route X Y)

abbrev systemMapC (c : Child) (D : Sheet C) :
    X.systemC c D ⟶ (narrow r.change.le).obj (Y.systemC c D) :=
  r.transport.systemMap (D.flowC c r.change.le)

theorem refl_systemMapC (X : Station n) (c : Child) (D : Sheet C) :
    (refl X).systemMapC c D = 𝟙 (X.systemC c D) := by
  change X.transport.flow (D.flowC c le_rfl) = _
  rw [D.flow_reflC, Transport.flow_refl]

theorem trans_systemMapC (s : Route Y Z) (c : Child) (D : Sheet C) :
    (r.trans s).systemMapC c D =
      r.systemMapC c D ≫ (narrow r.change.le).map (s.systemMapC c D) := by
  unfold systemMapC
  rw [← systemMap_trans, D.flow_transC]

end Route

namespace Seat

variable {H Q : Type} [Group H] [TopologicalSpace H] [Group Q] [TopologicalSpace Q]
    {ι : H →ₜ* Q} {T : Type} [Group T] [TopologicalSpace T]
    (s : Seat n ι) (c : Child) (D : Sheet C) (r : Dial ι T)
    {L M N : FRep T}

/-- Station system functorial in coefficients. -/
abbrev systemC : FRep T ⥤ Wheel C n ⥤ Formal.IP C :=
  s.systemsAlong r _ (D.flow_reflC c n)

theorem system_objC (M : FRep T) :
    (s.systemC c D r).obj M = (s.station r M).systemC c D := rfl

theorem system_mapC (f : M ⟶ N) :
    (s.systemC c D r).map f = (s.coeff r f).systemMapC c D := rfl

instance : (s.systemC c D r).Additive := s.additive_systemsAlong r _ _

theorem system_isSESC {f : L ⟶ M} {g : M ⟶ N} (h : FRep.SES f g) :
    IsSES ((s.systemC c D r).map f) ((s.systemC c D r).map g) :=
  s.isSES_systemsAlong r _ _ f g fun a => D.coeff_ses_child a h c

end Seat
end

/-! ### Principal station systems -/

section

abbrev Station.systemYC (X : Station (.glob S)) (c : Child) (D : Sheet C) :
    Wheel C (.glob S) ⥤ Formal.IP C :=
  X.transport.system (D.venueYC c S)

namespace Route

variable {X : Station (.glob S)} {Y : Station (.glob S)} {Z : Station (.glob S)}
    (r : Route X Y)

abbrev systemMapYC (c : Child) (D : Sheet C) :
    X.systemYC c D ⟶ Y.systemYC c D :=
  r.transport.systemMap (D.flowYC c S)

theorem refl_systemMapYC (X : Station (.glob S)) (c : Child) (D : Sheet C) :
    (refl X).systemMapYC c D = 𝟙 (X.systemYC c D) := by
  change X.transport.flow (D.flowYC c S) = _
  rw [D.flowY_reflC, Transport.flow_refl]

theorem trans_systemMapYC (s : Route Y Z) (c : Child) (D : Sheet C) :
    (r.trans s).systemMapYC c D =
      r.systemMapYC c D ≫ s.systemMapYC c D := by
  unfold systemMapYC
  rw [← systemMap_trans, D.flowY_transC]

end Route

namespace Seat

variable {H Q : Type} [Group H] [TopologicalSpace H] [Group Q] [TopologicalSpace Q]
    {ι : H →ₜ* Q} {T : Type} [Group T] [TopologicalSpace T]
    (s : Seat (.glob S) ι) (c : Child) (D : Sheet C) (r : Dial ι T)
    {L M N : FRep T}

/-- Station system functorial in coefficients. -/
abbrev systemYC : FRep T ⥤ Wheel C (.glob S) ⥤ Formal.IP C :=
  s.systemsAlong r _ (D.flowY_reflC c S)

theorem systemY_objC (M : FRep T) :
    (s.systemYC c D r).obj M = (s.station r M).systemYC c D := rfl

theorem systemY_mapC (f : M ⟶ N) :
    (s.systemYC c D r).map f = (s.coeff r f).systemMapYC c D := rfl

instance : (s.systemYC c D r).Additive := s.additive_systemsAlong r _ _

theorem systemY_isSESC {f : L ⟶ M} {g : M ⟶ N} (h : FRep.SES f g) :
    IsSES ((s.systemYC c D r).map f) ((s.systemYC c D r).map g) :=
  s.isSES_systemsAlong r _ _ f g fun a => D.coeffY_ses_child a h c

end Seat
end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
