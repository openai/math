module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Layout
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Eligible
import OAI.NumberTheory.Langlands.FRep.ScalarOp
import OAI.NumberTheory.Langlands.FRep.SemisimpleGalois
import OAI.NumberTheory.Langlands.FRep.InductionScalar
import OAI.NumberTheory.Langlands.FRep.Frobenius

/-! # Slots and scalar extension -/

@[expose] public section
set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.GCC

variable {p : ℕ} [Fact p.Prime]
variable {K G : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [Group G] [TopologicalSpace G] [GalCompact G]
variable {F : Type} [Field F] [NumberField F]


open scoped RoomTopology
open Window

variable [PeriodRings] {ι : QpBar p ≃+* ℂ}


open FRep
variable {X Y : FRep ℂ (AbsGal F)}
variable {L : Type} [Field L] [NumberField L]

omit [PeriodRings] in
lemma round_trip {k l G : Type} [Field k] [Field l] [Group G]
    (X : FRep k G) (e : k ≃+* l) :
    ((X.map e.toRingHom).map e.symm.toRingHom).Iso X := by
  refine (X.map_map ..).trans ?_
  have : e.symm.toRingHom.comp e.toRingHom = RingHom.id _ :=
    RingHom.ext fun _ => e.symm_apply_apply _
  rw [this]
  exact X.map_id

lemma Original.semisimple (h : Original ι X) : X.Semisimple :=
  h.2.of_map

variable [GeoAPI]

lemma Original.iso (h : Original ι X) (i : X.Iso Y) : Original ι Y :=
  Eligible.iso h (i.map _)

lemma Original.galRes (h : Original ι X) (e : ClosureHom F L) :
    Original ι (X.galRes e) := by
  unfold Original FRep.galRes
  rw [FRep.map_comp]
  exact Eligible.galRes h e

lemma Original.galInd [IndGeomAPI] (h : Original ι X) (e : ClosureHom L F) :
    Original ι (X.galInd e) :=
  (Eligible.galInd h e).iso (X.map_ind _ (e.injective_galMap e.finite)).symm

lemma Slot.embeds [IndGeomAPI] (s : Slot ι F) (e : ClosureHom ℚ F) :
    ∃ t : Slot ι ℚ, s.1.Embeds (t.1.galRes e) :=
  ⟨⟨_,s.2.galInd e⟩, s.1.embeds_ind_comp (e.injective_galMap e.finite)⟩

lemma original_of_openKer (h : X.OpenKer) : Original ι X :=
  .of_openKer (h.map _)


variable {U : FRep (QpBar p) (AbsGal F)}

lemma original_map : Original ι (U.map ι.toRingHom) ↔ Eligible U :=
  ⟨fun h => Eligible.iso h (round_trip ..), fun h => h.iso (round_trip ..).symm⟩

lemma original_iff : Original ι X ↔
    ∃ U, Eligible U ∧ (U.map ι.toRingHom).Iso X :=
  ⟨fun h => ⟨_,h,round_trip X ι.symm⟩, fun ⟨_,h,k⟩ => (original_map.mpr h).iso k⟩

variable (ι) in
abbrev slot (U : FRep (QpBar p) (AbsGal F)) (h : Eligible U) : Slot ι F :=
  ⟨U.map ι.toRingHom, original_map.mpr h⟩

variable (ι) in
abbrev gold : Slot ι ℚ :=
  slot ι _ (eligible_tate 1)

lemma gold_cyclo : Cyclo (gold ι) := Iso.refl _

lemma single_gold : (single (gold ι)).Good := ⟨(),rfl⟩

lemma nonempty_good : ∃ w : Window ι, w.Good := ⟨_,single_gold⟩

omit [GeoAPI] in
lemma Window.Good.exists_cyclo {w : Window ι} (h : w.Good) : ∃ i, Cyclo (w.x i) := by
  obtain ⟨i,e⟩ := h
  exact ⟨i, by unfold Cyclo; rw [e]⟩


namespace Wall

variable (D : Wall ι G)

lemma label_row (e : ClosureHom ℚ F) (h : Eligible U) :
    D.label.row e U = D.row e (slot ι U h) := by
  unfold label
  simp only
  rw [dite_eq_left (original_map.mpr h)]

omit [GeoAPI] in
lemma see_self (s : Slot ι ℚ) (k : KF G (.id ℚ)) :
    D.see _ s k = D.act s k := by
  ext v
  let f : s.1.Hom (s.1.galRes (.id ℚ)) :=
    ⟨.id,fun σ => LinearMap.ext fun x => by
        change s.1.ρ σ x = s.1.ρ ((ClosureHom.id ℚ).galMap σ) x
        rw [ClosureHom.id_galMap_apply]⟩
  exact D.respect _ _ _ f k v

end Wall

abbrev Display.output (D : Display ι G) (s : Slot ι ℚ) : FRep ℂ G :=
  .of ((Units.coeHom _).comp (D.act s).toMonoidHom)


lemma Wall.atQ (D : Wall ι G)
    {U : FRep (QpBar p) (AbsGal ℚ)} (h : Eligible U) :
    D.label.atQ U = D.toDisplay.output (slot ι U h) := by
  rw [Label.atQ, D.label_row _ h]
  apply congrArg FRep.of
  ext g v
  exact congrArg (fun a => a.val v) (D.see_self (slot ι U h) ⟨g,_⟩)

end OAI.NumberTheory.Langlands.BlochKato.GCC
