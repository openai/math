module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Obstruction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MasksCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets.Theatre.Trained.TrainedLocal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Deck.Shine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Cameo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.FitGeo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.RadicalArith

/-!
# Single-price transfer using global kernel colengths

For a table at a trained theatre, apply the global comparison plus
local comparison with a common level (capturing all points and recovery).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks
open _root_.CategoryTheory CategoryTheory SharedCat P2 P3.Jets Filter

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
  {L : ProCompletion C} {R : Theatre L} {u : Factorial}

namespace Plate
variable {I ι : Type}
variable {A : Program ι} {F : Level} {i : ι}

lemma arithmetic (A : Program ι) (i) : (A.P i).IsArith :=
  (A.fit i).toGeom.radical.isArith

lemma eventually_plate (A : Program ι) (i) [Fintype I]
    {T : Table (A.P i) (A.a i) I} (h : T.Valid) :
    ∀ᶠ F in atTop, ∃ P : Plate A F i I, T = P.toTable := by
  have := arithmetic A i
  obtain ⟨_,h⟩ := h
  filter_upwards [eventually_all.mpr (fun j => (A.P i).eventually_goodPoint (T.pt j))]
    with F good
  exact ⟨⟨T,good,h.dep_pos⟩,rfl⟩

abbrev deck (P : Plate A F i I) := P.toTable.deck (A.s i)

lemma reg (P : Plate A F i I) (r : R.Trained u) :
    P.deck.Regular R :=
  fun _ => r.regular _ (A.fit i)

variable [Fintype ι] [DecidableEq ι]

lemma pairing (P : Plate A F i I) {z v} (r : P.deck.Regular R)
    (W : R.LocalComparison u A F z v) :
    Chart.Pair W.toComparison (P.chart u z) (r.chart (Sector.ofPlace F z v)) where
  jet j := W.jet _ _ (P.good j) (r j)
  dep _ := rfl

lemma positive (P : Plate A F i I) (u) (z) : (P.chart u z).Pos := P.pos

open Pole

lemma pin_shadow {q : Pole} (hq : q.AtLevel F) (c : Pole) :
    ∃ p : Pole, p.Valid F ∧ p.width = q.width ∧
      ∀ z, c.down F z ≠ 0 → p.down F z = q.down F z := by
  let : Infinite (Place ℚ) :=
    Infinite.of_injective (fun q : Nat.Primes => Place.finite (ratPlace q)) (by
      intro _ _ h; exact Place.finite.inj h)
  obtain ⟨v,hv⟩ := c.finite_baseSupport.exists_notMem
  have h : (atBase v).Valid F := ⟨isPin_atBase _, atLevel_atBase _ _⟩
  refine ⟨q.pin + (q.width - q.pin.width) • atBase v,
    Valid.add ⟨isPin_pin _, hq.pin⟩ (h.smul _), by simp, ?_⟩
  intro z hz
  rw [down_eq] at hz
  rw [down_add, down_pin, down_smul, down_eq (atBase _), atBase_inl,
    _root_.ite_eq_right (fun e : (F.above z).base = v => hv (e ▸ mem_baseSupport hz)), mul_zero, add_zero]

abbrev sector (z : Place F) := Sector.ofPlace F z (z.below ℚ)

variable [Fintype I] {A : Program Unit}
variable (r : R.Trained u) {P : Plate A F () I}
variable (G : Gear u F A P.toTable) {S : Set I} {c : Pole}

include G in
lemma light (h : P.Valid) {z : Place F} {v} (hz : z.below ℚ = v) :
    ((P.reg r).chart (Sector.ofPlace F z v)).Light := by
  obtain ⟨_,h⟩ := h
  exact (P.pairing (P.reg r) (r.local A hz)).light (G.light z h.toFull)

include r G
lemma disjoint (h : P.Valid) (S) :
    Disjoint (R.kernel (P.deck.job S)) (R.kernel (P.deck.job Sᶜ)) := by
  let z := (Classical.ofNonempty : AbsPlace).res F
  exact (P.reg r).disjoint (Z := sector z) (Sector.ofPlace_nonempty rfl)
    (light r G h rfl).detects S

lemma bright (h : P.Pays S c) (v : Place F) :
    (P.reg r).Bright S (sector v) (c.down F v) := by
  have d := (light r G h.valid (z := v) rfl).detects
  exact ⟨d, P.can (F.res_above v) (P.pairing (P.reg r) (r.local A rfl)) d
    (by rw [down_eq]; exact h.affordable _)⟩

lemma bound (h : P.Pays S c) (price : G.rough = c)
    {J : Type} [Fintype J] {z : J → Place F}
    (hz : ∀ v, v ∈ Set.range z ↔ c.down F v ≠ 0)
    {q} (hq : AtLevel q F) :
    (P.reg r).Bound S (sector ∘ z) q (q.down F ∘ z) (c.down F ∘ z) := by
  obtain ⟨p,hp,hw,he⟩ := pin_shadow hq c
  have := arithmetic A ()
  obtain ⟨_,ha⟩ := h.valid
  have spl v := price ▸ G.split ha.toFull v S
  let W := r.global A hp hw
  have size_eq S : size (P.deck.cut R q S) = R.factor * size (P.cut u p S) :=
    W.size_eq (W.family_pair _ _ (fun i : S => P.good i) (fun i => P.dep i))
  let B (v : Place F) := r.local A (show v.below ℚ = _ by rfl)
  have pair v := P.pairing (P.reg r) (B v)
  rw [← show p.down F ∘ z = q.down F ∘ z from
    funext (fun i => he _ ((hz _).mp ⟨i,rfl⟩))]
  refine (P.reg r).bound_of_literal (G.literal hp spl (fun v => (hz v).mpr))
    R.factor_nonneg W.len_eq (size_eq S) (size_eq Sᶜ) (fun i => P.positive u (z i))
    (fun i => (B (z i)).toComparison) (fun i => (B (z i)).scale_eq)
    (fun i => pair (z i)) (fun i => spl (z i)) ?_
  exact fun i => Chart.can_split (bright r G h (z i)).2

lemma cover (h : P.Pays S c) (price : G.rough = c) (hc : c.AtLevel F) {p} (hp : AtLevel p F) :
    R.W.cut (le_add_of_nonneg_right h.nonneg) ≤
      P.deck.cut R (p+c) S ⊔ P.deck.cut R (p+c) Sᶜ := by
  rcases le_total p.width 0 with hw|hw
  · have hz : Limits.IsZero (R.W.obj p) := len_eq_zero.mp (by
      rw [R.len_obj, posPart_eq_zero.mpr hw, zero_mul])
    rw [Sheet.cut_eq_image, hz.eq_of_src (R.W.incl (le_add_of_nonneg_right h.nonneg)) 0, Limits.imageSubobject_zero]
    exact bot_le
  let J := (c.downFinsupp F).support
  have hz : ∀ v, v ∈ Set.range (Subtype.val : J → _) ↔ c.down F v ≠ 0 := by
    intro v; rw [Subtype.range_coe]; exact Finsupp.mem_support_iff
  have d v : (c.down F v)⁺ = c.down F v := posPart_of_nonneg (down_nonneg h.nonneg _)
  refine (P.reg r).cover (disjoint r G h.valid S) _ ?_ ?_ ?_ ?_
    (bound r G h price hz (hp.add hc))
  · exact fun _ _ ne => Sector.ofPlace_apart rfl rfl (mt Subtype.ext ne)
  · exact fun _ => Sector.ofPlace_at _ _ (hp.add hc)
  · simp only [Function.comp_apply, down_add, d, add_sub_cancel_right]
    exact fun _ => (Sector.ofPlace_at _ _ hp).below
  · refine le_trans (b := c.pin.width) ?_ ((width_le_width (pin_le h.nonneg)).trans
      (by rw [width_add]; exact le_add_of_nonneg_left hw))
    rw [hc.pin_eq_ofPlaces, width_ofPlaces]
    simp only [Function.comp_apply, d, sector, Sector.ofPlace_width rfl]
    exact (J.sum_attach (fun v => c.down F v * F.mass v)).le

end Plate

variable {I : Type} [Fintype I]

lemma priced (A : Program Unit) (u)
    {T : Table (A.P ()) (A.a ()) I} (h : T.Valid)
    {F₀ E c} (reco : T.Rec F₀ E c) (hc : 0 ≤ c) (pin : c.IsPin) :
    ∀ᶠ F in atTop, ∃ P : Plate A F () I, T = P.toTable ∧
      ∃ g : Gear u F A P.toTable, g.rough = c := by
  obtain ⟨_,h⟩ := h
  filter_upwards [Plate.eventually_plate A () h.valid, c.eventually_atLevel, eventually_ge_atTop F₀]
  rintro F ⟨P,rfl⟩ lev le
  exact ⟨P, rfl, Gear.available u h.toFull reco hc le ⟨pin,lev⟩⟩

lemma eventually_geared (A : Program Unit) (u)
    {T : Table (A.P ()) (A.a ()) I} (h : T.Valid) :
    ∀ᶠ F in atTop, ∃ P : Plate A F () I, T = P.toTable ∧ Nonempty (Gear u F A P.toTable) := by
  suffices ∃ F E c, T.Rec F E c ∧ 0 ≤ c ∧ c.IsPin by
    obtain ⟨F,E,c,r,hc,pin⟩ := this
    exact (priced A u h r hc pin).mono fun _ ⟨P,e,g,_⟩ => ⟨P,e,⟨g⟩⟩
  obtain ⟨_,h⟩ := h
  cases h.certified with
  | single hc pin r => exact ⟨_,_,_,r,hc,pin⟩
  | @direct d F E c hd hc pin all =>
    obtain ⟨sets,sep,p⟩ := all
    obtain ⟨i⟩ := h.nonempty
    obtain ⟨z,hz,-⟩ := sep i
    refine ⟨F,E,c,?_,hc,pin⟩
    simpa [Table.perturb_zero] using (p _ (hz ⟨0,hd⟩) 0 (by simp)).2

namespace Transfer

variable (r : R.Trained u) (A : Program Unit)
variable {T : Table (A.P ()) (A.a ()) I}
include r

lemma detect (h : T.Valid) :
    ((T.deck (A.s ())).tower R).Detects := by
  obtain ⟨_,P,rfl,⟨g⟩⟩ := (eventually_geared A u h).exists
  exact (Deck.detects_iff ..).mpr (Plate.disjoint r g h)

lemma single {S c} (h : T.Valid) (hc : 0 ≤ c) (pin : c.IsPin)
    {F E} (reco : T.Rec F E c)
    (cheap : ∀ x : AbsPlace, T.FullLocal x.abs (c (.inl x))) :
    (T.deck (A.s ())).Can R S c := by
  refine Deck.can_of_cover (detect r A h) hc fun q => ?_
  obtain ⟨p,rfl⟩ : ∃ p, q = p+c := ⟨_,(sub_add_cancel _ _).symm⟩
  obtain ⟨F,⟨P,rfl,g,rfl⟩,hp⟩ :=
    ((priced A u h reco hc pin).and p.eventually_atLevel).exists
  rw [R.W.cut_congr _ (le_add_of_nonneg_right hc) (add_sub_cancel_right ..)]
  exact Plate.cover r g ⟨h,hc,fun x => (cheap x).affordable S⟩ rfl g.valid.2 hp

end Transfer
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks
