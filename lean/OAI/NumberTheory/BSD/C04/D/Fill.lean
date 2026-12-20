module

public import OAI.NumberTheory.BSD.C04.D.Diagram
import OAI.NumberTheory.BSD.C04.D.Color
import OAI.NumberTheory.BSD.C04.D.Rank
import OAI.NumberTheory.BSD.C04.D.TriangleProof
import OAI.NumberTheory.BSD.C04.Indep
import OAI.NumberTheory.BSD.C04.Assembly.TapeMeasure
import OAI.NumberTheory.BSD.C04.B.Complete.Field
import OAI.NumberTheory.BSD.C02.Tape.Tint
import OAI.NumberTheory.ShaFiniteness.Green.Defined
import OAI.NumberTheory.ShaFiniteness.Twist.Hull
import OAI.NumberTheory.RankCircuits.Cash

noncomputable section

namespace OAI.NumberTheory.BSD.C04

/-!
## From colors to frames in the second ambient

The colors remain independent, so lattice terms in basic cuts still
decompose. Hence rank calculations restrict to one color where we can
use a distributive patch.
-/

section Frame

open RankCircuits RankCircuits.EC HeckeWeil.AR C02 MeasureTheory

section Match
variable {L L' : Type*} [RankLat L] [RankLat L'] {S : SpecSet L}

lemma FlagMatch.indep (m : FlagMatch L L' S)
    {α : Type*} [Fintype α] {f : α → L} (hf : ∀ i, S.cut (f i)) (hi : iSupIndep f) :
    iSupIndep (fun i ↦ m.cut (f i)) := by
  rw [iSupIndep_iff_len_iSup, ← m.cut_iSup f hf, m.len_cut (S.cut_iSup f hf), hi.len_iSup]
  exact Finset.sum_congr rfl fun i _ ↦ (m.len_cut (hf i)).symm

/-- Support family comes from a single specified flag. -/
def SpecSet.Ramp (S : SpecSet L) (h : ℝ) (u : ℝ → L) : Prop :=
  ∃ f, S.flag f ∧ ∀ t, t ≤ h → u t = scut f (h - t)

lemma SpecSet.Ramp.cut {h : ℝ} {u : ℝ → L}
    (hr : S.Ramp h u) {t} (ht : t ≤ h) : S.cut (u t) := by
  obtain ⟨f, hf, he⟩ := hr
  rw [he _ ht]
  exact S.cut_scut hf _

lemma SpecSet.Ramp.of_iSup {h : ℝ} {u : ℝ → L} {κ : Type*} [Fintype κ]
    (v : κ → ℝ → L) (hv : ∀ c, S.Ramp h (v c))
    (e : ∀ t, t ≤ h → u t = ⨆ c, v c t) :
    S.Ramp h u := by
  classical
  have aux (s : Finset κ) : S.Ramp h (fun t ↦ s.sup (fun c ↦ v c t)) := by
    induction s using Finset.induction_on with
    | empty =>
        exact ⟨0, S.flag_zero, fun t ht ↦ by simp [scut_zero, ht]⟩
    | @insert c s _ ih =>
        obtain ⟨f, hf, ef⟩ := hv c
        obtain ⟨g, hg, eg⟩ := ih
        refine ⟨f ⊔ g, S.flag_sup hf hg, ?_⟩
        intro t ht
        dsimp only
        rw [Finset.sup_insert, scut_sup, ← ef _ ht, ← eg _ ht]
  obtain ⟨f, hf, ef⟩ := aux Finset.univ
  refine ⟨f, hf, fun t ht ↦ ?_⟩
  simpa [e t ht, Finset.sup_eq_iSup] using ef t ht

end Match

section Single

variable {α : Type} [Fintype α] {h : ℝ} {a : α → ℝ}

omit [Fintype α] in
lemma TapeAtom.Ok.nonneg {b : TapeAtom α} (hb : b.Ok h) : 0 ≤ b.weight :=
  b.weight_nonneg hb.1

namespace DownRep

variable {L : Type*} [RankLat L] (D : DownRep h a L)

lemma cut_support_nonpos {t : ℝ} (ht : t ≤ 0) (β : α → ℝ) :
    D.cut (profileSupport t β) = ⊥ := by
  rw [← D.cut_bot]
  apply D.cut_eq
  intro x hx
  rw [mem_profileSupport]
  obtain ⟨hx₁, hx₂⟩ := mem_ageBox.mp hx
  have hsum : 0 ≤ ∑ i, max (β i) 0 * x.2 i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (le_max_right _ _) (hx₂ i).1.le
  simp [not_lt.mpr (ht.trans (add_nonneg hx₁.1.le hsum))]

lemma cut_full_age :
    D.cut (TapeAtom.event (.age h)) = D.cut ⊤ := by
  apply D.cut_eq
  intro x hx
  simp [(mem_ageBox.mp hx).1.2]

lemma Specs.event {D : DownRep h a L} {S : SpecSet L} (hs : D.Specs S)
    {b : TapeAtom α} (hb : b.Ok h) :
    S.cut (D.cut b.event) :=
  hs.support hb.nonneg hb.2

lemma Specs.ramp {D : DownRep h a L} {S : SpecSet L} (hs : D.Specs S)
    {β : α → ℝ} (hb : 0 ≤ β) :
    S.Ramp h (fun t ↦ D.cut (profileSupport t β)) :=
  ⟨_, hs β hb, fun _ ht ↦ by rw [D.scut_profile _ _ (sub_nonneg.mpr ht), sub_sub_cancel]⟩

variable {L' : Type*} [RankLat L'] {S : SpecSet L} (m : FlagMatch L L' S)

/-- Color part of a tape term. -/
def part (t : TapeTerm (TapeAtom α)) : L' :=
  t.eval (fun b ↦ m.cut (D.cut b.event))

lemma Specs.part_data {D : DownRep h a L} (hs : D.Specs S)
    {t : TapeTerm (TapeAtom α)} (ht : t.All (TapeAtom.Ok h)) :
    len (D.part m t) = len (D.cut (t.eval TapeAtom.event)) ∧
      ∀ {s} {β : α → ℝ}, s ≤ h → 0 ≤ β →
        D.cut (t.eval TapeAtom.event) ≤ D.cut (profileSupport s β) →
          D.part m t ≤ m.cut (D.cut (profileSupport s β)) := by
  obtain ⟨R, hr, hi⟩ := hs.lattice_match m
  have ee : R (D.cut (t.eval TapeAtom.event)) (D.part m t) := by
    unfold part
    induction t with
    | gen b =>
        have hb : b.Ok h := ht
        exact hi hb.2 hb.nonneg
    | bot =>
        rw [TapeTerm.eval, D.cut_bot]
        exact hr.bot
    | sup _ _ a b =>
        rw [TapeTerm.eval, D.cut_sup]
        exact hr.sup (a ht.1) (b ht.2)
    | inf _ _ a b =>
        rw [TapeTerm.eval, D.cut_inf]
        exact hr.inf (a ht.1) (b ht.2)
  exact ⟨hr.len_eq ee, fun he hb ↦ hr.mono ee (hi he hb)⟩

lemma Specs.full {D : DownRep h a L} (hs : D.Specs S) : S.cut (D.cut ⊤) := by
  rw [← D.cut_full_age]
  exact hs.event ⟨trivial, le_rfl⟩

lemma Specs.part_le {D : DownRep h a L} (hs : D.Specs S)
    {t : TapeTerm (TapeAtom α)} (ht : t.All (TapeAtom.Ok h)) :
    D.part m t ≤ m.cut (D.cut ⊤) := by
  rw [← D.cut_full_age]
  apply (hs.part_data m ht).2 (β := 0) le_rfl le_rfl
  change _ ≤ D.cut (TapeAtom.event (.age h))
  rw [D.cut_full_age]
  exact D.cut_mono le_top

end DownRep
end Single

namespace FrameColors

variable {ι : Type} [Finite ι] {pr : Set Nat.Primes}
    {E : Geo} {C : ℝ} {T : AgeError.Input}
    {X : State ι} {A : Ambient Sector} {S : SpecSet A.L}
    {g : TapeSym ι pr → A.L}
    {α : Type} [Fintype α] {B : Box}
    {v : α → Col ι} {F : NF} {P : α → Pt}
    (fc : FrameColors E C T X A S g B v F P)
    (base : TapeBase E X A.overlap g)

lemma specs (c) : (fc.rep c).Specs S :=
  fc.specified c

include base

lemma join_atom {b : TapeAtom α} (hb : b.Ok B.h) :
    g (b.sym B.band v P) = ⨆ c, (fc.rep c).cut b.event := by
  rcases le_or_gt b.threshold 0 with ht|ht
  · rw [base.invalid]
    · refine le_antisymm bot_le (iSup_le (fun c ↦ ?_))
      exact ((fc.rep c).cut_support_nonpos ht b.weight).le
    · cases b with
      | age => exact fun h ↦ not_lt.mpr ht h.1
      | pt => exact fun h ↦ not_lt.mpr ht h.2.2.2.1
  cases b with
  | age =>
      simp only [TapeAtom.event_age]
      exact fc.age ht hb.2
  | pt => exact fc.pt _ hb.1 ht hb.2

include fc

lemma ramp_age : S.Ramp B.h (fun t ↦ g (.age B.band t)) := by
  apply SpecSet.Ramp.of_iSup (fun c t ↦ (fc.rep c).cut (TapeAtom.event (.age t)))
  · intro c
    exact (fc.specs c).ramp (β := 0) le_rfl
  · intro _ ht
    exact fc.join_atom base (b := .age _) ⟨trivial, ht⟩

lemma ramp_pt (i : α) {β : ℝ} (hβ : 0 < β) :
    S.Ramp B.h (fun t ↦ g (.pt B.band (v i) (P i) β t)) := by
  apply SpecSet.Ramp.of_iSup (fun c t ↦ (fc.rep c).cut (TapeAtom.event (.pt i β t)))
  · intro c
    exact (fc.specs c).ramp (TapeAtom.weight_nonneg (s := .pt i β 0) hβ)
  · intro _ ht
    exact fc.join_atom base (b := .pt _ _ _) ⟨hβ, ht⟩

lemma ht_atom (hX : X.Ok) {b : TapeAtom α} (hb : b.Ok B.h) :
    A.ht (g (b.sym B.band v P)) ≤
      ↑(len (g (b.sym B.band v P)) *
        ageBound E C X.2 B.band B.h F (fun i ↦ X.span (v i)) P (fun i ↦ X.span (v i))) := by
  have hi : iSupIndep (fun c ↦ (fc.rep c).cut b.event) :=
    fc.indep.mono fun c ↦ (fc.rep c).cut_mono le_top
  rw [fc.join_atom base hb, hi.len_iSup, Finset.sum_mul]
  exact A.ht_iSup_le_coe fun c ↦ (fc.cost c).full B.pos (fun _ ↦ hX.span_pos _) _

variable {L' : Type*} [RankLat L'] (m : FlagMatch A.L L' S)

omit base in
lemma indep_transfer :
    iSupIndep (fun c ↦ m.cut ((fc.rep c).cut ⊤)) :=
  m.indep (fun c ↦ (fc.specs c).full) fc.indep

lemma join_transfer {t : TapeTerm (TapeAtom α)} (ht : t.All (TapeAtom.Ok B.h)) :
    t.eval (fun b ↦ m.cut (g (b.sym B.band v P))) =
      ⨆ c, (fc.rep c).part m t := by
  induction t with
  | gen b =>
      simp only [TapeTerm.eval]
      rw [fc.join_atom base ht]
      exact m.cut_iSup _ (fun c ↦ (fc.specs c).event ht)
  | bot =>
      simp [DownRep.part]
  | sup _ _ i j =>
      rw [TapeTerm.eval, i ht.1, j ht.2, ← iSup_sup_eq]
      rfl
  | inf _ _ i j =>
      rw [TapeTerm.eval, i ht.1, j ht.2]
      exact (fc.indep_transfer m).iSup_inf_iSup
        (fun c ↦ (fc.specs c).part_le m ht.1) (fun c ↦ (fc.specs c).part_le m ht.2)

lemma len_transfer {t : TapeTerm (TapeAtom α)} (ht : t.All (TapeAtom.Ok B.h)) :
    len (t.eval (fun b ↦ m.cut (g (b.sym B.band v P)))) =
      ∑ c, len ((fc.rep c).part m t) := by
  rw [fc.join_transfer base m ht]
  exact ((fc.indep_transfer m).mono fun c ↦ (fc.specs c).part_le m ht).len_iSup

theorem rank {t : TapeTerm (TapeAtom α)} (ht : t.All (TapeAtom.Ok B.h)) :
    len (t.eval (fun b ↦ m.cut (g (b.sym B.band v P)))) =
      X.boxRank B * (ageMeasure B.h (fun i ↦ X.span (v i))).real
        (t.eval TapeAtom.event : LowerSet (Age α)) := by
  rw [fc.len_transfer base m ht]
  have eq (c) : len ((fc.rep c).part m t) =
      X.boxRank B / F.deg * (ageMeasure B.h (fun i ↦ X.span (v i))).real
        (t.eval TapeAtom.event : LowerSet (Age α)) := by
    rw [((fc.specs c).part_data m ht).1, (fc.rep c).len_cut, fc.mass c]
  simp only [eq, Finset.sum_const, Finset.card_univ, F.card_gal, nsmul_eq_mul]
  rw [← mul_assoc, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr F.deg_pos.ne')]

end FrameColors

section Sum

variable {ι : Type} [Finite ι] {pr : Set Nat.Primes}
    {E : Geo} {C : ℝ} {T : AgeError.Input}
    {X : State ι} {A : Ambient Sector} {S : SpecSet A.L}
    {g : TapeSym ι pr → A.L}
    {B : Box} {v : Bool → Col ι} {F : NF} {P : Bool → Pt}

lemma FrameColors.sum_column
    (fc : FrameColors E C T X A S g B v F P)
    (base : TapeBase E X A.overlap g)
    {L' : Type*} [RankLat L'] (m : FlagMatch A.L L' S)
    {β : ℝ} (hβ : 0 < β) {t t' : ℝ} (ht : t ≤ B.h) (ht' : t' ≤ B.h)
    (ha : t + t' ≤ B.h) {z : A.L} (hz : S.cut z)
    (hle : ∀ c, (fc.rep c).cut (profileSupport B.h (fun _ ↦ β)) ≤ z) :
    m.cut (g (.pt B.band (v false) (P false) β t)) ⊓
        m.cut (g (.pt B.band (v true) (P true) β t')) ≤ m.cut z := by
  let q : TapeTerm (TapeAtom Bool) :=
    .inf (.gen (.pt false β t)) (.gen (.pt true β t'))
  have hq : q.All (TapeAtom.Ok B.h) := ⟨⟨hβ, ht⟩, ⟨hβ, ht'⟩⟩
  change q.eval (fun b ↦ m.cut (g (b.sym B.band v P))) ≤ _
  rw [fc.join_transfer base m hq]
  refine iSup_le fun c ↦ ?_
  have sp := fc.specs c
  have hb : (0 : Bool → ℝ) ≤ fun _ ↦ β := fun _ ↦ hβ.le
  refine le_trans ((sp.part_data m hq).2 le_rfl hb ?_)
    ((m.cut_le_iff (sp.support hb le_rfl) hz).mpr (hle c))
  apply (fc.rep c).cut_le
  intro x hx hxq
  have hx0 := (mem_ageBox.mp hx).1.1
  change x ∈ TapeAtom.event (.pt false β t) ∧ x ∈ TapeAtom.event (.pt true β t') at hxq
  rw [TapeAtom.mem_event_pt hβ.le, TapeAtom.mem_event_pt hβ.le] at hxq
  rw [mem_profileSupport]
  simp only [max_eq_left hβ.le, Fintype.sum_bool]
  linarith only [hx0, hxq.1, hxq.2, ha]

end Sum

end Frame

/-!
## A tape ready for transfer

Frame-derived properties; moving from totally complex fields to all
finite Galois fields.
-/

section PreparedStep

open RankCircuits RankCircuits.EC HeckeWeil.AR C02 MeasureTheory

section Fields

namespace ProfileFields

theorem one {E : Geo} {P : Pt} (hP : P ∈ ShaFiniteness.Algebraic E) :
    ∃ F : NF, P ∈ ShaFiniteness.Defined E F := by
  obtain ⟨K, hK, h⟩ := ShaFiniteness.exists_defined hP
  exact ⟨promote (ShaFiniteness.hull K), ShaFiniteness.Defined.mono ((ShaFiniteness.le_hull K).trans (le_promote _)) h⟩

theorem many {α : Type} [Fintype α] {E : Geo} {P : α → Pt}
    (hP : ∀ i, P i ∈ ShaFiniteness.Algebraic E) :
    ∃ F : NF, ∀ i, P i ∈ ShaFiniteness.Defined E F := by
  choose K hk using fun i ↦ one (hP i)
  obtain ⟨F, hF⟩ := (Set.finite_range K).bddAbove
  exact ⟨F, fun i ↦ ShaFiniteness.Defined.mono (NF.le_def.mp (hF (Set.mem_range_self i))) (hk i)⟩

open Real

private lemma log_le (I : Band) :
    log 2 ≤ log (2 / I.ell) :=
  Real.log_le_log (by norm_num) (by cash only [I.ell_pos, I.ell_le])

-- Doubling the constant pays for the extra ramification on promotion.
private lemma pay {C u r s d l : ℝ}
    (hc : 0 ≤ C) (hu : 0 ≤ u) (hd : 0 ≤ d)
    (hs : 0 ≤ s) (hr : r ≤ log 2 + s) (hl : log 2 ≤ l) :
    C * (u * (l + r) + d) ≤ (2*C) * (u * (l + s) + d) := by
  have : u * (l+r) ≤ u * (2*(l+s)) :=
    mul_le_mul_of_nonneg_left (by cash only [hr, hs, hl]) hu
  rw [mul_comm 2 C, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc
  cash only [this, hd]

lemma promote_bound {E : Geo} {C w u : ℝ} {α : Type} [Fintype α] {a d : α → ℝ}
    {I : Band} {P : α → Pt} {K : ShaFiniteness.Amb} [NumberField K] [IsGalois ℚ K]
    (hc : 0 ≤ C) (hu : 0 ≤ u)
    (hd : ∀ i, 0 < d i) (ha : ∀ i, d i ≤ a i) :
    ageBound E C w I u (promote K) a P d ≤ ageBound E (2*C) w I u K a P d := by
  unfold ageBound
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) I.avg_pos.le
  apply pay hc hu _ (rdLog_nonneg _) _ (log_le I)
  · apply Finset.sum_nonneg
    intro i _
    refine mul_nonneg (hd i).le (Real.log_nonneg ((one_le_div (hd i)).mpr ?_))
    exact (ha i).trans (le_mul_of_one_le_left ((hd i).le.trans (ha i))
      (Real.one_le_exp zero_le_one))
  · rw [← NF.R_eq, ← R_IField]
    exact R_promote_le K

lemma empty_bound {E : Geo} {C w u : ℝ} {I : Band} {a : Empty → ℝ}
    {P : Empty → Pt} (hc : 0 ≤ C) (hu : 0 ≤ u) :
    ageBound E C w I u IField a P a ≤ I.avg * (w + 2*C*u*log (2/I.ell)) := by
  simp only [ageBound, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) I.avg_pos.le
  rw [← NF.R_eq, R_IField, mul_assoc (2*C)]
  simpa using pay hc hu (d := 0) le_rfl (s := 0) le_rfl (r := log 2) (by simp) (log_le I)

end ProfileFields
end Fields

variable {ι : Type} [Finite ι] {pr : Set Nat.Primes}

/-- The hypotheses for a tape at one valid index in the first diagram. -/
structure Prepared (E : Geo) (C : ℝ) (T : AgeError.Input)
    (X : State ι) (A : Ambient Sector) (S : SpecSet A.L) (g : TapeSym ι pr → A.L) :
    Prop extends FirstTape E C T X A S g where
  c_nonneg : 0 ≤ C
  ok : X.Ok
  rank : total A.L = X.rank
  inc_spec {e} : 0 ≤ e → S.cut (g (.inc e))
  inc_ht {e} : 0 ≤ e → A.ht (g (.inc e)) = 0
  inc_zero : g (.inc 0) = ⊥
  inc_sup {e e'} : 0 ≤ e → 0 ≤ e' →
    g (.inc (e ⊔ e')) = g (.inc e) ⊔ g (.inc e')
  inc_len {e : TIndex ι pr} : 0 ≤ e →
    len (g (.inc e)) = X.rank - (X - e.deg).rank

namespace Prepared

variable {E : Geo} {C : ℝ} {T : AgeError.Input}
    {X : State ι} {A : Ambient Sector} {A' : Ambient Sector} {S : SpecSet A.L}
    {g : TapeSym ι pr → A.L} (H : Prepared E C T X A S g)
include H

lemma age_ramp (B : Box) (hu : B.m ≤ X.2) :
    S.Ramp B.h (fun t ↦ g (.age B.band t)) := by
  obtain ⟨f⟩ := H.frames
  exact (f.colors B hu Empty.elim (.of_subsingleton (fun i ↦ i.elim))
    IField Empty.elim (fun i ↦ i.elim)).ramp_age H.toTapeBase

lemma pt_ramp (B : Box) (hu : B.m ≤ X.2) {v : Col ι} (hv : v.Allowed)
    {P : Pt} (hP : P ∈ ShaFiniteness.Algebraic E) {β : ℝ} (hβ : 0 < β) :
    S.Ramp B.h (fun t ↦ g (.pt B.band v P β t)) := by
  obtain ⟨f⟩ := H.frames
  obtain ⟨F, hF⟩ := ProfileFields.one hP
  exact (f.colors B hu (fun _ : Unit ↦ v) (.single hv) F (fun _ ↦ P)
    (fun _ ↦ hF)).ramp_pt H.toTapeBase () hβ

lemma age_ht (B : Box) (hu : B.m ≤ X.2) :
    A.ht (g (.box B)) ≤ ↑(len (g (.box B)) *
      (B.band.avg * (X.2 + 2*C*B.h*Real.log (2/B.band.ell)))) := by
  obtain ⟨f⟩ := H.frames
  have hh := (f.colors B hu Empty.elim (.of_subsingleton (fun i ↦ i.elim))
    IField Empty.elim (fun i ↦ i.elim)).ht_atom H.toTapeBase H.ok
    (b := .age B.h) ⟨trivial, le_rfl⟩
  exact hh.trans (WithTop.coe_le_coe.mpr (mul_le_mul_of_nonneg_left
    (ProfileFields.empty_bound H.c_nonneg B.pos.le) (len_nonneg _)))

lemma pt_ht (B : Box) (hu : B.m ≤ X.2) {v : Col ι} (hv : v.Allowed)
    (K : ShaFiniteness.Amb) [NumberField K] [IsGalois ℚ K]
    {P : Pt} (hP : P ∈ ShaFiniteness.Defined E K) {β : ℝ} (hβ : 0 < β) :
    A.ht (g (.pt B.band v P β B.h)) ≤
      ↑(len (g (.pt B.band v P β B.h)) *
        ageBound E (2*C) X.2 B.band B.h K
          (fun _ : Unit => X.span v) (fun _ => P) (fun _ => X.span v)) := by
  obtain ⟨f⟩ := H.frames
  have hh := (f.colors B hu (fun _ : Unit ↦ v) (.single hv) (promote K)
    (fun _ ↦ P) (fun _ ↦ ShaFiniteness.Defined.mono (le_promote K) hP)).ht_atom H.toTapeBase H.ok
    (b := .pt () β B.h) ⟨hβ, le_rfl⟩
  exact hh.trans (WithTop.coe_le_coe.mpr (mul_le_mul_of_nonneg_left
    (ProfileFields.promote_bound H.c_nonneg B.pos.le
      (fun _ ↦ H.ok.span_pos v) (fun _ ↦ le_rfl)) (len_nonneg _)))

private lemma data (z : TapeSym ι pr) : S.cut (g z) ∧ A.ht (g z) < ⊤ := by
  by_cases h : z.Valid E X
  swap
  · rw [H.invalid z h, A.ht_bot]
    exact ⟨S.cut_bot, WithTop.coe_lt_top 0⟩
  cases z with
  | inc =>
      exact ⟨H.inc_spec h, (H.inc_ht h).trans_lt (WithTop.coe_lt_top 0)⟩
  | age I t =>
      let B : Box := ⟨I, t, h.1⟩
      exact ⟨(H.age_ramp B h.2).cut le_rfl,
        (H.age_ht B h.2).trans_lt (WithTop.coe_lt_top _)⟩
  | pt I v P β t =>
      obtain ⟨hv, hP, hβ, ht, hu⟩ := h
      obtain ⟨F, hF⟩ := ProfileFields.one hP
      let B : Box := ⟨I, t, ht⟩
      exact ⟨(H.pt_ramp B hu hv hP hβ).cut le_rfl,
        (H.pt_ht B hu hv F hF hβ).trans_lt (WithTop.coe_lt_top _)⟩

lemma spec (z) : S.cut (g z) := (H.data z).1
lemma finite (z) : A.ht (g z) ≠ ⊤ := (H.data z).2.ne

variable (m : Match A A' S)

private lemma witness_transfer : WitnessRule X (m.cut ∘ g) (fun _ ↦ True) := by
  intro u v w ht r hr hr'
  obtain ⟨c, hc, hlen, hw, hinter⟩ := H.witness ht r hr hr'
  refine ⟨m.cut c, trivial, hlen.trans_eq (m.len_cut hc).symm,
    (m.cut_le_iff hc (H.spec _)).mpr hw, ?_⟩
  intro s hs hs'
  simp only [Function.comp_apply]
  rw [← m.cut_sup (H.spec _) (H.spec _)]
  exact (m.cut_le_iff hc (S.cut_sup (H.spec _) (H.spec _))).mpr (hinter s hs hs')

/-- All but base rules. -/
lemma laws_of_base (hb : TapeBase E X A'.overlap (m.cut ∘ g)) :
    TapeLaws E (2*C) X A'.ht A'.overlap (m.cut ∘ g) := by
  have hz : (m.cut ∘ g) (.inc 0) = ⊥ := by rw [Function.comp_apply, H.inc_zero, m.cut_bot]
  have hs {e e'} (he : 0 ≤ e) (he' : 0 ≤ e') :
      (m.cut ∘ g) (.inc (e ⊔ e')) = (m.cut ∘ g) (.inc e) ⊔ (m.cut ∘ g) (.inc e') := by
    simp only [Function.comp_apply]
    rw [H.inc_sup he he', m.cut_sup (H.spec _) (H.spec _)]
  have hl {e} (he : 0 ≤ e) :
      len ((m.cut ∘ g) (.inc e)) = X.rank - (X - e.deg).rank :=
    (m.len_cut (H.spec _)).trans (H.inc_len he)
  refine {
    toTapeBase := hb
    rank := m.total_eq.trans H.rank
    inc_zero := hz
    inc_sup := hs
    inc_len := hl
    inc_ht := fun he ↦ ((m.ht_cut (H.spec _)).trans (H.inc_ht he)).le
    age_ht := ?_
    pt_ht := ?_
    triangle := WitnessRule.triangle (H.witness_transfer m) H.ok hz hs hl
    pt_add := ?_
    frame_rank := ?_
  }
  · intro B hu
    rw [Function.comp_apply, m.ht_cut (H.spec _), m.len_cut (H.spec _)]
    exact H.age_ht B hu
  · intro B hu v hv K _ _ P hP β hβ
    rw [Function.comp_apply, m.ht_cut (H.spec _), m.len_cut (H.spec _)]
    exact H.pt_ht B hu hv K hP hβ
  · intro I v hv P hP w hw hsum β hβ t t' ht ht' hu
    let B : Box := ⟨I, t+t', add_pos ht ht'⟩
    obtain ⟨f⟩ := H.frames
    obtain ⟨F, hF⟩ := ProfileFields.many hP
    exact (f.colors B hu v hv F P hF).sum_column H.toTapeBase m.toFlagMatch hβ
      (le_add_of_nonneg_right ht'.le) (le_add_of_nonneg_left ht.le) le_rfl (H.spec _)
      (fun c ↦ f.pt_add B hu v hv F P hF hw hsum c hβ)
  · intro α _ B hu v hv P hP t ht
    obtain ⟨f⟩ := H.frames
    obtain ⟨F, hF⟩ := ProfileFields.many hP
    exact (f.colors B hu v hv F P hF).rank H.toTapeBase m.toFlagMatch ht

end Prepared

end PreparedStep

/-!
## Local tests and tape law transfer
-/

section LocalStep

open RankCircuits RankCircuits.EC HeckeWeil.AR

variable {ι : Type} [Finite ι] {pr : Set Nat.Primes}
    {E : Geo} {C : ℝ} {T : AgeError.Input}
    {X : State ι} {A : Ambient Sector} {A' : Ambient Sector} {S : SpecSet A.L}
    {g : TapeSym ι pr → A.L}

section Local
variable {m : Match A A' S} {s : Sector} (hm : LocalMatch m s)
include hm

private lemma local_indep {α : Type} [Fintype α] {x : α → A.L}
    (hx : ∀ i, S.cut (x i)) (hf : ∀ i, A.ht (x i) ≠ ⊤)
    (hi : TapeIndep A.overlap s x) :
    TapeIndep A'.overlap s (fun i ↦ m.cut (x i)) := by
  intro d hd i
  rw [A'.overlap_comm]
  exact hm.disjoint
    (m.Cut_iSup (fun _ ↦ m.Cut_iSup fun _ ↦ m.cut_cut (hx _)))
    (m.cut_cut (hx i)) (hf i)
    (fun e he ↦ (A.overlap_comm ..).trans (hi e he i)) d hd

/-- Use one score for the whole family of inclusion tests, scaled to
synchronize durations. -/
private lemma inclusions
    {u : ℝ → A.L} {h : ℝ} (hr : S.Ramp h u)
    (bot : ∀ t, t ≤ 0 → u t = ⊥)
    {z : A.L} (hz : S.cut z) (hf : A.ht z ≠ ⊤)
    (D : ℝ → ℝ) {c : ℝ} (hc : 0 < c)
    (hd : ∀ t, D t = (h - t) * c)
    (src : ∀ t, 0 < t → t < h → TapeIncl A.overlap s (D t) (u t) z)
    {t} (ht : t < h) :
    TapeIncl A'.overlap s (D t) (m.cut (u t)) (m.cut z) := by
  obtain ⟨f, hflag, he⟩ := hr
  have eqn (a) (ha : a < h) : u a = scut (dil c f) (D a) := by
    rw [he a ha.le, hd, scut_dil hc, mul_div_cancel_right₀ _ hc.ne']
  have all (d) (hd' : 0 < d) : A.localGap s d (scut (dil c f) d) z = 0 := by
    let a := h - d/c
    have ha : a < h := sub_lt_self _ (div_pos hd' hc)
    have hDa : D a = d := by
      rw [hd, sub_sub_cancel, div_mul_cancel₀ _ hc.ne']
    have eq := eqn a ha
    rw [hDa] at eq
    rw [← eq]
    rcases le_or_gt a 0 with hn|hp
    · rw [bot _ hn]
      exact (A.isLocalGap s).of_le bot_le d
    exact (A.localGap_eq_zero_iff s hd'.le).mpr (src a hp ha d hd' hDa.ge)
  intro d hd' hle
  rw [eqn t ht, m.cut_scut (S.flag_dil hflag _)]
  apply (A'.localGap_eq_zero_iff s hd'.le).mp
  exact (A'.isLocalGap s).zero_mono
    (hm.inclusions (m.rel_flag (S.flag_dil hflag c)) (m.cut_cut hz) hf all _ (hd'.trans_le hle))
    hle le_rfl le_rfl

end Local

namespace Prepared

open Real

private lemma lp (s : Sector) : 0 < log s.p.val :=
  Real.log_pos (by exact_mod_cast s.p.prop.one_lt)

omit [Finite ι] in
private lemma usable (I : Band) {h : ℝ} (hh : 0 < h) {s : Sector}
    (ha : h * log s.p.val ≤ X.2) :
    h * I.ell ≤ X.2 := by
  refine le_trans (mul_le_mul_of_nonneg_left (I.ell_le.trans ?_) hh.le) ha
  exact ((show (0.54 : ℝ) < Real.log 2 from
    lt_trans (by norm_num) Real.log_two_gt_d9).le.trans
      (Real.log_le_log (by norm_num) (by exact_mod_cast s.p.prop.two_le)))

variable (H : Prepared E C T X A S g)
include H

private lemma age_data (s : Sector) (I : Band) {h : ℝ}
    (hh : 0 < h) (ha : h * log s.p.val ≤ X.2) :
    S.Ramp h (fun t ↦ g (.age I t)) ∧ ∀ t, t ≤ 0 → g (.age I t) = ⊥ :=
  ⟨H.age_ramp ⟨I, h, hh⟩ (usable I hh ha),
    fun _ ht ↦ H.invalid _ (fun he ↦ not_lt.mpr ht he.1)⟩

private lemma pt_data (s : Sector) (I : Band)
    {v : Col ι} (hv : v.Allowed) (P : Pt) {β : ℝ} (hb : 0 < β) {h : ℝ}
    (hh : 0 < h) (ha : h * log s.p.val ≤ X.2) :
    S.Ramp h (fun t ↦ g (.pt I v P β t)) ∧ ∀ t, t ≤ 0 → g (.pt I v P β t) = ⊥ := by
  refine ⟨?_, fun _ ht ↦ H.invalid _ (fun he ↦ not_lt.mpr ht he.2.2.2.1)⟩
  by_cases hp : P ∈ ShaFiniteness.Algebraic E
  · exact H.pt_ramp ⟨I, h, hh⟩ (usable I hh ha) hv hp hb
  · refine ⟨0, S.flag_zero, fun t ht ↦ ?_⟩
    dsimp only
    rw [H.invalid (.pt I v P β t) (fun he ↦ hp he.2.1), scut_zero, ite_eq_right (not_lt.mpr (sub_nonneg.mpr ht))]

variable (m : Match A A' S) (loc : ∀ s : Sector, s.p ∈ pr → LocalMatch m s)
include loc

private lemma prime (s : Sector) (hs : s.p ∈ pr) (B : Box)
    {u : ℝ} (hu : B.h * log s.p.val < u) (hw : u < X.2) :
    TapeIncl A'.overlap s (B.band.lower * (u - B.h * log s.p.val))
      (m.cut (g (.box B))) (m.cut (g (.prime ⟨s.p, hs⟩ u))) := by
  let h := u / log s.p.val
  have he : h * log s.p.val = u := div_mul_cancel₀ _ (lp s).ne'
  have hlt : B.h < h := (lt_div_iff₀ (lp s)).mpr hu
  obtain ⟨hr, bot⟩ := H.age_data s B.band (B.pos.trans hlt) (he.trans_le hw.le)
  apply inclusions (loc s hs) hr bot (H.spec _) (H.finite _)
    (fun t ↦ B.band.lower * (u - t * log s.p.val)) (mul_pos (lp s) B.band.lower_pos)
    _ _ hlt
  · intro t
    cash only [he]
  · intro t ht ht'
    exact H.prime_incl s hs ⟨B.band, t, ht⟩ ((lt_div_iff₀ (lp s)).mp ht') hw

private lemma base : TapeBase E X A'.overlap (m.cut ∘ g) where
  invalid z hz := by rw [Function.comp_apply, H.invalid z hz, m.cut_bot]
  neg _ hu _ hv _ hp _ hb := congrArg m.cut (H.neg _ hu hv hp hb)
  age_parts _ hu _ hr := by
    rw [Function.comp_apply, H.age_parts _ hu hr]
    exact m.cut_iSup _ (fun _ ↦ H.spec _)
  pt_parts _ hu _ hv _ hp _ hb _ hr := by
    rw [Function.comp_apply, H.pt_parts _ hu hv hp hb hr]
    exact m.cut_iSup _ (fun _ ↦ H.spec _)
  period := by
    intro s hs h hh ha r hr hfit
    obtain ⟨hi, hi'⟩ := H.period s hs hh ha r hr hfit
    exact ⟨m.indep (fun _ ↦ H.spec _) hi,
      local_indep (loc s hs) (fun _ ↦ H.spec _) (fun _ ↦ H.finite _) hi'⟩
  mixed_indep := by
    intro α κ _ _ B hu v hv P hP hpi β hb t ht j hj a ha hspan
    obtain ⟨hi, hi'⟩ := H.mixed_indep B hu hv P hP hpi hb t ht j hj a ha hspan
    exact ⟨m.indep (fun _ ↦ H.spec _) hi,
      fun s hs hw hp ↦ local_indep (loc s hs) (fun _ ↦ H.spec _) (fun _ ↦ H.finite _)
        (hi' s hs hw hp)⟩
  prime_incl := H.prime m loc
  age_cross := by
    intro s hs j hj I I' hII t t' ht htt ha
    obtain ⟨hr, bot⟩ := H.age_data s I (ht.trans htt) ha
    exact inclusions (loc s hs) hr bot (H.spec _) (H.finite _)
      (fun r ↦ (t' - r) * log s.p.val * min I.lower I'.lower)
      (mul_pos (lp s) (lt_min I.lower_pos I'.lower_pos)) (fun _ ↦ mul_assoc ..)
      (fun _ hx hx' ↦ H.age_cross s hs j hj I I' hII hx hx' ha) htt
  pt_cross := by
    intro s hs j hj I I' hII v hv P Q hf β hb t t' ht htt ha
    obtain ⟨hr, bot⟩ := H.pt_data s I hv P hb (ht.trans htt) ha
    exact inclusions (loc s hs) hr bot (H.spec _) (H.finite _)
      (fun r ↦ (t' - r) * log s.p.val * min I.lower I'.lower)
      (mul_pos (lp s) (lt_min I.lower_pos I'.lower_pos)) (fun _ ↦ mul_assoc ..)
      (fun _ hx hx' ↦ H.pt_cross s hs j hj I I' hII hv P Q hf hb hx hx' ha) htt
  pt_contact := by
    intro s hs hun I v hv P Q hp hq hc t t' ht htt ha
    obtain ⟨hr, bot⟩ := H.pt_data s I hv P zero_lt_one (ht.trans htt) ha
    exact inclusions (loc s hs) hr bot (H.spec _) (H.finite _)
      (fun r ↦ (t' - r) * contact E s.v.world P Q * I.lower)
      (mul_pos hc I.lower_pos) (fun _ ↦ mul_assoc ..)
      (fun _ hx hx' ↦ H.pt_contact s hs hun I hv hp hq hc hx hx' ha) htt

theorem laws : TapeLaws E (2*C) X A'.ht A'.overlap (m.cut ∘ g) :=
  H.laws_of_base m (H.base m loc)

end Prepared

end LocalStep

/-!
## Transfer of integrated cost

Apply uncrossing on each color and the lattice calculations pointwise
to get the averaged excess test.
-/

section CheapProof

open RankCircuits RankCircuits.EC HeckeWeil.AR ShaFiniteness C02 MeasureTheory

namespace Uncross

variable {α : Type} [Fintype α]

def baseScore (h : ℝ) : Age α → ℝ := profileScore h 0

def pointScore (β : ℝ) (d : α → ℝ) (i : α) : Age α → ℝ :=
  profileScore (β * d i) (TapeAtom.weight (.pt i β 0))

def pointScores (β : ℝ) (d : α → ℝ) :=
  Finset.univ.toList.map (pointScore β d)

/-- Threshold for the age test. Width must suffice for the specified
additivity test, on the *promoted* field, paying for its number of colors. -/
def output (T : AgeError.Input) : AgeError.Output :=
  fun a P K B h d β ε δ ↦
    let J := IField.field ⊔ K
    threshold (T a P J B) (baseScore h) (pointScores β d) (ε * δ / Module.finrank ℚ J)

lemma tiny_map {D X : Type*} [CompleteLattice X] (y : D → X) (f : D) (k : α → D) :
    tiny y f (Finset.univ.toList.map k) = y f ⊓ ⨅ i, y (k i) := by
  suffices ∀ l : List α, tiny y f (l.map k) = y f ⊓ ⨅ i ∈ l, y (k i) by
    simpa using this Finset.univ.toList
  intro l
  induction l with
  | nil => simp [tiny]
  | cons _ _ ih => simp [tiny, ih, iInf_or, iInf_inf_eq, inf_left_comm]

end Uncross

open Uncross

section Scores

namespace AgeTrial

variable {E : Geo} {α : Type} [Fintype α] (z : AgeTrial E α)

lemma test_base : IsTest z.B.h (baseScore (α := α) z.h) :=
  .profile le_rfl z.h_le

lemma test_point (i : α) : IsTest z.B.h (pointScore z.β z.d i) :=
  .profile (TapeAtom.weight_nonneg z.β_pos) (z.mul_le i)

lemma test_points : ∀ p ∈ pointScores z.β z.d, IsTest z.B.h p := by
  simp only [pointScores, List.mem_map]
  rintro _ ⟨i, _, rfl⟩
  exact z.test_point i

variable {L L' : Type*} [RankLat L] [RankLat L'] {a : α → ℝ}
    (D : DownRep z.B.h a L)

/-- Meet of age and point profile flags for this trial. -/
def meetProfile (y : (Age α → ℝ) → ShaFiniteness.F L) :=
  tiny y (baseScore z.h) (pointScores z.β z.d)

lemma eval_cut (s : TapeTerm (TapeAtom α)) :
    D.cut (s.eval TapeAtom.event) = s.eval (fun b ↦ D.cut b.event) := by
  induction s <;> simp [D.cut_sup, D.cut_inf, *]

lemma scut_base {t} (ht : 0 ≤ t) :
    scut (D.flag (baseScore z.h)) t = D.cut (TapeAtom.event (.age (z.h-t))) :=
  D.scut_profile _ _ ht

lemma scut_point {t} (ht : 0 ≤ t) (i : α) :
    scut (D.flag (pointScore z.β z.d i)) t =
      D.cut (TapeAtom.event (.pt i z.β (z.β * z.d i - t))) :=
  D.scut_profile _ _ ht

lemma scut_meet {t} (ht : 0 ≤ t) :
    scut (z.meetProfile D.flag) t = D.cut (z.region t) := by
  rw [region, z.eval_cut D, meetProfile, scut_tiny, pointScores, tiny_map]
  simp only [z.scut_base D ht, z.scut_point D ht, template,
    TapeTerm.eval_meetAllCons, TapeTerm.eval]

variable {S : SpecSet L}

lemma scut_transfer (hs : D.Specs S) (m : FlagMatch L L' S) {t} (ht : 0 ≤ t) :
    scut (z.meetProfile (m.flag ∘ D.flag)) t = D.part m (z.template t) := by
  rw [meetProfile, scut_tiny, pointScores, tiny_map]
  simp only [Function.comp_apply, ← m.cut_scut (hs.flag z.test_base),
    ← m.cut_scut (hs.flag (z.test_point _)),
    z.scut_base D ht, z.scut_point D ht, DownRep.part, template,
    TapeTerm.eval_meetAllCons, TapeTerm.eval]

end AgeTrial
end Scores

section Single

namespace AgeTrial

variable {E : Geo} {α : Type} [Fintype α] {A A' : Ambient Sector} {S : SpecSet A.L}
    {C w K : ℝ} {T : AgeError.Input} (z : AgeTrial E α)

private lemma region_cost (D : DownRep z.B.h z.a A.L)
    (hC : 0 ≤ C)
    (hc : D.CostBound A.ht (fun u d ↦ ageBound E C w z.B.band u (promote z.F) z.a z.P d))
    {t} (ht : 0 ≤ t) :
    A.ht (D.cut (z.region t)) ≤ ↑(len (D.cut (z.region t)) * z.bound (2*C) w) := by
  have hh := z.ε_pos.trans z.ε_lt_h
  refine le_trans (hc z.h z.d ⟨hh, z.h_le⟩ (fun i ↦ ⟨z.d_pos i, z.d_le i⟩) _ ?_)
    (WithTop.coe_le_coe.mpr (mul_le_mul_of_nonneg_left
      (ProfileFields.promote_bound hC hh.le z.d_pos z.d_le) (len_nonneg _)))
  intro x hx hx'
  obtain ⟨ha, hp⟩ := z.mem_region.mp hx
  refine ⟨ha.trans_le (sub_le_self _ ht), fun i ↦ (mul_lt_mul_iff_right₀ z.β_pos).mp ?_⟩
  exact (le_add_of_nonneg_left (mem_ageBox.mp hx').1.1.le).trans_lt
    ((hp i).trans_le (sub_le_self _ ht))

/-- Single-color excess. -/
lemma part_cheap (m : Match A A' S) {a} (D : DownRep z.B.h a A.L) (hs : D.Specs S)
    (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hc : D.CostBound A.ht (fun u d ↦ ageBound E C w z.B.band u (promote z.F) a z.P d))
    (ha : D.CostAdd A.ht K w (T a z.P (promote z.F) z.B))
    (hw : z.threshold (output T) ≤ w) (he : a = z.a) :
    ExcessLaw.averaged z.ε (z.δ * K / (promote z.F).deg) (fun t r ↦
      A'.ht (D.part m.toFlagMatch (z.template t)) ≤
        ↑(len (D.part m.toFlagMatch (z.template t)) * z.bound (2*C) w + r)) := by
  subst a
  have hd : 0 < z.ε * z.δ / (promote z.F).deg :=
    div_pos (mul_pos z.ε_pos z.δ_pos) (Nat.cast_pos.mpr (promote z.F).deg_pos)
  have H := hc.model z.B.pos (fun i ↦ (z.d_pos i).trans_le (z.d_le i)) ha
  have H' := H.transfer m hs.flag
  let f := z.meetProfile D.flag
  let g := z.meetProfile (m.flag ∘ D.flag)
  have hf : A.BoundedFlag f := H.bounded_tiny z.test_base z.test_points
  have hg : A'.BoundedFlag g := H'.bounded_tiny z.test_base z.test_points
  refine ⟨fun t ↦ A'.charge (scut g t) - A.charge (scut f t), ?_,
    (hg.integrable.sub hf.integrable).integrableOn, ?_⟩
  · intro t ht
    have eg : scut g t = D.part m.toFlagMatch (z.template t) :=
      z.scut_transfer D hs m.toFlagMatch ht.1
    have ef : scut f t = D.cut (z.region t) := z.scut_meet D ht.1
    have el : len (D.part m.toFlagMatch (z.template t)) = len (D.cut (z.region t)) :=
      (hs.part_data m.toFlagMatch (z.template_all ht.1)).1
    rw [el, ← eg, ← hg.coe, WithTop.coe_le_coe]
    rw [add_comm, ← sub_le_iff_le_add', sub_sub_cancel]
    rw [← WithTop.coe_le_coe, hf.coe, ef]
    exact z.region_cost D hC hc ht.1
  · rw [integral_sub hg.integrable.integrableOn hf.integrable.integrableOn,
      ← mul_div_assoc, ← mul_assoc, mul_div_right_comm]
    exact H.compare H' (fun hh ↦ m.fee_flag (hs.flag hh)) z.test_base z.test_points
      hK z.ε_pos.le hd hw

end AgeTrial
end Single

section Assembly

namespace ExcessLaw

lemma averaged_sum {κ : Type*} [Fintype κ] {ε err : ℝ} {goal : ℝ → ℝ → Prop}
    (e : κ → ℝ) (pred : κ → ℝ → ℝ → Prop)
    (h : ∀ i, averaged ε (e i) (pred i))
    (herr : ∑ i, e i = err)
    (hpred : ∀ t ∈ Set.Icc 0 ε, ∀ r : κ → ℝ, (∀ i, pred i t (r i)) → goal t (∑ i, r i)) :
    averaged ε err goal := by
  choose q hp hi hq using h
  refine ⟨fun t ↦ ∑ i, q i t, fun t ht ↦ hpred t ht _ (fun i ↦ hp i t ht),
    integrable_finsetSum _ (fun i _ ↦ hi i), ?_⟩
  rw [integral_finsetSum _ (fun i _ ↦ hi i), ← herr, Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ ↦ hq i)

end ExcessLaw

variable {ι : Type} [Finite ι] {pr : Set Nat.Primes}
    {E : Geo} {C : ℝ} {T : AgeError.Input}
    {X : State ι} {A : Ambient Sector} {A' : Ambient Sector} {S : SpecSet A.L}
    {g : TapeSym ι pr → A.L}

theorem Prepared.cheap (H : Prepared E C T X A S g) (m : Match A A' S) :
    TapeCheap .averaged E (2*C) (output T) X A'.ht (m.cut ∘ g) := by
  intro α _ z v ha
  let J := promote z.F
  obtain ⟨f⟩ := H.frames
  let fc := f.colors z.B ha.usable v ha.valid J z.P
    (fun i ↦ ShaFiniteness.Defined.mono (le_promote z.F) (z.defined i))
  apply ExcessLaw.averaged_sum _ _ (fun c : J.Gal ↦
    z.part_cheap m (fc.rep c) (fc.specs c) H.c_nonneg (H.ok.boxRank_pos _).le
      (fc.cost c) (fc.add c) ha.threshold_le (funext ha.span))
  · rw [Finset.sum_const, Finset.card_univ, J.card_gal, nsmul_eq_mul]
    exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr J.deg_pos.ne')
  · intro t ht r hr
    have ht' := z.template_all ht.1
    rw [← z.template_eval]
    simp only [Function.comp_apply]
    rw [fc.len_transfer H.toTapeBase m.toFlagMatch ht',
      fc.join_transfer H.toTapeBase m.toFlagMatch ht',
      Finset.sum_mul, ← Finset.sum_add_distrib]
    exact A'.ht_iSup_le_coe hr

end Assembly

end CheapProof

/-!
## Transfer a finite diagram

Apply the transfer of individual tapes at each index.
-/

section Fill

open RankCircuits RankCircuits.EC HeckeWeil.AR ShaFiniteness

namespace FirstDiagram

variable {E : Geo} {pr : Set Nat.Primes} {C : ℝ} {T : AgeError.Input}
    {b : GRW} {A B : Ambient Sector} {S : SpecSet A.L}
    (F : FirstDiagram E pr C T b A S) (m : Match A B S) (hC : 0 ≤ C)
    {i : b.Index pr}

include hC in
lemma prepared (hi : b.Valid i) :
    Prepared E C T (b.state i) (A.above _ (F.height hi.1))
      (S.above (F.cut i)) (F.gen i) where
  toFirstTape := F.tapes hi
  c_nonneg := hC
  ok := hi.2
  rank := F.rank hi.1
  inc_spec he := by
    rw [S.cut_above_iff (F.specified hi.1), F.inc hi _ he]
    exact F.specified (add_nonneg hi.1 he)
  inc_ht he := by
    change A.ht (F.gen i _).1 = 0
    rw [F.inc hi _ he, F.height (add_nonneg hi.1 he)]
  inc_zero := by
    apply Subtype.ext
    rw [F.inc hi _ le_rfl, add_zero]
    rfl
  inc_sup he he' := by
    apply Subtype.ext
    change _ = (F.gen i _).1 ⊔ (F.gen i _).1
    rw [F.inc hi _ (he.trans le_sup_left), F.inc hi _ he, F.inc hi _ he',
      add_sup, F.sup (add_nonneg hi.1 he) (add_nonneg hi.1 he')]
  inc_len he := by
    change len (F.gen i _).1 - len (F.cut i) = _
    rw [F.inc hi _ he, ← GRW.state_add, ← F.rank hi.1, ← F.rank (add_nonneg hi.1 he),
      sub_sub_sub_cancel_left]

include hC in
lemma spec_gen (hi : b.Valid i) (z) : S.cut (F.gen i z) :=
  (S.cut_above_iff (F.specified hi.1)).mp ((F.prepared hC hi).spec z)

abbrev lifted (hi : b.Valid i) :=
  m.above (m.cut_cut (F.specified hi.1)) (F.height hi.1)

open Classical in
def gen' (i : b.Index pr) : TapeSym (Fin b.g) pr → Set.Ici (m.cut (F.cut i)) :=
  if hi : b.Valid i then (F.lifted m hi).cut ∘ F.gen i else fun _ ↦ ⊥

lemma gen'_valid (hi : b.Valid i) :
    F.gen' m i = (F.lifted m hi).cut ∘ F.gen i :=
  dite_eq_left hi

include hC in
lemma coe_gen' (hi : b.Valid i) (z) :
    (F.gen' m i z).1 = m.cut (F.gen i z) := by
  rw [F.gen'_valid m hi]
  exact m.coe_above_cut _ _ ((F.prepared hC hi).spec z)

include F hC

theorem second (loc : ∀ s : Sector, s.p ∈ pr → LocalMatch m s) :
    Nonempty (SecondDiagram E pr (2*C) (Uncross.output T) b B) := by
  refine ⟨{
    cut := fun i ↦ m.cut (F.cut i)
    zero := by rw [F.zero, m.cut_bot]
    sup := fun hi hj ↦ by
      rw [F.sup hi hj, m.cut_sup (F.specified hi) (F.specified hj)]
    height := fun hi ↦ by rw [m.ht_cut (F.specified hi), F.height hi]
    rank := fun hi ↦ by rw [m.total_eq, m.len_cut (F.specified hi), F.rank hi]
    gen := F.gen' m
    inc := fun hi e he ↦ by rw [F.coe_gen' m hC hi, F.inc hi e he]
    projection := ?_
    laws := ?_
    cheap := ?_
  }⟩
  · intro i j hi hj hij z hp hi' hj'
    rw [F.coe_gen' m hC hi, F.coe_gen' m hC hj]
    exact (m.cut_le_iff (F.spec_gen hC hi z) (F.spec_gen hC hj z)).mpr
      (F.projection hi hj hij z hp hi' hj')
  · intro i hi
    rw [F.gen'_valid m hi]
    exact (F.prepared hC hi).laws (F.lifted m hi) (fun s hs ↦ (loc s hs).above ..)
  · intro i hi
    rw [F.gen'_valid m hi]
    exact (F.prepared hC hi).cheap (F.lifted m hi)

end FirstDiagram

public theorem diagramFill : DiagramGap where
  transfer _ _ C hC T :=
    ⟨2*C, mul_nonneg zero_le_two hC, Uncross.output T,
      fun _ _ _ _ m loc F ↦ F.second m hC loc⟩

end Fill

end OAI.NumberTheory.BSD.C04
