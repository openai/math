module

public import OAI.NumberTheory.BSD.RADCOM.C07.E.Cal.Prefix
import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Basic
import OAI.NumberTheory.BSD.RADCOM.C07.B.LegalAPI
import OAI.NumberTheory.BSD.RADCOM.C07.A.FracBasic
import OAI.NumberTheory.BSD.RADCOM.C07.E.Rectangle
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Lattice
import OAI.NumberTheory.BSD.RADCOM.Cat.Projector

/-!
# Pencil events with profile prefix

On the event tail, add the kernel of the event to that of a
profile (so the quotient corresponds to matching both conditions).

* Flatness of the sum and intersection.
* Extend integral formulas from box masked pieces to all profiles;
  common argument for rank here and calibration later.
* Rank formula: `PrefixEventLaw` in `ProfileTheory`.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.PhaseV

open Sheet OAI.NumberTheory.HeckeWeil.AR Cones Filter Topology MeasureTheory

/-! ## A functional of the pen quotient -/

section

variable {C : Sheet} [C.Length] {T : Tower}

/-- A quotient functional with two properties:
additivity for a pair of quotient pieces whose kernels together span,
and convergence as the kernels tend to a limit from above. -/
structure QuotLaw {E : Type*} [Add E] [TopologicalSpace E]
    (F : Pen T C) (q : (HMat ℕ → C.Cut) → E) : Prop where
  add {X Y Z} (hx : F.FlatCut X) (hy : F.FlatCut Y)
    (span : Set.EqOn (X ⊔ Y) F.full F.dom) (inf : Set.EqOn Z (X ⊓ Y) F.dom) :
    q Z = q X + q Y
  lim {X} {x : ℕ → HMat ℕ → C.Cut}
    (h : F.FlatCut X) (hf : ∀ n, F.FlatCut (x n))
    (hle : ∀ n A, A ∈ F.dom → X A ≤ x n A)
    (ht : ∀ A ∈ F.dom, Tendsto (fun n => x n A) atTop (𝓝 (X A))) :
    Tendsto (fun n => q (x n)) atTop (𝓝 (q X))

private lemma quotLaw_rk [C.Ab] {F : Pen T C} {A} (ha : A ∈ F.dom) :
    QuotLaw F (fun X => ((F.quot X).obj A).rk) where
  add {X Y Z} hx hy span inf := by
    simp only [Pen.quot_obj, inf ha, Pi.inf_apply]
    have e := len_val (X A) (Y A)
    have h : len (X A ⊔ Y A) = (F.obj A).rk := congrArg len (span ha)
    rw [Ob.rk_quot ((inf_le_left (b := Y A)).trans (hx.le ha)),
      Ob.rk_quot (hx.le ha), Ob.rk_quot (hy.le ha)]
    linarith only [e, h]
  lim h hf _ ht := by
    simp_rw [Pen.quot_obj, Ob.rk_quot (h.le ha), fun n => Ob.rk_quot ((hf n).le ha)]
    exact tendsto_const_nhds.sub ((continuous_len.tendsto _).comp (ht A ha))

end

/-! ## Integrals over pieces of boxes -/

section
open Set

variable {G : QGroup} {B S : Box} {U : Set (Z G)} (i : Intensity G)
  {e : Event} {H : ℕ → ℝ → ℝ}

private lemma integrate_piece (hs : S ≤ B) (hu : MeasurableSet U) :
    ∫ x in (B.profile.piece U).hypo, Event.frac (.inf e (Event.box S)) H (x.1.t,x.2) ∂i.μ =
    ∫ x in (S.profile.piece U).hypo, e.frac H (x.1.t,x.2) ∂i.μ := by
  let π := fun x : Z G × ℝ => (x.1.t,x.2)
  let a := π ⁻¹' S.cell.half
  have ae : S.profile.hypo =ᵐ[i.μ] a := by
    rw [Box.hypo_profile]
    change π ⁻¹' (Ioo S.lo S.hi ×ˢ Ico 0 S.h) =ᵐ[i.μ] π ⁻¹' S.cell.half
    apply i.marginal_preserving.quasiMeasurePreserving.preimage_ae_eq
    exact Measure.set_prod_ae_eq Ioo_ae_eq_Ioc
      (Ico_ae_eq_Ioc.filter_mono (ae_mono Measure.restrict_le_self))
  have m : MeasurableSet a := i.marginal_preserving.measurable Cell.measurableSet_half
  have eq (x) : Event.frac (.inf e (Event.box S)) H (π x) =
      a.indicator (fun y => e.frac H (π y)) x := by
    rw [Event.frac_inf_box]
    rfl
  change ∫ x in _, Event.frac _ H (π x) ∂i.μ = _
  simp_rw [eq]
  rw [setIntegral_indicator m, Profile.hypo_piece _ hu, Profile.hypo_piece _ hu]
  apply setIntegral_congr_set
  have sub := Profile.hypo_mono (Box.profile_mono (G := G) hs)
  filter_upwards [ae] with x hx
  exact propext ⟨fun h => ⟨hx.symm.mp h.2, h.1.2⟩, fun h => ⟨⟨sub h.1, h.2⟩, hx.mp h.1⟩⟩

private lemma integrable_frac {s} (he : e.Valid B s)
    (hH : ∀ k ∈ s, Measurable (H k)) :
    IntegrableOn (fun x => e.frac H (x.1.t,x.2)) B.profile.hypo i.μ := by
  have m := (he.meas_frac hH).comp i.marginal_preserving.measurable
  exact .of_bound (lt_top_iff_ne_top.mpr (i.finite _)) m.aestronglyMeasurable 1
    (.of_forall fun _ => Event.norm_frac_le)

end

/-! ## Adding an event kernel to the profile kernel -/

private lemma distrib {L : Type*} [Lattice L] [IsModularLattice L] {x y z u v : L}
    (h : x = u ⊔ v) (hu : u ≤ y) (hv : v ≤ z) :
    x ⊔ y ⊓ z = (x ⊔ y) ⊓ (x ⊔ z) := by
  rw [sup_inf_assoc_of_le _ le_sup_left, h, sup_assoc u v z, sup_of_le_right hv,
    inf_comm y (u ⊔ z), sup_inf_assoc_of_le _ hu, inf_comm z, ← sup_assoc,
    sup_of_le_left le_sup_left]

variable {T : Tower} [T.CoreBridge] {W : Coh} [W.Coords] {P : GoodSet}
  [W.RRegular P] {G : QGroup} {v : PhaseV T W P G} {z : Finset ℕ} {c : ℝ}
  {B S : Box} {w : ℝ} {p : Pairing T.E.dyadic} {e : Event}
  {f g : Profile G} {U : Set (Z G)} {A : HMat ℕ}

variable (v z B w p e) in
/-- Sum of event kernel and profile prefix. -/
abbrev joinedKer (f : Profile G) : HMat ℕ → W.G.Cut :=
  v.eventKer z B w p e ⊔ v.preKer z B w f

variable (v z c B p e) in
structure JoinInputs : Prop extends v.PrefixInputs z c where
  pairing : p.Valid v.y z
  signed : p.Signed
  valid : e.Valid B p.s

namespace JoinInputs

variable (h : v.JoinInputs z c B p e)
local notation "F" => Pen.gen (v.eventSlot z B w p e)
local notation "K" => v.joinedKer z B w p e
local notation "PK" => v.preKer z B w

include h

lemma pec_event :
    (v.slot z B w).PEC (F).dom (v.eventKer z B w p e) :=
  (h.pec.events h.pairing h.signed).pec h.valid w

lemma fine : (F).Fine := h.pec_event.fine

lemma masked_event (hu : MeasurableSet U) : v.MaskedCuts v.y z c p B e U :=
  h.mask.masked h.pairing h.signed h.valid hu

lemma sub (ha : A ∈ (F).dom) : A ∈ (v.slot z B w).gen.dom := h.pec_event.subset ha

omit h in
private lemma tail_box :
    (F).dom = Event.tail (.inf e (Event.box S)) (v.y ∪ z) B p :=
  Set.Subset.antisymm
    (Pen.dpHull_mono fun _ _ hl => Event.legal_inf.mpr ⟨hl, Event.legal_box⟩)
    Event.tail_inf_left

variable [Pen.Laws] [T.Laws]

lemma rect (hs : S ≤ B) (hu : MeasurableSet U) (ha : A ∈ (F).dom) :
    K (S.profile.piece U) A = v.maskedKer z B w p (.inf e (Event.box S)) U A := by
  have ht := ha
  rw [tail_box (S := S)] at ht
  have eq := ((h.pec.events h.pairing h.signed).lattice B w).inf
    h.valid (PrefixInputs.box_valid hs) ht
  rw [joinedKer, Pi.sup_apply, (h.piece h.pairing h.signed hs hu).2 (h.sub ha),
    maskedKer, maskedKer, Pi.sup_apply, Pi.sup_apply, eq, sup_assoc]

private lemma rect_flat (hs : S ≤ B) (hu : MeasurableSet U) :
    (F).FlatCut (K (S.profile.piece U)) := by
  have he := h.valid.inf (PrefixInputs.box_valid hs)
  have hf := ((h.mask.masked h.pairing h.signed he hu).pec w).flat
  rw [← tail_box (v := v) (z := z) (w := w)] at hf
  exact hf.congr fun _ ha => (h.rect hs hu ha).symm

private lemma join_span (hf : f ≤ B.profile) (hg : g ≤ B.profile) (d : Disjoint f g) :
    Set.EqOn (K f ⊔ K g) (F).full (F).dom := by
  intro A ha
  change (_ ⊔ PK f A) ⊔ (_ ⊔ PK g A) = _
  rw [sup_sup_sup_comm, sup_idem, h.span (h.law hf) (h.law hg) hf hg d (h.sub ha)]
  exact sup_eq_right.mpr (h.pec_event.flat.le ha)

private lemma join_inf (hf : f ≤ B.profile) (hg : g ≤ B.profile) (d : Disjoint f g) :
    Set.EqOn (K (f ⊔ g)) (K f ⊓ K g) (F).dom := by
  intro A ha
  obtain ⟨proj, ker, im⟩ := h.sides (h.law hf) (h.law hg) hf hg d (h.sub ha)
  rw [joinedKer, Pi.sup_apply, (h.union (h.law hf) (h.law hg) hf hg d).2 (h.sub ha)]
  have split := (proj.stable_iff (h.pec_event.flat.le ha)).mp
    ((h.masked_event f.measurableSet_support).preserve (h.slot_iff.mp (h.sub ha)) w)
  rw [sup_comm] at split
  exact distrib split.symm (inf_le_right.trans ker) (inf_le_right.trans im)

private lemma join_lim (hf : f ≤ B.profile) {g : ℕ → Profile G} (hm : Monotone g)
    (hg : ∀ n, g n ≤ f) (ht : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x))) (ha : A ∈ (F).dom) :
    Tendsto (fun n => K (g n) A) atTop (𝓝 (K f A)) :=
  tendsto_const_nhds.sup_nhds
    ((h.limit hf hm hg ht (fun n => h.law ((hg n).trans hf))).2 A (h.sub ha))

lemma flat (hf : f ≤ B.profile) : (F).FlatCut (K f) := by
  refine PrefixInputs.by_rect (Q := fun f => (F).FlatCut (K f)) hf
    (fun hs _ => h.rect_flat hs) ?_ ?_
  · intro f g hf hg d ih jh
    exact (ih.inf_of_sup jh h.fine.toLex
      (h.fine.toEx.flatCut_full.congr (h.join_span hf hg d).symm).toLexCut).congr
        (h.join_inf hf hg d).symm
  · exact fun _ hm hg ht ih => flat_limit ih (fun {_} => h.join_lim hf hm hg ht)

/-- Integral formula, assuming it for masked subboxes of the same band. -/
lemma formula {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : (HMat ℕ → W.G.Cut) → E} (hq : QuotLaw F q)
    {r : ℝ} {φ : Z G × ℝ → E} (hi : IntegrableOn φ B.profile.hypo v.intensity.μ)
    (rect : ∀ {S : Box} {U}, S ≤ B → S.band = B.band → MeasurableSet U →
      q (K (S.profile.piece U)) =
        r • ∫ x in (S.profile.piece U).hypo, φ x ∂v.intensity.μ)
    (hf : f ≤ B.profile) :
    q (K f) = r • ∫ x in f.hypo, φ x ∂v.intensity.μ := by
  have int {g} (hg : g ≤ B.profile) := hi.mono_set (Profile.hypo_mono hg)
  refine PrefixInputs.by_rect (Q := fun f => q (K f) =
    r • ∫ x in f.hypo, φ x ∂v.intensity.μ) hf rect ?_ ?_
  · intro f g hf hg d ih jh
    rw [hq.add (h.flat hf) (h.flat hg) (h.join_span hf hg d) (h.join_inf hf hg d), ih, jh,
      Profile.setIntegral_hypo_sup d (int hf) (int hg), smul_add]
  · intro g hm hg ht ih
    exact tendsto_nhds_unique_of_eventuallyEq
      (hq.lim (h.flat hf) (fun n => h.flat ((hg n).trans hf))
        (fun n _ ha => sup_le_sup le_rfl (h.anti (hg n) hf (h.sub ha)))
        (fun _ => h.join_lim hf hm hg ht))
      ((Profile.tendsto_setIntegral_hypo hm hg ht (int hf)).const_smul _)
      (.of_forall ih)

lemma eventLaw (hf : f ≤ B.profile) :
    v.PrefixEventLaw v.y z c B w p e f where
  flat_sup := h.flat hf
  flat_inf := h.pec_event.flat.inf_of_sup ((h.law hf).flat.over (h.pec_event (w := w)).subset)
    h.fine.toLex (h.flat hf).toLexCut
  rank {A} ha hl := by
    have hm : A ∈ (F).dom := hl.mem_tail ha
    refine h.formula (quotLaw_rk hm)
      (integrable_frac _ h.valid (fun _ _ => by unfold cap harm; fun_prop)) ?_ hf
    intro S U hs _ hu
    rw [Pen.quot_obj, h.rect hs hu hm]
    have he := h.valid.inf (PrefixInputs.box_valid hs)
    exact ((h.mask.masked h.pairing h.signed he hu).rank ha w).trans
      (congrArg (_ * ·) (integrate_piece _ hs hu))

end JoinInputs

end OAI.NumberTheory.BSD.RADCOM.PhaseV
