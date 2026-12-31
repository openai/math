module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ReadRect
import OAI.NumberTheory.Langlands.RectReads
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree

/-!
# Degree integrates for finite-valued readings

Readings over clear grids of functions taking finitely many rational
values (up to null events) are rational cuts with the expected degree.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

open Filter MeasureTheory
open scoped Classical

variable {R : Arith} [R.Coherent] {X Y : R.Bundle}
    {Ω : Type} [Preorder Ω] [MeasurableSpace Ω] {G : Grid Ω Y.Cut}
    {f : Ω → X.Cut} {y : (X.tensor Y).Cut}

private lemma event_gt (hf : (X.reader Y G).Reads f y) (x : X.Cut) :
    ∃ t, UpperEvent t ∧ ∀ᵐ ω ∂G.law, ω ∈ t ↔ ¬ f ω ≤ x := by
  obtain ⟨a,e,he,h,-⟩ := hf
  refine ⟨⋃ i : {i // ¬ a i ≤ x}, e i,
    .iUnion fun i => he i, h.mono fun ω hω => ?_⟩
  simp [hω,iSup_le_iff,Subtype.exists,and_comm]

private lemma event_ge (hf : (X.reader Y G).Reads f y) (x : X.Cut)
    {S : Finset X.Cut} (h : ∀ᵐ ω ∂G.law, f ω ∈ S) :
    ∃ s, UpperEvent s ∧ ∀ᵐ ω ∂G.law, ω ∈ s ↔ x ≤ f ω := by
  choose t ht he using fun z : ↥S => event_gt hf z
  refine ⟨⋂ z : {z : ↥S // ¬ x ≤ z.val}, t z, .iInter fun z => ht z, ?_⟩
  filter_upwards [h,ae_all_iff.mpr he] with ω hω h'
  simp only [Set.mem_iInter,Subtype.forall,h']
  exact ⟨fun hg => by_contra fun hn => hg _ hω hn le_rfl,
    fun hx _ _ hn hle => hn (hx.trans hle)⟩

/-- A rational cut in the product with debit the mean of the debits. -/
structure ReadsBill (X Y : R.Bundle) (G : Grid Ω Y.Cut) (f : Ω → X.Cut) (y : (X.tensor Y).Cut)
    : Prop where
  integrable : Integrable (fun ω => X.debit (f ω)) G.law
  rational : (X.tensor Y).Rational y
  debit : (X.tensor Y).debit y = ∫ ω, X.debit (f ω) ∂G.law

private lemma pays_bot (hf : (X.reader Y G).Reads f y) (h : ∀ᵐ ω ∂G.law, f ω = ⊥) :
    X.ReadsBill Y G f y := by
  have hz : y = ⊥ := (hf.congr h).unique (X.reader Y G).reads_bot
  subst y
  have hz : (fun ω => X.debit (f ω)) =ᵐ[G.law] 0 :=
    h.mono fun _ he => by simp [he,debit_bot]
  exact ⟨(integrable_zero ..).congr hz.symm,(X.tensor Y).rational_bot, by
    rw [debit_bot,integral_congr_ae hz]; simp⟩

private lemma read_on (hf : (X.reader Y G).Reads f y) {t : Set Ω} (ht : UpperEvent t) :
    (X.reader Y G).Reads (fun ω => if ω ∈ t then f ω else ⊥)
      (y ⊓ (X.reader Y G).right t) := by
  rw [← RectReader.top_rect]
  exact (hf.inf ((X.reader Y G).reads_rect ⊤ ht)).congr (.of_forall fun ω => by
    by_cases hw : ω ∈ t <;> simp [hw])

private lemma peel (hc : Y.ClearGrid G) (hf : (X.reader Y G).Reads f y)
    {x : X.Cut} (hx : X.Rational x)
    {s t : Set Ω} (hs : UpperEvent s) (ht : UpperEvent t)
    (h : ∀ᵐ ω ∂G.law, (ω ∈ s → x ≤ f ω) ∧
      (ω ∉ t → f ω = if ω ∈ s then x else ⊥))
    (ih : X.ReadsBill Y G (fun ω => if ω ∈ t then f ω else ⊥)
      (y ⊓ (X.reader Y G).right t)) :
    X.ReadsBill Y G f y := by
  let r := X.reader Y G
  let y' := y ⊓ r.right t
  let g ω := if ω ∈ t then f ω else ⊥
  change X.ReadsBill Y G g y' at ih
  have hg : r.Reads g y' := read_on hf ht
  have he : r.rect x s ⊔ y' = y := by
    refine RectReader.Reads.unique (((r.reads_rect x hs).sup hg).congr ?_) hf
    filter_upwards [h] with ω hω
    dsimp only [g]
    split
    · exact sup_eq_right.mpr (iSup_le hω.1)
    · rename_i hn
      rw [hω.2 hn]
      by_cases hw : ω ∈ s <;> simp [hw]
  have hm : r.rect x (s ∩ t) ≤ y' := by
    apply ((r.reads_rect x (hs.inter ht)).le_iff hg).mpr
    filter_upwards [h] with ω hω
    exact iSup_le fun hw => by rw [show g ω = f ω from ite_eq_left hw.2]; exact hω.1 hw.1
  let p (u : Set Ω) := u.indicator (fun _ => X.debit x)
  have ip {u : Set Ω} (hu : UpperEvent u) : Integrable (p u) G.law :=
    (integrable_const _).indicator hu.meas
  have hd : (fun ω => X.debit (f ω)) =ᵐ[G.law]
      fun ω => X.debit (g ω) + (p s ω - p (s ∩ t) ω) := by
    filter_upwards [h] with ω hω
    dsimp only [g]
    split
    · rename_i hw
      simp [p,Set.indicator,hw]
    · rename_i hw
      rw [hω.2 hw]
      by_cases hws : ω ∈ s <;> simp [p,hw,hws,debit_bot]
  rw [← he]
  have hi : Integrable (fun ω => p s ω - p (s ∩ t) ω) G.law := (ip hs).sub (ip (hs.inter ht))
  refine ⟨(ih.integrable.add hi).congr hd.symm, (hc.rational_rect hx hs).sup ih.rational, ?_⟩
  rw [hc.debit_insert hx hs ht ih.rational inf_le_right hm, ih.debit, integral_congr_ae hd,
    integral_add ih.integrable hi, integral_sub (ip hs) (ip (hs.inter ht))]
  unfold p
  rw [integral_indicator_const _ hs.meas, integral_indicator_const _ (hs.inter ht).meas,
    smul_eq_mul, smul_eq_mul, ← sub_mul, mul_comm (X.debit x)]

private lemma induction_bill (hc : Y.ClearGrid G) (hf : (X.reader Y G).Reads f y)
    (S : Finset X.Cut) (hS : ∀ x ∈ S, X.Rational x)
    (h : ∀ᵐ ω ∂G.law, f ω = ⊥ ∨ f ω ∈ S) :
    X.ReadsBill Y G f y := by
  induction S using Finset.strongInductionOn generalizing f y with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hne
    · exact pays_bot hf (by simpa using h)
    obtain ⟨x,hx,hm⟩ := Finset.exists_minimal hne
    obtain ⟨t,ht,et⟩ := event_gt hf x
    obtain ⟨s,hs,es⟩ := event_ge hf x (S := insert ⊥ S) (by simpa using h)
    apply peel hc hf (hS x hx) hs ht
    · filter_upwards [es,et,h] with ω he he' hω
      refine ⟨he.mp, fun hn => ?_⟩
      have hle : f ω ≤ x := by_contra fun hle => hn (he'.mpr hle)
      split
      · exact le_antisymm hle (he.mp ‹_›)
      · exact hω.resolve_right fun hw => ‹ω ∉ s› (he.mpr (hm hw hle))
    apply ih (S.erase x) (Finset.erase_ssubset hx) (read_on hf ht)
      (fun z hz => hS z (Finset.mem_of_mem_erase hz))
    filter_upwards [et,h] with ω he hω
    split
    · exact hω.imp_right fun hw => Finset.mem_erase.mpr ⟨fun h => he.mp ‹_› h.le,hw⟩
    · exact .inl rfl

lemma ClearGrid.readsBill_ae (hc : Y.ClearGrid G) (hf : (X.reader Y G).Reads f y)
    {S : Set X.Cut} (hS : S.Finite)
    (h : ∀ᵐ ω ∂G.law, f ω ∈ S ∧ X.Rational (f ω)) :
    X.ReadsBill Y G f y :=
  induction_bill hc hf (hS.toFinset.filter X.Rational)
    (fun _ hx => (Finset.mem_filter.mp hx).2)
    (h.mono fun _ hx => .inr (Finset.mem_filter.mpr ⟨hS.mem_toFinset.mpr hx.1,hx.2⟩))

lemma ClearGrid.readsBill (hc : Y.ClearGrid G) (hf : (X.reader Y G).Reads f y)
    (hs : (Set.range f).Finite) (h : ∀ᵐ ω ∂G.law, X.Rational (f ω)) :
    X.ReadsBill Y G f y :=
  hc.readsBill_ae hf hs (h.mono fun ω hx => ⟨⟨ω,rfl⟩,hx⟩)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
