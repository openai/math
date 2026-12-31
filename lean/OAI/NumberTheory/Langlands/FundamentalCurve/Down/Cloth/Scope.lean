module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Slice
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Rated
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Atelier.Accounting
public import OAI.NumberTheory.Langlands.FundamentalCurve.Vistas.Corner
public import OAI.NumberTheory.Langlands.Meter.Proj
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Bank
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Atelier.Polish

/-! Scope the Pool meter: slicing and sound projectors. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open ED Vistas
open scoped Ac
set_option autoImplicit false

namespace Cloth

variable [Division] {d : Type} [Fintype d] {G : Ac.{0}} [Abel G] [Measured G]
    {J : Type} {S : Atelier G J} {A : Diagram d G}
    {F : Cloth S A} [F.Still]
    {Ω : Type} [MeasurableSpace Ω] (m : Meter F.Pool Ω) {e : Set Ω}

def Pool.scan (F : Cloth S A) [F.Still] (W) : RankHom F.Pool (Sb (A W)) where
  toFun K := K W
  map_top' := rfl
  map_bot' := rfl
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  scale := 1
  scale_nonneg := zero_le_one
  rk_apply' K := (K.rk_at W).trans (one_mul _).symm

def pane (W) := m.push (Pool.scan F W)

theorem pane_cell (W E) : (pane m W).cell E = m.cell E W := Meter.cell_push ..

abbrev iv (e) : Invariant A (m.cell e).view := (m.cell e).flat.1

theorem panel (he : MeasurableSet e) (W) :
    On ((iv m e).inc W) (pane m W) e :=
  ⟨(iv m e).inc_monic W,he,by rw [Invariant.inc_range,pane_cell]⟩

def scope (he : MeasurableSet e) (W) := (panel m he W).sub

theorem scope_cell (he : MeasurableSet e) (W E) :
    (scope m he W).cell E = ((iv m e).inc W).pull (m.cell E W) := by
  rw [← pane_cell]
  rfl

theorem scope_push (he : MeasurableSet e) (W) {E} (hE : MeasurableSet E) :
    ((iv m e).inc W).push ((scope m he W).cell E) = m.cell (E ∩ e) W := by
  rw [scope_cell,Mor.push_pull,Invariant.inc_range,m.cell_inter hE he]
  rfl

private theorem pane_nat (E) {W V} (f : Division.Arrow W V) :
    (pane m W).proj E ≫ₐ A.map f = A.map f ≫ₐ (pane m V).proj E := by
  by_cases hE : MeasurableSet E
  · apply Meter.proj_natural _ _ hE <;>
      (rw [pane_cell,pane_cell]; exact (iv m _).sec f)
  rw [Meter.proj_not_meas _ hE,Meter.proj_not_meas _ hE]
  simp

private theorem proj_inc (he : MeasurableSet e) (W E) :
    (scope m he W).proj E ≫ₐ (iv m e).inc W =
    (iv m e).inc W ≫ₐ (pane m W).proj E := by
  by_cases hE : MeasurableSet E
  · apply Meter.proj_natural _ _ hE <;>
      (intro x hx; exact hx)
  rw [Meter.proj_not_meas _ hE,Meter.proj_not_meas _ hE]
  simp

theorem scope_nat (he : MeasurableSet e) (E) {W V} (f : Division.Arrow W V) :
    (iv m e).slice.map f ≫ₐ (scope m he V).proj E =
      (scope m he W).proj E ≫ₐ (iv m e).slice.map f := by
  apply ((iv m e).inc_monic V).cancel.mp
  rw [Mor.seq_assoc,Mor.seq_assoc,proj_inc,Invariant.map_inc,
    ← Mor.seq_assoc,Invariant.map_inc,Mor.seq_assoc,← pane_nat]
  rw [← Mor.seq_assoc ((scope m he W).proj E),proj_inc,Mor.seq_assoc]

private theorem splitIso (he : MeasurableSet e) (W) :
    (bip.desc ((iv m e).inc W) ((iv m eᶜ).inc W)).IsIso := by
  have comp := m.cell_isCompl he
  have epi : (bip.desc ((iv m e).inc W) ((iv m eᶜ).inc W)).Epic := by
    rw [Mor.epic_iff_range,bip.range_desc,Invariant.inc_range,Invariant.inc_range,
      ← Pool.sup_apply, comp.sup_eq_top]
    rfl
  refine Mor.Monic.isIso ?_ epi
  apply (len_faithful G).monic_of_rk
  rw [Length.rk_epic _ epi, Length.bip]
  change len _ _ = rk (m.cell e W) + rk (m.cell eᶜ W)
  rw [← rk_sup_add_rk_inf,← Pool.sup_apply,← Pool.inf_apply,comp.sup_eq_top,
    comp.inf_eq_bot,Pool.top_apply,Pool.bot_apply,Sb.rk_top,Sb.rk_bot,add_zero]

section
variable [S.Tame]

private theorem inv_sound (he : MeasurableSet e) (W) :
    S.Sound (F.m W) (S.plus (F.sliceM (iv m e) W) (F.sliceM (iv m eᶜ) W))
      (splitIso m he W).iso.inv := by
  have ll := (F.slice_sub (iv m e) W).good
  have rr := (F.slice_sub (iv m eᶜ) W).good
  exact (Atelier.Good.iso (e := (splitIso m he W).iso) (ll.desc rr) (by
    rw [S.plus_top,slice_total,slice_total]
    change _ ≤ F.bank S.tr W (m.cell e) + F.bank S.tr W (m.cell eᶜ)
    have comp := m.cell_isCompl he
    rw [← bank_modular,comp.sup_eq_top,comp.inf_eq_bot,bank_bot,add_zero]
    exact le_rfl)).2

theorem gainer (he : MeasurableSet e) (W) :
    ∃ r, (iv m e).inc W ≫ₐ r = aid _ ∧
      S.Sound (F.m W) (F.sliceM (iv m e) W) r := by
  refine ⟨_,?_,(inv_sound m he W).seq (S.good_fst ..)⟩
  let i := (splitIso m he W).iso
  have eq : bip.inl ≫ₐ i.hom = (iv m e).inc W := bip.inl_desc ..
  change _ ≫ₐ i.inv ≫ₐ bip.fst = _
  rw [← eq,Mor.seq_assoc,← Mor.seq_assoc i.hom,i.hom_inv,Mor.aid_seq,bip.inl_fst]

private theorem pane_sound (W E) :
    S.Sound (F.m W) (F.m W) ((pane m W).proj E) := by
  by_cases hE : MeasurableSet E
  · let i := (splitIso m hE W).iso
    have eq : i.hom ≫ₐ (pane m W).proj E =
        bip.desc ((iv m E).inc W) 0 := by
      change bip.desc ((iv m E).inc W) ((iv m Eᶜ).inc W) ≫ₐ _ = _
      apply bip.ext_out
      · rw [← Mor.seq_assoc,bip.inl_desc,bip.inl_desc]
        apply Mor.ext
        intro x
        rw [Mor.seq_apply]
        apply ((pane m W).proj_eq_self ..).mpr
        rw [pane_cell]
        exact Sb.incl_mem _ _
      · rw [← Mor.seq_assoc,bip.inr_desc,bip.inr_desc]
        apply Mor.ext
        intro x
        rw [Mor.seq_apply,Mor.zero_apply]
        apply ((pane m W).proj_eq_zero hE _).mpr
        rw [pane_cell]
        exact Sb.incl_mem _ _
    rw [← Mor.aid_seq ((pane m W).proj E),← i.inv_hom,Mor.seq_assoc,eq]
    exact (inv_sound m hE W).seq ((F.slice_sub ..).good.desc (S.good_zero ..))
  rw [Meter.proj_not_meas _ hE]
  exact S.good_zero ..

theorem scope_sound (he : MeasurableSet e) (W E) :
    S.Sound (F.sliceM (iv m e) W) (F.sliceM (iv m e) W) ((scope m he W).proj E) := by
  have sub := F.slice_sub (iv m e) W
  apply sub.lift
  rw [proj_inc]
  exact sub.good.seq (pane_sound m W E)

end

/-- Read score on a slice. -/
theorem receipt (he : MeasurableSet e) (W j) (s : Ω → ℝ)
    (h : Rated m.measure (fun E => m.cell E W) (F.val j W) s) :
    (∀ E, MeasurableSet E →
      S.d j (F.sliceM (iv m e) W) ((scope m he W).cell E) =
        ∫ a in E ∩ e, s a ∂m.measure) ∧
    (∀ t K, S.d j (F.sliceM (iv m e) W) K - t * rk K ≤
      ∫ a in e, max (s a - t) 0 ∂m.measure) := by
  have span {E : Set Ω} (hE : MeasurableSet E) : Span ∅ E := ⟨.empty,hE,Set.empty_subset _⟩
  have val_bot : F.val j W ⊥ = 0 := S.d_bot ..
  have sub := (F.slice_sub (iv m e) W).all j
  constructor
  · intro E hE
    have d := h.due (span (hE.inter he))
    rw [m.cell_empty,Pool.bot_apply,val_bot,sub_zero,Set.sdiff_empty] at d
    rw [← sub.push,scope_push m he _ hE]
    exact d
  · intro t K
    have d := h.dom (span he) t
    rw [m.cell_empty,Pool.bot_apply,Set.sdiff_empty] at d
    have le : ((iv m e).inc W).push K ≤ m.cell e W := by
      apply le_trans (Mor.push_mono _ le_top)
      rw [Mor.push_top,Invariant.inc_range]
    have bd := (h.le_win bot_le le t).trans d
    have rk_eq : rk (((iv m e).inc W).push K) = rk K :=
      Length.sb_push_monic _ sub.monic K
    rw [gain_eq,val_bot,Sb.rk_bot,rk_eq,sub_zero,sub_zero] at bd
    rw [← sub.push]
    exact bd

end Cloth
end OAI.NumberTheory.Langlands.FundamentalCurve.Down
