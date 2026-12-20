module
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Paired
public import OAI.NumberTheory.BSD.RADCOM.C07.A.NetBasic
public import OAI.NumberTheory.BSD.RADCOM.C07.A.FracBasic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Consequences of the paired cut theorem

Generator criterion, Boolean implication, and restriction to a subbox
inside the same root lattice.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Cones.Net.Law
open Set MeasureTheory

universe u v
variable {Λ : Type u} {L : Type v} [Infinite Λ] [Lattice L]
  [IsModularLattice L] [InfSet L] [SupSet L]
  [PairedThm.{u,v}]
  {n : Net Λ L} {B A : Box} {sh : Shape}
  {rank : L → ℝ} {m : ℝ} {p : Pairing Λ}
  (h : n.Law B sh rank m p)
  {s : Finset ℕ} {e f : Event} {t : Test} {w : L}

include h

theorem event_eq_span (hs : s ⊆ p.s) (he : e.Valid B s) :
    n.event B p e = n.span p s (e.Generator B s) := by
  rw [h.paired.generation hs he (U := fun _ => univ) (fun _ _ => infinite_univ)]
  simp

/-- Generator criterion, with pair set as small as the event needs. -/
theorem le_event (hs : s ⊆ p.s) (he : e.Valid B s) (hw : w ≤ n.hi)
    (hg : ∀ r : Grant Λ, e.Generator B s r → w ≤ n.rect p s r) :
    w ≤ n.event B p e := by
  rw [h.event_eq_span hs he]
  exact h.le_span hs (fun _ hr => hr.1) hw hg

theorem le_event_of_sites (hs : s ⊆ p.s) (he : e.Valid B s)
    {U : ℕ → Set Λ} (hU : ∀ i ∈ s, (U i).Infinite) (hw : w ≤ n.hi)
    (hg : ∀ r : Grant Λ, e.Generator B s r →
      (∀ i ∈ s, r.g i ∈ U i) → w ≤ n.rect p s r) :
    w ≤ n.event B p e := by
  rw [h.paired.generation hs he hU]
  exact h.le_span hs (fun _ hr => hr.1.1) hw (fun r hr => hg r hr.1 hr.2)

theorem event_le_of_implies (he : e.Valid B p.s) (hf : f.Valid B p.s)
    (himp : f.Implies e) :
    n.event B p e ≤ n.event B p f :=
  h.le_event (Finset.Subset.refl _) hf (h.event_mem he).2 fun _ hr =>
    h.event_le_rect (Finset.Subset.refl _) he ⟨hr.1, himp _ hr.2⟩

theorem event_le_of_frac (he : e.Valid B p.s) (hf : f.Valid B p.s)
    (himp : ∀ᵐ x ∂(volume.restrict B.cell.half),
      Event.frac (.inf e f) (sh.cap p) x = f.frac (sh.cap p) x) :
    n.event B p e ≤ n.event B p f := by
  have hg := he.inf hf
  have eq : n.event B p f = n.event B p (.inf e f) := by
    refine h.isRank.eq_of_le (h.event_mem hf) (h.event_mem hg) le_sup_right ?_
    apply le_of_eq
    suffices rank n.hi - rank (n.event B p (.inf e f)) = rank n.hi - rank (n.event B p f) from
      sub_right_injective this
    rw [h.paired.event_rank hf, h.paired.event_rank hg]
    congr 1
    exact integral_congr_ae himp
  exact le_sup_left.trans eq.ge

theorem event_le_of_holds (he : e.Valid B p.s) (hf : f.Valid B p.s)
    (himp : ∀ x ∈ B.cell.half, ∀ d : ℕ → ℝ,
      (∀ i ∈ p.s, d i ∈ Ioc 0 (sh.cap p i x.1)) →
      f.Holds x d → e.Holds x d) :
    n.event B p e ≤ n.event B p f := by
  refine h.event_le_of_frac he hf ?_
  filter_upwards [ae_restrict_mem Cell.measurableSet_half] with x hx
  apply Event.frac_eq
  intro u hu
  rw [Event.holds_inf, and_iff_right_iff_imp]
  apply himp x hx
  intro i hi
  have hp := h.cap_pos hi x.1
  exact ⟨mul_pos (hu i).1 hp, mul_le_of_le_one_left hp.le (hu i).2⟩

/-- Cone generated on a subbox is precisely the cone clipped by that box cut. -/
theorem cone_subbox (ht : t.Valid B p.s) (hA : A ≤ B) :
    n.cone A p t = n.cone B p t ⊔ n.box A := by
  apply le_antisymm _ (sup_le (h.cone_anti_box le_rfl ht.sub hA) (h.box_le_cone hA ht.sub))
  refine h.le_event ht.sub ((Event.valid_cone.mpr ht.self).inf (Event.valid_box.mpr hA))
    (h.cone_mem hA ht.sub).2 ?_
  intro r hr
  have hb : r.b ≤ A := hr.2.2
  exact h.cone_le_rect hA ht.sub (hr.1.self.mono_box hb) hr.2.1

/-- Likewise for any event whose box atoms are inside the subbox. -/
theorem event_subbox (he : e.Valid B p.s) (hA : A ≤ B) (he' : e.Valid A p.s) :
    n.event A p e = n.event B p e ⊔ n.box A := by
  induction e with
  | var a =>
    cases a with
    | cone => exact h.cone_subbox (Event.valid_cone.mp he) hA
    | box => exact (sup_eq_left.mpr (h.grid.anti (Event.valid_box.mp he') hA)).symm
  | top => exact (sup_eq_right.mpr (h.grid.anti hA le_rfl)).symm
  | bot => exact (sup_eq_left.mpr (h.grid.bound hA).2).symm
  | sup e f ih jh =>
    obtain ⟨he,hf⟩ := Event.valid_sup.mp he
    obtain ⟨he',hf'⟩ := Event.valid_sup.mp he'
    rw [event_sup, ih he he', jh hf hf']
    have ha : (Event.box A).Valid B p.s := Event.valid_box.mpr hA
    have l := (he.inf ha).sup (hf.inf ha)
    have r := (he.sup hf).inf ha
    exact (h.event_le_of_implies l r (fun _ => or_and_right.mp)).antisymm
      (h.event_le_of_implies r l (fun _ => or_and_right.mpr))
  | inf _ _ ih jh =>
    obtain ⟨he,hf⟩ := Event.valid_inf.mp he
    obtain ⟨he',hf'⟩ := Event.valid_inf.mp he'
    rw [event_inf, event_inf, ih he he', jh hf hf', sup_sup_sup_comm, sup_idem]

theorem rank_event_sup_box (he : e.Valid B p.s) (hA : A ≤ B) :
    rank n.hi - rank (n.event B p e ⊔ n.box A) =
      m * A.cell.integral (e.frac (sh.cap p)) := by
  have := h.paired.event_rank (he.inf (Event.valid_box.mpr hA))
  rw [event_inf, event_box] at this
  rw [this]
  congr 1
  have hs : A.cell.half ⊆ B.cell.half := Cell.half_mono (Box.le_cell.mpr hA)
  simp_rw [Cell.integral, Event.frac_inf_box]
  rw [setIntegral_indicator Cell.measurableSet_half, inter_eq_self_of_subset_right hs]

theorem rank_cone (ht : t.Valid B p.s) (hA : A ≤ B) :
    rank n.hi - rank (n.cone A p t) =
      m * A.cell.integral ((Event.cone t).frac (sh.cap p)) := by
  rw [h.cone_subbox ht hA]
  exact h.rank_event_sup_box (Event.valid_cone.mpr ht) hA

end OAI.NumberTheory.BSD.RADCOM.Cones.Net.Law
