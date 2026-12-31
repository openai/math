module
public import OAI.NumberTheory.Langlands.WindowLemmas
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.CoreBasic
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.LocalOp
import OAI.NumberTheory.Langlands.AbelOp
import OAI.NumberTheory.Langlands.Length.Integral

/-! # Comparison on a transition layer -/

public section
namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands

open scoped Ac
open Depths

variable {C : Ac} [Abel C] [TauDepth C]

/-- Exhibit `Z` as the t-transition image of `X`. -/
structure TransitionPair (t : ℝ) {X Z : C} (p : Mor X Z) (i : Mor Z X) : Prop where
  epic : p.Epic
  monic : i.Monic
  eq : p ≫ₐ i = tau t X

namespace TransitionPair

variable {d e t : ℝ} {X Y U V : C} {p : Mor X U} {i : Mor U X} {q : Mor Y V} {j : Mor V Y}


theorem exists_D (t : ℝ) (X : C) :
    ∃ p, TransitionPair t p (D t X).incl := by
  rw [← tau_range]
  exact ⟨_, (tau t X).factor_epic, Sb.incl_monic _, (tau t X).factor_incl⟩

theorem range (h : TransitionPair t p i) : i.range = D t X := by
  rw [← h.epic.range_seq i, h.eq, tau_range]

theorem killed (h : TransitionPair t p i) (ht : 0 ≤ t) (hd : 0 ≤ d)
    (hx : Killed (t+d) X) : Killed d U := by
  rw [killed_iff_tau, ← h.monic.cancel, ← h.epic.cancel, tau_nat,
    ← Mor.seq_assoc,h.eq, ← tau_add ht hd,killed_iff_tau.mp hx,Mor.zero_seq,Mor.seq_zero]

variable [Measured C] [LocalCore C]

theorem profile (h : TransitionPair t p i) (v : Eval C) (ht : 0 ≤ t) (hd : 0 ≤ d) :
    (evlen v).profile U d = (evlen v).profile X (t+d) := by
  rw [(evlen v).profile_iso
    (h.monic.iso (D t X).incl_monic (by rw [h.range,Sb.range_incl]))]
  exact (evlen v).profile_D X ht hd

theorem length_eq {X Y : C}
    (h : ∀ v : Eval C, ∀ d : ℝ, 0 ≤ d → (evlen v).profile X d = (evlen v).profile Y d) :
    len C X = len C Y := by
  rw [← integral_evlen, ← integral_evlen]
  congr 1
  funext v
  obtain ⟨a,ha⟩ := LocalCore.torsion X
  obtain ⟨b,hb⟩ := LocalCore.torsion Y
  rw [← (evlen v).integral_profile_total (killed_iff_tau.mpr ha),
    ← (evlen v).integral_profile_total (killed_iff_tau.mpr hb)]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun d hd =>
    h v d (le_of_lt hd)

variable [SemTensor C] [TailTensor C]

/-- D of a tail product is canonically the tail product of D's as a quotient. -/
theorem tensor (h : TransitionPair t p i) (k : TransitionPair t q j) (ht : 0 ≤ t) :
    ∃ a, TransitionPair t (p ⊗ₐ q) a := by
  have ep := h.epic.tensor k.epic
  suffices ∃ a, p ⊗ₐ q ≫ₐ a = tau t (X ⊗ₒ Y) by
    obtain ⟨a,ha⟩ := this
    refine ⟨a,ep,?_,ha⟩
    rw [(len_faithful C).monic_iff, Length.rk, ← ep.range_seq, ha, tau_range]
    exact length_eq fun v d hd => by
      rw [(evlen v).profile_D _ ht hd, profile_tensor, profile_tensor,
        h.profile _ ht hd, k.profile _ ht hd]
  have l := TensorRightExact.tLeft_rightExact U q.exact_ker k.epic
  have z : U ◁ₐ q.ker.incl ≫ₐ i ▷ₐ Y = 0 := by
    apply (h.epic.tensor ((IsoA.refl q.ker.obj).hom_epic)).cancel.mp
    change p ▷ₐ _ ≫ₐ _ = _
    rw [← Mor.seq_assoc, wr_seq_wl, ← wl_seq_wr, Mor.seq_assoc, ← wr_seq, h.eq,
      ← tau_tensor_right, tau_tensor, ← wl_seq, ← k.eq, ← Mor.seq_assoc,
      q.exact_ker.seq_eq_zero,Mor.zero_seq,Mor.seq_zero]
    exact (tLeft X).map_zero _ _
  have l' : ∃ a, U ◁ₐ q ≫ₐ a = i ▷ₐ Y := ⟨_,l.1.seq_desc l.2 _ z⟩
  obtain ⟨a,ha⟩ := l'
  exact ⟨a,by rw [← wr_seq_wl,Mor.seq_assoc,ha,← wr_seq,h.eq,tau_tensor_right]⟩

variable [StarTensor C] [WindowTensor C]

open scoped WindowOp in
/-- D of a prefix product is canonically the prefix product of D's as a subobject. -/
theorem star (h : TransitionPair t p i) (k : TransitionPair t q j) (ht : 0 ≤ t) :
    ∃ a, TransitionPair t a (i ⋆ₐ j) := by
  have l : TransitionPair t i.op p.op := ⟨(Mor.epic_op _).mpr h.monic,
    (Mor.monic_op _).mpr h.epic,congrArg Mor.op h.eq⟩
  have m : TransitionPair t j.op q.op := ⟨(Mor.epic_op _).mpr k.monic,
    (Mor.monic_op _).mpr k.epic,congrArg Mor.op k.eq⟩
  obtain ⟨a,r⟩ := l.tensor m ht
  exact ⟨a.unop,(Mor.epic_unop _).mpr r.monic,(Mor.monic_unop _).mpr r.epic,
    congrArg Mor.unop r.eq⟩

/-- Under these identifications, D of comparison is comparison. Indeed
the displayed composite through the two transition images (epi, shorter
comparison, mono) is exactly the longer comparison times the transition. -/
theorem subdivide (h : TransitionPair (e-d) p i) (k : TransitionPair (e-d) q j)
    (hd : 0 ≤ d) (hle : d ≤ e) (hx : Killed e X) (hy : Killed e Y) :
    p ⊗ₐ q ≫ₐ winComp d U V ≫ₐ i ⋆ₐ j =
      tau (e-d) _ ≫ₐ winComp e X Y := by
  have hu := h.killed (sub_nonneg.mpr hle) hd (by simpa)
  have hv := k.killed (sub_nonneg.mpr hle) hd (by simpa)
  rw [tau_tensor_right, ← h.eq,wr_seq,Mor.seq_assoc,
    ← winComp_nat (hu.mono hle) hy hx hy,
    ← winComp_subdivide hle hu hy hv k.epic k.monic k.eq,
    Mor.seq_assoc,Mor.seq_assoc,swl_seq_swr, ← wr_seq_wl, Mor.seq_assoc]

end TransitionPair

variable [Measured C] [LocalCore C] [SemTensor C] [TailTensor C] [StarTensor C] [WindowTensor C]

theorem winComp_long {d e : ℝ} {X Y : C} (hle : d ≤ e) (hx : Killed d X) (hy : Killed d Y) :
    winComp e X Y = tau (e-d) _ ≫ₐ winComp d X Y := by
  obtain ⟨p,h⟩ := TransitionPair.exists_D (e-d) Y
  rw [← winComp_subdivide hle hx (hy.mono hle) (hy.sub _) h.epic h.monic h.eq,
    winComp_nat hx (hy.sub _) hx hy, ← Mor.seq_assoc, ← wl_seq,h.eq,tau_tensor]

end OAI.CategoryTheory.Langlands
