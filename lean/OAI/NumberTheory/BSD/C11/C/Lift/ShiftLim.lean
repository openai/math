module

public import OAI.NumberTheory.BSD.C11.B.Limit
public import OAI.NumberTheory.BSD.C11.C.Lift.QShift
import OAI.NumberTheory.BSD.C09.Relax.Upper

/-!
# Uncentering and relaxation

Passage of splitting, centrality, and the central charge shift
formula to limits of quaternionic degrees.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD
open HeckeWeil.AR Filter Topology MeasureTheory

variable {ι : Type*} {U : Ultrafilter ι} {L : ι → Type*} {K : Type*}
  [∀ i, RankLat (L i)] [RankLat K] {s : ι → ℝ}
  {p : ∀ i, Cell (L i)} {q : Cell K}

namespace RLim.Relax

variable {R : RLim U s L K} {D : ∀ i, Degree (L i)} {E : Degree K}
variable (h : R.Relax D E)
include h

private lemma paysPair_split (hp : ∀ᶠ i in (U : Filter ι), (D i).Splits (p i)) :
    Degree.PaysPair U s D (fun i => (p i).yes) s D (fun i => (p i).no) (E.d ⊤) := by
  have htop := h.rec_top.pays
  rw [R.lim_top] at htop
  intro a ha
  filter_upwards [htop a ha, hp] with i hi hp
  exact ⟨hp.yes,hp.no, by rw [← mul_add,hp.d_add]; exact hi.2⟩

lemma lim_splits (hy : R.lim (fun i => (p i).yes) = q.yes)
    (hn : R.lim (fun i => (p i).no) = q.no)
    (hp : ∀ᶠ i in (U : Filter ι), (D i).Splits (p i)) : E.Splits q := by
  unfold Degree.Splits
  apply le_antisymm
  · simpa only [q.inf_eq_bot,q.sup_eq_top,E.extd_bot,zero_add] using E.supermod_extd q.yes q.no
  · rw [← hy,← hn,E.extd_top]
    exact h.upperLim.upper_pair h.upperLim (h.paysPair_split hp)

lemma rec_split (hy : R.lim (fun i => (p i).yes) = q.yes)
    (hn : R.lim (fun i => (p i).no) = q.no)
    (hp : ∀ᶠ i in (U : Filter ι), (D i).Splits (p i)) :
    R.Rec D E (fun i => (p i).yes) ∧ R.Rec D E (fun i => (p i).no) := by
  apply h.upperLim.split h.upperLim
  rw [hy, hn, (h.lim_splits hy hn hp).d_add]
  exact h.paysPair_split hp

lemma lim_central (hy : R.lim (fun i => (p i).yes) = q.yes)
    (hn : R.lim (fun i => (p i).no) = q.no)
    (hp : ∀ᶠ i in (U : Filter ι), (D i).Central (p i)) : E.Central q := by
  refine ⟨h.lim_splits hy hn (hp.mono fun _ hi => hi.splits), fun v hv => ?_⟩
  obtain ⟨a,rfl,ha⟩ := h.recover hv
  rw [Cell.Preserves, ← hy, ← hn, ← R.lim_inf, ← R.lim_inf, ← R.lim_sup]
  apply R.lim_congr
  filter_upwards [hp,ha.eventually_reg] with i hi hr using hi.preserves hr

end RLim.Relax

namespace QDegree

variable {κ : Type} [Fintype κ] {β : Set.Ioc (0:ℝ) 1}
    {R : RLim U 1 L K} {D : ∀ i, QDegree κ (L i)} {E : QDegree κ K}

namespace IsLimit

variable (h : IsLimit R D E β)
include h

lemma lim_splits (hy : R.lim (fun i => (p i).yes) = q.yes)
    (hn : R.lim (fun i => (p i).no) = q.no)
    (hp : ∀ᶠ i in (U : Filter ι), (D i).Splits (p i)) : E.Splits q := by
  classical
  have hA : (1 : QHerm κ).PD := QHerm.pd_one
  apply (splits_iff_scalar hA).mpr
  exact (h.scalar_relax hA).lim_splits hy hn (hp.mono fun _ hi => hi.scalar ..)

lemma rec_split (hy : R.lim (fun i => (p i).yes) = q.yes)
    (hn : R.lim (fun i => (p i).no) = q.no)
    (hp : ∀ᶠ i in (U : Filter ι), (D i).Splits (p i)) :
    Rec R D E (fun i => (p i).yes) q.yes ∧ Rec R D E (fun i => (p i).no) q.no := by
  classical
  have hA : (1 : QHerm κ).PD := QHerm.pd_one
  obtain ⟨py,pn⟩ := (h.scalar_relax hA).rec_split hy hn (hp.mono fun _ hi => hi.scalar ..)
  rw [← hy, ← hn]
  exact ⟨h.rec_of_scalar hA py, h.rec_of_scalar hA pn⟩

lemma lim_central (hy : R.lim (fun i => (p i).yes) = q.yes)
    (hn : R.lim (fun i => (p i).no) = q.no)
    (hp : ∀ᶠ i in (U : Filter ι), (D i).Central (p i)) : E.Central q := by
  classical
  have hA : (1 : QHerm κ).PD := QHerm.pd_one
  apply (central_iff_scalar hA).mpr
  exact (h.scalar_relax hA).lim_central hy hn (hp.mono fun _ hi => hi.scalar ..)

end IsLimit

variable {α : Type*} [MeasurableSpace α] {β' : Set.Ioc (0:ℝ) 1}
  {D' : ∀ i, QDegree κ (L i)} {E' : QDegree κ K}
  {x : ∀ i, Label (L i) α} {y : Label K α} {g : α → QHerm κ}

structure ShiftLim (R : RLim U 1 L K)
    (D D' : ∀ i, QDegree κ (L i)) (x : ∀ i, Label (L i) α) (y : Label K α)
    (g : α → QHerm κ) : Prop where
  shift : ∀ᶠ i in (U : Filter ι), (D i).Uncenters (D' i) (x i) g
  integral : ∀ a : ∀ i, L i, (∀ᶠ i in (U : Filter ι), (x i).Preserves (a i)) →
    Tendsto (fun i => ∫ t, g t ∂((x i).massOn (a i))) U
      (𝓝 (∫ t, g t ∂(y.massOn (R.lim a))))

namespace ShiftLim

variable (h : ShiftLim R D D' x y g)
include h

lemma symm : ShiftLim R D' D x y (fun t => -g t) where
  shift := h.shift.mono fun _ hi => hi.symm
  integral a ha := by
    simp only [integral_neg]
    exact (h.integral a ha).neg

lemma tendsto {a : ∀ i, L i} {v} (ha : Rec R D E a v) :
    (∀ᶠ i in (U : Filter ι), (D' i).reg (a i)) ∧
    Tendsto (fun i => (D' i).d (a i)) U (𝓝 (E.d v + ∫ t, g t ∂(y.massOn v))) := by
  have hh := h.shift.and ha.eventually_reg
  refine ⟨hh.mono fun i hi => (hi.1.reg_iff _).mpr hi.2, ?_⟩
  have hg := h.integral a (hh.mono fun _ hi => hi.1.preserves hi.2)
  rw [ha.lim] at hg
  exact (ha.d.add hg).congr' (hh.mono fun _ hi => (hi.1.d hi.2).symm)

variable (hE : IsLimit R D E β) (hE' : IsLimit R D' E' β')
include hE hE'

lemma le {v} (hv : E.reg v) :
    E'.reg v ∧ E.d v + (∫ t, g t ∂(y.massOn v)) ≤ E'.d v := by
  obtain ⟨a,ha⟩ := hE.recover hv
  simpa only [ha.lim] using hE'.limit (h.tendsto ha).1 (h.tendsto ha).2

lemma reg : E'.reg = E.reg :=
  funext fun _ => propext
    ⟨fun hv => (h.symm.le hE' hE hv).1, fun hv => (h.le hE hE' hv).1⟩

lemma d {v} (hv : E.reg v) :
    E'.d v = E.d v + ∫ t, g t ∂(y.massOn v) := by
  obtain ⟨hv',hle⟩ := h.le hE hE' hv
  refine le_antisymm ?_ hle
  rw [← sub_le_iff_le_add, sub_eq_add_neg, ← integral_neg]
  exact (h.symm.le hE' hE hv').2

lemma also_rec {a : ∀ i, L i} {v} (ha : Rec R D E a v) : Rec R D' E' a v :=
  ⟨ha.lim,(h.le hE hE' ha.reg).1,(h.tendsto ha).1,by rw [h.d hE hE' ha.reg]; exact (h.tendsto ha).2⟩

lemma uncenters (hc : y.All E.Central) (hi : Integrable g y.mass) :
    E.Uncenters E' y g :=
  ⟨hc,hi,h.reg hE hE',h.d hE hE'⟩

end ShiftLim
end QDegree
end OAI.NumberTheory.BSD
