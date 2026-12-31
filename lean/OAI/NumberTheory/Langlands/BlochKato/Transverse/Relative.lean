module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Budget
public import OAI.NumberTheory.Langlands.BlochKato.Incr
public import OAI.NumberTheory.Langlands.BlochKato.Cok
import OAI.NumberTheory.Langlands.BlochKato.Transverse.Product

/-!
# Relative projection: horizontal

First saturate the horizontal budget on a scalar step of short support.
Then localize arbitrary substeps, using rich approximation.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse

open Section Fam Model _root_.MeasureTheory _root_.Filter
open scoped ENNReal

local notation "e+" => ENNReal.ofReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}

open Gauge TimeGroup Surface

namespace Deck

open Analysis.Langlands

variable {p : Nat.Primes} {c : Corners F} {R : Radar F} {M N : F.Model}

local notation "ν" => legMeasure G p
local notation "μ" => phaseMeasure G p
local notation "κ" => kappa G
local notation "j" => R.j p

variable [F.Sound] [BasicAPI] [AxisAPI] [RRAPI] [SecondCountableTopology G]
variable (k : Deck c R) (hp : p ∈ B.good)

include k hp

variable {a : ℝ} {f : Age G}

/- Break slope: the scalar footprint reads f. -/
omit k hp [F.Sound] [BasicAPI] [AxisAPI] [RRAPI] [SecondCountableTopology G] in
lemma break_foot (hf : Short a f) (z : PhasePair G p) :
    B.foot z (Age.u (B.focal a z))⁻¹ (B.rel f) = f (B.focal a z) := by
  rw [B.foot_focal a _ _ (hf.window p),rayFactor,inv_mul_cancel₀ (Age.u_pos _).ne',
    min_self,one_mul]

private lemma sharp (hm : M.Tame) (hf : Short a f) :
    toll j false M (twist (B.rel f) M) =ᵐ[ν] (fun z => e+ (f (B.focal a z))) := by
  have g := Part.full hf.nn
  have hi := focal_mass B g.integrable g.nn (g.off hf (p := p))
  have h := Hop.scalar k.adm hf.cap hm
  symm
  refine ae_eq_of_ae_le_of_lintegral_le ?_ ((B.integrable_focal a f.integrable).lintegral_lt_top.ne)
    ((k.scan hp).toll_meas ..) ?_
  · filter_upwards [k.jet.below_scalar k.adm hm.adm hf.cap hp] with z hz
    have hs := inv_pos.mpr (Age.u_pos (B.focal a z))
    specialize hz hs
    rw [break_foot hf] at hz
    refine hz.compare hs fun t ht => ?_
    simpa [factor] using (k.scan hp).cok_toll (i := false) h.toStep (by simp) z hs ht
  · rw [hi]
    simpa [F.ax.charges_twist,moment_h,Age.H_def] using k.budget_all hp (i := false) h (by simp)

/-- Domination by scalar rate using a common endpoint. -/
private lemma h_le_age (h : Hop (B.rel f) M N) (hf : Short a f) :
    ∀ᵐ z ∂ν, toll j false M N z ≤ e+ (f (B.focal a z)) := by
  have g : (B.age (-(B.rel f))).Compact := by rw [map_neg]; exact h.compact.neg
  have s := k.sharp hp (h.right.twist k.adm g) hf
  rw [twist_neg'] at s
  filter_upwards [s] with z hz
  exact (rate_left _ _ _ (show (twist (-(B.rel f)) N).val ≤ M.val from
    le_twist_iff.mp h.bound)).trans_eq hz

variable [T2Space G]

lemma h_toll (h : Hop (B.rel f) M N) (hf : Short a f) :
    ∀ᵐ z ∂ν, toll j false M N z ≤ e+ (delta R.rel M N (B.focal a z)) := by
  have g := k.cal.part h.toStep
  refine localized (B.embedding_focal a) (B.preserving_focal a) ((k.scan hp).toll_meas ..)
    g.meas.restrict.ennreal_ofReal g.integrable.restrict.lintegral_lt_top ?_
  intro A hA ε hε
  have patch := (Part.full hf.nn).indicator hA
  obtain ⟨t,ht,err⟩ := k.rich.approx f hf.nn _ patch.integrable patch.bounds ε hε
  have hs := hf.of_le ht
  have hu := hf.of_le (g := f - t) ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  have pt : Part f t :=
    ⟨t.measurable.aemeasurable,.of_forall fun y => ⟨hs.val _,Age.le_iff.mp ht.2 y⟩⟩
  have pe := patch.dist pt
  obtain ⟨P,h₁,h₂⟩ := Hop.split k.adm (by simpa) (B := B) (M := M) (N := N)
    hs.cap hu.cap
  have g₁ := k.cal.part h₁.toStep
  refine ⟨(fun y => e+ |A.indicator f y - t y|),
    (fun y => e+ (delta R.rel M P y)), toll j false M P,
    pe.meas.restrict.ennreal_ofReal,?_,?_,?_,?_⟩
  · rw [pe.mass hf]
    exact ENNReal.ofReal_le_ofReal (pe.le_weight.trans err.le)
  · filter_upwards [k.h_le_age hp h₂ hu] with z hz hA
    rw [Set.indicator_of_mem hA]
    exact (rate_trans _ _ _ h₁.le h₂.le).trans (add_le_add le_rfl
      (hz.trans (ENNReal.ofReal_le_ofReal (le_abs_self _))))
  · apply ae_restrict_of_ae
    filter_upwards [g₁.bounds] with y hy
    by_cases e : y ∈ A
    · rw [Set.indicator_of_mem e]
      exact (ENNReal.ofReal_le_ofReal (sub_le_sub ((k.cal.relFit.reads y).mono h₂.le)
        le_rfl)).trans le_self_add
    rw [Set.indicator_of_notMem e,Set.indicator_of_notMem e,zero_add,zero_sub,abs_neg]
    exact ENNReal.ofReal_le_ofReal (hy.2.trans (le_abs_self _))
  · intro b hb
    rw [g₁.mass hs,k.cal.relFit.bill h₁.near]
    exact k.budget hp (i := false) h₁.toStep h₁.left.adm.finite h₁.right.adm.finite (by simp) hb

end Deck
end OAI.NumberTheory.Langlands.BlochKato.Transverse
