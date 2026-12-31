module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RawPortal
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Approx
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Kill
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Calm
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Pad
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bar.Still
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.HyperTransfer

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter Scale

open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {E : ℕ → Point} {s : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
variable {P : Packets K} {b : ℕ → ℝ} {T : Point.Transfer E uf.ultra s κ}

open scoped Slices
variable {I : ℕ → Type}

local notation "t" => P.hbar I b
local notation "t'" => P.bar b


namespace Bar

variable {R M : Type} [Ring R] [AddCommGroup M] [Module R M] {X : HD I K → Submodule R M}

lemma Calm.sandwich (c : (t).Calm X) (h : (t).Seed X) :
    (t).Sandwich ((t).sat X) := by
  intro d s
  have z : ∀ e, ∀ᶠ ε in HB.tiny I, ∀ v, (t).SmallPad d.axes ε v →
      (t).sat X (e+v) = (t).sat X e ∧ (t).sat X (e-v) = (t).sat X e := by
    refine h.still _ _ d.axes 1 ?_
    intro e he hw
    filter_upwards [c e he d.axes,HB.eventually_small (0 : HB I)] with ε k l v hv
    have lo := (hv.up (l.2.trans (HB.recip_le _))).down he hw
    rw [h.sat_eq he,h.sat_eq (he.add h.ok hv.nonneg hv.null),h.sat_eq lo]
    exact ⟨(k v hv).1,(k v hv).2 lo⟩
  obtain ⟨x,k⟩ := HB.eventually_tiny.mp ((eventually_all_finset s).mpr (fun e _ => z e))
  obtain ⟨v,u,hv,hu,l,r⟩ := P.approx_twist b d x
  exact ⟨v,u,hv.up x.recip_le,hu,l,r,fun e he => (k _ le_rfl e he _ hv).symm⟩

end Bar

namespace Raw

lemma OK.fuel {U : Raw P b T} (h : U.OK) (hI : QBatch I) (a : U.Air I) :
    (t).Fueled U.w (P.wind I b) where
  toSource := h.w_source
  kill := h.kill a (h.still hI)
  pad r {_} hp d _ := h.pad hI r ((P.wind I b).positive hp) d
  steady i d hd := (h.still hI d hd {i}).mono
    (fun _ k _ hx l => k _ (Bar.smallPad_mark i hx l))

end Raw

/-- The raw portal theorem. -/
theorem rawPortal : RawPortal where
  law h hI := ⟨h.still hI,h.fuel hI⟩
  stasis s c := c.sandwich s

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
