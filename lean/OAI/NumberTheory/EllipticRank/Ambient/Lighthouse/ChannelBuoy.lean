module

public import OAI.NumberTheory.EllipticRank.Ambient.Radio.MarkerBuoy
public import OAI.NumberTheory.EllipticRank.Ambient.Lighthouse.Graves

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance
set_option synthInstance.maxSize 4096
set_option allowUnsafeReducibility true
attribute [local reducible] HX.Knobs.prod HX.Knobs.pi FQ.Input.pair FQ.Input.pairShape FQ.Input.reg
  FQ.Input.many Performance.padWire Performance.rawWire snapshot
  Program.script Scenery.theater

namespace Run
open Filter
variable [PrismAPI] (z : Run)

/-- Sonar avoiding dry flags. -/
def deep (p o) : Filter (z.Dot p o) where
  sets := {U | ∃ f, z.cfg.Dry f ∧ ∀ᶠ ω in z.sonar p o, ω.cell ∉ f → ω ∈ U}
  univ_sets := by obtain ⟨f,h⟩ := z.cfg.dry_empty (p := p); exact ⟨f,h,by simp⟩
  sets_of_superset := by
    rintro _ _ ⟨f,h,a⟩ l; exact ⟨f,h,a.mono (fun _ m k => l (m k))⟩
  inter_sets := by
    rintro _ _ ⟨f,h,a⟩ ⟨g,k,b⟩
    obtain ⟨u,d,e⟩ := h.union k
    refine ⟨u,d,?_⟩
    filter_upwards [a,b] with ω s t no
    rw [e,not_or] at no
    exact ⟨s no.1,t no.2⟩

lemma deep_sonar (p o) : z.deep p o ≤ z.sonar p o := by
  obtain ⟨f,h⟩ := z.cfg.dry_empty (p := p)
  exact fun _ m => ⟨f,h,Eventually.mono m (fun _ e _ => e)⟩

variable {p : HPrime}

@[internal] def Safe (s : Slot) (c : z.cfg.Cell p) :=
  ℙᵃ(P.Safe s c)

lemma deep_safe [z.toPlayhouse.OffBook] (p o) (s : Slot) :
    ∀ᶠ ω in z.deep p o, z.Safe s ω.cell := by
  let f : z.cfg.Flag p := ℙᵃ(fun c => ¬ P.Safe s c)
  have r (c : z.cfg.Cell p) : c ∉ f → z.Safe s c := by
    standardize; exact not_not.mp
  have l : heval (z.cfg.cloud p) (z.cfg.shade f) ≤
      2*z.trim + 3*z.cfg.dust p := by
    dstd
    push_cast
    refine le_trans (A.measure.mono_on ?_) (P.safe_charge A s)
    intro c _
    split_ifs <;> exact le_rfl
  refine ⟨f,?_,Eventually.of_forall fun ω => r ω.cell⟩
  unfold Params.Dry
  trop only [l,z.weather,z.v.range]

end Run

end OAI.NumberTheory.EllipticRank.Casting
