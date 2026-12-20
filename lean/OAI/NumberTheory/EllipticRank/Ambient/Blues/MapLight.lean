module
public import OAI.NumberTheory.EllipticRank.Ambient.Gallery.Reel

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square Gate Gems FQ
set_option synthInstance.maxSize 4096

open NSA HX Growth ScaleSeq
open scoped Performance
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi
namespace Run
variable (z : Run)

/-- Internal slot permission: covers both `Live` and `Extra`, so sufficient
 when gating construction of morphisms (see `Intermission`). -/
@[internal] def Lamp (s : Slot) :=
  z.Spot s ∧ s.t ≤ z.bar

variable {s t : Slot}

lemma lamp_live (h : z.cfg.Live s) : z.Lamp s :=
  ⟨z.live_spot z.v h, by trop only [h,z.cfg.gaps_d]⟩

lemma lamp_extra (h : z.cfg.Extra s) : z.Lamp s :=
  ⟨z.extra_spot z.v h, by unfold Params.Extra at h; trop only [h,z.cfg.gaps_bigger]⟩

lemma lamp (h : z.cfg.Live s ∨ z.cfg.Extra s) : z.Lamp s :=
  h.elim (z.lamp_live ·) (z.lamp_extra ·)

variable {z}

lemma Lamp.mono (h : z.Lamp s) (e : t ≤ s) : z.Lamp t := by
  obtain ⟨u,v⟩ := (Slot.le_def ..).mp e
  obtain ⟨a,b⟩ := HB.subset.mp u
  exact ⟨⟨v.trans h.1.1, b.trans h.1.2.1,(inv_anti₀ s.a_pos a).trans h.1.2.2⟩, v.trans h.2⟩

lemma Lamp.mu (h : z.Lamp s) : z.cfg.Strip s.mu :=
  ⟨s.mu_pos.le,(mul_le_of_le_one_right s.t_pos.le s.ell_lt.le).trans h.2⟩
