module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Fork.Drum
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SharpAPI
public import OAI.NumberTheory.Langlands.PNT.Primes
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Fork.Deepen
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.PortArrow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeTrivial

/-!
# The pulse separator and AJ laws
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Fork

open ArithmeticIntersections Arith TimeGroup Filter Topology
open scoped Ac

open FundamentalCurve.Jet
variable {B : Base} [Ambient B.R] {L : ℝ} {t : Tape B.P L} {l : t.Label Unit} {w : ℝ}

namespace Drum

variable (h : Drum l)
include h

variable {C : B.R.Bundle} {X Y Y' W : C.Cut}
local notation:max "J" => jet l (sm B) Port.tape
local notation:max "Γ" => KernelSource.sections (jetSource l) (sm B)

private theorem small (hy : (sm B).Core C Y) {δ : ℝ} (hd : 0 < δ) :
    ∃ U ∈ 𝓝 (1 : TimeGroup Unit), ∃ c : ℝ, 0 < c ∧
      ∀ (i : Box L) (v : ℝ), i.profile.Thin U c 1 → i.mass ≤ v →
        dist (J v i.profile C Y) (Y.boxPlus (K t v i)) ≤ i.mass * δ := by
  obtain ⟨U,hU,c,hc,e⟩ := h.jets.thin hy δ hd
  refine ⟨U,hU,c,hc,fun i v ht hi => ?_⟩
  have f := drum_fit hi
  have k := e (a := 0) (z := 1) bot_le f (by rwa [tsub_zero])
  rw [h.jets.toGenericLaws.layer_zero f.valid, grCut, h.jets.toGenericLaws.D_zero f.valid,
      inf_top_eq, tsub_zero, hy.act_one, h.mult, one_mul, Box.mass_profile] at k
  rw [h.as_F f.valid]
  exact k

private theorem snap {k} (hc : (sm B).Code C W) (hk : SlopeLower C W k)
    {i : Box L} (hi : i.mass ≤ w) (hki : i.mass ≤ w + k) :
    Clean (C := C.tensor (t.T w)) (Γ w C W) ((tLeft C.gen).sub (K t w i)) ∧
      Γ w C W ⊔ (tLeft C.gen).sub (K t w i) = J w i.profile C W := by
  have f := drum_fit hi
  rw [h.as_F f.valid]
  rw [← Box.mass_profile (G := Unit)] at hki
  let D := Port.tape.D l w i.profile C
  have e : Γ w C W ⊔ D = J w i.profile C W := by
    rw [← (h.jets.lift f).image_eq hc hk f.valid hki, baseImage, Port.evG_tape,
      tMap_aid, Mor.aid_push]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, e⟩
  · exact (h.opts.core_clear (hc.core.neutral.tensor (h.neutral f.valid))
      (h.sec.clear_sections f.valid hc.core)).visible
  · exact (h.opts.core_tLeft (h.sec.core_ker f.valid _) hc.core.neutral).visible
  · exact e.symm ▸ (h.jets.tape hc.core f).visible
  · intro p a b
    have := h.places.spec (Set.mem_univ p)
    have s := (h.jets.places f hc.core (B.P.spec p)).eval hc hk f.valid hki a b
    rw [show Port.tape.ev t w = aid (t.T w).obj from rfl,
      tMap_aid, AF.map_aid, Mor.aid_push, ← e] at s
    exact s.symm

variable [SharpAPI]

/-- Pulse separator: use sections of a slope-bounded subcode approximating the upper
target. On the fat packet, sharp inclusion gives the containment; on the thin packet,
adding the cylinder gives exactly the projected jet even after specialization, by
slope control and choosing broad enough width. The thin jet also controls distance. -/
theorem aj : AJ t where
  neutral := h.neutral
  rank := h.rank
  anti := h.anti
  move := h.move
  rat := h.rat
  cross := h.cross
  pulse {C X Y Y'} hx hy hy' {ε} he := by
    let δ := (ε - dist Y Y') / 2
    have hd : 0 < δ := half_pos (sub_pos.mpr he)
    obtain ⟨W,le,dw,hw⟩ := deepen h.opts hy' hd
    obtain ⟨k,hk⟩ := hw.2
    obtain ⟨U,hU,c,hc,f⟩ := h.small hy hd
    refine ⟨U,hU,c,hc,fun i j ht g => ?_⟩
    obtain ⟨v,hv⟩ := exists_gt (max i.mass (max j.mass (j.mass-k)))
    obtain ⟨hi,hj,hk'⟩ : i.mass < v ∧ j.mass < v ∧ j.mass < v + k := by
      simpa only [max_lt_iff, sub_lt_iff_lt_add] using hv
    have fj := drum_fit hj.le
    obtain ⟨clean,snap⟩ := h.snap hw.code hk hj.le hk'.le
    refine ⟨v,hi,hj,Γ v C W, h.sec.clear_sections fj.valid hw.1, ?_, clean, ?_⟩
    · rw [h.as_F fj.valid]
      refine (h.sec.sections_mono fj.valid hw.1 hy'.core le).trans ?_
      apply h.setup.good.sharp fj.valid hy'.core hx (f := i.profile)
      intro γ _ u b hb hbu
      rw [one_mul]
      exact g γ u hb hbu
    · rw [snap, h.rank hj.le]
      refine (dist_triangle _ (J v j.profile C Y) _).trans ?_
      erw [h.jets.toGenericLaws.dist_jet fj hw.1 hy, Box.mass_profile, h.mult, one_mul]
      refine (add_le_add le_rfl (f j v ht hj.le)).trans ?_
      rw [← mul_add, mul_comm ε, dist_comm W]
      exact mul_le_mul_of_nonneg_left
        (by dsimp [δ] at *; linarith only [dw, dist_triangle Y Y' W]) j.mass_pos.le

end Drum

theorem drum [PNT.PrimeTheorem] [KernelAPI] [OptimizationAPI] [SharpAPI]
    [SetupAPI] [SpecializationAPI] (ht : t.Valid) (hf : t.Full)
    (hu : t.uses = Set.univ) (hm : t.mult = 1) :
    AJ t := by
  have p := ht.trivial_phase Unit
  rw [hu] at p
  have s : Setup (t.trivialLabel Unit) (sm B) := p.jetSetup
  exact Drum.aj (l := t.trivialLabel Unit)
    ⟨s,s.specializationLaws hf,s.good.sectionLaws,s.good.optimizerLaws,hu,hm⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Fork
