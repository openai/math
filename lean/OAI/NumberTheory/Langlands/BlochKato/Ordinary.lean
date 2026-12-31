module

public import OAI.NumberTheory.Langlands.BlochKato.HSSlate
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Affine

/-!
# Ordinary spectral probe

This file records the *ordinary* probe on degree-finite flags.
Slate-level reserves, checked on chains using the spectral
interval reserve, then give both HS trace and guard by Slate pullback.
P9 sw:X7, sr:19, sr:41.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato
open Filter Section
open scoped RealInnerProductSpace

namespace Section.Fam

variable {D : DivSys} {F : Fam D}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {d d' : F.Generic → H} {w w' : Score2 F.Generic → H}

theorem Response.inner_const (h : F.Response d w) (z : H) :
    F.Response (fun x => ⟪d x,z⟫) (fun X => ⟪w X,z⟫) where
  point C hc _ hs := by
    rw [h.point C hc hs]
    simp only [sum_inner, real_inner_smul_left, inner_sub_left, smul_eq_mul]
  tendsto hu := (h.tendsto hu).inner tendsto_const_nhds

theorem Response.sub (h : F.Response d w) (h' : F.Response d' w') :
    F.Response (d - d') (w - w') where
  point C hc _ hs := by
    simp only [Pi.sub_apply, h.point C hc hs, h'.point C hc hs, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [← smul_sub, sub_sub_sub_comm]
  tendsto hu := (h.tendsto hu).sub (h'.tendsto hu)

theorem Response.congr (h : F.Response d w) (e : ∀ {x}, F.Regular x → d x = d' x) :
    F.Response d' w where
  point C hc _ hs := by
    rw [h.point C hc hs]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [e (show F.Regular (C.hi i) from hc _), e (show F.Regular (C.lo i) from hc _)]
  tendsto := h.tendsto

variable [F.Sound] [RRAPI] {M : F.Model}

theorem Model.FiniteChi.le_chain (hm : M.FiniteChi) {n} (C : FlagChain F.Generic n)
    (hc : ∀ i, F.Regular (C.cut i)) :
    M.chi.toReal ≤ ∑ i, (M.chiOn (C.lo i) (C.hi i)).toReal := by
  have z : M.chiOn ⊥ ⊥ = 0 := by
    simp [chiOn, resid, hilb, poly, polar, chargesOn]
  have t := C.sum_sub (fun x => (M.chiOn ⊥ x).toReal)
  rw [z, EReal.toReal_zero, sub_zero] at t
  rw [chi, ← t]
  refine Finset.sum_le_sum fun i _ => ?_
  have u : F.Cell ⊥ (C.lo i) := ⟨bot_le, F.rr.regular_bot, hc _⟩
  have v : F.Cell (C.lo i) (C.hi i) := ⟨C.le i, hc _, hc _⟩
  exact sub_le_iff_le_add'.mpr ((Model.reserve_chi hm).split u v)

end Section.Fam

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} {L : Bool → Lottery}

/-- Ordinary (non-exceptional) spectral probe, used on joint domain. -/
abbrev Section.Fam.Model.field (M : F.Model) := F.lift M.spectral

variable [F.Sound] [Fam.RRAPI]

namespace Slate

theorem records_spectral_of_reserve (S : Slate F L) (hs : ∀ k, (S.model k).Admissible)
    (hr : ∀ k, (S.model k).Reserve (S.model k).fund)
    {d} (he : ∀ k {x}, F.Regular x → (S.model k).spectral x = d x) :
    S.Records d S.chi := by
  refine ⟨_, hr, fun n C hc => ?_⟩
  let E := (∑ i, ‖d (C.hi i) - d (C.lo i)‖ ^ 2 / C.mass i) / 2
  change _ + E ≤ _
  rw [chi, ← (keys L).avg_const E, ← Lottery.avg_add]
  apply Lottery.avg_le
  intro k
  refine (add_le_add_left ((hs k).finite.le_chain C hc) E).trans ?_
  apply le_of_eq
  rw [show E = _ from Finset.sum_div .., ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← he k (show F.Regular (C.hi i) from hc _), ← he k (show F.Regular (C.lo i) from hc _)]
  rfl

end Slate

end OAI.NumberTheory.Langlands.BlochKato
