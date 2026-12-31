module

public import OAI.NumberTheory.Langlands.GenericBasic

/-!
# Generic cuts and saturated subbundles

Reduction of a generic cut to each width is a saturated system; we show
this identifies the ordered sets.
-/

@[expose] public section

noncomputable section

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands

open scoped Ac

universe u

variable [GenericSeed.{u}] {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable {A B Z : FB C}

/-- A strict subbundle representing the generic cut. -/
structure CutLift (S : Sb (gen C B)) where
  obj : FB C
  incl : Mor obj B
  mono : incl.StrictMono
  range : ((gen C).map incl).range = S

instance (S : Sb (gen C B)) : Nonempty (CutLift S) := by
  obtain ⟨A, _, i, _, h, k⟩ := gen_lift_cut S
  exact ⟨A, i, h.mono, k⟩

/-- Reduction of generic cuts. -/
def genRed (d : ℝ) (S : Sb (gen C B)) : Sb (win d B) :=
  ((win d).map (Classical.ofNonempty : CutLift S).incl).range

theorem range_le_genRed_iff (S : Sb (gen C B)) (f : Mor A B) :
    (∀ d, ((win d).map f).range ≤ genRed d S) ↔ ((gen C).map f).range ≤ S := by
  let l : CutLift S := Classical.ofNonempty
  exact (l.mono.gen_range_iff f).symm.trans (by rw [l.range])

theorem genRed_le_iff (S T : Sb (gen C B)) :
    (∀ d, genRed d S ≤ genRed d T) ↔ S ≤ T := by
  let l : CutLift S := Classical.ofNonempty
  exact (range_le_genRed_iff T l.incl).trans (by rw [l.range])

theorem genRed_mono (d : ℝ) :
    Monotone (genRed d : Sb (gen C B) → Sb (win d B)) :=
  fun S T h => (genRed_le_iff S T).mpr h d

theorem genRed_range {i : Mor A B} (hi : i.StrictMono) (d : ℝ) :
    genRed d ((gen C).map i).range = ((win d).map i).range :=
  let l : CutLift ((gen C).map i).range := Classical.ofNonempty
  le_antisymm ((hi.gen_range_iff l.incl).mp l.range.le d)
    ((range_le_genRed_iff _ i).mpr le_rfl d)

theorem genRed_ker {p : Mor B Z} (hp : p.StrictEpi) (d : ℝ) :
    genRed d ((gen C).map p).ker = ((win d).map p).ker := by
  have w := hp.short
  rw [← w.gen.exact.range, genRed_range w.mono, (w d).exact.range]

theorem saturated_genRed (S : Sb (gen C B)) : Saturated (genRed · S) :=
  (Classical.ofNonempty : CutLift S).mono.saturated

theorem genRed_down (S : Sb (gen C B)) {d e : ℝ} (h : d ≤ e) :
    (down B h).push (genRed e S) = genRed d S :=
  (saturated_genRed S).push_down h

theorem genRed_up (S : Sb (gen C B)) {d e : ℝ} (h : d ≤ e) :
    (up B h).pull (genRed e S) = genRed d S :=
  (saturated_genRed S).pull_up h

/-- Generic cuts are precisely saturated systems, with pointwise order. -/
def genRedIso (B : FB C) :
    Sb (gen C B) ≃o {S : ∀ d, Sb (win d B) // Saturated S} :=
  OrderIso.ofSurjective
    (OrderEmbedding.ofMapLEIff (fun S => ⟨_, saturated_genRed S⟩)
      (fun S T => genRed_le_iff S T))
    fun ⟨S, h⟩ => by
      refine ⟨((gen C).map h.incl).range, Subtype.ext <| funext fun d => ?_⟩
      change genRed d _ = S d
      exact (genRed_range h.short.mono d).trans (S d).range_incl

@[simp] theorem genRedIso_apply (S : Sb (gen C B)) (d : ℝ) :
    (genRedIso B S).val d = genRed d S := rfl

@[simp] theorem genRed_top (d : ℝ) :
    genRed d (⊤ : Sb (gen C B)) = ⊤ := by
  simpa using genRed_range (Mor.IsIso.aid B).strictMono d

@[simp] theorem genRed_bot (d : ℝ) :
    genRed d (⊥ : Sb (gen C B)) = ⊥ := by
  simpa using genRed_ker (Mor.IsIso.aid B).strictEpi d

theorem gen_sends_iff (S : Sb (gen C A)) (T : Sb (gen C B)) (f : Mor A B) :
    ((gen C).map f).Sends S T ↔
      ∀ d, ((win d).map f).Sends (genRed d S) (genRed d T) := by
  obtain ⟨_, _, i, _, h, rfl⟩ := gen_lift_cut S
  simpa only [Mor.sends_iff_push, genRed_range h.mono, AF.map_seq, Mor.range_seq] using
    (range_le_genRed_iff T (i ≫ₐ f)).symm

theorem push_genRed_le (d : ℝ) (S : Sb (gen C A)) (f : Mor A B) :
    ((win d).map f).push (genRed d S) ≤ genRed d (((gen C).map f).push S) :=
  Mor.sends_iff_push.mp ((gen_sends_iff _ _ f).mp (Mor.sends_iff_push.mpr le_rfl) d)

theorem genRed_le_pull (d : ℝ) (T : Sb (gen C B)) (f : Mor A B) :
    genRed d (((gen C).map f).pull T) ≤ ((win d).map f).pull (genRed d T) :=
  Mor.sends_iff_pull.mp ((gen_sends_iff _ _ f).mp (Mor.sends_iff_pull.mpr le_rfl) d)

theorem genRed_push {i : Mor A B} (hi : i.StrictMono) (d : ℝ) (S : Sb (gen C A)) :
    genRed d (((gen C).map i).push S) = ((win d).map i).push (genRed d S) := by
  obtain ⟨_, _, f, _, h, rfl⟩ := gen_lift_cut S
  simpa only [AF.map_seq, Mor.range_seq, genRed_range h.mono] using genRed_range (h.mono.seq hi) d

theorem genRed_pull {p : Mor A B} (hp : p.StrictEpi) (d : ℝ) (T : Sb (gen C B)) :
    genRed d (((gen C).map p).pull T) = ((win d).map p).pull (genRed d T) := by
  obtain ⟨_, _, _, g, h, rfl⟩ := gen_lift_cut T
  rw [h.gen.exact.range]
  simpa only [AF.map_seq, Mor.ker_seq, genRed_ker h.epi] using genRed_ker (hp.seq h.epi) d

end OAI.CategoryTheory.Langlands
