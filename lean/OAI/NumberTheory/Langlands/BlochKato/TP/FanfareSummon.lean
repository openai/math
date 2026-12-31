module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Fanfare.Realify
public import OAI.NumberTheory.Langlands.BlochKato.TP.Synthesis
import OAI.NumberTheory.Langlands.BlochKato.TP.PackedSynthesis

/-!
# Summon

Build **one** marker list meeting all the modes. It is useful to have a
normalized marker (even if all modes requested have multiplicity zero).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Matrix Module

variable {K d d' J : Type} [Group K] [Fintype J]

namespace Choir

def relabel (C : Choir K d J) (f : d → d') : Choir K d' J where
  __ := C
  mark b k i := f (C.mark b k i)

theorem Sound.relabel {χ : Chime K d} {χ' : Chime K d'}
    {C : Choir K d J} {A : K → Matrix J J ℝ} (h : C.Sound χ A)
    (f : d → d') (hg : ∀ g i j, χ'.gram g (f i) (f j) = χ.gram g i j) :
    (C.relabel f).Sound χ' A where
  ortho := h.ortho
  W_one := h.W_one
  intertwine := h.intertwine
  hit := h.hit
  miss := h.miss
  gram := by simpa [Choir.relabel, hg] using h.gram
  first_gram := by simpa [Choir.relabel, hg] using! h.first_gram

def empty : Choir K d J where
  B := Empty
  wide b := b.elim
  first b := b.elim
  copies b := b.elim
  W b := b.elim
  ins b := b.elim
  test b := b.elim
  mark b := b.elim

theorem sound_empty (χ : Chime K d) (A : K → Matrix J J ℝ) : empty.Sound χ A := by
  constructor <;> first | rintro ⟨⟩ | rintro _ ⟨⟩

end Choir

namespace Fanfare

open scoped InnerProductSpace

variable [TopologicalSpace K] (p : ℕ) [Fact p.Prime]
  {D S : Type} [Fintype D] [DecidableEq D] [Fintype S]
  {H : HilbRep (TimeGroup K)} {m : S → ℕ}

theorem summon {U : S → K → Matrix D D ℂ}
    (hu : H.Unitary) (h : ∀ s, Bright H (U s) (m s))
    {q : LieQuotient K} (hl : ∀ s, (realify p (U s)).Lesser q)
    {w : H} (hn : ‖w‖ = 1) (hw : ∀ z : TimeGroup K, q.proj z.2 = 1 → H.ρ z w = w) :
    ∃ (d : Type) (_ : Fintype d) (χ : Chime K d) (C : S → Choir K d (D × Fin 2)),
      χ.Born H q.proj ∧ χ.Spare ∧
      (∀ s, (C s).Sound χ (realify p (U s)).U) ∧
      (∀ s, 4 * m s ≤ (C s).rank) := by
  classical
  choose d fd χ C hb _ hg hr using fun s => Pack.synthesis reIm hu (fun _ => h s)
  choose v hv hf using hb
  let e := Option (Σ s, d s)
  let f s (i : d s) : e := some ⟨s,i⟩
  let y : e → H
    | some ⟨s,i⟩ => v s (Pi.single i 1)
    | none => w
  refine ⟨e, inferInstance, .byVectors y, fun s => (C s).relabel (f s),
    Chime.born_byVectors _ hu _ ?_, ⟨none, ?_⟩, fun s => ?_, fun s => ?_⟩
  · rintro z hz (_|⟨s,i⟩)
    · exact hw z (hz.trans (map_one _))
    · have : (realify p (U s)).U z.2 = (realify p (U s)).U 1 := hl s _ _ hz
      rw [realify_U, realify_U] at this
      exact hf s z this _
  · change ⟪w,H.ρ 1 w⟫_ℂ = 1
    rw [map_one, one_apply_eq_self, inner_self_eq_norm_sq_to_K, hn]
    simp
  · rw [funext (realify_U _ _)]
    refine (hg s).relabel _ (fun g i j => ?_)
    simpa [Chime.cross, Pi.single_apply] using!
      (hv s).cross_v (Pi.single i 1) (Pi.single j 1) (1,g)
  · simpa using! hr s

end Fanfare
end OAI.NumberTheory.Langlands.BlochKato.TP
