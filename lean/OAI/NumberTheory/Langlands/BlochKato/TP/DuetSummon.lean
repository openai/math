module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Fanfare.DuetAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.FanfareSummon
import OAI.NumberTheory.Langlands.BlochKato.TP.Duet.RealMode

/-! Enhanced Summon with pair markers. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Matrix Module

variable {K : Type} [Group K]

namespace Duet

variable {d d' J : Type} [Fintype J]

private def rename (f : d → d') (b : Bard K d J) : Bard K d' J where
  __ := b
  mark := f ∘ b.mark

theorem relabel {M : Matrix J J ℝ} {U : K → Matrix J J ℝ}
    {χ : Chime K d} {χ' : Chime K d'} {n : ℕ}
    (h : Duet M χ U n) (f : d → d')
    (hg : ∀ g i j, χ'.gram g (f i) (f j) = χ.gram g i j) : Duet M χ' U n := by
  obtain ⟨y,hy,hm⟩ := h
  refine ⟨fun i => rename f (y i), ⟨fun i => ?_, fun i => ?_⟩, fun i => ?_⟩
  · have s := hy.sound i
    exact ⟨s.ortho, s.W_one, s.intertwine, s.hit,
      by simpa [rename,hg] using s.gram⟩
  · obtain ⟨T,r,hi,s⟩ := hy.inspect i
    exact ⟨T,r,hi,s.hit,s.miss,
      by simpa [Bard.spot,rename,hg] using s.one,
      by simpa [Bard.spot,rename,hg] using s.zero⟩
  · obtain ⟨j,t,e⟩ := hm i
    dsimp only
    rw [e]
    exact ⟨j,t,rfl⟩

end Duet

namespace Fanfare

open scoped InnerProductSpace

variable [TopologicalSpace K] (p : ℕ) [Fact p.Prime]
  {D S : Type} [Fintype D] [DecidableEq D] [Fintype S]
  {H : HilbRep (TimeGroup K)} {m : S → ℕ}

theorem summonMore {U : S → K → Matrix D D ℂ}
    (hu : H.Unitary) (h : ∀ s, Bright H (U s) (m s))
    {q : LieQuotient K} (hl : ∀ s, (realify p (U s)).Lesser q)
    {w : H} (hn : ‖w‖ = 1) (hw : ∀ z : TimeGroup K, q.proj z.2 = 1 → H.ρ z w = w) :
    ∃ (d : Type) (_ : Fintype d) (χ : Chime K d) (C : S → Choir K d (D × Fin 2)),
      χ.Born H q.proj ∧ χ.Spare ∧
      (∀ s, (C s).Sound χ (realify p (U s)).U) ∧
      (∀ s, 4 * m s ≤ (C s).rank) ∧
      (∀ s, Duet (modeI D) χ (realify p (U s)).U (2 * m s)) := by
  classical
  obtain ⟨d,fd,χ,C,⟨v,hv,hf⟩,⟨j,hj⟩,hc,hr⟩ := summon p hu h hl hn hw
  choose e fe x hx hd using fun s => Duet.mode p hu (h s)
  let y : d ⊕ (Σ s, e s) → H
    | .inl i => v (Pi.single i 1)
    | .inr ⟨s,i⟩ => x s i
  let χ' := Chime.byVectors y
  have hg g i j : χ'.gram g (.inl i) (.inl j) = χ.gram g i j := by
    simpa [Chime.cross, Pi.single_apply] using!
      hv.cross_v (Pi.single i 1) (Pi.single j 1) (1,g)
  refine ⟨_, inferInstance, χ', fun s => (C s).relabel Sum.inl,
    Chime.born_byVectors _ hu _ ?_, ⟨.inl j, (hg ..).trans hj⟩,
    fun s => (hc s).relabel _ hg, hr,
    fun s => (hd s).relabel (fun i => .inr ⟨s,i⟩) (fun _ _ _ => rfl)⟩
  rintro z hz (i|⟨s,i⟩)
  · exact hf z hz _
  · exact hx s z (hl s _ _ hz) i

end Fanfare

end OAI.NumberTheory.Langlands.BlochKato.TP
