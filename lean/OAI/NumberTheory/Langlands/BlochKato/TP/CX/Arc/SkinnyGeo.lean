module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Ticket
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RudderAPI
import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Hearth
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.Gales

/-!
# Skinny probes at ticket stars

A chilly cut restriction is injective on first cohomology. This is the
‘skinny’ part of ticket detection; polynomially-late skinny seams suffice
to get a negative leaf credit while paying an infinitesimal at root.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc

open Filter Studio Scale
open scoped Classical Studio.Slices

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  [PaletteAPI K] {I : Batch}

/-- The spare-probe and finite-vertex widths. -/
structure Bay (p : Panel K) (S : Finset (Place ℚ)) (J : Finset ℕ) (z : ℕ) : Prop where
  wet : (S.erase archPin).Nonempty
  white x : x ∈ J → p.b x = 1
  spare : z ∉ J
  wide : p.b z = 1

open Fabric
open scoped Studio.RowGrowth

variable {R : Type} [Ring R] {F : Fabric R (HD I K)} {p : Panel K}
  {S : Finset (Place ℚ)} {J : Finset ℕ} {z x : ℕ}
  {k : Set (HD I K)} {E : HS I K}

omit [PaletteAPI K] [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
private lemma leaf_credit (hy : p.b z = 1) :
    icicle (p.bed I) z = -1 := by
  simp [icicle, headroom, polarity, Bed.w, Panel.bed, hy]

omit [PaletteAPI K] [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
private lemma bid (hy : p.b z = 1) (h : Slim p.P E 1) :
    Bid (p.bed I) false Set.univ x z (-E) 1 (icicle (p.bed I) z) := by
  have h0 : 0 ≤ E.mass := by simpa using HS.mass_mono h.nonneg
  obtain ⟨u,hs,hu,hb,-⟩ := h
  obtain ⟨a,b,al,ha,bb⟩ := hs.rebate_right
  refine ⟨a,b,al.nonneg,al.flip.nonneg,fun _ _ => ⟨al.neg,al.neg.flip⟩,?_,?_⟩
  · simp [Panel.bed, polarity]
    apply le_trans _ (le_add_of_nonneg_right h0)
    obtain ⟨_, ha⟩ := (ha.trans hu).nat_bound
    row_growth [ha]
  · rw [leaf_credit hy]
    simp [Panel.bed, polarity]
    ultra [bb,hb] with n h₁ h₂ i
    linarith only [h₁ i, h₂ i]

variable (b : Bay p S J z) (hp : p.Use F)
include b hp

private lemma ice (s : Star (· ∈ J) x k) (h : Trial p.P E) :
    F.Monic k (seam x z E) ∧
      ∃ leaves, z ∉ leaves ∧ ∃ n : ℕ, F.Stock (p.bed I) (hRoad I K) false
        Set.univ (icicle (p.bed I)) x k 0 leaves leaves n := by
  suffices main : k = ∅ ∨ ∃ y ∈ J, x ∈ J ∧ x ≠ y ∧
      ∃ a, Trial p.P a ∧ k = {seam x y a} by
    rcases main with e|⟨y,hy,hx,hxy,a,ha,rfl⟩
    · subst k
      refine ⟨F.monic_empty (seam_nonneg h.nonneg), ∅, by simp, 0, ?_⟩
      simpa using Stock.nil hp.loom.ok
    · have hxz : x ≠ z := ne_of_mem_of_not_mem hx b.spare
      have hyz : y ≠ z := ne_of_mem_of_not_mem hy b.spare
      obtain ⟨r,hr,g⟩ := ha.familiar.guided (p := p) hxy
      obtain ⟨n,hn⟩ := hr.nat_bound
      exact ⟨hp.monic (.fork hxz hxy hyz.symm h.nonneg ha.nonneg h.short ha.short),
        {y}, by simpa using hyz.symm, n, ((g.plain hp).stock le_rfl).mono Set.Subset.rfl
          (by simp [leaf_credit (b.white _ hy)]) (by simpa using hn)⟩
  cases s with
  | vertex => exact .inl rfl
  | root x y a hx hy hxy ma =>
    obtain ⟨_,hm,rfl⟩ := ma
    exact .inr ⟨_,hy,hx,hxy,_,hm.trial ..,rfl⟩
  | leaf y x a hy hx hyx ma =>
    obtain ⟨e,hm,rfl⟩ := ma
    exact .inr ⟨_,hy,hx,hyx.symm,_,hm.turn.trial ..,by rw [← HS.turn_const, seam_turn]⟩

theorem Bay.cut_injective [ForestTheorem] (s : Star (· ∈ J) x k)
    (h : Slim p.P E 1) :
    ∀ᶠ d in atTop, ∀ c : ℝ, 0 ≤ c →
      Function.Injective ((F.cut k (seam x z E) (float S x d c)).H 1) := by
  obtain ⟨mon,leaves,fresh,n,pile⟩ := ice b hp s h.trial
  have hx : x ∈ J := by cases s <;> assumption
  filter_upwards [eventually_ge_atTop (n + 2 : ℝ)] with d hd c hc
  apply cut_inj mon
  unfold float stock
  rw [← map_neg, ← map_sub]
  refine chill hp.loom.bounds hp.loom.ok pile (ne_of_mem_of_not_mem hx b.spare)
    fresh (bid b.wide h) ?_
  simp [headroom, polarity, Bed.w, Panel.bed, b.white _ hx]
  ultra with r i
  have wet : (1:ℝ) ≤ (S.erase archPin).card := by exact_mod_cast b.wet.card_pos
  have d0 : 0 ≤ d := (by positivity : 0 ≤ (n:ℝ)+2).trans hd
  refine le_add_of_nonneg_of_le (by positivity) (le_trans ?_ (le_mul_of_one_le_left d0 wet))
  linarith

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc
