module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Reprise
public import OAI.NumberTheory.Langlands.BlochKato.SR.Load
import OAI.NumberTheory.Langlands.BlochKato.SR.Rich

/-!
# Book assembly for SR

The upper bound from
* `Finale`, the endpoints,
* `Festival`, pressure arenas organized for all precisions.

This uses campaign challenges at pressure target approaching m/n.
Here and below the word heat units are normalized so a matrix block
has squared rate 1.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR
open Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    {n m : ℕ} {B : Movie K n m} {S : Roll K}
    {T : Screen B S}

/-- Pressure-ready sky. -/
public structure Sky.Feature (Y : Sky T) (A : Device T.music → Prop) : Prop where
  ready : Y.Ready
  wealth : Y.Tight → ∃ F, Y.Wealth F
  woven : Y.Woven A

/-- Skies at all precisions. -/
@[expose] public def Festival (c : Cast B) (S : Roll K)
    (A : Device (c.music S) → Prop) (On : Screen B S → Prop) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ l : ℕ,
    ∃ (T : Screen B S) (Y : Sky T),
      T.price ≤ C ∧ T.ζ ≤ ε ∧ l ≤ T.top ∧ Y.Feature A ∧ On T ∧ T.Rented ∧ Y.Thread


namespace Sky
variable {Y : Sky T} {A : Device T.music → Prop}

def budget (n m : ℕ) (C : ℝ) :=
  C * (mass n m + 4) + 2 * Real.sqrt (mass n m) + mass n m + 1


lemma Feature.campaign (h : Y.Feature A) {k δ π C}
    (hd : 0 < δ) (hπ : π ≤ (m:ℝ)/n - 2*T.ζ)
    (hp : T.price ≤ C) (hz : T.ζ ≤ 1) (hf : Y.Finished k δ)
    {On : Screen B S → Prop} (onT : On T) (rent : T.Rented) (th : Y.Thread) :
    ∃ g, Game.Campaign g A k δ (budget n m C) π ∧ Mounted On g := by
  have st := h.ready.arena 0
  have hc := le_trans st.price_pos.le hp
  have hm : 0 ≤ mass n m := by unfold mass; positivity
  have hs := Real.sqrt_nonneg (mass n m)
  have hc0 : 0 ≤ C * (mass n m + 4) := by positivity
  have hc1 : T.price * (mass n m + 4) ≤ budget n m C := by
    calc
      _ ≤ C * _ := mul_le_mul_of_nonneg_right hp (by positivity)
      _ ≤ _ := by unfold budget; linarith
  have hc2 : Real.sqrt (mass n m) ≤ budget n m C := by unfold budget; linarith
  obtain ⟨tight,p,q,⟨r⟩,mirror,proj,warm,left,right⟩ := hf
  obtain ⟨_,hw⟩ := h.wealth tight
  refine ⟨⟨_,p,q,mirror⟩, ⟨⟨proj,?_,hw.pressure r ?_ ?_⟩,
    h.woven hd hc1 left, h.woven hd hc1 right⟩,
    T,Y,onT,rent,h.ready,th,k,δ,p,q,mirror,rfl,⟨r⟩,left,right⟩
  · intro x s u t hu ht
    obtain ⟨y,le,hy⟩ := warm x s hu ht
    exact ⟨y, le.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc2 hu)), hy⟩
  · unfold mass; linarith
  · unfold budget
    rw [← le_sub_iff_add_le', abs_le]
    constructor <;> linarith [st.ζ_nonneg]

end Sky


public theorem Festival.repertory {c : Cast B} {A On}
    (fest : Festival c S A On) (fin : Finale) :
    Repertory A ((m:ℝ)/n) (Mounted On) := by
  obtain ⟨C,hC,h⟩ := fest
  refine ⟨Sky.budget n m C, by unfold Sky.budget mass; positivity, Eventually.frequently ?_⟩
  filter_upwards [eventually_ge_atTop 2] with k hk
  have hk0 : 0 < (k:ℝ) := by positivity
  intro ε he
  obtain ⟨δ,l,hd,le,hf⟩ := fin B S k hk ε he
  obtain ⟨T,Y,hp,hz,hl,feat,onT,rent,th⟩ := h (min 1 ((1/(k:ℝ))/2)) (by positivity) l
  rw [le_min_iff] at hz
  obtain ⟨g,hg⟩ := feat.campaign (π := (m:ℝ)/n-1/k)
    hd (by linarith [hz.2]) hp hz.1 (hf T Y feat.ready hl) onT rent th
  exact ⟨δ,g,hd,le,hg⟩

end OAI.NumberTheory.Langlands.BlochKato.SR

