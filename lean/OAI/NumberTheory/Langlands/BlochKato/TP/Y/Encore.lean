module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Shine.Players
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Matinee
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Lot.Shadow
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Shine.ShineVertical
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Market

/-!
# Films to mask and vertical estimates
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Pad Light ED Lot
open Cap hiding Cost
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
variable [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable (χ : Rates K)
variable (A : Chart (Pole K)) (w : Widths)
variable {R : Type} [CommRing R] (B : Budget R (Cost (Pole K)))
variable (E : Point) [Module E.R R]
variable [B.toSpectrum.Resonates E] [B.FiniteLength E]
variable (M : ℕ)
variable (x y : ℕ)
variable (f : Profile K → Shape B ℝ)
variable (p : Film K E (Pulse B (J M)) (Cost (Pole K)))

/-- Film inputs for seam masks and wards. -/
structure Encore : Prop where
  ne : x ≠ y
  sound {F} : Gentle F → (f F).Sound E
  positive {I : Band} : I.Pos → ∃ q,
    Shine χ A w x y (B.aura E I) (fun F => auraRead B E I (f F)) q
  pulse : Shine χ A w x y (B.slot E (J M)) (fun F => slotRead B E (J M) (f F)) p

namespace Encore

variable {χ A w B E M x y f p}
variable (k : Encore χ A w B E M x y f p)
variable [Algebra K0 R] [Quartic] [Package]
variable {v : Place ℚ}
variable (h : Excellent A w B E)

include k h

lemma ward (market : Market A w B E M (·.Sound E)) (m : MarkAPI χ)
    {a : Pole K} (ha : Room A (nib K v) a)
    {b : ℝ} (hb : 0 ≤ b) {F : Profile K} {r : ℝ} (hf : χ.Rated F r) :
    SeamWard A w B E M x y (coin K v b) a F.moment (f F) := by
  have s := k.sound hf.gentle
  refine market.seam k.ne (coin_nonneg hb) ha.apart.snd (coin_apart hb _ ha.apart) ha.width
    (Shine.moment_nn F) s (fun I hi => ?_) ?_
  · obtain ⟨q, hq⟩ := k.positive hi
    have vert := hq.vertical m ha k.ne hb hf
    simp only [auraRead, h.radial.aura_add, s.aura_add] at vert
    exact vert
  · have vert := k.pulse.vertical m ha k.ne hb hf
    simp only [slotRead, Budget.slot_add h.radial.closed, s.slot_add] at vert
    exact vert

variable [IsReduced R] [B.Scalar]
variable [SMulCommClass K0 E.R R] [RadAPI]
variable [NeZero M]
variable {a b : ℝ}
variable {σ : Type} [Finite σ]
variable {e : σ → Echo K}
variable {H r : ℝ} {d : Cost (Pole K)}

lemma mask (pack : Pack.Statement) (gh : GhostAPI χ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (g : Tales χ v (4*a) (4*b) e)
    (wx : a ≤ A.wide w (.inl x) d) (wy : b ≤ A.wide w (.inl y) d)
    (hH : 1 < H) (hr : 0 < r)
    (z : Role e → Pulse B (J M)) (hz : ∀ i, B.Gauge d r (z i)) :
    ∃ out ∈ B.slot E (J M) d,
      (∀ i, out - z i ∈ p.block v (coin K v a) (coin K v b) d e i) ∧
      E.Force (1000 * A.vol w d / H)
        (fun i => B.Gauge d ((100 * H)^3 * (r / 2)) (i • out)) := by
  obtain ⟨L, rfl, rfl, pin, m, hl, hd⟩ := matinee (v := v) k.pulse.width k.ne ha hb wx wy
  obtain ⟨c, hc, cg⟩ := flee_square hl hd
  have le := Passage.le hd
  have hcB := h.radial.closed
  obtain ⟨out, ho, fit, fo⟩ := shadow pack h m (thread e f)
    (fun i n j => k.sound ((g.chamber j).gentle _ n))
    (fun I hi => by
      obtain ⟨q, hq⟩ := k.positive hi
      exact hq.phantom pin g gh)
    (k.pulse.phantom pin g gh) hH hr hc z (fun i => (hz i).larger hcB (Passage.le cg))
  refine ⟨out, (screen_slot h (J M)).mono le ho, fun i => ?_,
    (fo.mono ?_).imp (fun _ hx => hx.larger hcB le)⟩
  · rw [← k.pulse.block_quarter pin g ha hb gh cg hc, ← neg_sub (z i)]
    exact neg_mem (fit i)
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Passage.vol hd _ _) (by norm_num)) (one_pos.trans hH).le

end Encore

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
