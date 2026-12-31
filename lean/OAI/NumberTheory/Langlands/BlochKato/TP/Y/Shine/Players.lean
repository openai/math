module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Flee
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Tales
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Lot.Phantom

/-!
# Ghost kernels as Light blocks
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y.Shine

open Pad Light Lot Triangle
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
variable [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {χ : Rates K}
variable {A : Chart (Pole K)} {w : Widths}
variable {v : Place ℚ}
variable {a b : ℝ}
variable {σ : Type}
variable {e : σ → Echo K}
variable {E : Point}
variable {G : Type} [AddCommGroup G] [Module E.R G]
variable {W : Cost (Pole K) → Submodule E.R G}
variable {S : Profile K → Mark (Cost (Pole K)) (Submodule E.R G)}
variable {p : Film K E G (Cost (Pole K))}
variable {L : Lot (Pole K)}

variable (h : Shine χ A w L.x L.y W S p)
variable (pin : L.p = coin K v a)

include h

lemma stage :
    widen (flee L.x L.y v L.d) W = p.wAway v L.d := by
  rw [h.toReflector.widen_away, ← h.plain]
  rfl

lemma extras {F : Profile K} (g : Gentle F) :
    (S F).far (flee L.x L.y v L.d) 1 = p.zAway v F L.d := by
  rw [Mark.far, h.toReflector.widen_away]
  simp only [h.seam g, Film.zAway]

lemma far_nick (x : ℕ) (q : Pole K) (s : I) :
    (nick W x q).far (flee L.x L.y v L.d) s = p.wAway v (L.d - poi x ((s : ℝ) • q)) := by
  rw [Mark.far, h.toReflector.widen_away]
  simp only [nick_eq _ _ _ _ (lo s), Film.wAway, h.plain, add_sub_right_comm L.d]

include pin

lemma duo (s t : I) :
    L.slot (flee L.x L.y v L.d) W (nick W L.y (coin K v b)) s t =
      p.duo v (coin K v (s * a)) (coin K v (t * b)) L.d := by
  rw [slot, h.far_nick, h.far_nick, pin, smul_coin, smul_coin, Film.duo, h.x_eq, h.y_eq]

variable (g : Tales χ v a b e)

include g

lemma block (s t : I) (i : Role e) :
    L.ghost (flee L.x L.y v L.d) W (nick W L.y (coin K v b)) (thread e S) s t i =
      p.block v (coin K v (s * a)) (coin K v (t * b)) L.d e i := by
  rw [ghost, Film.block, h.duo pin]
  have eq (n j) := h.extras (v := v) ((g.chamber j).gentle (i j) n)
  simp only [thread, eq]

lemma phantom [Finite σ] (hp : GhostAPI χ) :
    L.Phantom (flee L.x L.y v L.d) W (nick W L.y (coin K v b)) (thread e S) where
  valid i n j := h.valid ((g.chamber j).gentle _ n)
  cover i n δ hδ := by
    obtain ⟨m, hm⟩ := g.stretch i n ⟨δ, hδ.le⟩ hδ
    exact ⟨m, fun j => h.reach ((g.chamber j).gentle _ n) ((g.chamber j).gentle _ m) _ (hm j) _⟩
  solve x hx := by
    rw [h.stage] at hx ⊢
    obtain ⟨y, hy, fit⟩ := (g.split (hp h.lit)).epic _ x hx
    refine ⟨y, hy, fun i => ?_⟩
    rw [h.block pin g, show ((1 : I) : ℝ) = 1 from rfl, one_mul, one_mul, ← neg_sub y]
    exact neg_mem (fit i)
  equal s t z hz fit := by
    rw [h.stage] at hz
    simp only [h.block pin g] at fit
    rw [h.duo pin]
    have gs := g.restrict (mul_nonneg (lo s) g.ha) (mul_nonneg (lo t) g.hb)
      (mul_le_of_le_one_left g.ha (hi s)) (mul_le_of_le_one_left g.hb (hi t))
    exact (gs.split (hp h.lit)).detect hz fit

omit pin g

lemma block_quarter (pin : L.p = coin K v (4*a)) (g : Tales χ v (4*a) (4*b) e)
    [Finite σ] (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : GhostAPI χ)
    {d c : Cost (Pole K)} (hd : c ∈ flee L.x L.y v d) (hc : c ∈ flee L.x L.y v L.d)
    (i : Role e) :
    L.ghost (flee L.x L.y v L.d) W (nick W L.y (coin K v (4*b))) (thread e S) quarter quarter i =
      p.block v (coin K v a) (coin K v b) d e i := by
  rw [h.block pin g, show (quarter : ℝ) * (4*a) = a by dsimp [quarter]; ring,
    show (quarter : ℝ) * (4*b) = b by dsimp [quarter]; ring]
  obtain ⟨u, hu, eu⟩ := h.toReflector.flees.mp hd
  obtain ⟨t, ht, et⟩ := h.toReflector.flees.mp hc
  have gm := (g.restrict ha hb (by linarith) (by linarith)).split (hp h.lit)
  rw [← gm.move ht L.d, ← et, eu, gm.move hu]

end OAI.NumberTheory.Langlands.BlochKato.TP.Y.Shine
