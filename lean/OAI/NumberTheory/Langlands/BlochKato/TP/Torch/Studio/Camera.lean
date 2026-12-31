module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Slate.Cut
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Pile

/-!
# Camera: basic slate for primal dials

Bundle parameters at which we construct a Display. Send dial levels
through the cut operation. Every dial, without any field condition,
yields a score. (A field-of-definition condition will be used to
compare results across cameras.)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Studio

open ArithmeticIntersections Toric Toric.Axis First OrdFrame
open Filter _root_.Topology OrderDual MPoly _root_.NumberField

variable {g : ℕ} {μ : Type} [Finite μ]

structure Camera (g : ℕ) (μ : Type) [Finite μ] where
  tower : PlaceTower
  device : Machine (frame g) tower
  e : μ ≃ Fin g
  F : GField
  a : Vec g
  pos : Pos a
  rat : ∀ i, ∃ q : ℚ, (q : ℝ) = a i
  W : (frame g).Width

namespace Camera

variable (c : Camera g μ)

abbrev R := Slate.basic c.e c.pos c.rat
abbrev box := c.R.pad c.F c.W
abbrev lattice := (c.device.Slab c.F (axes c.a) c.W)ᵒᵈ

abbrev window (d : Dial μ) :=
  d.lit U.ultra c.F (sky c.W.w) (c.a ∘ c.e)

variable [BookAPI] (d : Dial μ)

abbrev still (X : Word μ U.ultra) : c.lattice :=
  c.R.cut c.F c.W c.device X

def slide (t : ℝ) : c.lattice :=
  c.still (c.window d t)

lemma slide_rk (t : ℝ) : rk (c.slide d t) = c.F.d * rate c.F (c.window d t) :=
  Slate.cut_rk c.device (Dial.legal_lit omega_free) Dial.lit_le

lemma still_mono {X Y} (h : X ≤ Y) : c.still X ≤ c.still Y :=
  Slate.cut_mono _ _ _ _ h

lemma still_box : c.still c.box = ⊤ := Slate.cut_top ..
lemma still_bot : c.still ⊥ = ⊥ := Slate.cut_bot ..

lemma slide_anti : Antitone (c.slide d) := fun _ _ h => c.still_mono (Dial.lit_anti h)

omit [BookAPI] in
abbrev cap := d.flood (Pin.width (sky c.W.w)) (c.a ∘ c.e)

lemma slide_high (t : ℝ) (h : c.cap d < t) : c.slide d t = ⊥ :=
  (congrArg c.still (Dial.lit_high omega_free h)).trans c.still_bot

lemma slide_eq (t : ℝ) : c.slide d t = ⨅ s < t, c.slide d s := by
  refine eq_of_le_of_rk_ge (le_iInf₂ fun _ h => c.slide_anti d h.le) ?_
  have ht : Tendsto (fun s => rk (c.slide d s)) (𝓝[<] t) (𝓝 (rk (c.slide d t))) := by
    simp only [slide_rk]
    apply Tendsto.const_mul
    exact (rate_left omega_free Dial.lit_closed (fun _ => Dial.legal_lit omega_free) _ _)
      |>.mono_left (nhdsWithin_mono _ Set.Iio_subset_Iic_self)
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with s hs using rk_mono (iInf₂_le s hs)

def filmScore : Score c.lattice where
  ge := c.slide d
  ge_eq := c.slide_eq d
  iSup_ge_eq_top := top_unique (le_iSup_of_le d.ebb
    (((congrArg c.still (Dial.lit_low le_rfl)).trans c.still_box).ge))
  iInf_ge_eq_bot := bot_unique (iInf_le_of_le _ (c.slide_high d _ (lt_add_one _)).le)

def cartridge : Cartridge μ c.lattice where
  site i x := c.filmScore (.site i x)
  pin q := c.filmScore (.pin q)

end Camera

end Studio
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
