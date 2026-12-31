module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Quote.Pay
import OAI.NumberTheory.Langlands.CAT0Basic
import Mathlib.Tactic.LinearCombination

/-! # DC control, one side -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Analysis.Langlands

open scoped RealInnerProductSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : Spectrum ι}
variable {D : Deck} {L : Layer R D} {w : D.X → R.M.Space}

/-- Three collinear points of the joint domain. -/
structure Arc (D : Deck) where
  x : D.X
  y : D.X
  t : ℝ
  hx : x ∈ D.d.dom
  hy : y ∈ D.d.dom
  ht : 0 ≤ t
  ht' : t ≤ 1

namespace Arc
variable (c : Arc D)

def z : D.X := interp c.x c.y c.t

lemma hz : c.z ∈ D.d.dom :=
  (D.d.mix 1 1).concave.1 c.hx c.hy c.ht c.ht'

/-- Jensen gain. -/
def gain (g : D.X → ℝ) : ℝ :=
  g c.z - ((1-c.t) * g c.x + c.t * g c.y)

lemma gain_nonneg (g : D.X → ℝ) (hg : GeoConcaveOn D.d.dom g) :
    0 ≤ c.gain g :=
  sub_nonneg.mpr (hg.2 c.hx c.hy c.ht c.ht')

lemma gain_h : 0 ≤ c.gain D.d.h :=
  sub_nonneg.mpr (D.d.h.concave.2 c.hx.1 c.hy.1 c.ht c.ht')

lemma gain_v : 0 ≤ c.gain D.d.v :=
  sub_nonneg.mpr (D.d.v.concave.2 c.hx.2 c.hy.2 c.ht c.ht')

def bend (a b : ℝ) := a * c.gain D.d.h + b * c.gain D.d.v

lemma bend_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ c.bend a b :=
  add_nonneg (mul_nonneg ha c.gain_h) (mul_nonneg hb c.gain_v)

lemma bend_eq (j : Station D) : c.bend j.a j.b = c.gain j.val := by
  unfold bend gain
  simp only [Station.val_eq]
  ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def defect (g : D.X → H) : H := g c.z - ((1-c.t) • g c.x + c.t • g c.y)

lemma inner_defect (g : D.X → H) (v : H) :
    ⟪v, c.defect g⟫ = c.gain (fun x => ⟪v, g x⟫) := by
  simp [gain, defect, inner_sub_right, inner_add_right, real_inner_smul_right]

lemma miss (j : Station D) :
    j.miss c.z ≤ (1-c.t) * j.miss c.x + c.t * j.miss c.y := by
  have hd := half_interp c.x c.y j.x c.ht c.ht' le_rfl
  rw [halfDist_comm, halfDist_comm c.x j.x, halfDist_comm c.y j.x] at hd
  change halfDist j.x c.z ≤ _ at hd
  have hv := c.gain_nonneg j.val (D.d.mix j.a j.b).concave
  unfold gain at hv
  have ht := c.ht
  have ht' := sub_nonneg.mpr c.ht'
  unfold Station.miss
  linear_combination hd + hv + c.t * (1-c.t) * halfDist_nonneg c.x c.y

end Arc

open Set

private lemma grow {F : ℝ → ℝ} {B : ℝ} (h₀ : F 0 ≤ 0) (h₁ : F 1 ≤ 0)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, F t ≤ B)
    (h : ∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1, F ((u+v)/2) ≤ (F u + F v)/2) :
    ∀ t ∈ Icc (0:ℝ) 1, F t ≤ 0 := by
  let S := F '' Icc (0:ℝ) 1
  have hS : S.Nonempty := (nonempty_Icc.mpr zero_le_one).image _
  have bd : BddAbove S := by
    use B
    rintro _ ⟨t, ht, rfl⟩
    exact hb t ht
  have up : ∀ t ∈ Icc (0:ℝ) 1, F t ≤ sSup S := fun t ht => le_csSup bd ⟨_, ht, rfl⟩
  have step : sSup S ≤ sSup S / 2 := by
    apply csSup_le hS
    rintro _ ⟨t, ⟨ht, ht'⟩, rfl⟩
    rcases le_total (2*t) 1 with h2 | h2
    · rw [show t = (2*t + 0)/2 by ring]
      have ht2 : 2*t ∈ Icc (0:ℝ) 1 := ⟨by positivity, h2⟩
      linarith only [h₀, h _ ht2 0 ⟨le_rfl, zero_le_one⟩, up _ ht2]

    · rw [show t = ((2*t-1) + 1)/2 by ring]
      have ht2 : 2*t-1 ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
      linarith only [h₁, h _ ht2 1 ⟨zero_le_one, le_rfl⟩, up _ ht2]
  intro t ht
  linarith [up _ ht]

private lemma gain_mp (f : D.X → ℝ)
    (h : ∀ x ∈ D.d.dom, ∀ y ∈ D.d.dom, f (interp x y (1/2)) ≤ (f x + f y)/2)
    (c : Arc D) (B : ℝ)
    (hb : ∀ d : Arc D, d.x = c.x → d.y = c.y → d.gain f ≤ B) :
    c.gain f ≤ 0 := by
  let F := fun t => f (interp c.x c.y t) - ((1-t) * f c.x + t * f c.y)
  apply grow (F := F) (B := B) (by simp [F]) (by simp [F]) _ _ c.t ⟨c.ht, c.ht'⟩
  · exact fun t ht => hb { c with t := t, ht := ht.1, ht' := ht.2 } rfl rfl
  · intro u hu v hv
    have mem {t} (ht : t ∈ Icc (0:ℝ) 1) := (D.d.mix 1 1).concave.1 c.hx c.hy ht.1 ht.2
    have := h _ (mem hu) _ (mem hv)
    rw [interp_interp _ _ hu.1 hu.2 hv.1 hv.2 (by norm_num) (by norm_num),
      show (1-1/2)*u + 1/2*v = (u+v)/2 by ring] at this
    unfold F
    linear_combination this

private lemma inner_bdd (hw : HS.Trace D.d w 0) (v : R.M.Space) (c : Arc D) :
    ∃ B : ℝ, ∀ d : Arc D, d.x = c.x → d.y = c.y → d.gain (fun x => ⟪v, w x⟫) ≤ B := by
  let j : Station D := ⟨1, 1, c.x, one_pos, one_pos⟩
  let m := max (j.miss c.x) (j.miss c.y)
  let B := ‖v‖ * (2 * m + j.a * j.b * j.S)
  have b {x} (hx : x ∈ D.d.dom) (hm : j.miss x ≤ m) : |⟪v, w x⟫ - ⟪v, w j.z⟫| ≤ B := by
    rw [← inner_sub_right]
    apply (abs_real_inner_le_norm ..).trans
    rw [← dist_eq_norm]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    linear_combination j.stable hw hx one_pos (by simp [j]) + 2 * hm
  use 2 * B
  intro d hx hy
  have dx : j.miss d.x ≤ m := by rw [hx]; exact le_max_left ..
  have dy : j.miss d.y ≤ m := by rw [hy]; exact le_max_right ..
  have ht := d.ht
  have ht' := sub_nonneg.mpr d.ht'
  have dz : j.miss d.z ≤ m := by
    linear_combination d.miss j + (1-d.t) * dx + d.t * dy
  unfold Arc.gain
  linear_combination (1-d.t) * (abs_le.mp (b d.hx dx)).1 +
    d.t * (abs_le.mp (b d.hy dy)).1 + (abs_le.mp (b d.hz dz)).2

theorem Quote.one_side {f : Age R.G} {a b C : ℝ} (Q : Quote R f a b C)
    (h : L.Responds w) (c : Arc D) :
    ⟪R.M.vec f, c.defect w⟫ ≤ 5 * C * c.bend a b := by
  let H := 4 * (C * a) + Age.V f
  let F := fun x => -R.fare w f x - 4 * (C * a) * D.d.h x
  let G := fun x => ⟪R.M.vec f, w x⟫
  have eq (d : Arc D) :
      d.gain G = d.gain F + H * d.gain D.d.h + Age.H f * d.gain D.d.v := by
    unfold Arc.gain G F H Spectrum.fare
    ring
  have main : c.gain F ≤ 0 := by
    obtain ⟨B, hb⟩ := inner_bdd h.1 (R.M.vec f) c
    apply gain_mp F _ c B
    · intro d dx dy
      have bd : d.gain G ≤ B := hb d dx dy
      have hp : 0 ≤ H := add_nonneg (mul_nonneg (by norm_num) Q.pos) Q.tile.V
      have := Q.tile.H
      linear_combination bd - eq d + H * d.gain_h + Age.H f * d.gain_v
    · intro x hx y hy
      have := Q.midpoint h hx hy
      dsimp only at this
      unfold F
      linear_combination this
  rw [Arc.inner_defect, eq c, Arc.bend]
  have hh : H ≤ 5 * C * a := by unfold H; linear_combination Q.v
  have hv : Age.H f ≤ 5 * C * b := by
    linear_combination Q.h + 4 * mul_nonneg Q.nn Q.hb.le
  have := c.gain_h
  have := c.gain_v
  linear_combination main + c.gain D.d.h * hh + c.gain D.d.v * hv

end OAI.NumberTheory.Langlands.BlochKato.SR
