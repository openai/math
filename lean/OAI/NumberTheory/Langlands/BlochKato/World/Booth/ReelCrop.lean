module

public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.ReelFilm
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.HorizontalFresh
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ChartSupport
import OAI.NumberTheory.Langlands.BlochKato.Square.Post.PostNames

/-!
# Truncate a film: square-side
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace World.Booth

open scoped Pointwise
open Descent Section Fam

open ArithmeticIntersections Packet Mark Section

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} {W : World C k B E r s} [HaveMarker]
  {T : Surface (C.G k)}

variable (b : W.Booth T) (i : Bool)

local notation "G" => C.G k
local notation "J" => Chart G Early
local notation "X" => Cut W.fresh.space

theorem film_axis (P : Square.Post G Early) {c} (h : 0 ≤ c) :
    b.viewer.FilmStrip P i (b.F.scalar (T.axis i c)) (b.spines.axis c (P.get i)) where
  eval := b.studio.fits P i h
  integral := b.F.scalar_anti ((T.axis i).nonneg h)
  apart := by
    exact (P.apart_iff).mpr ⟨_, Local.empty, fun _ _ => smul_scalar .., disjoint_bot_left⟩
  has := (b.spines.axis c).has _
  fresh := (b.spines.axis c).apart (b.payload.mobile.apart_obj
    (Chart.apart_iff.mpr (P.wire_ne i))).symm

namespace ReelFilm

open _root_.Filter

variable {b i} {u : Set Wire} {d c : ℝ} {x : b.F}
  {v : Chart (C.G k) Early → Cut W.fresh.space} {a : W.mega.space.pred Mat.one}
  (f : b.ReelFilm i u d c x v a)
include f
variable (p : T.Bad) {t : ℝ} (ht : 0 ≤ t)

local notation "ℓ" => logPrime p.val
local notation "D" => T.far i p
local notation "B₀" => b.spines.solid p.val (t*ℓ)
local notation "v₀" => fun P => v P ⊓ B₀ P
local notation "raw" => (x ⊔ b.F.scalar (t • D))
local notation "M" => negativeStrip i D x t
local notation "d₀" => (t*ℓ + d)

include ht
theorem raw_eval {P : Square.Post G Early} (p₁ : Sky u d₀ (P.get i))
    (p₂ : Sky u 0 (P.get (!i))) :
    b.viewer.FilmStrip P i raw ((v₀) (P.get i)) := by
  have s := mul_nonneg ht (logPrime_pos p.val).le
  have p' : Sky u d (P.get i) := ⟨p₁.1, by linarith [p₁.2]⟩
  rw [far_solid]
  exact (f.eval p' p₂).sup b.payload.toSeams (b.film_axis i P ((T.solid _).nonneg s))

variable [W.slots.DetectionLaws] [b.F.Sound] [BasicAPI]

theorem raw_cost {P : Square.Post G Early} (p₁ : Sky u d₀ (P.get i))
    (p₂ : Sky u 0 (P.get (!i))) :
    coSlot P.w raw ≤ T.D.deg (t • D) i * (1 - rk (b.F.gen x)) * P.w (!i) := by
  have g : 0 < P.w (!i) := p₂.2
  rw [(f.raw_eval p ht p₁ p₂).cost b.payload.toSeams, max_eq_left g.le, f.generic, far_solid,
    Surface.deg_axis, wp_self, Surface.mass_solid]
  have e := b.spines.deg_solid p.val (mul_nonneg ht (logPrime_pos p.val).le)
  apply mul_le_mul_of_nonneg_right _ g.le
  exact (f.overlap B₀ (by rw [e]; exact p₁)).trans (le_of_eq (by rw [e]))

variable [AxisAPI] [OrdinaryAPI]

theorem glass : Cube i p t M := by
  refine negativeStrip_glass (T.far_nonneg i p) (T.deg_far_pos i p)
    (by simp) f.integral' ht (Eventually.frequently ?_)
  filter_upwards [eventually_ge_atTop (wp i (d₀ + 1) 1)] with w h
  rw [width_le_iff i, wp_self, wp_not] at h
  obtain ⟨P,e,x',y'⟩ := exists_post (C := C) (k := k) f.near w i
  subst w
  exact f.raw_cost p ht ⟨x', (lt_add_one _).trans_le h.1⟩ ⟨y', zero_lt_one.trans_le h.2⟩

theorem cut_eval {P : Square.Post G Early} (p₁ : Sky u d₀ (P.get i))
    (p₂ : Sky u 0 (P.get (!i))) (a : Apart P (M).val) :
    b.viewer.FilmStrip P i (M).val ((v₀) (P.get i)) := by
  refine (f.raw_eval p ht p₁ p₂).extend a (le_negativeStrip f.integral') ?_
    (negativeStrip_ell (T.far_nonneg i p) (T.deg_far_pos i p) (by simp) f.integral'
      ht ?_ (f.raw_cost p ht p₁ p₂))
  · rw [← val_free]; exact (f.glass p ht).upper
  rw [far_solid, Surface.deg_axis, Surface.mass_solid, width_le_iff i, wp_self, wp_not]
  exact ⟨(le_add_of_nonneg_right f.nonneg).trans p₁.2.le, p₂.2.le⟩

end ReelFilm
end World.Booth
end OAI.NumberTheory.Langlands.BlochKato
