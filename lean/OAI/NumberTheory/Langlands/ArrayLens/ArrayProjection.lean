module

public import OAI.NumberTheory.Langlands.ArrayLensFlag
import OAI.Geometry.Langlands.CAT0Circumcenters
import OAI.NumberTheory.Langlands.ScoreComplete
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.ScoreClip
import OAI.NumberTheory.Langlands.Score.NormalizedBounds

/-!
# Projection to fixed flags

Via orbit circumcenter for a matrix group. Distances are normalized;
arrays and flags themselves are not.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArrayLens

open Geometry.Langlands

open Score

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C] [QLinear C]
  {E : C} {I : Type*} [Finite I]
  {F P Q : Score (Sb (copies I E))}

omit [QLinear C] in
theorem nd2_zero_imp (hf : F.L2) (hp : P.L2) (h : F.nd2 P = 0) : F = P := by
  have i := (rk_mul_nd2_sq F P).symm
  rw [h] at i
  have e : (⟨F,hf⟩ : Score2 _) = ⟨P,hp⟩ := by
    apply dist_eq_zero.mp
    change F.d2 P = 0
    simpa using i
  exact congrArg Score2.toScore e

variable {G : Type*} [Group G] (φ : G →* MatIso I I)

def Frozen (P : Score (Sb (copies I E))) : Prop := ∀ g, (φ g).act P = P

structure Projects (F P : Score (Sb (copies I E))) : Prop where
  source : F.L2
  l2 : P.L2
  fixed : Frozen φ P
  pyth {Q : Score (Sb (copies I E))} : Q.L2 → Frozen φ Q → F.nd2 P ^ 2 + P.nd2 Q ^ 2 ≤ F.nd2 Q ^ 2

private noncomputable def act2 (g : MatIso I I) (F : Score2 (Sb (copies I E))) :
    Score2 (Sb (copies I E)) := ⟨g.act F.toScore, F.l2.act g⟩

private theorem dist_act2 (g : MatIso I I) (x y : Score2 (Sb (copies I E))) :
    dist (act2 g x) (act2 g y) = dist x y := by
  simp [act2, Score2.dist_eq, MatIso.act]

private theorem orbit_projection (hf : F.L2) :
    ∃ P, Projects φ F P ∧
      ∀ d, (∀ g, F.moved2 (φ g) ≤ d) → F.nd2 P ≤ d := by
  let x : Score2 (Sb (copies I E)) := ⟨F,hf⟩
  let s := Set.range (fun g => act2 (φ g) x)
  have hx : x ∈ s := ⟨1, Score2.toScore_injective (by simp [act2])⟩
  have hb : Bornology.IsBounded s := by
    refine (Metric.isBounded_closedBall (x := 0) (r := dist x 0)).subset ?_
    rintro _ ⟨g, rfl⟩
    have z : act2 (φ g) (0 : Score2 (Sb (copies I E))) = 0 := by
      apply Score2.toScore_injective; simp [act2, MatIso.act]
    have i := dist_act2 (φ g) x 0
    rw [z] at i
    exact i.le
  have : Nonempty (Score2 (Sb (copies I E))) := ⟨x⟩
  let p := geoCenter s
  refine ⟨p.toScore, ⟨hf, p.l2, ?_, ?_⟩, ?_⟩
  · intro g
    suffices act2 (φ g) p = p by exact congrArg Score2.toScore this
    apply geoCenter_fixed ⟨_, hx⟩ hb _ (fun _ _ => (dist_act2 ..).le)
    rintro _ ⟨a, rfl⟩
    refine ⟨_, ⟨g⁻¹ * a, rfl⟩, ?_⟩
    apply Score2.toScore_injective
    simp only [act2, ← MatIso.mul_act, ← map_mul, mul_inv_cancel_left]
  · intro Q hq hz
    let y : Score2 (Sb (copies I E)) := ⟨Q,hq⟩
    have bd : ∀ z ∈ s, dist y z ^ 2 ≤ dist y x ^ 2 := by
      rintro _ ⟨a, rfl⟩
      have eq : act2 (φ a) y = y := Score2.toScore_injective (hz a)
      rw [← dist_act2 (φ a) y x, eq]
    have i := geoCenter_bound ⟨_, hx⟩ hb y _ bd x hx
    rw [dist_comm _ x, dist_comm y x] at i
    rw [nd2_sq_eq, nd2_sq_eq, nd2_sq_eq, ← add_div]
    exact div_le_div_of_nonneg_right i (rk_nonneg _)
  intro d hd
  have hd0 : 0 ≤ d := (moved2_nonneg ..).trans (hd 1)
  apply le_of_sq_le_sq _ hd0
  let m := rk (⊤ : Sb (copies I E))
  have bd : ∀ z ∈ s, dist x z ^ 2 ≤ m * d ^ 2 := by
    rintro _ ⟨a, rfl⟩
    rw [Score2.dist_eq, ← rk_mul_nd2_sq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (moved2_nonneg ..) (hd a) 2)
      (rk_nonneg _)
  have i := geoCenter_bound ⟨_, hx⟩ hb x _ bd x hx
  rw [dist_comm _ x] at i
  have j := (le_add_of_nonneg_right (sq_nonneg _)).trans i
  rw [nd2_sq_eq]
  apply div_le_of_le_mul₀ (rk_nonneg _) (sq_nonneg _)
  rw [mul_comm]; exact j

theorem exists_projects (hf : F.L2) : ∃ P, Projects φ F P :=
  (orbit_projection φ hf).imp fun _ h => h.1

namespace Projects

variable {φ}

private theorem proj (h : Projects φ F P) :
    IsGeoProj {x : Score2 (Sb (copies I E)) | Frozen φ x.toScore} ⟨F, h.source⟩ ⟨P, h.l2⟩ := by
  refine ⟨h.fixed, fun y hy => ?_⟩
  rw [Score2.dist_eq, Score2.dist_eq, Score2.dist_eq, ← rk_mul_nd2_sq, ← rk_mul_nd2_sq,
    ← rk_mul_nd2_sq, ← mul_add]
  exact mul_le_mul_of_nonneg_left (h.pyth y.l2 hy) (rk_nonneg _)

theorem eq (h : Projects φ F P) (g : Projects φ F Q) : P = Q :=
  congrArg Score2.toScore (h.proj.unique g.proj)

theorem min (h : Projects φ F P) (hq : Q.L2) (hz : Frozen φ Q) : F.nd2 P ≤ F.nd2 Q := by
  apply le_of_sq_le_sq _ (nd2_nonneg ..)
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans (h.pyth hq hz)

theorem eq_of_le (h : Projects φ F P) (hq : Q.L2) (hz : Frozen φ Q)
    (hle : F.nd2 Q ≤ F.nd2 P) : P = Q := by
  apply nd2_zero_imp h.l2 hq
  nlinarith [h.pyth hq hz, nd2_nonneg F Q]

theorem le_motions (h : Projects φ F P) {d : ℝ} (hd : ∀ g, F.moved2 (φ g) ≤ d) :
    F.nd2 P ≤ d := by
  obtain ⟨Q, g, i⟩ := orbit_projection φ h.source
  rw [h.eq g]; exact i d hd

theorem contract {F' : Score (Sb (copies I E))} (h : Projects φ F P) (g : Projects φ F' Q) :
    P.nd2 Q ≤ F.nd2 F' :=
  div_le_div_of_nonneg_right (h.proj.dist_le g.proj) (Real.sqrt_nonneg _)

theorem bound (h : Projects φ F P) {a b : ℝ} (hr : F.InRange a b) (hab : a ≤ b) :
    P.InRange a b := by
  have i := P.inRange_clip hab
  have z : Frozen φ (P.clip a b) := by
    intro g
    calc
      _ = ((φ g).act P).clip a b := by simp [MatIso.act, clip]
      _ = _ := by rw [h.fixed g]
  have d := d2_clip_le h.source h.l2 a b
  rw [hr.clip_eq] at d
  have e := h.eq_of_le i.l2 z (div_le_div_of_nonneg_right d (Real.sqrt_nonneg _))
  rw [e]
  exact i

theorem bounded (h : Projects φ F P) (hf : F.Bounded) : P.Bounded := by
  obtain ⟨t, ht, hr⟩ := hf.exists_inRange
  exact (h.bound hr (by linarith)).bounded

end Projects

theorem Frozen.act {φ : G →* MatIso I I} (h : Frozen φ P) {w : MatIso I I}
    (hw : ∀ g, Commute (φ g) w) :
    Frozen φ (w.act P) := by
  intro g
  rw [← MatIso.mul_act, (hw g).eq, MatIso.mul_act, h g]

namespace Projects

variable {φ}

theorem act (h : Projects φ F P) {w : MatIso I I}
    (hw : ∀ g, Commute (φ g) w) :
    Projects φ (w.act F) (w.act P) := by
  refine ⟨h.source.act w, h.l2.act w, h.fixed.act hw, ?_⟩
  intro Q hq hz
  have j := h.pyth (hq.act w.symm) (hz.act fun g => (hw g).inv_right)
  rw [MatIso.nd2_act, ← w.act_symm_act Q, MatIso.nd2_act, MatIso.nd2_act]
  exact j

theorem motion (h : Projects φ F P) {w : MatIso I I}
    (hw : ∀ g, Commute (φ g) w) :
    P.moved2 w ≤ F.moved2 w :=
  h.contract (h.act hw)

theorem fixes (h : Projects φ F P) {w : MatIso I I}
    (hw : ∀ g, Commute (φ g) w) (hf : w.act F = F) :
    w.act P = P := by
  have j := h.act hw
  rw [hf] at j
  exact j.eq h

end Projects

end OAI.NumberTheory.Langlands.ArrayLens
