module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Air
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.CapsDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.IIDW
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Band
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Template

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World

open H.Row RS CAT

section
variable (S : World) (X Y : Type) [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]

private opaque breezeBox :
    {f : (S : World) → (X : Type) → [Finite X] → [Nonempty X] → ℝ → S.Flight X //
      ∀ S X [Finite X] [Nonempty X] t, f S X t = S.flight (S.a.ghz _ 0 (S.k*t))} :=
  ⟨_,fun _ _ _ _ _ => rfl⟩

/-- The finite-bottom anchor (bottom at zero, `t ≥ 0`). -/
def breeze (t : ℝ) : S.Flight X := breezeBox.val S X t

theorem breeze_eq (t : ℝ) : S.breeze X t = S.flight (S.a.ghz _ 0 (S.k*t)) :=
  breezeBox.property S X t

@[simp] theorem breeze_zero : S.breeze X 0 = 0 := by simp [breeze_eq]

theorem ten_breeze (t : ℝ) : S.breeze X t ⊗ₛ S.breeze Y t = S.breeze (X × Y) t := by
  rw [breeze_eq, breeze_eq, breeze_eq, ten_flight, S.a.ten_ghz (S.rated_fullReg X)
    (S.rated_fullReg Y), S.a.perm_ghz]

variable {X Y} in
@[simp] theorem perm_breeze (e : X ≃ Y) (t : ℝ) :
    e ◂ₛ S.breeze X t = S.breeze Y t := by
  rw [breeze_eq, breeze_eq, perm_flight, S.a.perm_ghz]

theorem dist_breeze_sq {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dist (S.breeze X s) (S.breeze X t)^2 = (s-t)^2 * Info.bits X := by
  rw [breeze_eq, breeze_eq, dist_flight, mul_pow,
    S.a.dist_ghz_sq _ (mul_nonneg S.k_pos.le hs) (mul_nonneg S.k_pos.le ht),
    S.rate_fullReg X, S.μ_sq]
  field_simp [S.k_pos.ne']
  ring

theorem dist_breeze {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dist (S.breeze X s) (S.breeze X t) = |s-t| * √(Info.bits X) :=
  (sq_eq_sq₀ dist_nonneg (by positivity)).mp (by
    rw [dist_breeze_sq _ _ hs ht, mul_pow, sq_abs, Real.sq_sqrt (Info.bits_nonneg X)])

theorem ray_breeze : Ray (S.breeze X) (√(Info.bits X)) :=
  fun _ _ => S.dist_breeze X

theorem dist_breeze_zero {t : ℝ} (ht : 0 ≤ t) :
    dist (S.breeze X t) 0 = t * √(Info.bits X) := by
  rw [← breeze_zero S X, dist_breeze _ _ ht le_rfl, sub_zero, abs_of_nonneg ht]

end

/-- Specification shared with the implementation of the recentering theorem. -/
structure RecenterKit where
  recenter {S : World} {X : Type} [AddCommGroup X] [Finite X]
      (x : S.Sky X) (t : ℝ) : S.Flight X
  dist_recenter {S : World} {X : Type} [AddCommGroup X] [Finite X]
      {x y : S.Sky X} {t : ℝ} (hx : x.Caps 0 t) (hy : y.Caps 0 t) :
      dist (recenter x t) (recenter y t) = dist x y
  recenter_ten {S : World} {X : Type} [AddCommGroup X] [Finite X]
      {Y : Type} [AddCommGroup Y] [Finite Y]
      {x : S.Sky X} {y : S.Sky Y} {t : ℝ}
      (hx : x.Caps 0 t) (hy : y.Caps 0 t) :
      recenter (x ⊗ₛ y) t = recenter x t ⊗ₛ recenter y t
  recenter_perm {S : World} {X : Type} [AddCommGroup X] [Finite X]
      {Y : Type} [AddCommGroup Y] [Finite Y]
      {x : S.Sky X} {t : ℝ} (e : X ≃+ Y)
      (hx : x.Caps 0 t) :
      recenter (e.toEquiv ◂ₛ x) t = e.toEquiv ◂ₛ recenter x t
  recenter_beacon (S : World) (X : Type) [AddCommGroup X] [Finite X]
      {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
      recenter (S.beacon X s) t = S.breeze X s
  j_recenter {S : World} {X : Type} [AddCommGroup X] [Finite X]
      {M : Type} [MetricSpace M] [Surface M] [GoodMetric M] [CompactSpace M] [ConnectedSpace M]
      {ι : Type} [Finite ι] [Nonempty ι] (H : Config M ι)
      {x : ι → S.Sky X} {t : ℝ} (hx : ∀ i, (x i).Caps 0 t) :
      W.j H (fun i => recenter (x i) t) ≤ W.j H x
  caps_probe (S : World) {X : Type} [AddCommGroup X] [Finite X]
      {Q : Type} [AddCommGroup Q] [Finite Q] {K : Type} [AddCommGroup K] [Finite K]
      (F : Flag X Q K) {t : ℝ} (ht : 0 ≤ t) :
      (F.e.symm ◂ₛ (S.beacon Q t ⊗ₛ S.beacon K 0)).Caps 0 t
  recenter_flag (S : World) {X : Type} [AddCommGroup X] [Finite X]
      {Q : Type} [AddCommGroup Q] [Finite Q] {K : Type} [AddCommGroup K] [Finite K]
      (F : Flag X Q K) {t : ℝ} (ht : 0 ≤ t) :
      recenter (F.e.symm ◂ₛ (S.beacon Q t ⊗ₛ S.beacon K 0)) t =
        F.e.symm ◂ₛ (S.breeze Q t ⊗ₛ (0 : S.Flight K))
  recenter_step {S : World}
      {α : Type} [Finite α] {a b c : α → Band} (h : Labels.Split a b c)
      {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) {x : S.Sky (Labels a)} (hx : x.Caps 0 t) :
      dist (recenter x t)
          (h.equiv.symm ◂ₛ ((0 : S.Flight (Labels b)) ⊗ₛ S.breeze (Labels c) s)) ≤
        dist x (h.equiv.symm ◂ₛ (S.beacon (Labels b) 0 ⊗ₛ S.beacon (Labels c) s)) +
          8 * t * Nat.card α

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World
