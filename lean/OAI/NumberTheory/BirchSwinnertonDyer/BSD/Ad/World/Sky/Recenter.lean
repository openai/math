module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Spec
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.RC.Proof

/-! Finite-bottom recentering (Ad H.2). On capped states, `recenter` preserves
distances and tensor products and does not increase the hole cost of a tuple. -/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky

open RS

private theorem hasKit : Nonempty RecenterKit := by
  exact RC.hasKit

private opaque kit : RecenterKit := hasKit.some

variable {S : World} {X Y Q K : Type} [AddCommGroup X] [Finite X]
    [AddCommGroup Y] [Finite Y] [AddCommGroup Q] [Finite Q] [AddCommGroup K] [Finite K]

/-- Recenter to finite bottoms. Intended for `x.Caps 0 t`. -/
def recenter (x : S.Sky X) (t : ℝ) : S.Flight X := kit.recenter x t

theorem dist_recenter {x y : S.Sky X} {t : ℝ} (hx : x.Caps 0 t) (hy : y.Caps 0 t) :
    dist (recenter x t) (recenter y t) = dist x y :=
  kit.dist_recenter hx hy

theorem recenter_ten {x : S.Sky X} {y : S.Sky Y} {t : ℝ}
    (hx : x.Caps 0 t) (hy : y.Caps 0 t) :
    recenter (x ⊗ₛ y) t = recenter x t ⊗ₛ recenter y t :=
  kit.recenter_ten hx hy

theorem recenter_perm {x : S.Sky X} {t : ℝ} (e : X ≃+ Y)
    (hx : x.Caps 0 t) :
    recenter (e.toEquiv ◂ₛ x) t = e.toEquiv ◂ₛ recenter x t :=
  kit.recenter_perm e hx

variable (S X) in
theorem recenter_beacon {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    recenter (S.beacon X s) t = S.breeze X s :=
  kit.recenter_beacon S X hs hst

theorem j_recenter
    {M : Type} [MetricSpace M] [Surface M] [GoodMetric M] [CompactSpace M] [ConnectedSpace M]
    {ι : Type} [Finite ι] [Nonempty ι] (H : Config M ι)
    {x : ι → S.Sky X} {t : ℝ} (hx : ∀ i, (x i).Caps 0 t) :
    W.j H (fun i => recenter (x i) t) ≤ W.j H x :=
  kit.j_recenter H hx

variable (S) in
theorem caps_probe (F : Flag X Q K) {t : ℝ} (ht : 0 ≤ t) :
    (F.e.symm ◂ₛ (S.beacon Q t ⊗ₛ S.beacon K 0)).Caps 0 t :=
  kit.caps_probe S F ht

variable (S) in
theorem recenter_flag (F : Flag X Q K) {t : ℝ} (ht : 0 ≤ t) :
    recenter (F.e.symm ◂ₛ (S.beacon Q t ⊗ₛ S.beacon K 0)) t =
      F.e.symm ◂ₛ (S.breeze Q t ⊗ₛ (0 : S.Flight K)) :=
  kit.recenter_flag S F ht

theorem recenter_step
    {α : Type} [Finite α] {a b c : α → Band} (h : Labels.Split a b c)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) {x : S.Sky (Labels a)} (hx : x.Caps 0 t) :
    dist (recenter x t)
        (h.equiv.symm ◂ₛ ((0 : S.Flight (Labels b)) ⊗ₛ S.breeze (Labels c) s)) ≤
      dist x (h.equiv.symm ◂ₛ (S.beacon (Labels b) 0 ⊗ₛ S.beacon (Labels c) s)) +
        8 * t * Nat.card α :=
  kit.recenter_step h hs hst hx

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky
