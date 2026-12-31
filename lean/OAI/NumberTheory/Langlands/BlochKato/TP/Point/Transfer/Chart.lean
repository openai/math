module

public import OAI.NumberTheory.Langlands.BlochKato.TP.MigrationFleet
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Transfer.Bridge

/-!
# The slot bridge

For finite cuts (Cart), a slot of the fleet identifies with the transfer of
the corresponding slots; as complexes and hence also on cohomology. Likewise
for the first step, the `w` subcomplexes. There is no regularity requirement.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Filter Scale Studio
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {I : ℕ → Type}
variable {c l : Set (HD I K)} {c' l' : RowSeq I (Set (Paint K))}
variable {d e : HD I K} {d' e' : RowSeq I (Paint K)}

namespace Point.Transfer

open DC Function

variable {E : ℕ → Point} {s : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
  (T : Point.Transfer E uf.ultra s κ)
  (F : ∀ n, I n → Fabric (E n).R (Paint K))

section Sub

variable {X : ∀ n, I n → DC (E n).R}
variable {B : (T.dc X).Sub} (A : ∀ n i, (X n i).Sub)
  (h : B.space = T.lane (fun n i => (A n i).space))

@[no_expose]
def subBridge (h : B.space = T.lane (fun n i => (A n i).space)) :
    T.Bridge B.cx (fun n i => (A n i).cx) where
  cross := {
    f := (T.lanesIn _ h).toLinearMap
    d_f := by
      intro x
      apply T.lanes_ext
      filter_upwards [T.rep_lanesIn _ h x, T.rep_lanesIn _ h (B.cx.d x),
        T.rep_dc_d (fun n i => (A n i).cx) (T.lanesIn _ h x), T.rep_dc_d _ x.val] with ω a b c d i
      simp only [LinearEquiv.coe_coe, c]
      apply Subtype.ext
      rw [b, Sub.cx_d, Sub.cx_d, d, a]
    p_f := by
      intro j x
      apply T.lanes_ext
      filter_upwards [T.rep_lanesIn _ h x, T.rep_lanesIn _ h (B.cx.p j x),
        T.rep_dc_p (fun n i => (A n i).cx) j (T.lanesIn _ h x), T.rep_dc_p _ j x.val] with ω a b c d i
      simp only [LinearEquiv.coe_coe, c]
      apply Subtype.ext
      rw [b, Sub.cx_p, Sub.cx_p, d, a]
  }
  bij := (T.lanesIn _ h).bijective

lemma rep_subBridge (x : B.space) :
    ∀ᶠ ω in T.env, ∀ i, ((T.subBridge A h).rep x ω i).val = T.rep x.val ω i :=
  T.rep_lanesIn _ h x

end Sub

@[no_expose]
def wChart (hd : Draw d d') :
    T.Bridge ((T.fleet F).w d).cx (fun n i => ((F n i).w (d' n i)).cx) :=
  T.subBridge _ (T.fleet_w F hd)

lemma rep_wChart (hd : Draw d d') (x : ((T.fleet F).w d).space) :
    ∀ᶠ ω in T.env, ∀ i, ((T.wChart F hd).rep x ω i).val = T.rep x.val ω i :=
  T.rep_subBridge _ _ _

private def rfRows (c' : RowSeq I (Set (Paint K))) (hd : Draw d d') :
    ((T.fleet F).w d).cx ⟶d T.dc (fun n i => (F n i).slot (c' n i) (d' n i)) :=
  (T.dcMap (fun n i => (F n i).rf (c' n i) (d' n i))).comp (T.wChart F hd).cross

private lemma rfRows_surj (c' : RowSeq I (Set (Paint K))) (hd : Draw d d') :
    Surjective (T.rfRows F c' hd).f :=
  (T.flock_surjective _ (.of_forall fun n i => (F n i).rf_surj _ _)).comp
    (T.wChart F hd).bij.2

private lemma rep_rfRows (c' : RowSeq I (Set (Paint K))) (hd : Draw d d')
    (x : ((T.fleet F).w d).space) :
    ∀ᶠ ω in T.env, ∀ i, T.rep ((T.rfRows F c' hd).f x) ω i =
      ((F _ i).rf (c' _ i) (d' _ i)).f ((T.wChart F hd).rep x ω i) :=
  T.rep_dcMap (fun n i => (F n i).rf (c' n i) (d' n i)) ((T.wChart F hd).cross.f x)

private lemma rfRows_zero (hc : Cart c c') (hd : Draw d d')
    (x : ((T.fleet F).w d).space) :
    (T.rfRows F c' hd).f x = 0 ↔ x.val ∈ ((T.fleet F).den c d).space := by
  rw [lanes_zero_iff, T.fleet_den F hc hd, mem_lane]
  apply eventually_congr
  filter_upwards [T.rep_rfRows F c' hd x, T.rep_wChart F hd x] with ω h a
  apply forall_congr'
  intro i
  rw [h, Fabric.rf_zero, a]

private def crossSlot (hc : Cart c c') (hd : Draw d d') :
    (T.fleet F).slot c d ⟶d T.dc (fun n i => (F n i).slot (c' n i) (d' n i)) :=
  (((T.fleet F).den c d).inside _).liftQ (T.rfRows F c' hd)
    (fun x hx => (T.rfRows_zero F hc hd x).mpr hx)

private lemma crossSlot_rf (hc : Cart c c') (hd : Draw d d')
    (x : ((T.fleet F).w d).space) :
    (T.crossSlot F hc hd).f (((T.fleet F).rf c d).f x) = (T.rfRows F c' hd).f x := rfl

/-- Slot identification for finite cuts. -/
@[no_expose]
def slotChart (hc : Cart c c') (hd : Draw d d') :
    T.Bridge ((T.fleet F).slot c d) (fun n i => (F n i).slot (c' n i) (d' n i)) where
  cross := T.crossSlot F hc hd
  bij := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x
      obtain ⟨y, rfl⟩ := (T.fleet F).rf_surj _ _ x
      rw [crossSlot_rf, Fabric.rf_zero]
      exact (T.rfRows_zero F hc hd y).mp
    · intro x
      obtain ⟨y, rfl⟩ := T.rfRows_surj F c' hd x
      exact ⟨_, T.crossSlot_rf F hc hd y⟩

lemma zoom_rf (hc : Cart c c') (hd : Draw d d') :
    (T.wChart F hd).Zoom (T.slotChart F hc hd) ((T.fleet F).rf c d)
      (fun n i => (F n i).rf (c' n i) (d' n i)) := by
  intro x
  unfold Bridge.rep slotChart
  simp only [crossSlot_rf]
  exact T.rep_rfRows F c' hd x

@[no_expose]
def WChart (hd : Draw d d') :
    (T.fleet F).W d ≃ₗ[T.target.R] T.lanes (fun n i => (F n i).W (d' n i)) :=
  T.lanesIn _ (T.fleet_W F hd)

lemma rep_WChart (hd : Draw d d') (x : (T.fleet F).W d) :
    ∀ᶠ ω in T.env, ∀ i, (T.rep (T.WChart F hd x) ω i).val = T.rep x.val ω i :=
  T.rep_lanesIn _ _ x

end Point.Transfer
end OAI.NumberTheory.Langlands.BlochKato.TP
