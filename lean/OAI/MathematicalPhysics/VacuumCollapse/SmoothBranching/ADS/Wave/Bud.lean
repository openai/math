module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFHuntChase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MemChart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIAF
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackAPITubeAlgebra

/-!
# No mixed output in a positive row from pure inputs

ADS hcell. Apply the ordered three-word exclusion, keeping arbitrary
satellite occupation factors, to see which positive rows can be sourced.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Bud

set_option autoImplicit false

public section

open ZoomCalc Mem Pack

variable [Request] [Design] [Block] [Loom]
variable {C : Canopy} {primary e : Bool}

omit [Loom] in
private theorem slots_ne {L : K} {x y z : Rad}
    (h : afOrder L x y z ≠ 0) : x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> apply h
  · simpa using afOrder_add_fst L 0 0 y z
  · simpa using afOrder_add_snd L x 0 0 z
  · simpa using afOrder_add_thd L x y 0 0

theorem G_enter [Through] [AFTheory] {x : Bud} (xe : ∀ w, ess (x.X w))
    {w} (h : x.G w ≠ 0) :
    x.X w ≠ 0 ∨ ∃ u v z : Word, u+v-z = w ∧ afOrder 0 (x.X u) (x.X v) (x.X z) ≠ 0 := by
  by_contra! H
  have hz (u v) : af 0 (x.X u) (x.X v) (x.X (u+v-w)) = 0 := by
    rw [af_eq_order (xe _) (xe _), H.2 _ _ _ (by abel), H.2 _ _ _ (by abel), add_zero, smul_zero]
  apply h
  funext p
  simp only [G, H.1, smul_zero, sub_zero, Pi.sub_apply, Pi.add_apply, afG, afLog,
    hz, Pi.zero_apply, integralZ_zero, mADens, rang]
  have hd : difZ (0 : Rad) p (spinGen x.w p) = 0 := difZ_const 0 p _
  rw [hd, smul_zero, add_zero, sub_zero]

private theorem pure_combo {u v z : Word} (hu : C.Positive u) (hv : C.Positive v)
    (hz : C.Positive z)
    (eq : ∀ i j k, u i ≠ 0 → v j ≠ 0 → z k ≠ 0 → C.flag i = C.flag j ∧ C.flag j = C.flag k) :
    C.Pure (u+v-z) := by
  obtain ⟨i, hi⟩ := hu.1.2
  obtain ⟨j, hj⟩ := hv.1.2
  obtain ⟨k, hk⟩ := hz.1.2
  suffices h : ∀ n, (u+v-z) n ≠ 0 → C.flag n = C.flag j from
    fun a b ha hb => (h a ha).trans (h b hb).symm
  intro n hn
  by_cases e₁ : u n ≠ 0
  · exact (eq _ _ _ e₁ hj.1 hk.1).1
  by_cases e₂ : v n ≠ 0
  · exact (eq _ _ _ hi.1 e₂ hk.1).1.symm.trans (eq _ _ _ hi.1 hj.1 hk.1).1
  have e₃ : z n ≠ 0 := by
    push Not at e₁ e₂
    simpa only [Pi.sub_apply, Pi.add_apply, e₁, e₂, add_zero, zero_sub, neg_ne_zero] using hn
  exact (eq _ _ _ hi.1 hj.1 e₃).2.symm
variable [Through] [AFTheory] [ChaseTheory] {p : ℝ} {x : Bud}

private theorem pick (hc : C.Valid primary 1.1) (he : e ≤ primary)
    (hp : p ≤ 1.1) (hx : Sheaf.Fits C e p x.X)
    (pure : ∀ w, x.X w ≠ 0 → C.Pure w)
    {w} (hw : C.Positive w) (hg : x.G w ≠ 0) :
    x.X w ≠ 0 ∨ ∃ u v z : Word, u+v-z = w ∧
      (x.X u ≠ 0 ∧ x.X v ≠ 0 ∧ x.X z ≠ 0) ∧
      ∀ i j k, u i ≠ 0 → v j ≠ 0 → z k ≠ 0 →
        C.flag i = C.flag j ∧ C.flag j = C.flag k := by
  have tube (w) := hx.tube w _ hp (.inr hc.fits)
  have xe (w) : ess (x.X w) := by
    obtain ⟨_,_,a,b,h⟩ := tube w
    exact h.symm ▸ a.ess.add b.ess
  rcases G_enter xe hg with h|⟨u,v,z,rfl,k⟩
  · exact .inl h
  obtain ⟨a,b,c⟩ := slots_ne k
  rcases ChaseTheory.chase hc (hx.shot a) (hx.shot b) (hx.shot c) hw
    (pure _ a) (pure _ b) (pure _ c) he (tube _) (tube _) (tube _) k with rfl|eq
  · exact .inl (by simpa using a)
  · exact .inr ⟨_,_,_,rfl,⟨a,b,c⟩,eq⟩
theorem G_pure (hc : C.Valid primary 1.1) (he : e ≤ primary)
    (hp : p ≤ 1.1) (hx : Sheaf.Fits C e p x.X)
    (pure : ∀ w, x.X w ≠ 0 → C.Pure w)
    {w} (hw : C.Positive w) (hg : x.G w ≠ 0) : C.Pure w := by
  rcases pick hc he hp hx pure hw hg with h|⟨u,v,z,rfl,⟨a,b,c⟩,eq⟩
  · exact pure _ h
  exact pure_combo (hx.shot a) (hx.shot b) (hx.shot c) eq

theorem G_car (hc : C.Valid true 1.1) (hp : p ≤ 1.1) (hx : Sheaf.Fits C e p x.X)
    (car : ∀ w, x.X w ≠ 0 → ∃ i, Stem.car i = w)
    {w} (hw : C.Positive w) (hg : x.G w ≠ 0) : ∃ i, Stem.car i = w := by
  have pure (u) (hne : x.X u ≠ 0) : C.Pure u := by
    obtain ⟨i,rfl⟩ := car _ hne
    simp [Canopy.Pure, Stem.car, Pi.single_apply]
  rcases pick hc (by simp) hp hx pure hw hg with h|⟨u,v,z,rfl,⟨a,b,c⟩,eq⟩
  · exact car _ h
  obtain ⟨j,rfl⟩ := car _ b
  obtain ⟨k,rfl⟩ := car _ c
  obtain ⟨i,hi⟩ := (hx.shot a).1.2
  obtain ⟨e₁,e₂⟩ := eq i j k hi.1 (by simp [Stem.car]) (by simp [Stem.car])
  rw [hc.basic.single rfl j k (e₁ ▸ hi.2.1) e₂, add_sub_cancel_right]
  exact car _ a

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Bud
